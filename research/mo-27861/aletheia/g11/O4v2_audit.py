"""Independent coverage audit of the O4 corollary pipeline. Does not rewrite inputs."""
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path

here = Path(__file__).resolve().parent
census = here.parents[1] / "search" / "out"
out = []


def log(s=""):
    out.append(str(s))


def primes(m):
    res, d = [], 2
    while d * d <= m:
        if m % d == 0:
            res.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        res.append(m)
    return res


def ppart(m, ps):
    r = 1
    for p in ps:
        while m % p == 0:
            m //= p
            r *= p
    return r


def data_lines(path):
    rows = []
    done = False
    for line in path.read_text(encoding="ascii", errors="replace").splitlines():
        if not line or line.startswith("#"):
            if "DONE" in line:
                done = True
            continue
        rows.append(line.split())
    return rows, done


# census completeness and extract agreement
rows = {}
for path in census.glob("ag_*_*.txt"):
    order = int(path.stem.split("_")[1])
    if order > 511:
        continue
    for line in path.read_text().splitlines():
        n, i, flag, s, target, index, zaut = line.split()
        key = int(n), int(i)
        value = flag, int(s)
        previous = rows.setdefault(key, value)
        if previous != value or key[0] != order:
            log(f"census conflict {key}")
expected = 0
missing_nr = []
for n in range(1, 512):
    nr_path = census / f"nr_{n}.txt"
    if not nr_path.exists():
        missing_nr.append(n)
        continue
    expected += int(nr_path.read_text())
log(f"census keys {len(rows)} expected sum nr {expected} missing nr files {missing_nr}")
big = []
for (n, i), (flag, s) in rows.items():
    if flag in {"cyc", "zl"}:
        continue
    if flag not in {"ok", "big"} or s <= 511:
        continue
    big.append((n, i, s))
all_txt = []
for line in (here / "O4_all.txt").read_text().splitlines():
    if line:
        n, i, s = line.split()
        all_txt.append((int(n), int(i), int(s)))
log(f"extract big {len(big)} O4_all {len(all_txt)} equal {sorted(big) == sorted(all_txt)}")

# stage 1
s1 = []
s1_done = []
max_h = 0
h_ge = 0
for f in sorted(here.glob("O4_check1_p*.out")):
    recs, done = data_lines(f)
    s1_done.append((f.name, done, len(recs)))
    for w in recs:
        n, i, s, z, h = map(int, w[:5])
        s1.append((n, i, s, z, h))
        max_h = max(max_h, h)
        if h >= 2**39:
            h_ge += 1
log(f"stage1 parts {s1_done} rows {len(s1)} distinct {(len(set((a,b) for a,b,_,_,_ in s1)))} max h {max_h} h>=2^39 {h_ge}")

# stage invariants
inv = {}
s3in_done = []
for f in sorted(here.glob("O4_check3_p*.out")):
    recs, done = data_lines(f)
    s3in_done.append((f.name, done, len(recs)))
    for w in recs:
        n, i, s = int(w[0]), int(w[1]), int(w[2])
        zi = [int(x) for x in w[3].split(",")] if w[3] != "1" else []
        ai = [int(x) for x in w[4].split(",")] if w[4] != "1" else []
        nil = w[5] == "true"
        inv[n, i] = (s, zi, ai, nil)
log(f"stage-invariant parts {s3in_done} rows {len(inv)}")
s1_keys = {(n, i) for n, i, _, _, _ in s1}
log(f"stage1 keys equal invariant keys {s1_keys == set(inv)}")

# recompute stage-2 keep with two exponent caps; compare to O4_stage2.txt
def roles_for(n, s, zi, ai, nil, amax):
    z = 1
    for x in zi:
        z *= x
    if z == 0 or (s * z) % n:
        return []
    o = s * z // n
    h = 1
    for a in ai:
        for b in zi:
            h *= gcd(a, b)
    pz = primes(z)
    roles = []
    m = pz[0] if len(pz) == 1 and nil else 1
    if len(pz) == 1:
        p = pz[0]
        if (len(zi) == 1 or z == p * p) and ppart(o, [p]) == o and h * n >= s * m:
            roles.append("K")
        if ppart(o, [p]) == o:
            c = p
            a = 1
            while a <= amax and c <= h:
                if c * n >= s * m and (c * n) % s == 0 and ppart(c * n // s, [p]) == c * n // s:
                    roles.append("La" if a != 2 else "La/Lb")
                a += 1
                c *= p
            if a > amax and p ** amax <= h and p ** (amax + 1) <= h:
                # truncated while a larger power still <= h
                roles.append("TRUNC")
    if len(pz) == 2 and z == pz[0] * pz[1] and ppart(o, pz) == o and h * n >= s:
        roles.append("Kpq")
    for q in pz:
        hit = False
        for p in range(2, q):
            if any(p % d == 0 for d in range(2, p)):
                continue
            if not set(pz) <= {p, q}:
                continue
            c = p * q
            if c <= h and c * n >= s and (c * n) % s == 0 and ppart(o, [p, q]) == o \
                    and ppart(c * n // s, [p, q]) == c * n // s:
                roles.append("Lpq")
                hit = True
                break
        if hit:
            break
    return sorted(set(roles))


file_s2 = {}
for line in (here / "O4_stage2.txt").read_text().splitlines():
    if not line:
        continue
    n, i, s, roles = line.split()
    file_s2[int(n), int(i)] = (int(s), roles)
re_39 = {}
re_80 = {}
trunc = []
for (n, i), (s, zi, ai, nil) in inv.items():
    r39 = roles_for(n, s, zi, ai, nil, 39)
    r80 = roles_for(n, s, zi, ai, nil, 80)
    if "TRUNC" in r39 or "TRUNC" in r80:
        trunc.append((n, i, r39, r80))
    r39 = [x for x in r39 if x != "TRUNC"]
    r80 = [x for x in r80 if x != "TRUNC"]
    if r39:
        re_39[n, i] = (s, ",".join(r39))
    if r80:
        re_80[n, i] = (s, ",".join(r80))
log(f"stage2 file {len(file_s2)} recompute a<=39 {len(re_39)} equal {file_s2 == re_39}")
log(f"recompute a<=80 {len(re_80)} equal to a<=39 {re_39 == re_80} trunc flags {len(trunc)}")
by_order = Counter(n for n, _ in file_s2)
log(f"stage2 order 256 {by_order[256]} 384 {by_order[384]} other {sum(v for k,v in by_order.items() if k not in (256,384))}")

# stage 3
s3_all = {}
s3_keep = {}
s3_done = []
dup3 = []
for f in sorted(here.glob("O4_check4_p*.out")):
    recs, done = data_lines(f)
    s3_done.append((f.name, done, len(recs)))
    for w in recs:
        n, i, s, c, ok = int(w[0]), int(w[1]), int(w[2]), int(w[3]), w[4]
        key = n, i
        if key in s3_all and s3_all[key] != (s, c, ok):
            dup3.append((key, s3_all[key], (s, c, ok)))
        s3_all[key] = (s, c, ok)
        if ok == "true":
            s3_keep[key] = (s, c)
log(f"stage3 parts {s3_done} rows {len(s3_all)} keep {len(s3_keep)} disagreements {len(dup3)}")
need = {k for k in file_s2 if k[0] not in (256, 384)}
log(f"stage2 nonexceptional {len(need)} missing from stage3 {len(need - set(s3_all))} extra {len(set(s3_all) - need)}")
bad_exc = [k for k in s3_all if k[0] in (256, 384)]
log(f"stage3 exceptional-order rows {len(bad_exc)}")

# stage 4
s4 = defaultdict(list)
s4_done = []
hits = []
for f in sorted(here.glob("O4_check6_p*.out")):
    recs, done = data_lines(f)
    s4_done.append((f.name, done, len(recs)))
    for w in recs:
        key = int(w[0]), int(w[1])
        s4[key].append(w)
        if w[-1] == "true":
            hits.append(w)
log(f"stage4 parts {s4_done} keys {len(s4)} hit lines {len(hits)}")
missing4 = sorted(set(s3_keep) - set(s4))
extra4 = sorted(set(s4) - set(s3_keep))
log(f"stage4 missing {len(missing4)} extra {len(extra4)}")
disagree = []
reasons = Counter()
for key, lines in s4.items():
    parsed = []
    for w in lines:
        if w[4] == "false":
            reason = "Gaschuetz"
        elif w[5] == "O1-fails":
            reason = "O1"
        elif w[5] == "I-fails":
            reason = "I"
        elif w[-1] == "true":
            reason = "HIT"
        else:
            reason = "Aut"
        parsed.append(reason)
    if len(set(parsed)) > 1:
        disagree.append((key, parsed))
    reasons[parsed[-1]] += 1
log(f"stage4 reason counts {dict(reasons)} duplicate-key disagreements {len(disagree)}")
log(f"duplicate keys {sum(1 for v in s4.values() if len(v) > 1)}")

# valuation identity used in (2a), odd p^a
def v_p(m, p):
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v


def phi(m):
    r, d = m, 2
    while d * d <= m:
        if m % d == 0:
            r = r // d * (d - 1)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        r = r // m * (m - 1)
    return r


bad_v = []
ps = []
d = 3
while d < 200:
    if all(d % k for k in range(2, int(d ** 0.5) + 1)):
        ps.append(d)
    d += 1
for p in ps:
    pa = 1
    for a in range(1, 40):
        pa *= p
        if pa > 10**18:
            break
        got = v_p(phi(phi(pa)), p)
        expect = max(a - 2, 0)
        if got != expect or a <= expect:
            bad_v.append((p, a, got, expect))
log(f"valuation identity failures {bad_v[:5]} count {len(bad_v)}")

text = "\n".join(out) + "\n"
(here / "O4v2_audit.out").write_text(text, encoding="ascii")
print(text)

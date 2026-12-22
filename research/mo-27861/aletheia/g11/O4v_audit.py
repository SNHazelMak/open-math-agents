"""Independent audit of O4 computational pipeline. Writes O4v_audit.out."""
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path

here = Path(__file__).resolve().parent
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


def roles_for(n, s, zi, ai, nil, amax):
    z = 1
    for x in zi:
        z *= x
    if (s * z) % n:
        return z, None, []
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
            while c <= h and a <= amax:
                if c * n >= s * m and (c * n) % s == 0 and ppart(c * n // s, [p]) == c * n // s:
                    roles.append("La")
                    break
                a += 1
                c *= p
            else:
                if a > amax and p ** (amax + 1) <= h:
                    roles.append("LA_TRUNC")
    if len(pz) == 2 and z == pz[0] * pz[1] and ppart(o, pz) == o and h * n >= s:
        roles.append("Kpq")
    for q in pz:
        for p in range(2, q):
            if any(p % d == 0 for d in range(2, p)):
                continue
            if not set(pz) <= {p, q}:
                continue
            c = p * q
            if c <= h and c * n >= s and (c * n) % s == 0 and ppart(o, [p, q]) == o \
                    and ppart(c * n // s, [p, q]) == c * n // s:
                roles.append("Lpq")
                break
    return z, h, roles


# stage-1
s1 = {}
s1_counts = Counter()
for f in sorted(here.glob("O4_check1_p*.out")):
    for line in f.read_text().splitlines():
        if not line or line.startswith("#"):
            if line.startswith("#"):
                s1_counts[f.name] += 0
            continue
        n, i, s, z, h = map(int, line.split())
        s1[n, i] = (s, z, h)
log(f"stage1 survivors {len(s1)}")
big_h = [(n, i, s, z, h) for (n, i), (s, z, h) in s1.items() if h >= 2 ** 39]
log(f"stage1 with h>=2^39: {len(big_h)}")
for row in sorted(big_h)[:30]:
    log(f"  {row}")
log(f"stage1 h>=2^39 by order: {sorted(Counter(n for n,_,_,_,_ in big_h).items())}")
need_big_c = [(n, i, s, z, h) for (n, i), (s, z, h) in s1.items()
              if h >= 2 ** 40 and s / n > 2 ** 39 and n not in (256, 384)]
log(f"stage1 outside 256/384 with h>=2^40 and s/n>2^39: {len(need_big_c)}")
for row in sorted(need_big_c)[:40]:
    log(f"  {row}")

# stage-2 recompute from check3, comparing amax 39 vs 80
rows = []
for f in sorted(here.glob("O4_check3_p*.out")):
    for line in f.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        n, i, s, zi, ai, nil = line.split()
        rows.append((int(n), int(i), int(s), [int(x) for x in zi.split(",")],
                     [int(x) for x in ai.split(",")], nil == "true"))
log(f"stage3-input rows {len(rows)}")
miss = []
kept39 = kept80 = 0
for n, i, s, zi, ai, nil in rows:
    _, h, r39 = roles_for(n, s, zi, ai, nil, 39)
    _, _, r80 = roles_for(n, s, zi, ai, nil, 80)
    if r39:
        kept39 += 1
    if r80:
        kept80 += 1
    if ("LA_TRUNC" in r80 or (set(r80) - {"LA_TRUNC"}) != (set(r39) - {"LA_TRUNC"})) and n not in (256, 384):
        miss.append((n, i, s, h, r39, r80))
    elif "LA_TRUNC" in r80 and n in (256, 384):
        pass
log(f"recomputed keep a<=39 {kept39} a<=80 {kept80}")
log(f"non-256/384 truncation discrepancies {len(miss)}")
for row in miss[:40]:
    log(f"  {row}")

# how many LA_TRUNC at all
trunc = []
for n, i, s, zi, ai, nil in rows:
    _, h, r80 = roles_for(n, s, zi, ai, nil, 80)
    if "LA_TRUNC" in r80:
        trunc.append((n, i, s, h, r80))
log(f"LA_TRUNC any order {len(trunc)} by order {sorted(Counter(t[0] for t in trunc).items())}")

# stage2 file
stage2 = {}
for line in (here / "O4_stage2.txt").read_text().splitlines():
    if not line:
        continue
    parts = line.split()
    stage2[int(parts[0]), int(parts[1])] = int(parts[2])
log(f"stage2 file rows {len(stage2)}")

# stage3
s3 = {}
s3_all = {}
bad_s3 = []
for f in sorted(here.glob("O4_check4_p*.out")):
    for line in f.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        w = line.split()
        if len(w) != 5:
            bad_s3.append(line)
            continue
        n, i, s, c = map(int, w[:4])
        ok = w[4]
        s3_all[n, i] = (s, c, ok, f.name)
        if ok == "true":
            s3[n, i] = (s, c)
log(f"stage3 rows {len(s3_all)} survivors {len(s3)} badlines {len(bad_s3)}")
log(f"stage3 orders 256/384: {sum(1 for n,_ in s3_all if n in (256,384))}")
missing_s3 = [k for k in stage2 if k[0] not in (256, 384) and k not in s3_all]
extra_s3 = [k for k in s3_all if k not in stage2]
log(f"stage2 non-256/384 missing from stage3 {len(missing_s3)} extra {len(extra_s3)}")

# stage4
decisions = defaultdict(list)
bad_s4 = []
hits = []
for f in sorted(here.glob("O4_check6_p*.out")):
    for lineno, line in enumerate(f.read_text().splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        w = line.split()
        if len(w) < 7:
            bad_s4.append((f.name, lineno, line))
            continue
        key = int(w[0]), int(w[1])
        decisions[key].append((f.name, line))
        if w[-1] == "true":
            hits.append((f.name, line))
log(f"stage4 distinct keys {len(decisions)} badlines {len(bad_s4)} cycle-true {len(hits)}")
disagree = []
for key, items in decisions.items():
    reasons = []
    for _, line in items:
        w = line.split()
        if w[4] == "false":
            reasons.append("G")
        elif w[5] == "O1-fails":
            reasons.append("O1")
        elif w[5] == "I-fails":
            reasons.append("I")
        elif w[-1] == "true":
            reasons.append("HIT")
        else:
            reasons.append("A:" + w[5])
    if len(set(reasons)) > 1:
        disagree.append((key, reasons, items))
log(f"duplicate keys {sum(1 for v in decisions.values() if len(v)>1)} disagreements {len(disagree)}")
for row in disagree[:20]:
    log(f"  {row[0]} {row[1]}")
missing_s4 = sorted(k for k in s3 if k not in decisions)
log(f"stage3 survivors missing from stage4 {len(missing_s4)}")
log(f"missing by order {sorted(Counter(n for n,_ in missing_s4).items())}")
for k in missing_s4[:30]:
    log(f"  missing {k} {s3[k]}")
extra_s4 = [k for k in decisions if k not in s3]
log(f"stage4 keys not in stage3 survivors {len(extra_s4)}")

# reason counts using first decision
how = Counter()
for key, items in decisions.items():
    w = items[0][1].split()
    if w[4] == "false":
        how["G"] += 1
    elif w[5] == "O1-fails":
        how["O1"] += 1
    elif w[5] == "I-fails":
        how["I"] += 1
    elif w[-1] == "true":
        how["HIT"] += 1
    else:
        how["A"] += 1
log(f"reasons {dict(how)}")
(here / "O4v_audit.out").write_text("\n".join(out) + "\n", encoding="ascii")
print("\n".join(out))

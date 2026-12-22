"""Replay the O4 residue reduction. Run before GAP and with --audit afterwards."""
from collections import Counter
from math import prod
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
old = here.parent / "g11"
prev = here.parent / "g12"
graph = here.parents[1] / "search" / "out"


def lines(path):
    for line in path.read_text().splitlines():
        if line and not line.startswith("#"):
            yield line.split()


certified = {(int(n), int(i)): (int(s), role)
             for n, i, s, role in lines(old / "O4_stage2.txt") if n in ("256", "384")}
residue = {}
for n in (256, 384):
    for i, s, role in lines(prev / f"O4r_{n}.txt"):
        assert (n, int(i)) not in residue
        residue[n, int(i)] = int(s), role
assert residue == certified
assert Counter(n for n, i in residue) == {256: 53015, 384: 16778}

seen = set()
for n in (256, 384):
    for path in graph.glob(f"ag_{n}_*.txt"):
        for m, i, tag, s, *_ in lines(path):
            key = int(m), int(i)
            if key in residue:
                assert int(s) == residue[key][0] > 511 and key not in seen
                seen.add(key)
assert seen == set(residue)
print("g11 = g12; matching census orders:", len(seen))

prior = {}
for part in range(4):
    for i, s, c, tag in lines(prev / f"O4r_256_p{part}.out"):
        assert int(s) == residue[256, int(i)][0]
        assert int(i) not in prior
        prior[int(i)] = int(c), tag.split(":")[0]

counts, running = Counter(), {}
seen.clear()
for part in range(3):
    for n, i, s, z, ab, nil in lines(old / f"O4_check3_p{part}.out"):
        n, i, s = int(n), int(i), int(s)
        if (n, i) not in residue:
            continue
        assert (n, i) not in seen and s == residue[n, i][0]
        seen.add((n, i))
        z = list(map(int, z.split(",")))
        ab = list(map(int, ab.split(",")))
        assert nil in ("true", "false")
        if n == 384:
            reason = "cyclic Sylow" if nil == "true" else "O5"
        elif prod(z) == n:
            reason = "abelian"
        elif max(z) == 2:
            reason = "elementary"
        elif max(z) > max(ab):
            reason = "exponent"
        elif len(z) > 1 and s > 128 * max(z):
            reason = "partner order"
        else:
            reason = "GAP"
            running[i] = s, prod(z), max(z), max(ab)
        counts[n, reason] += 1
assert seen == set(residue)
print("partition:", sorted(counts.items()))
print("old tags among GAP rows:", sorted(Counter(prior.get(i, (0, "unseen"))[1]
                                                 for i in running).items()))
print("old SURV partition:", sum(tag == "SURV" for c, tag in prior.values()),
      "of which sent to GAP:", sum(prior.get(i, (0, ""))[1] == "SURV" for i in running))
payload = "".join(" ".join(map(str, (i, *running[i]))) + "\n" for i in sorted(running))
target = here / "O4r2_input.txt"
if "--audit" not in sys.argv:
    target.write_bytes(payload.encode("ascii"))
    sys.exit()

assert target.read_text() == payload
decisions, repeats = {}, 0
for part in range(2):
    path = here / f"O4r2_check{part}.out"
    assert path.read_text().strip().endswith("# DONE")
    for i, s, c, e, tag, value in lines(path):
        i, s, c, e, value = map(int, [i, s, c, e, value])
        assert i not in decisions and s == running[i][0] and i % 2 == part
        if i in prior:
            assert c == prior[i][0]
            repeats += 1
        if tag == "abelian":
            assert s == c
        elif tag == "exp":
            assert e != running[i][2]
        elif tag == "role":
            assert running[i][1] > running[i][2] and c > e
        elif tag == "outer":
            assert 128 * c < s
        elif tag == "I":
            assert 256 % value != 0
        else:
            assert tag == "aut" and value != 256
        decisions[i] = tag
assert set(decisions) == set(running)
print("matched old centres:", repeats)
print("decisions:", sorted(Counter(decisions.values()).items()))
print("survivors: []")

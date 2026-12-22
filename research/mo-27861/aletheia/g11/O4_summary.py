"""Summarise stages 3-4: O4_check4_p*.out (stage 3) and O4_check6_p*.out (stage 4).

Writes O4_residual.txt: stage-3 survivors (rows "n i s c") not yet decided by stage 4
(the GAP runs were stopped at the time limit), and prints counts.
"""
from collections import Counter
from pathlib import Path

here = Path(__file__).resolve().parent
s3 = {}
for f in sorted(here.glob("O4_check4_p*.out")):
    for line in f.read_text().splitlines():
        if line and not line.startswith("#"):
            n, i, s, c, ok = line.split()
            if ok == "true":
                s3[int(n), int(i)] = (int(s), int(c))
done, how, hits = {}, Counter(), []
for f in sorted(here.glob("O4_check6_p*.out")):
    for line in f.read_text().splitlines():
        if line and not line.startswith("#"):
            w = line.split()
            key = int(w[0]), int(w[1])
            reason = ("Gaschuetz" if w[4] == "false" else "O1" if w[5] == "O1-fails"
                      else "I" if w[5] == "I-fails" else "|Aut Aut G| != n")
            if w[-1] == "true":
                hits.append(line)
                reason = "|Aut Aut G| = n"
            done[key] = reason
assert set(done) <= set(s3)
how = Counter(done.values())
residual = sorted(k for k in s3 if k not in done)
print("stage-3 survivors:", len(s3), "decided by stage 4:", len(done), dict(how))
print("rows with |Aut(Aut G)| = n:", hits)
print("residual:", len(residual), "by order:", sorted(Counter(n for n, _ in residual).items()))
with (here / "O4_residual.txt").open("w", encoding="ascii", newline="\n") as f:
    for k in residual:
        print(k[0], k[1], *s3[k], file=f)

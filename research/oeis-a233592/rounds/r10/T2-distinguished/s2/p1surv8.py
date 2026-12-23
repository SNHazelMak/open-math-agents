"""P1 on the 394 archived n = 8 local survivors (r09/C-H1-n8, read-only).
For each prefix: R0 = least positive residue of -N^2 mod h^2, k0 = (N^2+R0)/h^2 (the only possible k, r09 C1.4).
Test the Pell side R0 | 4 gcd(k0, N^2) (P1)."""
import json
from math import gcd
from pathlib import Path
SRC = Path(__file__).resolve().parents[3] / 'r09' / 'C-H1-n8'
def mat(word):
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = A*b+B, A*b, C*b+D, C*b
    return A, B, C, D
tot = passp1 = 0
for fn in ('local_surv.json', 'local_surv_f2.json'):
    for r in json.loads((SRC / fn).read_text()):
        w = (r['a'], r['B'], *r['I'])
        A, B, C, D = mat(w)
        g = gcd(A, C); N, h = A // g, C // g
        R0 = (-N * N) % (h * h)
        k0 = (N * N + R0) // (h * h)
        tot += 1
        if R0 > 0 and (4 * gcd(k0, N * N)) % R0 == 0:
            passp1 += 1
            print('passes P1', w, R0, k0)
print('survivors', tot, 'passing the Pell-side test P1', passp1)

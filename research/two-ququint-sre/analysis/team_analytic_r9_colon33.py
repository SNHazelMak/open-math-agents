"""Team analytic r9: colon test (I_{4,4} : N)_{3,3} versus I_{3,3}, mod a prime, per charge-sector orbit.

Same conventions as team_analytic_r9_colon22.py.  Sectors (torus row charge + characters x, x^2, kx)
are permuted by the affine maps (k,x)->(ck+e, sx+bk+a) and by the swap psi<->phi; these maps
permute the residual generators' span (they permute the labels z of R_z), so the colon dimension
is constant on sector orbits and one representative per orbit suffices.
An excess > 0 in sector sigma would force L4(mu*l) = 0 (mu in the colon, l a (1,1) monomial)
for any (6,6) lift, since N^2*mu*l = (N mu)(N l) lies in I_{6,6}.
"""
import sys, time
sys.path.insert(0, 'analysis')
from team_analytic_r9_common import GENS, charge
from collections import defaultdict
from itertools import combinations_with_replacement as cwr

p = 2147483647
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 9   # max #A-columns per sector to attempt


def modp(c):
    return (c.numerator * pow(c.denominator, p - 2, p)) % p


G = [{k: modp(c) for k, c in g.items()} for key, g in GENS]
G = [g for g in G if g]
Gch = [charge(next(iter(g))) for g in G]


def addch(a, b):
    return (tuple(x + y for x, y in zip(a[0], b[0])), (a[1] + b[1]) % 5, (a[2] + b[2]) % 5, (a[3] + b[3]) % 5)


def negch(a):
    return (tuple(-x for x in a[0]), (-a[1]) % 5, (-a[2]) % 5, (-a[3]) % 5)


def parts(n):
    ps = defaultdict(list); fs = defaultdict(list)
    for c in cwr(range(25), n): ps[charge(c)].append(c)
    for c in cwr(range(25, 50), n): fs[charge(c)].append(c)
    return ps, fs


def monos_in(sector, ps, fs):
    out = []
    for cp, lp in ps.items():
        need = addch(sector, negch(cp))
        if need in fs:
            for a in lp:
                for b in fs[need]: out.append(a + b)
    return out


# group of variable permutations
perms = []
for c in range(1, 5):
    for e in range(5):
        for s in range(1, 5):
            for b in range(5):
                for a in range(5):
                    pm = [0] * 50
                    for k in range(5):
                        for x in range(5):
                            k2 = (c * k + e) % 5; x2 = (s * x + b * k + a) % 5
                            pm[5 * k + x] = 5 * k2 + x2; pm[25 + 5 * k + x] = 25 + 5 * k2 + x2
                    perms.append(pm)
                    perms.append([(v + 25) % 50 for v in pm])  # followed by swap


class Elim:
    def __init__(self):
        self.piv = {}; self.rank = 0

    def add(self, col):
        col = dict(col)
        while col:
            lead = max(col)
            r = self.piv.get(lead)
            if r is None:
                inv = pow(col[lead], p - 2, p)
                self.piv[lead] = {k: v * inv % p for k, v in col.items()}; self.rank += 1
                return True
            f = col[lead]
            for k, v in r.items():
                nv = (col.get(k, 0) - f * v) % p
                if nv: col[k] = nv
                else: del col[k]
        return False


def mul(poly, extra):
    return {tuple(sorted(k + extra)): c for k, c in poly.items()}


if __name__ == "__main__":
    t0 = time.time()
    p3, f3 = parts(3); p2, f2 = parts(2)
    sectors = set()
    for cp in p3:
        for cf in f3: sectors.add(addch(cp, cf))
    rep_of = {}; orbits = []
    for sig in sorted(sectors):
        if sig in rep_of: continue
        mono = monos_in(sig, p3, f3)[0]
        orb = set()
        for pm in perms:
            orb.add(charge(tuple(pm[v] for v in mono)))
        for o in orb: rep_of[o] = sig
        orbits.append((sig, len(orb)))
    print("(3,3) sectors: %d, orbits under affine perms+swap: %d  (%.1fs)" % (len(sectors), len(orbits), time.time() - t0))
    tot = 0; skipped = []
    for sig, osz in orbits:
        mus = monos_in(sig, p3, f3)
        acols = []
        for g, gc in zip(G, Gch):
            for m in monos_in(addch(sig, negch(gc)), p2, f2):
                acols.append((g, m))
        if len(acols) > LIMIT:
            skipped.append((sig, osz, len(mus), len(acols))); continue
        e = Elim()
        for g, m in acols: e.add(mul(g, m))
        rA = e.rank
        for mu in mus:
            col = {}
            for c in range(25): col[tuple(sorted(mu + (c, 25 + c)))] = 1
            e.add(col)
        colon = len(mus) - (e.rank - rA)
        ee = Elim()
        # I_{3,3,sigma} = span{E_i * psi_a phi_b}
        for g, gc in zip(G, Gch):
            need = addch(sig, negch(gc))
            for a in range(25):
                for b in range(25, 50):
                    if charge((a, b)) == need: ee.add(mul(g, (a, b)))
        exc = colon - ee.rank
        tot += exc * osz
        print(sig, "orbit", osz, "#mu", len(mus), "#Acols", len(acols), "rankA", rA, "colon", colon, "dim I33", ee.rank,
              "EXCESS", exc, "(%.0fs)" % (time.time() - t0), flush=True)
    print("skipped (too large):", skipped)
    print("total excess (weighted by orbit size) over computed sectors:", tot)

"""Exact check (Rule C): plain PSL(2,7) orbits on degree <= 3 bit-monomials of Z_4^8 equal S_8 orbits -> max_err >= sqrt(221/35)."""
from __future__ import annotations
import itertools, math, sys
sys.path.insert(0, ".")
from strategies.r5s3 import _gf, _closure, _entangling_monomials, _monomial_orbits


def main():
    n, d = 8, 4
    add, mul, neg, inv = _gf(7)
    sq = sorted({mul[a][a] for a in range(1, 7)})
    mob = lambda fn: tuple(fn(x) for x in range(8))
    gens = [(mob(lambda x: 7 if x == 7 else add[x][1]), 1, 0),
            (mob(lambda x: 0 if x == 7 else (7 if x == 0 else neg[inv[x]])), 1, 0)]
    gens += [(mob(lambda x, s=s: 7 if x == 7 else mul[s][x]), 1, 0) for s in sq if s != 1]
    psl = _closure(gens, 8)
    assert len(psl) == 168

    mons, degs = _entangling_monomials(n, d)
    orbs_psl, _, _, _ = _monomial_orbits(mons, degs, psl, d)

    # Check whether every PSL(2,7) orbit is invariant under ALL transpositions (i, i+1) generating S_8!
    mon_idx = {m: i for i, m in enumerate(mons)}
    s8_gens = [tuple(i + 1 if k == i else (i if k == i + 1 else k) for k in range(8)) for i in range(7)]
    all_s8 = True
    for oi, orb in enumerate(orbs_psl):
        orb_set = set(orb)
        for g in s8_gens:
            for mi in orb:
                m2 = tuple(sorted((g[s], b) for s, b in mons[mi]))
                if mon_idx[m2] not in orb_set:
                    all_s8 = False
                    print(f"Orbit {oi} NOT S_8-invariant!")
                    break
    rk_bound = math.comb(4 + 4 - 1, 4 - 1)  # dim Sym^4(C^4) = 35
    lb = math.sqrt(256.0 / rk_bound - 1.0)
    print(f"|PSL(2,7)| = {len(psl)}, entangling deg<=3 monomials = {len(mons)}, PSL orbits = {len(orbs_psl)}")
    print(f"Every PSL(2,7) cubic bit-monomial orbit is S_8-invariant: {all_s8}")
    print(f"Consequence: psi in Sym^8(C^4) => 4-party RDM rank <= {rk_bound} => exact max_err >= {lb:.6f}")


if __name__ == "__main__":
    main()

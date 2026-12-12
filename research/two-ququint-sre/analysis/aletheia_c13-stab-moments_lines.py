"""Round c13-stab-moments, script 4: Householder/CSS lemma, general-rho form of the GNW identities,
the circularity theorem, and the line-local form of M3 and Y.

Part A (EXACT, Z[w] integer arithmetic): for every nonzero k in F_5^t with k.1 = 0 (t = 3, 4)
    sum_{z in F_5^2} D_{k_1 z} (x) ... (x) D_{k_t z} = 5 r(T_k),
    T_k = graph of the Householder reflection O_k = I - 2 q(k)^{-1} k k^T   if q(k) = k.k != 0,
    T_k = {(x + a k, x) : k.x = 0, a in F_5}  (CSS / code type, N = <k>) if q(k) = 0,
  and T_k in Sigma_{t,t}(5); the double-coset class of T_k is reported.
Part B (float64 diagnostics, labelled): (i) for random NON-pure Hermitian rho, GNW t=3 holds with the 12 values
  tr(R(T) rho^{(x)3}); the six class-1 values differ (so only their average enters); (ii) the circularity
  identity m3(rho) - (6/5)(1 + Mbar3(rho)) = (2/5)(tr rho^3 - 1) for flat Hermitian rho (tr rho = 1);
  (iii) for random pure psi: M3 = (1/25) sum_z d(z)^2 d(3z) = (1/3) sum_lines sum_k pi_l(k)^3 - 3 and
  Y = (1/25)[1 + sum_lines sum_{j != 0} d(jz)^3 d(2jz)]; and the isotropic-triangle form of the t=3 identity
  I := sum_{z1, z2 indep., [z1,z2]=0} d(z1) d(z2) d(-z1-z2) = 180 + 300 M3 (pure psi); (iv) its failure for flat d = r.
Part C (mpmath 50 digits, labelled numeric with huge margin): position of the pseudomoment point (M3_F, Y_F)
  in the line region { |sigma| - 1 <= omega <= 1 } of Proposition 5.2.
Run (from research/two-ququint-sre):  py analysis/aletheia_c13-stab-moments_lines.py
"""
import importlib.util
import itertools
import os
import sys
import time
from fractions import Fraction as Fr
from pathlib import Path

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import mpmath
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
spec = importlib.util.spec_from_file_location("c13c", "analysis/aletheia_c13-stab-moments_commutant.py")
c13c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c13c)
spec2 = importlib.util.spec_from_file_location("c13i", "analysis/aletheia_c13-stab-moments_identify.py")
c13i = importlib.util.module_from_spec(spec2)
spec2.loader.exec_module(c13i)
p = 5
INV = {1: 1, 2: 3, 3: 2, 4: 4}


def expected_T(k):
    t = len(k)
    xs = list(itertools.product(range(p), repeat=t))
    q = sum(c * c for c in k) % p
    if q:
        f = (2 * INV[q]) % p
        T = [tuple(x) + tuple((x[i] - f * k[i] * sum(k[j] * x[j] for j in range(t))) % p for i in range(t)) for x in xs]
        # r(T) = sum |O x><x| : pairs (y, x) with y = O x
        T = [e[t:] + e[:t] for e in T]
    else:
        T = [tuple((x[i] + a * k[i]) % p for i in range(t)) + tuple(x) for x in xs
             if sum(k[j] * x[j] for j in range(t)) % p == 0 for a in range(p)]
    return tuple(sorted(T))


def part_a():
    print("== Part A (EXACT): Householder / CSS lemma ==")
    Z2 = list(itertools.product(range(p), repeat=2))
    for t in (3, 4):
        Ts = c13c.sigma(t)
        cls, _ = c13c.double_cosets(Ts, t)
        index = {T: i for i, T in enumerate(Ts)}
        tally = {}
        for k in itertools.product(range(p), repeat=t):
            if not any(k) or sum(k) % p:
                continue
            terms = [c13i.D_tensor([tuple(ki * c % p for c in z) for ki in k]) for z in Z2]
            m = c13i.as_integer_matrix(c13i.accumulate(t, terms), 5)
            assert m is not None, k
            T = c13i.T_of(m, t)
            assert T == expected_T(k), k
            assert T in index, k
            q = sum(c * c for c in k) % p
            key = ("householder" if q else "CSS", cls[index[T]])
            tally[key] = tally.get(key, 0) + 1
            if k in ((1, 1, 3), (1, 1, 1, 2), (1, 1, 4, 4), (1, 2, 3, 4), (1, 1, 3, 0)):
                print(f"  t={t} k={k}: q(k)={q}, T_k in Sigma, class {cls[index[T]]}")
        print(f"  t={t}: all {sum(tally.values())} admissible k verified; (type, class) counts: {sorted(tally.items())}")


def rT_rho(T, t, rho4):
    E = np.array(T)
    out = np.ones((len(E), len(E)), dtype=complex)
    for i in range(t):
        x, y = E[:, i], E[:, t + i]
        out *= rho4[y[:, None], y[None, :], x[:, None], x[None, :]]
    return out.sum()


def part_b():
    print("== Part B (float64 diagnostics) ==")
    rng = np.random.default_rng(11)
    Ls = c13c.lagrangians()
    assert len(Ls) == 156
    bases = c13c.stab_bases(Ls, rng)
    Ts = c13c.sigma(3)
    cls, _ = c13c.double_cosets(Ts, 3)
    zs = list(itertools.product(range(p), repeat=4))
    Dz = {z: c13c.D2(z) for z in zs}

    def m_t(rho, t):
        return sum(np.sum(np.real(np.einsum("ij,ik,kj->j", V.conj(), rho, V)) ** t) for V in bases)

    def gnw3(rho):
        rho4 = rho.reshape(p, p, p, p)
        vals = [rT_rho(T, 3, rho4) for T in Ts]
        return vals

    # (i) non-pure Hermitian rho
    A = rng.normal(size=(25, 25)) + 1j * rng.normal(size=(25, 25))
    H = A + A.conj().T
    rho = H / np.trace(H).real
    vals = gnw3(rho)
    tr1, tr2, tr3 = np.trace(rho).real, np.trace(rho @ rho).real, np.trace(rho @ rho @ rho).real
    c1 = [v for v, c in zip(vals, cls) if c == 1]
    c0 = [v for v, c in zip(vals, cls) if c == 0]
    print(f"  (i) random Hermitian rho: m3 = {m_t(rho, 3):.12f}; (1/5) sum_T tr R(T) rho^3 = {np.real(sum(vals)) / 5:.12f}")
    print(f"      class-0 values sum {np.real(sum(c0)):.12f} vs (tr)^3 + 3 tr tr2 + 2 tr3 = {tr1**3 + 3*tr1*tr2 + 2*tr3:.12f}")
    print(f"      class-1 values (differ for non-pure rho): {[f'{v.real:+.6f}{v.imag:+.6f}i' for v in c1]}")
    # (ii) flat Hermitian rho with tr rho = 1: rho = (1/25) sum_z d(z) D_z^dagger, |d| = r, d(-z) = conj d(z)
    r = 1 / np.sqrt(26)
    for trial in range(3):
        d = {}
        for z in zs:
            if z in d:
                continue
            mz = tuple((-c) % p for c in z)
            if not any(z):
                d[z] = 1.0
                continue
            ph = 0.0 if trial == 0 else rng.uniform(0, 2 * np.pi)
            d[z] = r * np.exp(1j * ph)
            d[mz] = np.conj(d[z])
        rho = sum(d[z] * Dz[z].conj().T for z in zs) / 25
        assert np.allclose(rho, rho.conj().T)
        for z in zs[:7]:
            assert abs(np.trace(rho @ Dz[z]) - d[z]) < 1e-12
        vals = gnw3(rho)
        Mbar = np.real(sum(v for v, c in zip(vals, cls) if c == 1)) / 6
        tr2, tr3 = np.trace(rho @ rho).real, np.trace(rho @ rho @ rho).real
        lhs = m_t(rho, 3) - 1.2 * (1 + Mbar)
        ev = np.linalg.eigvalsh(rho)
        print(f"  (ii) flat Hermitian rho #{trial} ({'d = r' if trial == 0 else 'random phases'}): tr rho^2 = {tr2:.12f},"
              f" tr rho^3 = {tr3:.6f}, m3 - (6/5)(1+Mbar3) = {lhs:.12f}, (2/5)(tr rho^3 - 1) = {0.4*(tr3-1):.12f};"
              f" eigenvalues in [{ev.min():.4f}, {ev.max():.4f}]")
    # (iii) pure psi: line-local forms
    for trial in range(2):
        psi = rng.normal(size=25) + 1j * rng.normal(size=25)
        psi /= np.linalg.norm(psi)
        dd = {z: np.vdot(psi, Dz[z] @ psi) for z in zs}
        tw = c13c.phase_point_values(psi)
        M3a = np.sum(tw ** 3).real / 25
        M3b = sum(dd[z] ** 2 * dd[tuple(3 * c % p for c in z)] for z in zs) / 25
        rho4 = np.outer(psi, psi.conj()).reshape(p, p, p, p)
        M3c = rT_rho(Ts[[i for i, c in enumerate(cls) if c == 1][0]], 3, rho4)
        lines, seen = [], set()
        for z in zs:
            if any(z) and z not in seen:
                lines.append(z)
                for j in range(1, 5):
                    seen.add(tuple(j * c % p for c in z))
        assert len(lines) == 156
        w = np.exp(2j * np.pi / 5)
        s3 = 0.0
        s4 = 0.0
        Yl = 1.0
        for z in lines:
            dj = [dd[tuple(j * c % p for c in z)] for j in range(5)]
            pi = [np.real(sum(w ** (-j * k) * dj[j] for j in range(5))) / 5 for k in range(5)]
            s3 += sum(x ** 3 for x in pi)
            s4 += sum(x ** 4 for x in pi)
            Yl += sum(dj[j] ** 3 * dj[2 * j % 5] for j in range(1, 5))
        Ya = sum(dd[z] ** 3 * dd[tuple(2 * c % p for c in z)] for z in zs) / 25
        Pv = sum(abs(dd[z]) ** 4 for z in zs) / 25
        Cv = sum(abs(dd[z]) ** 2 * abs(dd[tuple(2 * c % p for c in z)]) ** 2 for z in zs) / 25
        print(f"  (iii) pure psi #{trial}: M3 = (1/25)sum t^3 = {M3a:.12f}; (1/25)sum d^2 d(3z) = {M3b.real:+.12f}{M3b.imag:+.1e}i;"
              f" <R(T)> class 1 = {M3c.real:.12f}; (1/3)sum_l ||pi_l||_3^3 - 3 = {s3/3 - 3:.12f}")
        print(f"        sum_l ||pi_l||_4^4 = {s4:.12f}; (275 + 300 M3 + 100 Y + 75 P + 150 C)/125 = "
              f"{(275 + 300 * M3a + 100 * Ya.real + 75 * Pv + 150 * Cv) / 125:.12f}")
        print(f"        Y = {Ya.real:+.12f}{Ya.imag:+.1e}i; line form = {(Yl/25).real:+.12f}")
        I = isotropic_triangle_sum(dd, zs)
        print(f"        isotropic triangle sum I = {I.real:.10f}{I.imag:+.1e}i; 180 + 300 M3 = {180 + 300 * M3a:.10f}")
    # (iv) the same sum for the flat Hermitian operator with d = r (all p_L >= 0, not pure)
    d0 = {z: (1.0 if not any(z) else r) for z in zs}
    I0 = isotropic_triangle_sum(d0, zs)
    M30 = (1 + 624 * r ** 3) / 25
    print(f"  (iv) flat d = r: I = 74880 r^3 = {I0.real:.6f} vs 180 + 300 M3_line = {180 + 300 * M30:.6f} (identity fails: not pure)")


def isotropic_triangle_sum(dd, zs):
    """sum over ordered pairs (z1, z2), z1, z2 linearly independent, [z1, z2] = 0, of d(z1) d(z2) d(-z1-z2)."""
    tot, cnt = 0j, 0
    for z1 in zs:
        if not any(z1):
            continue
        span1 = {tuple(j * c % p for c in z1) for j in range(p)}
        for z2 in zs:
            if z2 in span1 or c13c.symp(z1, z2):
                continue
            z3 = tuple((-a - b) % p for a, b in zip(z1, z2))
            tot += dd[z1] * dd[z2] * dd[z3]
            cnt += 1
    assert cnt == 74880
    return tot


def part_c():
    print("== Part C (mpmath, 50 digits): pseudomoment point in the line region ==")
    mpmath.mp.dps = 50
    MF = mpmath.mpf(955633463301359893638247) / 15716035654990179271180288
    YF = mpmath.mpf(313669660355436123624227) / 7858017827495089635590144
    r = 1 / mpmath.sqrt(26)
    sigma = (25 * MF - 1) / (312 * r ** 3)
    omega = (25 * YF - 1) / (624 * r ** 4)
    print(f"  sigma = {mpmath.nstr(sigma, 15)}, omega = {mpmath.nstr(omega, 15)}; |sigma| - 1 <= omega <= 1: "
          f"{abs(sigma) - 1 <= omega <= 1} (margins {mpmath.nstr(omega - abs(sigma) + 1, 6)}, {mpmath.nstr(1 - omega, 6)})")
    print(f"  SIC line bounds: Y in [1/325, 1/13] = [{float(Fr(1, 325)):.8f}, {float(Fr(1, 13)):.8f}];"
          f" M3 in 1/25 -+ 24/(25 sqrt 26) = [{mpmath.nstr(Fr(1,25).__float__() - 24/(25*mpmath.sqrt(26)), 10)},"
          f" {mpmath.nstr(Fr(1,25).__float__() + 24/(25*mpmath.sqrt(26)), 10)}]")


def main():
    t0 = time.process_time()
    part_a()
    print(f"Part A CPU {time.process_time()-t0:.1f}s")
    part_b()
    print(f"Part B CPU {time.process_time()-t0:.1f}s")
    part_c()
    print(f"total CPU {time.process_time()-t0:.1f}s")


if __name__ == "__main__":
    main()

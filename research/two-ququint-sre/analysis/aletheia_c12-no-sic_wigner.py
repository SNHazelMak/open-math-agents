"""Round c12-no-sic: floating-point SANITY checks (not used as proof; all identities are proved in draft_1.md).

1. Phase-point operators R_w = D_w R D_w^dagger (R|x> = |-x>), w in F_5^4: tr R_w = 1, tr(R_w R_w') = 25 delta, sum_w R_w = 25 I.
2. Wigner-squaring: tr(Q(psi) R_{(a, 2b)}) = <psi|R_{(a,b)}|psi>^2 for all (a,b)  [Q = sum-port state of round 11].
3. P(psi) = (1/25) sum_w <psi|R_w|psi>^4.
4. Iterated port: the operator Y_2 with Weyl coefficients c^4 is positive definite at a (hypothetical) flat point by the norm bound
   624/676 < 1; illustrated on Alltop and random states (positivity of Q(Q) holds for every state anyway).
Run: py analysis/aletheia_c12-no-sic_wigner.py
"""
import sys
import numpy as np

sys.path.insert(0, '.')
from engine.core import normalize, char, purity, alltop_f25, random_state  # noqa: E402

D5, N = 5, 25
om = np.exp(2j * np.pi / 5)
pts = [(x1, x2) for x1 in range(5) for x2 in range(5)]
idx = {p: 5 * p[0] + p[1] for p in pts}


def Amat(a, b):
    M = np.zeros((N, N), complex)
    for x in pts:
        M[idx[((x[0] + a[0]) % 5, (x[1] + a[1]) % 5)], idx[x]] = om ** ((b[0] * x[0] + b[1] * x[1]) % 5)
    return M


def Dmat(a, b):
    return om ** ((3 * (a[0] * b[0] + a[1] * b[1])) % 5) * Amat(a, b)


Rpar = np.zeros((N, N))
for x in pts:
    Rpar[idx[((-x[0]) % 5, (-x[1]) % 5)], idx[x]] = 1
W = [((a1, a2), (b1, b2)) for a1 in range(5) for a2 in range(5) for b1 in range(5) for b2 in range(5)]
Rw = {w: Dmat(*w) @ Rpar @ Dmat(*w).conj().T for w in W}


def Qport(psi):
    xi = np.zeros((N, N), complex)  # xi[s, d]
    for s in pts:
        for d in pts:
            xi[idx[s], idx[d]] = psi[idx[((s[0] + d[0]) % 5, (s[1] + d[1]) % 5)]] * psi[idx[((s[0] - d[0]) % 5, (s[1] - d[1]) % 5)]]
    return xi @ xi.conj().T


def main():
    S = sum(Rw.values())
    print("max |sum_w R_w - 25 I| =", np.abs(S - 25 * np.eye(N)).max())
    print("max |tr R_w - 1| =", max(abs(np.trace(R) - 1) for R in Rw.values()))
    G = np.array([[np.trace(Rw[w] @ Rw[w2]).real for w2 in W[:40]] for w in W[:40]])
    print("max |tr(R_w R_w') - 25 delta| on 40x40 block =", np.abs(G - 25 * np.eye(40)).max())
    rng = np.random.default_rng(12)
    states = {"alltop": alltop_f25()}
    for i in range(3):
        states[f"random{i}"] = normalize(rng.normal(size=N) + 1j * rng.normal(size=N))
    for name, psi in states.items():
        psi = normalize(psi)
        Q = Qport(psi)
        t = {w: np.vdot(psi, Rw[w] @ psi).real for w in W}
        err = max(abs(np.trace(Q @ Rw[(a, ((2 * b[0]) % 5, (2 * b[1]) % 5))]) - t[(a, b)] ** 2) for (a, b) in W)
        P1 = purity(psi)
        P2 = sum(v ** 4 for v in t.values()) / 25
        P3 = np.trace(Q @ Q).real
        print(f"{name:8s}: max|tr(Q R_(a,2b)) - <R_(a,b)>^2| = {err:.2e};  P = {P1:.12f}, (1/25)sum t^4 = {P2:.12f}, trQ^2 = {P3:.12f};"
              f" sum t = {sum(t.values()):.6f}, sum t^2 = {sum(v*v for v in t.values()):.6f}, min eig Q = {np.linalg.eigvalsh(Q).min():.2e}")
        # iterated port Q(Q) for the mixed state Q: lambda_min
        QQ = np.zeros((N, N), complex)
        # Q(sigma)(s,s') = sum_d sigma(s+d,s'+d) sigma(s-d,s'-d)  (sum port of sigma (x) sigma)
        for s in pts:
            for s2 in pts:
                acc = 0
                for d in pts:
                    acc += Q[idx[((s[0] + d[0]) % 5, (s[1] + d[1]) % 5)], idx[((s2[0] + d[0]) % 5, (s2[1] + d[1]) % 5)]] * \
                        Q[idx[((s[0] - d[0]) % 5, (s[1] - d[1]) % 5)], idx[((s2[0] - d[0]) % 5, (s2[1] - d[1]) % 5)]]
                QQ[idx[s], idx[s2]] = acc
        ev = np.linalg.eigvalsh(QQ)
        print(f"          iterated port Q(Q): trace {np.trace(QQ).real:.6f}, eigenvalues in [{ev.min():.4e}, {ev.max():.4e}]")


if __name__ == "__main__":
    main()

"""Numerical feasibility of the R-algebra transport SDP for each eigenvalue mu = zeta^m.

Necessary condition for an AME vector flat on A|B with T psi = mu psi (see proof file, section 3):
there are Hermitian PSD N_w (w = 1..4), indexed by (k, j) with k in K_w = {5-w..4}, j = 1..7, with
  (i)  sum_{k,k' in K_w} N_w[(k,j),(k',l)] = conj(mu^j) mu^l G_w[j,l]
  (ii) sum_{w in W_k & W_k'} N_w[(k,j),(k',l)] = delta_{kk'} G_k[j,l],   W_k = {5-k..4}.
Status is NUMERICAL (cvxpy / SCS or CLARABEL); infeasibility would still need an exact certificate.
"""
import numpy as np
import cvxpy as cp

G = np.load("ralg_gram_claudeopus55_r1.npy")  # G[w, j, l], j,l = 0..7
J = list(range(1, 8))
zeta = np.exp(2j * np.pi / 8)


def solve(m, solver="CLARABEL"):
    mu = zeta ** m
    K = {w: list(range(5 - w, 5)) for w in range(1, 5)}
    idx = {w: {(k, j): n for n, (k, j) in enumerate((k, j) for k in K[w] for j in J)} for w in K}
    N = {w: cp.Variable((len(idx[w]), len(idx[w])), hermitian=True) for w in K}
    t = cp.Variable()
    cons = []
    for w in K:
        cons.append(N[w] - t * np.eye(len(idx[w])) >> 0)
        for j in J:
            for l in J:
                target = np.conj(mu ** j) * mu ** l * G[w, j, l]
                cons.append(sum(N[w][idx[w][(k, j)], idx[w][(kp, l)]] for k in K[w] for kp in K[w]) == target)
    for k in range(1, 5):
        for kp in range(1, 5):
            ws = [w for w in K if k in K[w] and kp in K[w]]
            for j in J:
                for l in J:
                    val = G[k, j, l] if k == kp else 0.0
                    cons.append(sum(N[w][idx[w][(k, j)], idx[w][(kp, l)]] for w in ws) == val)
    prob = cp.Problem(cp.Maximize(t), cons + [t <= 1])
    prob.solve(solver=solver)
    return prob.status, t.value


if __name__ == "__main__":
    for m in range(8):
        st, tv = solve(m)
        print(f"m={m} mu=zeta^{m}: status={st}, max min-eigenvalue slack t={tv}")

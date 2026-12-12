"""Team analytic r8: solve the symmetry-reduced DPS(4)+PPT(2|2) relaxation (floating point, CVXOPT LMI form).
Primal (moments): min obj.y s.t. N4.y = 1, M_B(y) >= 0 for the 41 representative blocks (18 Y, 23 PPT).
Dual: obj - lam*N4 = sum_B A_B^*(Z_B), Z_B >= 0  =>  relaxation value >= lam.
Also solves the bare symmetric relaxation (Y blocks only).  Saves dual data to team_analytic_r8_dual.npz."""
import os, time
os.environ.setdefault("OMP_NUM_THREADS", "4")
import numpy as np
from cvxopt import matrix, spmatrix, solvers
here = os.path.dirname(__file__)
d = np.load(os.path.join(here, "team_analytic_r8_sdpdata.npz"))
obj, N4, kinds, sizes, vidx, haar = d["obj"], d["N4"], d["kinds"], d["sizes"], d["vidx"], d["haar"]
nv = len(obj)
offs = np.concatenate([[0], np.cumsum(sizes ** 2)])
blocks = [(str(kinds[i]), int(sizes[i]), vidx[offs[i]:offs[i + 1]]) for i in range(len(sizes))]
print("variables", nv, "blocks", len(blocks), "objective at Haar moment", obj @ haar, flush=True)
SC = 25.0 * 26 * 27 * 28  # rescaled normalisation N4.y = SC so moments are O(1)
solvers.options.update(dict(show_progress=False, abstol=1e-7, reltol=1e-9, feastol=1e-8, maxiters=200))


def solve(use_ppt):
    sel = [b for b in blocks if use_ppt or b[0] == "Y"]
    Gs, hs = [], []
    for (k, n, vi) in sel:
        V = vi.reshape(n, n)
        rows = (np.arange(n)[None, :] * n + np.arange(n)[:, None]).ravel()  # column-major position of (i,j)
        cols = V.ravel()
        Gs.append(spmatrix(-1.0, rows.tolist(), cols.tolist(), (n * n, nv)))
        hs.append(matrix(0.0, (n, n)))
    t0 = time.time()
    x0 = haar * SC
    ps = {"x": matrix(x0), "ss": [matrix(x0[vi].reshape(n, n)) for (k, n, vi) in sel]}
    sol = solvers.sdp(matrix(obj), Gs=Gs, hs=hs, A=matrix(N4[None, :]), b=matrix(SC), primalstart=ps)
    y = np.array(sol["x"]).ravel() / SC; mu = float(sol["y"][0])
    Z = [np.array(z) / SC for z in sol["zs"]]
    print(f"PPT={use_ppt}: status {sol['status']}, primal {sol['primal objective']/SC:.12g}, "
          f"dual {sol['dual objective']/SC:.12g}, time {time.time()-t0:.1f}s", flush=True)
    acc = np.zeros(nv)
    for (k, n, vi), z in zip(sel, Z):
        np.add.at(acc, vi, z.ravel())
    lam = -mu  # multiplier of N4.y = SC; Z rescaled by 1/SC so that obj - lam*N4 = sum A*(Z)
    print("   lam =", lam, " identity residual max|obj - lam*N4 - sum A*(Z)| =", np.abs(obj - lam * N4 - acc).max(),
          " min eig Z", min(np.linalg.eigvalsh(z).min() for z in Z),
          " min eig M(y)", min(np.linalg.eigvalsh(y[vi].reshape(n, n)).min() for (_, n, vi) in sel), flush=True)
    return y, lam, Z, sel


for use_ppt in [False, True]:
    y, lam, Z, sel = solve(use_ppt)
    if use_ppt:
        np.savez(os.path.join(here, "team_analytic_r8_dual.npz"), lam=lam, y=y, **{f"Z{i}": z for i, z in enumerate(Z)})
        print("   primal moment y:", np.array2string(y, precision=6, max_line_width=150))





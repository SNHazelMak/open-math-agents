"""Team analytic r9: does the COMPLEXIFIED local variety {R_z = 0 (z in l0perp\\0), N = 1} have points?

Replace conj(psi) by an independent vector phi.  c(z) = sum_x phi(x+u) w^{v.x} psi(x),
cb(z) = sum_x psi(x+u) w^{-v.x} phi(x), N = sum_x psi(x) phi(x), R_z = c cb - t N^2.
(R_{-z} = R_z, so 62 equations + N = 1, in 50 complex unknowns.)
If complex points exist, no ideal-membership (Nullstellensatz) certificate N^k in (R_z) exists at
any degree: every certificate for the local problem must use positivity.  Floating point only.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np, time
from scipy.optimize import least_squares

t = 1 / 26; w = np.exp(2j * np.pi / 5); D = 25
pts = [(a, b) for a in range(5) for b in range(5)]
half = []; seen = set()
for u in pts:
    for v in pts:
        if u[0] != 0 or (u == (0, 0) and v == (0, 0)): continue
        m = (((-u[0]) % 5, (-u[1]) % 5), ((-v[0]) % 5, (-v[1]) % 5))
        if m in seen: continue
        seen.add((u, v)); half.append((u, v))
O = []; Ob = []
for (u, v) in half:
    A = np.zeros((D, D), complex); B = np.zeros((D, D), complex)
    for i, x in enumerate(pts):
        j = ((x[0] + u[0]) % 5) * 5 + (x[1] + u[1]) % 5
        A[j, i] = w ** ((v[0] * x[0] + v[1] * x[1]) % 5)      # c = phi^T A psi
        B[i, j] = w ** (-(v[0] * x[0] + v[1] * x[1]) % 5)     # cb = phi^T B psi  (psi(x+u) phi(x))
    O.append(A); Ob.append(B)
O = np.array(O); Ob = np.array(Ob)


def F(z):
    psi = z[:D]; phi = z[D:]
    c = (O @ psi) @ phi; cb = (Ob @ psi) @ phi; N = phi @ psi
    return np.r_[c * cb - t * N ** 2, N - 1]


def J(z):
    psi = z[:D]; phi = z[D:]
    c = (O @ psi) @ phi; cb = (Ob @ psi) @ phi; N = phi @ psi
    dc_psi = np.einsum('j,zji->zi', phi, O); dc_phi = O @ psi
    db_psi = np.einsum('j,zji->zi', phi, Ob); db_phi = Ob @ psi
    Jr = np.hstack([cb[:, None] * dc_psi + c[:, None] * db_psi - 2 * t * N * phi[None, :],
                    cb[:, None] * dc_phi + c[:, None] * db_phi - 2 * t * N * psi[None, :]])
    return np.vstack([Jr, np.r_[phi, psi][None, :]])


def realF(x):
    z = x[:2 * D] + 1j * x[2 * D:]; f = F(z); return np.r_[f.real, f.imag]


def realJ(x):
    z = x[:2 * D] + 1j * x[2 * D:]; Jc = J(z)
    return np.block([[Jc.real, -Jc.imag], [Jc.imag, Jc.real]])


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    x = rng.normal(size=4 * D); e = 1e-7 * rng.normal(size=4 * D)
    print("jacobian check", np.abs(realF(x + e) - realF(x) - realJ(x) @ e).max())
    best = []; t0 = time.time(); n = 0
    while time.time() - t0 < 600 and n < 400:
        x0 = rng.normal(size=4 * D)
        r = least_squares(realF, x0, jac=realJ, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=4000)
        best.append((float(np.sum(r.fun ** 2)), r.x)); n += 1
    best.sort(key=lambda b: b[0])
    print("runs", n, "smallest residual^2:", ["%.3e" % b[0] for b in best[:8]])
    x = best[0][1]; z = x[:2 * D] + 1j * x[2 * D:]; psi = z[:D]; phi = z[D:]
    Jc = J(z); sv = np.linalg.svd(Jc, compute_uv=False)
    print("best point: |psi|=%.4f |phi|=%.4f |phi - conj(psi)*s| rel (best scalar s) = %.4f"
          % (np.linalg.norm(psi), np.linalg.norm(phi),
             np.linalg.norm(phi - (np.vdot(psi.conj(), phi) / np.vdot(psi.conj(), psi.conj())) * psi.conj()) / np.linalg.norm(phi)))
    print("complex Jacobian (63x50) singular values, smallest 8:", np.round(sv[-8:], 8))
    print("numerical local dimension estimate (50 - rank at 1e-7*max):", 50 - int(np.sum(sv > 1e-7 * sv[0])))
    np.save("analysis/team_analytic_r9_complexvar_best.npy", x)

"""Numerical positive-margin search on the exact pin quotient; not a certificate."""
import argparse
from time import perf_counter

from analysis.team_sdp_r7_affine import system
from analysis.team_sdp_r7_bases import prep
from analysis.team_sdp_r7_gram import Q, np
from analysis.team_sdp_r7_orbits import Orbits
from analysis.team_sdp_r7_spectrum import evaluate, stencil
from analysis.team_sdp_r8_face import complements
from scipy.optimize import minimize_scalar
from scipy.sparse.linalg import lsqr


def run(steps, candidate=None):
    t0 = perf_counter()
    orbit = Orbits()
    op, rhs, ix, scale = system(t0, orbit)
    seed = lsqr(op, rhs, atol=1e-13, btol=1e-13, iter_lim=150)
    x = seed[0]
    print(f"affine seed LSQR iterations={seed[2]}", flush=True)
    data = prep()
    cones = []
    y = np.zeros(orbit.size)
    y[ix[0]] = 1
    y[ix[1:]] = x / scale[1:]
    for q in Q:
        for k, basis in complements(q, data):
            s = stencil(orbit, basis, k)
            cones.append((q, k, s, np.trace(evaluate(s, y)).real / len(basis)))
    assert all(w > 0 for _, _, _, w in cones)

    def loss(z, grad, target, report=False):
        y[ix[1:]] = z / scale[1:]
        value = 0
        minimum = np.inf
        g = np.zeros(orbit.size)
        for q, k, s, w in cones:
            m = evaluate(s, y) / w
            if grad:
                e, u = np.linalg.eigh(m)
            else:
                e = np.linalg.eigvalsh(m)
            d = np.minimum(e-target, 0.)
            value += d @ d / 2
            minimum = min(minimum, e[0])
            if report:
                print(f"  charge={q} sector={k} scaled min={e[0]:.9g} mean-diagonal scale={w:.9g}",
                      flush=True)
            if grad and d[0] < 0:
                n, i, j, ids, p, phase = s
                dual = ((u*d) @ u.conj().T)[i, j].conj() / w
                weights = np.real(dual[:, None] * phase[None, :]) * ((1/26.)**p)
                weights[i != j] *= 2
                g += np.bincount(ids.ravel(), weights.ravel(), minlength=len(g))
        return value, minimum, g[ix[1:]] / scale[1:]

    for step in range(steps+1):
        target = 0.002
        v, e, g = loss(x, True, target, report=step in (0, steps))
        print(f"iteration={step} target={target:.3g} loss={v:.9g} scaled minimum={e:.9g} "
              f"max affine residual={abs(op @ x-rhs).max():.3g} "
              f"elapsed={perf_counter()-t0:.3f}s", flush=True)
        if step == steps or not np.any(g):
            break
        g /= np.linalg.norm(g)
        p = g - lsqr(op, op @ g, atol=1e-11, btol=1e-11, iter_lim=120)[0]
        if np.linalg.norm(p) < 1e-10:
            print("Projected gradient too small", flush=True)
            break
        p /= np.linalg.norm(p)
        fit = minimize_scalar(lambda a: loss(x-a*p, False, target)[0],
                              bounds=(0., 0.0004), method="bounded",
                              options={"maxiter": 18, "xatol": 1e-10})
        if fit.fun >= v:
            print("No descent step", flush=True)
            break
        x -= fit.x*p
    if candidate:
        y[ix[1:]] = x / scale[1:]
        np.save(candidate, y)
    print("Floating-point diagnostics only; no exact affine or PSD verification.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--steps", type=int, default=5)
    parser.add_argument("--candidate")
    args = parser.parse_args()
    run(args.steps, args.candidate)

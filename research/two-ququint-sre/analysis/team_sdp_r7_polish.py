"""Bounded numerical full-cone feasibility attempt; not a certificate."""
import argparse
from time import perf_counter

from analysis.team_sdp_r7_affine import system
from analysis.team_sdp_r7_bases import make_basis, prep
from analysis.team_sdp_r7_gram import Q, np
from analysis.team_sdp_r7_orbits import Orbits
from analysis.team_sdp_r7_spectrum import characters, evaluate, stencil
from scipy.optimize import minimize_scalar
from scipy.sparse.linalg import lsqr


def run(candidate, steps, output=None):
    t0 = perf_counter()
    orbit = Orbits()
    y0 = np.load(candidate)
    data = prep()
    stencils = []
    scale = []
    for q in Q:
        bases, full = make_basis(q, data)
        assert full
        for k in characters(q):
            t = perf_counter()
            s = stencil(orbit, np.asarray(bases[k]), k)
            stencils.append(s)
            m = evaluate(s, y0)
            scale.append(max(np.trace(m).real / len(m), 1e-10))
            print(f"charge={q} sector={k} stencil wall={perf_counter()-t:.3f}s", flush=True)
    op, rhs, ix, column_scale = system(t0, orbit)
    x = y0[ix[1:]] * column_scale[1:]

    def loss(z, grad):
        y = y0.copy()
        y[ix[1:]] = z / column_scale[1:]
        value = 0
        minimum = 0
        g = np.zeros(orbit.size)
        for s, w in zip(stencils, scale):
            m = evaluate(s, y) / w
            if grad:
                e, u = np.linalg.eigh(m)
            else:
                e = np.linalg.eigvalsh(m)
            value += sum(e[e < 0]**2) / 2
            minimum = min(minimum, e[0])
            if not grad:
                continue
            n, i, j, ids, p, phase = s
            d = ((u*e.clip(max=0.)) @ u.conj().T)[i, j].conj() / w
            weights = np.real(d[:, None] * phase[None, :]) * ((1/26.)**p)
            weights[i != j] *= 2
            g += np.bincount(ids.ravel(), weights.ravel(), minlength=len(g))
        return value, minimum, g[ix[1:]] / column_scale[1:]

    for step in range(steps+1):
        t = perf_counter()
        v, e, g = loss(x, True)
        print(f"iteration={step} scaled negative-spectrum penalty={v:.12g} "
              f"scaled min eigenvalue={e:.12g} max affine residual={abs(op @ x-rhs).max():.3g}",
              flush=True)
        if step == steps:
            break
        norm = np.linalg.norm(g)
        if norm == 0:
            break
        g /= norm
        p = g - lsqr(op, op @ g, atol=1e-10, btol=1e-10, iter_lim=100)[0]
        norm = np.linalg.norm(p)
        if norm == 0:
            break
        p /= norm
        trial = min(0.001, np.linalg.norm(x)/100)
        fit = minimize_scalar(lambda alpha: loss(x-alpha*p, False)[0],
                              bounds=(0., trial), method="bounded",
                              options={"maxiter": 16, "xatol": 1e-10})
        if fit.fun >= v:
            print(f"no descent step; wall={perf_counter()-t:.3f}s", flush=True)
            break
        x -= fit.x*p
        print(f"descent step={fit.x:.5g} wall={perf_counter()-t:.3f}s", flush=True)
    print(f"numerical conic attempt total wall={perf_counter()-t0:.3f}s")
    if output:
        y0[ix[1:]] = x / column_scale[1:]
        np.save(output, y0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("candidate")
    parser.add_argument("--steps", type=int, default=3)
    parser.add_argument("--output")
    args = parser.parse_args()
    run(args.candidate, args.steps, args.output)

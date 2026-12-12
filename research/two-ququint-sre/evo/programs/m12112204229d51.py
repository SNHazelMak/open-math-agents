NAME = "c1211220127706a"
PARENT = "c1211215549c4c4"
IDEA = "after each minimum, probe random directional curvature on the sphere and re-polish from both signs along the most negative direction"
import time
import numpy as np
from engine.core import local_min, random_state, purity


def phase_seed(rng):
    x1, x2 = np.divmod(np.arange(25), 5)
    c = rng.integers(0, 5, 10)
    ph = (c[0]*x1*x1 + c[1]*x1*x2 + c[2]*x2*x2 + c[3]*x1 + c[4]*x2 + c[5]*x1**3 + c[6]*x2**3 + c[7]*x1*x1*x2 + c[8]*x1*x2*x2)
    amp = np.exp(rng.normal(0, 0.3, 25) * (c[9] % 2))
    psi = amp * np.exp(2j*np.pi*ph/5) + 0.05*random_state(rng)
    return psi / np.linalg.norm(psi)


def clifford_move(psi, rng):
    """Apply a random single-qudit Clifford-like orbit move, then a tiny kick."""
    a = psi.reshape(5, 5)
    if rng.random() < 0.5:
        # Fourier transform on the first or second tensor factor.
        axis = int(rng.integers(0, 2))
        a = np.fft.fft(a, axis=axis, norm="ortho")
    if rng.random() < 0.5:
        a = a.T
    if rng.random() < 0.7:
        z = np.arange(5)
        chirp = np.exp(2j * np.pi * int(rng.integers(1, 5)) * z * z / 10)
        if rng.random() < 0.5:
            a = chirp[:, None] * a
        else:
            a = a * chirp[None, :]
    moved = a.ravel()
    moved += (0.01 + 0.03 * rng.random()) * random_state(rng)
    return moved / np.linalg.norm(moved)


def local_val(psi, d, t):
    v = np.cos(t) * psi + np.sin(t) * d
    return purity(v / np.linalg.norm(v))


def search(rng, budget_s, log):
    t0, out, n = time.time(), [], 0
    while time.time() - t0 < budget_s:
        seed = random_state(rng)
        if n % 2 == 1:
            seed = phase_seed(rng)
        P, psi = local_min(seed, gtol=1e-10, maxiter=3000)
        out.append((P, psi)); n += 1
        # Move along exact Clifford orbits, then kick off the orbit and polish on P.
        for _ in range(3):
            if time.time() - t0 >= budget_s:
                break
            trial = clifford_move(psi, rng)
            q, state = local_min(trial, gtol=1e-10, maxiter=1800)
            out.append((q, state)); n += 1
        # Negative-curvature probe: pick the most negative of random directional second differences, step both signs.
        best_d, best_c = None, 0.0
        for _ in range(8):
            d = rng.normal(size=25) + 1j * rng.normal(size=25)
            d -= np.vdot(psi, d) * psi
            d /= np.linalg.norm(d)
            h = 0.05
            f = [local_val(psi, d, s * h) for s in (-1, 0, 1)]
            c = (f[0] - 2 * f[1] + f[2]) / h**2
            if c < best_c:
                best_d, best_c = d, c
        if best_d is not None:
            for s in (-0.3, 0.3):
                q, state = local_min(psi + s * best_d, gtol=1e-10, maxiter=1800)
                out.append((q, state)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]


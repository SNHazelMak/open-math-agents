NAME = "c1211220127cbc5"
PARENT = "c1211215549c4c4"
IDEA = "Clifford-orbit moves plus geodesic tunneling: start from the lowest-purity point on random geodesics between archived minima (and their Clifford images)"
import time
import numpy as np
from engine.core import local_min, random_state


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


def tunnel(a, b, rng):
    from engine.core import purity
    ov = np.vdot(b, a)
    b = b * (ov / abs(ov)) if abs(ov) > 1e-12 else b
    best, bp = None, 9
    for s in np.linspace(0.15, 0.85, 8):
        c = (1 - s) * a + s * b + 0.02 * random_state(rng)
        c = c / np.linalg.norm(c)
        p = purity(c)
        if p < bp:
            best, bp = c, p
    return best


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
            if len(out) > 2 and rng.random() < 0.5:
                trial = tunnel(psi, out[int(rng.integers(len(out)))][1], rng)
            q, state = local_min(trial, gtol=1e-10, maxiter=1800)
            out.append((q, state)); n += 1
        if n % 20 == 0:
            log(best=min(o[0] for o in out), restarts=n, n_eval=n)
    out.sort(key=lambda o: o[0])
    log(best=out[0][0], restarts=n, n_eval=n)
    return [o[1] for o in out[:200]]



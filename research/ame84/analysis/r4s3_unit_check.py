"""Unit check for r4s3: verify exact analytic gradients (sparse & full smooth-max) via finite differences."""
import os
import sys
import time

os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from engine.core import Problem
from strategies.r4s3 import _SparseSupport, _make_full_fg, _generate_nonlinear_near_oa_pool

t0 = time.time()
prob = Problem(4, 3)
rng = np.random.default_rng(7)
pool, best_e, is_nl = _generate_nonlinear_near_oa_pool(prob, rng, time.time() + 0.3, lambda m: None, 1)
sps = _SparseSupport(prob, pool[0])

for tau in (0.0, 4.0):
    a = (rng.normal(size=sps.N) + 1j * rng.normal(size=sps.N)) / np.sqrt(2 * sps.N)
    f0, g0 = sps.fg(a, tau=tau)
    v = rng.normal(size=sps.N) + 1j * rng.normal(size=sps.N)
    eps = 1e-6
    fp, _ = sps.fg(a + eps * v, tau=tau)
    fm, _ = sps.fg(a - eps * v, tau=tau)
    fd = (fp - fm) / (2 * eps)
    an = float(np.sum(g0.real * v.real + g0.imag * v.imag))
    print(f"Sparse tau={tau}: fd={fd:.8f} an={an:.8f} ratio={fd/an:.10f}")

    _, to_c, to_r, fg = _make_full_fg(prob, tau=tau)
    x = to_r(prob.random_state(rng))
    f1, g1 = fg(x)
    d = rng.normal(size=len(x))
    fp1, _ = fg(x + eps * d)
    fm1, _ = fg(x - eps * d)
    fd1 = (fp1 - fm1) / (2 * eps)
    an1 = float(g1 @ d)
    print(f"Full   tau={tau}: fd={fd1:.8f} an={an1:.8f} ratio={fd1/an1:.10f}")

print(f"Unit check done in {time.time() - t0:.2f}s (oa_E={best_e}, nl={is_nl})")

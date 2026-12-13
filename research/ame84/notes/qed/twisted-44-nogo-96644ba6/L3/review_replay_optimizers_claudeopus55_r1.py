"""Bounded numerical replays of each original L-BFGS driver."""

import runpy
import sys

import numpy as np
import scipy.optimize


def main():
    name = sys.argv[1]
    cap = int(sys.argv[2])
    args = sys.argv[3:]
    original = scipy.optimize.minimize

    def bounded(*args, **kwargs):
        options = dict(kwargs.get("options", {}))
        options["maxiter"] = min(cap, options["maxiter"])
        kwargs["options"] = options
        return original(*args, **kwargs)

    from cutsubset_opt_claudeopus55_r1 import Obj

    ob = Obj(-1j, [(0, 2, 4, 6), (0, 1, 2, 7), (0, 1, 2, 3)])
    rng = np.random.default_rng(13)
    point = rng.normal(size=2 * ob.n)
    direction = rng.normal(size=2 * ob.n)
    direction /= np.linalg.norm(direction)
    value, gradient = ob.fg(point)
    h = 1e-3
    centered = (ob.fg(point + h * direction)[0] - ob.fg(point - h * direction)[0]) / (2 * h)
    assert abs(centered - gradient @ direction) < 1e-9
    assert abs(value - np.sum(ob.errs(point[:ob.n] + 1j * point[ob.n:], ob.cuts) ** 2)) < 1e-12
    print(f"NUMERICAL: objective and gradient agree; directional residual {abs(centered - gradient @ direction):.3g}")
    print(f"NUMERICAL: original {name} driver, iteration cap {cap}, args {args}", flush=True)
    scipy.optimize.minimize = bounded
    script = f"{name}_claudeopus55_r1.py"
    sys.argv = [script] + args
    runpy.run_path(script, run_name="__main__")


if __name__ == "__main__":
    main()

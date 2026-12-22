"""Replay the cited scripts without overwriting the submitted arrays."""

import contextlib
from pathlib import Path
import runpy
import sys
from unittest.mock import patch

import numpy as np


ROOT = Path(__file__).resolve().parent


def replay(name, arguments):
    script = ROOT / name
    print(f"> {name} {' '.join(arguments)}", flush=True)
    # The original numerical outputs are evidence; suppress only replay saves.
    with patch.object(sys, "argv", [str(script), *arguments]), patch.object(np, "save"):
        runpy.run_path(str(script), run_name="__main__")


def controls():
    replay("rotation_convention_check.py", [])
    replay("grad_check.py", [])
    for n, count in [(4, 20), (6, 5), (7, 6)]:
        replay("small_controls.py", [str(n), "2", str(count), "2000"])


def target():
    for mode in ("bilinear", "hermitian"):
        replay("complex_search.py", ["0,1", "2", mode])


def rescore():
    from itertools import combinations

    pi = (4, 3, 6, 7, 2, 1, 0, 5)
    x = np.array(np.unravel_index(np.arange(4**8), (4,) * 8))
    y = np.empty_like(x)
    y[list(pi)] = x
    destinations = np.ravel_multi_index(y, (4,) * 8)
    signs = (1 - 2 * (y[0] // 2)) * (1 - 2 * (y[1] // 2))
    identity = np.eye(256)
    sites = set(range(8))
    cuts = list(combinations(range(8), 4))
    for mode in ("bilinear", "hermitian"):
        psi, phi = np.load(ROOT / f"complex_best_pair_{mode}.npy")
        assert psi.shape == phi.shape == (4,) * 8
        twist = [np.max(np.abs(signs * v.ravel() - mu * v.ravel()[destinations]))
                 for v, mu in [(psi, -1j), (phi, 1j)]]
        loss = 0.0
        worst = other_worst = 0.0
        for cut in cuts:
            axes = cut + tuple(sorted(sites - set(cut)))
            P = psi.transpose(axes).reshape(256, 256)
            F = phi.transpose(axes).reshape(256, 256)
            residual = 256 * F.T @ P - identity
            max_entry = np.max(np.abs(residual))
            if 0 in cut:
                loss += np.linalg.norm(residual) ** 2
                worst = max(worst, max_entry)
            else:
                other_worst = max(other_worst, max_entry)
        pnorm2, fnorm2 = [np.linalg.norm(v) ** 2 for v in (psi, phi)]
        gauge = (pnorm2 - fnorm2) ** 2
        print(f"{mode}: eigencharacter max errors {twist}, 35-cut loss {loss:.12f}, "
              f"gauge {gauge:.9g}, maxima (representatives/complements) "
              f"{worst:.12f}/{other_worst:.12f}")


if __name__ == "__main__":
    groups = {"controls": controls, "target": target, "rescore": rescore}
    group = sys.argv[1]
    with (ROOT / f"replay_claudeopus55_r1_review_{group}.out").open(
        "w", encoding="utf-8"
    ) as log, contextlib.redirect_stdout(log):
        groups[group]()

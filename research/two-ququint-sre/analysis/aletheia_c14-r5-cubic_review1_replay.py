"""Bounded floating-point replays, plus re-evaluation of all archived endpoints."""

import builtins
import importlib.util
import io
import json
import os
from pathlib import Path
import sys
from time import process_time
from unittest.mock import patch

for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
PREFIX = "aletheia_c14-r5-cubic_"


def import_script(name):
    path = HERE / (PREFIX + name + ".py")
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def replay(mod, args, limit=None):
    real_open = builtins.open
    minimize = mod.minimize
    deadline = process_time() + 200

    def capture(path, mode="r", *a, **kw):
        if mode == "w" and Path(path).name.startswith(PREFIX):
            return io.StringIO()
        return real_open(path, mode, *a, **kw)

    def bounded(*args, **kwargs):
        def check(_):
            if process_time() > deadline:
                raise TimeoutError("Stopped at 200 CPU seconds")

        if limit is not None:
            kwargs["options"]["maxiter"] = min(kwargs["options"]["maxiter"], limit)
        return minimize(*args, **kwargs, callback=check)

    print("Floating replay:", Path(mod.__file__).name, *args, "| cap:", limit, flush=True)
    with patch.object(sys, "argv", [mod.__file__, *args]), patch("builtins.open", capture), patch.object(mod, "minimize", bounded):
        try:
            mod.main()
        except TimeoutError as err:
            print(err)


def archived(model):
    for kind in ("search", "search2", "continue", "parity"):
        count = eligible = 0
        for path in sorted(HERE.glob(PREFIX + kind + "_*.json")):
            rows = json.loads(path.read_text())
            if isinstance(rows, dict):
                rows = [rows]
            label = path.stem[len(PREFIX + kind + "_"):]
            for row in rows:
                count += 1
                g = model.full(np.array(row["theta"]))
                minp = float(g["p"].min())
                if "min_p" in row:
                    assert abs(minp - row["min_p"]) < 5e-12
                eqs = [g["e3"], g["e4"]]
                for letter, key in (("A", "vA"), ("B", "vAc")):
                    if label.startswith(letter):
                        eqs.append(g[key] - g["M3"] - row.get("delta", 0))
                violation = 0
                if kind == "parity":
                    fmax = float((model.FM @ model.dvec(np.array(row["theta"]))).real.max())
                    violation = max(0.0, fmax - 1)
                elif kind in ("search", "search2"):
                    other = "vAc" if label.startswith("A") else "vA"
                    violation = max(0.0, g[other] - 1)
                eligible += max(abs(v) for v in eqs) < 1e-8 and minp >= 0 and violation <= 1e-8
                print(f"  {kind} {label} delta={row.get('delta', 0):+.5f}: eq={max(map(abs, eqs)):.2e}, "
                      f"min p={minp:+.8f}, upper-bound violation={violation:.2e}")
        print(f"{kind}: {count} stored endpoints checked; {eligible} pass floating screening at their sampled delta.")


def main():
    start = process_time()
    model = import_script("search")
    replay(model, ["A", "2", "0.35", "8"], 8)
    replay(import_script("search2"), ["A", "-1", "0.0"], 8)
    cont = import_script("continue")
    for mode in ("A", "B"):
        replay(cont, [mode, "2", "6"], 6)
    replay(import_script("parity"), ["N", "c13", "250"])
    archived(model)
    print(f"Total CPU {process_time() - start:.1f} s")


if __name__ == "__main__":
    main()

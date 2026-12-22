"""Replay all cited round-2 scripts, preserving the submitted certificates."""

import builtins
import contextlib
import io
import json
import runpy
import sys
from pathlib import Path
from unittest.mock import patch


def main():
    mode = sys.argv[1]
    cases = [
        (4, 2, 4, 4),
        (3, 2, 4, 3),
        (5, 2, 3, 3),
        (6, 2, 3, 3),
        (4, 3, 4, 3),
        (7, 2, 3, 3),
    ]
    if mode == "generator":
        generator = "toy_calculus_claudeopus55_r2.py"
        outputs = {}
        original_open = builtins.open

        def capture_certificate(file, mode="r", *args, **kwargs):
            if mode == "w" and str(file).startswith("toy_certificate_"):
                stream = outputs[file] = io.StringIO()
                return contextlib.nullcontext(stream)
            return original_open(file, mode, *args, **kwargs)

        for args in cases:
            print("## args:", *args, flush=True)
            with patch.object(sys, "argv", [generator, *map(str, args)]):
                with patch.object(builtins, "open", capture_certificate):
                    runpy.run_path(generator, run_name="__main__")
            for name, stream in outputs.items():
                assert json.loads(stream.getvalue()) == json.loads(Path(name).read_text())
                print(f"{name}: regenerated JSON equals submitted JSON", flush=True)
            outputs.clear()
    elif mode == "checks":
        for script in (
            "ame42_single_alternator_claudeopus55_r2.py",
            "ame72_terminal_count_claudeopus55_r2.py",
            "verify_toy_certificate_claudeopus55_r2.py",
        ):
            print(f"## {script}", flush=True)
            with patch.object(sys, "argv", [script]):
                runpy.run_path(script, run_name="__main__")
    else:
        raise ValueError(mode)


if __name__ == "__main__":
    main()

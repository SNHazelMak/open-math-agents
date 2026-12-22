"""One sequential worker at a time; restart only on abnormal exit."""
import argparse
import json
from pathlib import Path
import faulthandler
import traceback
from contextlib import redirect_stdout, redirect_stderr
import time

OUT = Path(__file__).resolve().parent
LOG = OUT / "progress.jsonl"


def record(**fields):
    with LOG.open("a", encoding="utf8") as f:
        print(json.dumps(dict(timestamp=time.time(), **fields)), file=f)


def previous_error():
    # Never reload saved states; only recover the incumbent threshold.
    best = float("inf")
    if LOG.exists() and (OUT / "best_state.npy").exists():
        with LOG.open(encoding="utf8") as f:
            for line in f:
                try:
                    best = min(best, json.loads(line)["best"])
                except (ValueError, KeyError):
                    continue
    return best


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=8990)
    parser.add_argument("--seed", type=int, default=935184)
    args = parser.parse_args()
    stop = time.monotonic() + args.seconds
    seed = args.seed
    while time.monotonic() < stop:
        best = previous_error()
        record(launch=seed, seconds=args.seconds)
        with (OUT / "faults.log").open("a", encoding="utf8") as faults:
            print(f"{time.ctime()} seed={seed}", file=faults, flush=True)
            faulthandler.enable(file=faults)
            try:
                with redirect_stdout(faults), redirect_stderr(faults):
                    import round3
                    round3.run(seed, best, stop)
                rc = 0
            except Exception:
                traceback.print_exc(file=faults)
                rc = 1
            finally:
                faulthandler.disable()
        record(exit_code=rc, worker=seed)
        if rc == 0:
            return
        seed += 1
        time.sleep(min(1, max(0, stop-time.monotonic())))


if __name__ == "__main__":
    main()

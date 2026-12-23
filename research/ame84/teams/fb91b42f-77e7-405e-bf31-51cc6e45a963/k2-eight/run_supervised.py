"""One sequential worker at a time; restart only on abnormal exit."""
import argparse
import json
import os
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
    parser.add_argument("--seconds", type=float, default=14340)
    parser.add_argument("--recheck")
    args = parser.parse_args()
    stop = time.monotonic() + args.seconds
    seed = 0
    while time.monotonic() < stop:
        best = previous_error()
        record(launch=seed, seconds=args.seconds)
        with (OUT / "faults.log").open("a", encoding="utf8") as faults:
            print(f"{time.ctime()} seed={seed}", file=faults, flush=True)
            faulthandler.enable(file=faults)
            try:
                with redirect_stdout(faults), redirect_stderr(faults):
                    import close_frames
                    close_frames.run(best, stop, args.recheck, args.seconds<=60 and not args.recheck)
                rc = 0
            except Exception:
                traceback.print_exc(file=faults)
                rc = 1
            finally:
                faulthandler.disable()
        record(exit_code=rc, worker=seed)
        if rc == 0 or args.recheck or seed >= 4:
            if rc:
                raise SystemExit(rc)
            return
        seed += 1
        time.sleep(min(1, max(0, stop-time.monotonic())))


if __name__ == "__main__":
    main()
    # All workers joined and all logs closed. Avoid native finalizers after
    # the previous run faulted following its successful exit record.
    os._exit(0)

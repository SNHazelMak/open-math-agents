"""Re-run the submitted orbit unmodified in bounded shards; compare first hits."""
import json
import sys
from collections import Counter
from math import isqrt
from pathlib import Path
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import explore


def shard(lo, hi):
    started = perf_counter()
    checked, hits = 0, {}
    for k in range(lo, hi + 1):
        if isqrt(k)**2 == k:
            continue
        digits, first = explore.orbit(k, 60)
        checked += 1
        assert len(digits) == 60
        if first is not None:
            hits[k] = first
    print(lo, hi, checked, Counter(hits.values()), perf_counter() - started, flush=True)
    return checked, hits


if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=4) as pool:
        jobs = [pool.submit(shard, max(2, lo), lo + 12499)
                for lo in range(1, 100001, 12500)]
        runs = [job.result() for job in jobs]
    checked = sum(n for n, hits in runs)
    all_hits = {k: i for n, hits in runs for k, i in hits.items()}
    counts = Counter(str(i) for i in all_hits.values())
    saved = json.loads((HERE.parent / "results.json").read_text(encoding="utf8"))["forward"]
    assert checked == saved["checked"]
    assert counts == saved["fixed_onset_counts"]
    assert checked - sum(i <= 2 for i in all_hits.values()) == saved["late_or_missing_count"]
    print("submitted implementation:", checked, counts, "missing", checked - len(all_hits))
    (HERE / "forward-hits.json").write_text(json.dumps(all_hits), encoding="utf8")

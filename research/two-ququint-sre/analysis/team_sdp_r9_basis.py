"""Reconstruct and certify a full rational null basis from the modular pivots."""
import argparse
import gzip
import json
from math import isqrt, lcm
from pathlib import Path
from time import process_time

from analysis.team_sdp_r9_lift import PREFIX, matrix, np, profile, reconstruct, replay, subprocess_run


def check(candidate, labels, ptr, flat, pivots):
    free = sorted(set(range(len(labels))) - {j for _, j in pivots})
    assert candidate["free"] == free
    assert candidate["columns"] == labels.tolist()
    assert len(candidate["vectors"]) == len(free)
    bound = max(np.diff(ptr)) * int(max(abs(flat[:, 1])))
    t = process_time()
    for k, (den, z) in enumerate(candidate["vectors"]):
        assert type(den) is int and den > 0 and len(z) == len(labels)
        assert all(type(c) is int for c in z)
        assert [z[j] for j in free] == [den if j == k else 0 for j in range(len(free))]
        max_coeff = max(map(abs, z))
        if int(bound)*max_coeff < 2**63:
            x = np.array(z, dtype=np.int64)
            residual = np.add.reduceat(x[flat[:, 0]] * flat[:, 1], ptr[:-1])
            assert not np.any(residual), k
        else:
            assert replay(ptr, flat, z) is None, k
        if (k+1) % 8 == 0 or k+1 == len(free):
            print(f"rational kernel vectors checked={k+1}/{len(free)}; "
                  f"rows/vector={len(ptr)-1}; CPU={process_time()-t:.3f}s", flush=True)
    print(f"rational rank exactly {len(pivots)} using the modular minor and "
          f"{len(free)} independent exact kernel vectors", flush=True)


def run(args):
    labels, ptr, flat = matrix()
    _, pivots = profile(args.prime, args.strategy)
    cache = Path(PREFIX + f"_basis_{args.prime}.txt")
    cert = Path(PREFIX + "_basis.json.gz")
    if args.replay:
        candidate = json.loads(gzip.decompress(cert.read_bytes()))
        check(candidate, labels, ptr, flat, pivots)
        return
    p = args.prime
    cache.unlink(missing_ok=True)
    subprocess_run(["pwsh", "-NoProfile", "-File", PREFIX + "_eliminate.ps1",
                    "-Prime", str(p), "-Budget", str(args.budget),
                    "-Strategy", "5", "-Digits", str(args.digits),
                    "-ProfilePath", PREFIX + f"_p{p}_s{args.strategy}.bin"], check=True)
    modulus = p**args.digits
    bound = isqrt((modulus-1)//2)
    candidate = dict(free=[], columns=labels.tolist(), vectors=[])
    with cache.open(encoding="utf-8") as f:
        for line in f:
            j = int(line)
            v = [reconstruct(int(x), modulus, bound) for x in next(f).split()]
            assert all(a is not None for a in v), (j, "insufficient modulus")
            d = lcm(*(a.denominator for a in v))
            z = [a.numerator*(d//a.denominator) for a in v]
            candidate["free"].append(j)
            candidate["vectors"].append((d, z))
    cache.unlink()
    denmax = max(d for d, _ in candidate["vectors"])
    nummax = max(max(map(abs, z)) for _, z in candidate["vectors"])
    print(f"rational kernel maximum denominator={denmax}; max |numerator|={nummax}", flush=True)
    check(candidate, labels, ptr, flat, pivots)
    cert.write_bytes(gzip.compress(json.dumps(candidate, separators=(",",":")).encode(), mtime=0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--prime", type=int, default=1033)
    parser.add_argument("--strategy", type=int, default=3)
    parser.add_argument("--digits", type=int, default=48)
    parser.add_argument("--budget", type=int, default=300)
    parser.add_argument("--replay", action="store_true")
    run(parser.parse_args())

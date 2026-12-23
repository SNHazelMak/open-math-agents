"""Count occurrences of the rank-zero diagonal-inequality auxiliaries."""
from pathlib import Path
import gzip
import sys
from collections import Counter

ROOT = Path(__file__).resolve().parents[3] / "aletheia" / "a212cd40-b55d-46fd-b0db-b5fc386a23cc"
sys.path.insert(0, str(ROOT))
import encode


class Stop(Exception):
    pass


class Probe(encode.Writer):
    def emit(self, family, *lits):
        if family == "missing":
            raise Stop
        if family == "distinct":
            distinct.add(abs(lits[0]))


class Null:
    def write(self, data):
        pass


if __name__ == "__main__":
    distinct = set()
    encode.Writer = Probe
    try:
        encode.encode(Null(), [], False)
    except Stop:
        pass
    print("distinct variables", len(distinct), min(distinct), max(distinct))
    counts = Counter()
    with gzip.open(ROOT / "0-00001.rup.gz", "rt") as trace:
        for n, line in enumerate(trace, 1):
            hits = [x for x in map(int, line.split()) if abs(x) in distinct]
            if hits:
                counts.update(hits)
    print("trace length", n, "distinct signed literals", len(counts), "occurrences", sum(counts.values()))

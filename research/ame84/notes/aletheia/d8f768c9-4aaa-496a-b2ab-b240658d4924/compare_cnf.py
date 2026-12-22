"""Compare each original replay clause with the independently generated CNF."""
import json
from pathlib import Path
import sys
import tempfile
from traces import formula

here = Path(__file__).resolve().parent
root = here.parents[2]
team = root / "teams" / "885f9caf-6207-4f8d-a41c-d58eac95449e" / "r2-support"
sys.path[:0] = [str(team), str(root)]
import search

search.OUT = here
tempfile.tempdir = str(here)
search.log = lambda **kw: None
search.end = float("inf")


class Comparator:
    def __init__(self, rows):
        self.expected = formula(rows)
        self.count = 0

    def extend(self, clauses):
        for clause in clauses:
            assert clause == next(self.expected), self.count
            self.count += 1


for log in ("satcheck.jsonl", "progress.jsonl"):
    with (team / log).open(encoding="utf8") as stream:
        rec = next(json.loads(line) for line in stream if '"proof"' in line)
    sink = Comparator(rec["checks"])
    search.sat(rec["checks"], 2, replay=sink)
    assert next(sink.expected, None) is None
    print(rec["proof"], "identical clauses in order:", sink.count)

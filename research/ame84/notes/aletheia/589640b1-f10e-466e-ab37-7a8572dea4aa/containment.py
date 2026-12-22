"""Optional consequence of the three verified rank-one necessary-condition CNFs."""
import json
from audit import HERE, frames


def weight(x):
    return sum((x >> (2*i)) % 4 != 0 for i in range(8))


def read(name):
    return list(map(json.loads,(HERE/name).read_text().splitlines()))


def residual(records):
    for key,basis in records:
        span = [0]
        for a in basis:
            span += [x^a for x in span]
        if all(weight(x)>=7 for x in span[1:]):
            yield [key,basis]


proofs = read('proofs.jsonl')
assert {weight(r['basis'][0]) for r in proofs[:9]
        if len(r['basis'])==1 and 's VERIFIED' in r['checker']} == {4,5,6}
remaining,previous = frames()
rows = list(residual(remaining.items()))
assert not list(residual(previous.items()))
for snapshot in ['open9.jsonl','open11.jsonl']:
    assert list(residual(read(snapshot)))==rows
for key,basis in rows:
    print(key,basis)

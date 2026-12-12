"""Read physical binary census representatives and verify the packed SQLite keys; no verdicts."""
import hashlib
import json
import sqlite3
from collections import Counter
from itertools import combinations
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
RECORDS = ROOT / "teams" / "94ee27fe-eb79-4799-bfb6-d204e1856096" / "exact" / "classes.jsonl"
DATABASE = ROOT / "teams" / "ca83a689-b37d-483d-9928-ee5b6cd96469" / "exact" / "classes.sqlite"


def swap(x, i, j, width):
    diff = ((x >> i) ^ (x >> j)) & ((1 << width)-1)
    return x ^ (diff << i) ^ (diff << j)


def archive_order():
    spaces = {(0,), *((0, p) for p in range(1, 64))}
    for p, q in combinations(range(1, 64), 2):
        spaces.add(tuple(sorted((0, p, q, p ^ q))))
    spaces = sorted(spaces, key=lambda s: (len(s), s))
    ids = {s: i for i, s in enumerate(spaces)}
    assert Counter(map(len, spaces)) == {1: 1, 2: 63, 4: 651}
    # Blockwise swaps/shears generate GL(2,2); adjacent block swaps generate S3.
    generators = []
    for j in (0, 2, 4):
        generators.append([swap(x, j, j+1, 1) for x in range(64)])
        generators.append([x ^ (((x >> j) & 1) << (j+1)) for x in range(64)])
    for j in (0, 2):
        generators.append([swap(x, j, j+2, 2) for x in range(64)])
    order, seen = [], set()
    for i, s in enumerate(spaces):
        if i in seen:
            continue
        todo, orbit = [s], {i}
        while todo:
            w = todo.pop()
            for g in generators:
                v = tuple(sorted(g[x] for x in w))
                if ids[v] not in orbit:
                    orbit.add(ids[v])
                    todo.append(v)
        assert seen.isdisjoint(orbit)
        seen.update(orbit)
        order.extend(sorted(orbit))
    assert len(order) == len(spaces) == 715
    return spaces, order


def residual(key, order):
    digits = []
    for _ in range(5):  # Fixed width, including any leading zero.
        key, d = divmod(key, len(order))
        digits.append(order[d])
    assert key == 0
    return digits[::-1]


def audit():
    spaces, order = archive_order()
    frame = [spaces.index(tuple(i << shift for i in range(4))) for shift in (4, 2, 0)]
    with sqlite3.connect(DATABASE.as_uri() + "?mode=ro&immutable=1", uri=True) as db:
        keys = [k for k, in db.execute("select key from result")]
    assert len(set(keys)) == len(keys)
    for path in (RECORDS, DATABASE):
        print(path.name, "SHA-256", hashlib.sha256(path.read_bytes()).hexdigest())

    physical = Counter()
    packed = Counter()
    rooted = Counter()
    distances = Counter()
    seen, seen_root = set(), set()
    records = RECORDS.read_text(encoding="utf-8").splitlines()
    for line in records:
        row = json.loads(line)
        key, conf, forms = row["key"], row["conf"], row["forms"]
        assert key not in seen and key == min(forms)
        assert len(set(forms)) == len(forms) and seen_root.isdisjoint(forms)
        seen.add(key)
        seen_root.update(forms)
        assert conf == frame + residual(key, order)
        # Letters of every one of the 64 messages of the physical representative.
        columns = [spaces[i][1:3] for i in conf]
        words = [tuple(sum(((m & v).bit_count() % 2) << j for j, v in enumerate(col))
                       for col in columns) for m in range(64)]
        assert len(set(words)) == 64
        ranks = sorted((len(set(letters)).bit_length()-1) for letters in zip(*words))
        assert sorted(len(spaces[i]).bit_length()-1 for i in conf) == ranks
        physical[tuple(ranks)] += 1
        distances[min(sum(bool(x) for x in w) for w in words[1:])] += 1
        packed[min(len(spaces[i]) for i in residual(key, order))] += 1
        for form in forms:
            rooted[min(len(spaces[i]) for i in residual(form, order))] += 1
    assert set(keys) == seen
    print("Physical classes = distinct SQLite class keys:", len(seen))
    print("Eight-site binary-rank profiles:", dict(physical))
    print("Minimum nonzero site weights:", dict(distances))
    print("Minimum residual subspace size, class keys:", dict(packed))
    print("Minimum residual subspace size, all listed rooted keys:", dict(rooted))
    assert physical == {(2,)*8: 1579} and min(distances) >= 5
    assert packed == {4: 1579} and rooted == {4: 51335}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O.")
    audit()

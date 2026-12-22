"""Mechanical consistency checks for the saved GAP evidence (standard library only)."""
import ast
import collections
import json
import pathlib
import re


def lines(name):
    data = pathlib.Path(name + ".out").read_text().splitlines()
    assert not any(re.search(r"Error|LIMIT|TIMEOUT|Warning|warning", s) for s in data), name
    return [s for s in data if s]


def bases(name, n, length):
    data = lines(name)
    assert data[-1].startswith(f"ALLDONE {n} {length} ")
    ids = [int(s.split()[1]) for s in data if s.startswith("BASE ")]
    assert len(set(ids)) == len(ids)
    return set(ids)


def actions(names, n, expected):
    ids, pending = set(), []
    totals = [0] * 10
    active = 0
    for name in names:
        data = lines(name)
        done = [s for s in data if s.startswith("DONE ")]
        assert data[-1].startswith(f"ALLDONE {n} {len(done)} "), name
        assert len(done) == sum(s.startswith("START ") for s in data)
        counts = collections.Counter()
        for line in data:
            if line.startswith("ROW "):
                _, size, group, col, stage, *_ = line.split()
                assert int(size) == n
                counts[int(group), int(col), int(stage)] += 1
                if stage == "5":
                    pending.append([n, int(group), ast.literal_eval(line[line.index("[ ["):])])
        for line in done:
            size, group, *fields = map(int, re.findall(r"\d+", line))
            assert size == n and group not in ids and len(fields) == 17, line
            ids.add(group)
            assert sum(fields[:10]) == fields[-2], line
            active += int(fields[-2] > 0)
            for col in (1, 2):
                for stage in (4, 5):
                    assert fields[5 * (col - 1) + stage - 1] == counts[group, col, stage]
            totals = [x + y for x, y in zip(totals, fields)]
    assert ids == expected, (names, ids ^ expected)
    print(names, len(ids), "bases;", active, "active;", totals[:5], totals[5:], sum(totals))
    return pending


def post(name, expected):
    data = lines(name)
    assert data[-1] == f"ALLDONE {len(expected)}"
    seq = []
    stages = collections.Counter()
    for row in data:
        if not row.startswith("SHAPE "):
            continue
        _, n, group, stage, body = row.split(" ", 4)
        pos = body.rindex(" ] [ [") + 2
        m, y = ast.literal_eval(body[:pos])
        assert int(stage) == next(i for i in range(1, 4) if m[i-1] != y[i-1])
        stages[stage] += 1
        seq.append([int(n), int(group), ast.literal_eval(body[pos:].strip())])
    assert seq == expected, name
    print(name, "stages", dict(stages))


assert not actions(["scan128a", "scan128b"], 128, bases("bases128", 128, 2328))
ext = bases("order256b", 256, 34)
high = bases("bases256c", 256, 466)
print("256 unique eligible bases:", len(ext | high))
pending_ext = actions(["scan256a", "scan256b"], 256, ext)
pending_high = actions(["high1", "high2", "high3"], 256, high)
prefix = [x for x in pending_high if x[1] < 55820]
post("postall", pending_ext + prefix)
post("posttail", pending_high[len(prefix):])
for name in ("checksmall", "checkrank"):
    data = lines(name)
    assert data[-1] == "ALLDONE"
    assert {16, 32, 64, 128, 256, 512} <= {int(line.split()[1]) for line in data[:-1]}
    print(name, len(data)-1, "lines")
for tag, result in (("128_1621", "verify128"), ("256_53064", "verify256"), ("256_53089", "verify256c")):
    score = json.loads(pathlib.Path(f"cand_{tag}.eval").read_text())
    assert not score["valid"] and 0 < score["score"] < 100
    assert lines(result)[0].startswith(f"MARK {score['size']} ")
    print(tag, score["score"], lines(result)[2])

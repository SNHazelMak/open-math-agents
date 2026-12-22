"""Check completed ID sets and screen histograms, not GAP itself."""
from ast import literal_eval
from collections import Counter
import json
from pathlib import Path
import re


def lines(name):
    text = Path(name + ".out").read_text()
    assert not any(t in text for t in ["Error,", "Syntax error", "brk>"]), name
    return text.splitlines()


def bases(name, start, stop):
    log = lines(name)
    last = log[-1].split()
    if last[0] == "LIMIT":
        assert int(last[1]) == stop + 1
        last = last[1:]
    assert int(last[1]) == stop - start + 1
    ids = [int(l.split()[1]) for l in log if l.startswith("BASE ")]
    assert ids == sorted(set(ids)) and len(ids) == int(last[3])
    assert all(start <= i <= stop for i in ids)
    print(name, "visited", last[1], "aut", last[2], "retained", len(ids))
    return set(ids)


def audit(rank, ids, scans):
    done = {}
    for name in scans:
        log = lines(name)
        if not log:
            continue
        inputs = literal_eval(re.search(r"Batch9\((\[.*?\])\)", Path(name + ".g").read_text())[1])
        completed = []
        for line in log:
            if not line.startswith(("DONE ", "SKIP ")):
                continue
            ident = int(line.split()[1])
            assert ident in ids and ident not in done, (ident, name)
            completed.append(ident)
            if line.startswith("SKIP "):
                assert int(line.split()[2]) % 12 != 0
                done[ident] = None
                continue
            counts, stats = map(literal_eval, re.findall(r"\[.*?\]", line))
            assert sum(counts) == stats[-1] and len(counts) == 9
            done[ident] = counts
        assert completed == inputs[:len(completed)]
        if log[-1].startswith("ALLDONE "):
            assert len(completed) == len(inputs) == int(log[-1].split()[1])
        elif log[-1].startswith("LIMIT "):
            assert inputs[len(completed)] == int(log[-1].split()[1])
        print(name, "completed", len(completed), "last", log[-1][:75])
    print("rank", rank, "missing", sorted(ids - done.keys()))
    hist = [sum(c[k] for c in done.values() if c) for k in range(9)]
    print("mod-2 skips", sum(c is None for c in done.values()), "hist", hist, "total", sum(hist))
    print("late", [(i, c[6:]) for i, c in done.items() if c and any(c[6:])])
    return done


def twist_audit(done, logs):
    targets = {i for i, c in done.items() if c and any(c[6:])}
    tested = set()
    counts = Counter()
    survivors = []
    ordinary = []
    for name in logs:
        inputs = []
        matched_twists = []
        logged = Counter()
        announced = Counter()
        for line in lines(name):
            if line.startswith("DONE "):
                i = int(line.split()[1])
                if i in targets:
                    c = literal_eval(re.search(r"\[.*?\]", line)[0])
                    assert c == done[i] and i not in tested, (name, i)
                    assert [logged[i, k] for k in (7, 8, 9)] == c[6:]
                    tested.add(i)
            elif line.startswith(("QCOUNT ", "RCOUNT ")):
                tag, ident, data = line.split(" ", 2)
                assert int(ident) in targets
                for k, n in enumerate(literal_eval(data)):
                    counts[tag, k + 1] += n
                    announced[int(ident), k+1] += n
            elif line.startswith("ROW ") and int(line.split()[2]) >= 7:
                i, k = map(int, line.split()[1:3])
                logged[i, k] += 1
                inputs.append([i, 0, literal_eval(line[line.rindex("[ [ "):])])
                if k == 9:
                    ordinary.append(inputs[-1])
            elif line.startswith("TWIST "):
                i, k = map(int, line.split()[1:3])
                logged[i, k] += 1
                if k == 3:
                    matched_twists.append([i, int(line.split()[3]), literal_eval(line[line.rindex("[ [ "):])])
        assert all(logged[i, k] == announced[i, k] for i in targets for k in (2, 3))
        assert matched_twists == driver("check" + name[-1], "Post9")
        post = "outer" + name[-1]
        assert inputs == driver(post, "Late9")
        result = lines(post)
        assert result[-1].startswith("ALLDONE ")
        assert int(result[-1].split()[1]) == len(inputs)
        histogram = literal_eval(re.search(r"\[.*?\]", result[-1])[0])
        assert sum(histogram) == len(inputs)
        tail = [literal_eval(l[l.index("] [ ") + 2:]) for l in result if l.startswith("POST ") and l.split()[2] == "5"]
        assert len(tail) == histogram[-1]
        survivors.extend(tail)
        print(post, result[-1])
    assert ordinary == driver("exactF2", "Post9")
    for name in ["checkA", "checkB", "exactF2"]:
        assert lines(name)[-1].startswith(f"ALLDONE {len(driver(name, 'Post9'))} ")
    assert survivors == driver("quotient4", "Quotient9") == driver("last4", "Last9")
    assert len(survivors) == 12 and {s[0] for s in survivors} == {13595}
    final = lines("last4")
    assert sum(l.startswith("CENTRE ") for l in final) == 8
    assert final[-1].startswith("ALLDONE 12 1 256 [ 196, 60, 0,")
    assert not any(l.startswith(("OTHER ", "ISOTEST ")) for l in final)
    print("twist missing", sorted(targets - tested), "counts", sorted(counts.items()))
    return targets == tested


def driver(name, call):
    text = Path(name + ".g").read_text().split(call + "(", 1)[1]
    return literal_eval(text.split(");", 1)[0])


def tail_audit():
    histogram = Counter()
    for batch in ("A", "B"):
        rows = driver("outer" + batch, "Late9")
        log = [line for line in lines("tails" + batch) if line]
        counts = Counter()
        for line in log[:-1]:
            assert line.startswith("TAIL ")
            (ident, j, low, target, high), n = literal_eval(line[5:])
            assert n > 0 and j > 1 and not (j & (j - 1))
            assert 0 <= low <= high <= 1024 and (target < low or target > high)
            counts[ident] += n
            histogram[j, low, target, high] += n
        assert counts == Counter(row[0] for row in rows)
        assert log[-1].startswith(f"ALLDONE {len(rows)} {len(counts)} 0 unresolved ")
    checks = lines("tailscheck")
    tags = ("GROUP ", "MATCH ", "INV ", "SIZES ", "CHECKS ")
    original = [l for name in ("compare", "finalcheck") for l in lines(name) if l.startswith(tags)]
    assert [l for l in checks if l.startswith(tags)] == original
    assert sum(l.startswith("CHECKS ") and "false" not in l for l in checks) == 5
    assert sum(l.startswith("13595 ") for l in checks) == 12
    assert any(l.startswith("ALLDONE [ 318, 7632, 896 ]") for l in checks)
    print("class-size bounds", sorted(histogram.items()), "rows", sum(histogram.values()))


def diagnostics():
    results = lines("finalcheck")
    assert results[-1].startswith("ALLDONE 6 5 ")
    assert sum(l.startswith("PROFILE ") for l in results) == 3
    assert len([l for l in results if l.startswith("CHECKS ") and "false" not in l]) == 3
    for name in ("Q128", "Q256", "R53066"):
        data = json.loads(Path("cand_" + name + ".eval").read_text(encoding="utf-8-sig"))
        assert not data["valid"] and abs(data["score"] - 610/7) < 1e-7
    print("three candidate markings checked")


if __name__ == "__main__":
    b4 = bases("bases4", 6732, 15601) | bases("bases4b", 15602, 26972)
    b5 = bases("bases5", 26973, 55625)
    d4 = audit(4, b4, ["census4a", "census4b", "census4c"])
    d5 = audit(5, b5, ["census5a", "census5b", "census5c", "census5d"])
    complete = twist_audit({**d4, **d5}, ["correctedA", "correctedB"])
    tail_audit()
    diagnostics()
    assert d4.keys() == b4 and d5.keys() == b5 and complete, "incomplete"
    print("ID and histogram audit complete")

"""Independent small-case replay: full words, no native pruning or ledger import."""
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
import sys


def audit(basis, bound=20000):
    periods = [0]
    for x in basis:
        periods += [p ^ x for p in periods]
    rep = [min(x ^ p for p in periods) for x in range(65536)]
    sides = defaultdict(list)
    masks = defaultdict(set)
    invalid = set()
    for x in range(65536):
        m = frozenset(i for i in range(8) if (x >> (2*i)) & 3)
        if x and len(m)<4:
            invalid.add(rep[x])
        if len(m)==4:
            sides[rep[x]].append((m,x))
            masks[m].add(rep[x])
    valid = set(rep)-invalid
    whole = frozenset(range(8))
    stack = [{0}]
    nodes = 0
    while stack:
        nodes += 1
        assert nodes<=bound, "inconclusive: increase bound"
        chosen = stack.pop()
        while len(chosen)*len(periods)<=512:
            forced = set()
            allowed = valid.copy()
            for root in sorted(chosen):
                row = {}
                labels = Counter()
                for u in chosen:
                    for m,x in sides[root^u]:
                        if m in row:
                            allowed.clear()
                            break
                        row[m] = x
                        for i in m:
                            for pair in combinations(sorted(m-{i}),2):
                                labels[i,pair,(x>>(2*i))&3] += 1
                        if whole-m in row:
                            forced.add(rep[root^x^row[whole-m]])
                    if not allowed:
                        break
                if not allowed or max(labels.values(),default=0)>2:
                    allowed.clear()
                    break
                if root==0:
                    first = row
                for m,x in row.items():
                    allowed.difference_update(root^q for q in masks[m] if q!=rep[x])
            if not allowed:
                break
            allowed = {q for q in allowed if all((q^u) in valid for u in chosen)}
            if not (chosen|forced)<=allowed:
                break
            if forced-chosen:
                chosen |= forced
                continue
            options = []
            for m in masks.keys()-first.keys():
                other = rep[first.get(whole-m,0)]
                values = {q for q in masks[m]&allowed if (q^other) in allowed}
                options.append((not other,len(values),sorted(m),values))
            assert options, "root completed: not excluded"
            stack.extend(chosen|{q} for q in min(options)[-1])
            break
    return nodes


if __name__=="__main__":
    notes = Path(__file__).resolve().parents[3]/"notes"/"aletheia"/"67288686-1692-47aa-b62b-bfec5ca3de72"
    for key in sys.argv[1:]:
        rank,index = map(int,key.split("-"))
        basis = json.loads((notes/f"unresolved{rank}.jsonl").read_text().splitlines()[index-1])
        print(key,"independent exhaustion",audit(basis))

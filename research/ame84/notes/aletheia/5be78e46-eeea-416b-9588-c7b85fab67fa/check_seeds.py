"""Exact containment up to independent site-symbol permutations and a permutation of sites."""
from collections import Counter
from itertools import combinations
import json
import re

from audit_words import HERE, I, distance

SEEDS = {
    "original-ten": "20101223 00301120 02300231 22122233 03201023 02121031 12222123 10312100 23300200 20110231",
    "kappa": "00000000 00202201 11102101 21002111 00001111 11111111",
    "sigma": "00000000 00010101 01000011 11100000 30113100 30220100",
    "tf1": "00000000 03320323 01230002 03121121 02232232 00001111 02310233 11111111",
    "tf2": "00000000 11111111 00001111 23200022 00131133 20100033 22002311 01230100",
}


def signature(rows):
    # First occurrence index canonically labels each equality class within the column.
    return sorted(tuple(col.index(x) for x in col) for col in zip(*rows))


class Ambience:
    def __init__(self, words):
        self.words = sorted(set(words))
        self.near = [[0] * 9 for _ in self.words]
        self.freq = Counter()
        for i, j in combinations(range(len(self.words)), 2):
            d = distance(self.words[i], self.words[j])
            self.near[i][d] |= 1 << j
            self.near[j][d] |= 1 << i
            self.freq[d] += 1

    def match(self, seed):
        pair = min(combinations(seed, 2), key=lambda ab: self.freq[distance(*ab)])
        order = list(pair)
        while len(order) < len(seed):
            def cost(w):
                p = 1
                for v in order:
                    p *= self.freq[distance(w, v)]
                return p
            order.append(min((w for w in seed if w not in order), key=cost))
        spec = [signature(order[:k+1]) for k in range(len(order))]
        dists = [[distance(w, u) for u in order[:k]] for k, w in enumerate(order)]
        counts = [0] * len(seed)

        def branch(image):
            k = len(image)
            if k == len(order):
                return [self.words[i] for i in image]
            possible = (1 << len(self.words)) - 1
            for idx, d in zip(image, dists[k]):
                possible &= self.near[idx][d]
            while possible:
                bit = possible & -possible
                possible ^= bit
                nxt = image + [bit.bit_length() - 1]
                if k >= 2 and signature([self.words[i] for i in nxt]) != spec[k]:
                    continue
                counts[k] += 1
                witness = branch(nxt)
                if witness:
                    return witness
            return None

        return branch([]), counts


def main():
    cases = {k: v.split() for k, v in SEEDS.items()}
    pattern = r"\|\*\*\d+\*\*\|`([0-3]{8})`"
    original = HERE.parent / "0d0db4b6-2c18-437e-844c-aee8bab74e86" / "draft_1.md"
    newer = HERE.parent / "ad81df6b-75b7-44af-a26a-937cee19a7e1" / "draft_2.md"
    assert sorted(re.findall(pattern, original.read_text(encoding="utf-8"))) == sorted(cases["original-ten"])
    bold = re.findall(pattern, newer.read_text(encoding="utf-8"))
    for label in ("kappa", "sigma", "tf1", "tf2"):
        n = len(cases[label])
        assert sorted(bold[:n]) == sorted(cases[label])
        bold = bold[n:]
    assert not bold
    for seed in cases.values():
        control = ["".join(str((int(w[7-i]) + 3*i + 1) % 4) for i in I) for w in seed]
        image, _ = Ambience(control).match(seed)
        assert image and set(image) == set(control)
    print("five positive controls: reversed sites + local symbol permutations")
    for name in ("symmetric", "latin", "closed"):
        words = json.loads((HERE / (name + "_words.json")).read_text())
        target = Ambience(words)
        print(name, "physical words", len(words))
        for label, seed in cases.items():
            image, counts = target.match(seed)
            print(" ", label, "image:", image, "matching prefixes:", counts)
            assert image is None


if __name__ == "__main__":
    main()

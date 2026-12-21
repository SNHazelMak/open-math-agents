"""Independent exact C2 orbit check in packed A/B half-position masks."""

SITE = (0, 4, 2, 6, 1, 3, 7, 5)
REPS = (
    "0123", "0124", "0126", "0127", "0134", "0135", "0136",
    "0145", "0147", "0235", "0236", "0246", "0367",
)
I0 = frozenset("0123 0124 0126 0127 0134 0135 0147 0235 0236 0367".split())
I1 = frozenset("0123 0124 0126 0127 0135 0136 0145 0147 0235 0236".split())
ALL = frozenset(REPS) - {"0246"}


def rotate(nibble):
    return ((nibble << 1) & 15) | (nibble >> 3)


def shift(mask):
    return (mask & 240) | rotate(mask & 15)


def reflect(mask):
    packed = f"{mask:08b}"
    return int(packed[:4][::-1] + packed[4:][::-1], 2)


def canonical(mask):
    images = []
    for _ in range(4):
        images.extend((mask, mask ^ 255))
        mask = rotate(mask & 15) | (rotate(mask >> 4) << 4)
    return min(images)


labels = {
    canonical(sum(1 << SITE.index(int(site)) for site in rep)): rep
    for rep in REPS
}
cuts = [mask for mask in range(256) if mask.bit_count() == 4]
assert len(cuts) == 70 and {canonical(mask) for mask in cuts} == labels.keys()
actions = set()
for k in range(8):
    for e in (0, 1):
        action = {}
        for cut in cuts:
            image = reflect(cut) if e else cut
            for _ in range(k):
                image = shift(image)
            src, dst = labels[canonical(cut)], labels[canonical(image)]
            assert action.setdefault(src, dst) == dst
        actions.add(tuple(action[rep] for rep in REPS))
        assert {action[rep] for rep in ALL} == ALL
        assert {action[rep] for rep in I0} == (I1 if k % 2 else I0)
        assert {action[rep] for rep in I1} == (I0 if k % 2 else I1)
        if (k, e) in ((1, 0), (0, 1)):
            print(f"S^{k}F^{e}:", {rep: action[rep] for rep in REPS if action[rep] != rep})
assert len(actions) == 8
print("PASS: 70 oriented cuts, 13 orbits, 8 distinct cut actions, exact stabilizers verified.")

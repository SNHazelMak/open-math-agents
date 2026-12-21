from itertools import combinations


A = (0, 4, 2, 6)
B = (1, 3, 7, 5)
SITES = frozenset(range(8))
REPS = (
    "0123", "0124", "0126", "0127", "0134", "0135", "0136",
    "0145", "0147", "0235", "0236", "0246", "0367",
)
E = set(REPS) - {"0246", "0134", "0367", "0136", "0145"}
I0 = E | {"0134", "0367"}
I1 = E | {"0136", "0145"}


def rotate(cycle):
    return dict(zip(cycle, cycle[1:] + cycle[:1]))


PI = rotate(A) | rotate(B)
SHIFT = rotate(A) | {j: j for j in B}
REFLECT = dict(zip(A + B, A[::-1] + B[::-1]))


def move(cut, permutation):
    return frozenset(permutation[j] for j in cut)


def cut_orbit(cut):
    orbit = set()
    for _ in range(4):
        orbit.update((cut, SITES - cut))
        cut = move(cut, PI)
    return orbit


labels = {}
for rep in REPS:
    for cut in cut_orbit(frozenset(map(int, rep))):
        assert cut not in labels
        labels[cut] = rep
assert set(labels) == set(map(frozenset, combinations(SITES, 4)))


def induced_action(permutation):
    action = {}
    for cut, rep in labels.items():
        image = labels[move(cut, permutation)]
        assert action.setdefault(rep, image) == image
    assert set(action.values()) == set(REPS)
    return action


s = induced_action(SHIFT)
f = induced_action(REFLECT)
assert s["0246"] == f["0246"] == "0246"
assert {s[c] for c in E} == {f[c] for c in E} == E
assert {s[c] for c in I0} == I1 and {s[c] for c in I1} == I0
assert {f[c] for c in I0} == I0 and {f[c] for c in I1} == I1
print("cut   shift(A)  reflection")
for c in REPS:
    print(f"{c}  {s[c]}      {f[c]}")
print("Verified all 70 oriented cuts; A-shift exchanges I0 and I1; reflection preserves each.")

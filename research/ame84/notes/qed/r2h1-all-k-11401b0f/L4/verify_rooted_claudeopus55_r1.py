"""Independent checker for a rooted 5-ball configuration (L4, prover claudeopus55, round 1).
Does not import the encoder.  Checks, for the saved word list Y (relative to root 0):
  (a) 0 in Y and every word of Y has weight <= R;
  (b) for every 4-set U and every a in Q^U with wt(a) <= R - 4, exactly 3 words of Y restrict to a on U
      (all 16 completions have weight <= R, so the full four-site fibre lies inside the ball);
  (c) all pairwise Hamming distances in Y are >= 3.
Usage: python verify_rooted_claudeopus55_r1.py R
"""
import sys, itertools
import numpy as np

R = int(sys.argv[1]) if len(sys.argv) > 1 else 5
Y = [tuple(int(c) for c in row) for row in np.load(f'rooted_model_R{R}_claudeopus55_r1.npy')]
S = set(Y)
assert len(S) == len(Y)
ok = (0,) * 8 in S and all(sum(1 for c in y if c) <= R for y in Y)
print('root present and weights <= R:', ok)
bad = 0
checked = 0
for U in itertools.combinations(range(8), 4):
    cnt = {}
    for y in Y:
        key = tuple(y[s] for s in U)
        cnt[key] = cnt.get(key, 0) + 1
    for a in itertools.product(range(4), repeat=4):
        if sum(1 for c in a if c) <= R - 4:
            checked += 1
            if cnt.get(a, 0) != 3:
                bad += 1
print(f'four-site fibres checked: {checked}, violations: {bad}')
arr = np.array(Y, dtype=np.int8)
mind = 9
for i in range(len(arr)):
    d = (arr[i + 1:] != arr[i]).sum(axis=1)
    if len(d):
        mind = min(mind, int(d.min()))
print('number of words:', len(Y), ' minimum pairwise distance:', mind)
print('VERIFIED' if ok and bad == 0 and mind >= 3 else 'FAILED')

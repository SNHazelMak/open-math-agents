"""Exact covariance LMIs at all non-fixed, commuting one-turn triangles in L/G."""
from packing import PRIOR, Q, cv, gzip, json, np
from itertools import product
from check_extension import physical_readouts


def main():
    data = json.loads(gzip.decompress((PRIOR / "extended_primal.json.gz").read_bytes()))
    tab, den, key, _ = cv.decode_primal(data["primal"])
    nums = np.array(list(map(int, data["p_num"])), np.int64)
    md = 4*int(data["p_den"])
    lab, fac = cv.sector()
    ms = [physical_readouts(f,nums,lab,fac) for f in "LG"]
    def mean(w):
        f = w[0] ^ w[2]
        assert f in (0, 4)
        xs = tuple(w[b] for _,b in cv.PAIRS)
        assert w == cv.physical("G" if f else "L",xs)
        return Q(int(ms[bool(f)][np.ravel_multi_index(xs,(16,)*4)]),md)
    best = None
    total = negatives = positives = 0
    symerr = [0,0]
    for fam, xs in product("LG", product(range(16),repeat=4)):
        w = cv.physical(fam,xs)
        m0 = mean(w)
        S = tuple(w[i] for i in (3,0,1,2,4,5,6,7))
        F = tuple(w[i] for i in (3,2,1,0,7,6,5,4))
        symerr[0] += mean(S) != (-1)**(S[0]&1)*m0
        symerr[1] += mean(F) != (-1)**sum(map(cv.y,w))*m0
        v = tuple(w[i] for i in (3,0,1,2,7,4,5,6))
        eps = (-1)**((v[0]^v[4]) & 1)
        assert mean(v) == eps*m0
        ph = sum(cv.mul(x,y) for x,y in zip(w,v)) % 4
        d = tuple(x^y for x,y in zip(w,v))
        if ph % 2 or d in ((0,)*8,(4,)*8):
            continue
        s = (-1)**(ph//2)*eps
        m = mean(d)
        A, B = Q(tab[key(w)],den), Q(tab[key(d)],den)
        assert A == Q(tab[key(v)],den)
        assert m*m <= B <= Q(1,33) and 0 <= A <= Q(1,33)
        t = s*A*m
        # All off-diagonals of the diagonally normalized 4x4 Gamma have
        # squared magnitude <= 1/33; zero-variance rows vanish.
        assert 33*t*t <= A*A and 33*t*t <= A*B
        total += 1
        gap = t*t - A*(1-A)*(B-m*m)
        if gap > 0 and t < 0:
            negatives += 1
            if best is None or gap > best[0]:
                best = (gap,w,v,d,s,A,B,m)
        positives += gap > 0 and t > 0
    print("first-mean signed symmetry mismatches, relative shift and antiunitary reflection:",symerr)
    print("commuting nonfixed oriented raw labels tested:",total,
          "forced negative:",negatives,"forced positive:",positives)
    gap,w,v,d,s,A,B,m = best
    for name,val in zip(("u","pi u","d","sigma eps","a_u","a_d","m_d","squared gap"),
                        (w,v,d,s,A,B,m,gap)):
        print(name,val)
    assert negatives == 3168 and gap > 0 and s*m < 0
    assert (s*A*m + Q(3,8000)) < 0
    assert (s*A*m + Q(3,8000))**2 > A*(1-A)*(B-m*m)
    print("this cubic entry is strictly below -3/8000; every signed 4x4 + 3x3 local LMI admits t=s*a_u*m_d")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    main()

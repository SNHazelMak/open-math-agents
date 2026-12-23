"""Is a monotone (i)-word on the distinguished divisor?"""
from fractions import Fraction as F

def mat(word):
    # product of [[b,b],[1,0]] in order
    A, B, C, D = 1, 0, 0, 1
    for b in word:
        A, B, C, D = b*A + b*C, b*B + b*D, A, B
    return A, B, C, D

def is_distinguished(word, q):
    # word is b1..b_{L}, and we need t and the tail. 
    # The chain word in scripts/chain.py is the digits before the tail, and (i) doesn't include t separately.
    # Mapika: word of digits, then one more digit t, then tail q.
    # Our (i) words ARE b1..bL with tail q, so the last digit of the word is t? 
    # chain.py: digits b1..bL < q, condition (i) on the whole word with tail q.
    # Mapika's word is the digits BEFORE t, then t, then q.
    # So if chain word is (b1,...,bL) with tail q, then Mapika word is (b1,...,b_{L-1}), t=bL.
    if len(word) < 2:
        return None
    inner, t = word[:-1], word[-1]
    A, B, C, D = mat(inner)
    E = A*D + B*C
    G = 2*B*D
    H = 2*A*C
    delta = abs(A*D - B*C)
    if delta == 0 or E + delta == 0:
        return "deg"
    t_dist = F(G, delta)
    q_dist = H * t_dist / (E + delta)
    return (t_dist == t and q_dist == q, str(t_dist), str(q_dist), t, q)

def hits(q, L):
    D = q*(q+4)
    out = []
    def rec(prefix, lo):
        if len(prefix) == L:
            u, v = F(q, 2), F(1, 2)
            for b in reversed(prefix):
                nrm = u*u - v*v*D
                iu, iv = u/nrm, -v/nrm
                u, v = b*(1+iu), b*iv
            if (2*u+1)**2 - 4*v*v*D == 1:
                out.append(prefix[:])
            return
        for b in range(lo, q):
            rec(prefix+[b], b)
    rec([], 1)
    return out

dist = nondist = 0
examples = []
for L, qmax in ((3, 40), (4, 22)):
    for q in range(2, qmax):
        for w in hits(q, L):
            r = is_distinguished(w, q)
            if r and r[0] is True:
                dist += 1
            else:
                nondist += 1
                if len(examples) < 8:
                    examples.append((q, w, r))
print("dist", dist, "nondist", nondist)
print("nondist ex", examples)

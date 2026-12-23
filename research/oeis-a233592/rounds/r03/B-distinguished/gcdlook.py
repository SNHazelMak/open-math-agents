import sys
from fractions import Fraction as F
from math import gcd
import sympy
from explore import T_of, dist_words

def conts(word):
    # al_j, ga_j, j=0..len(word)+1 for B-chain (b_0 := 1)
    al = [1, 1]; ga = [0, 1]; bs = [1] + word
    for j in range(2, len(word)+2):
        al.append(bs[j-1]*al[j-1] + bs[j-2]*al[j-2]); ga.append(bs[j-1]*ga[j-1] + bs[j-2]*ga[j-2])
    return al, ga

L = int(sys.argv[1]); B = int(sys.argv[2])
worst = []
for w, q in dist_words(L, B):
    pre = w[:-1]
    al, ga = conts(pre)
    aL, gL, a1, g1 = al[L], ga[L], al[L-1], ga[L-1]
    P2 = 1
    for x in pre[:-1]: P2 *= x
    if L % 2 == 1:
        Dun = g1*(aL*g1 + 2*P2); Nun = aL*(a1*a1 - g1*g1) - 2*P2*g1
    else:
        Dun = gL*g1*g1; Nun = gL*(a1*a1 - g1*g1) + 2*a1*P2
    G = gcd(Dun, Nun)
    nu = Nun//G
    worst.append((F(nu, 2*w[0]+1), w, q, nu, G, P2))
worst.sort()
print('count', len(worst))
for r in worst[:int(sys.argv[3]) if len(sys.argv) > 3 else 12]:
    fr, w, q, nu, G, P2 = r
    print(float(fr), w, q, 'nu', nu, 'G', sympy.factorint(G), 'P2', sympy.factorint(P2), 'q', sympy.factorint(q), 'q+4', sympy.factorint(q+4))

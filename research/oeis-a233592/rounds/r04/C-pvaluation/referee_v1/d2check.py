from fractions import Fraction as Fr
from audit import word_data
for b4 in (16,17,40):
    d = word_data((1,1,1,b4))
    if d is None: print(b4,"not dist"); continue
    Phi = d['A']*d['gm'] + 2*d['p']
    lb = Fr(Phi, 2*d['p']*d['ap']**3)
    print("D2 check", (1,1,1,b4), "t",d['t'],"q",d['q'],"Phi/(2p al'^3) =", lb, ">1" if lb>1 else "<=1", "den", d['den'])

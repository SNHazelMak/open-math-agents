"""Referee: independent exact checks of C4 examples and C3 identities on a genuine rational-k orbit.

Elements of Q(sqrt k) are pairs (A,B) meaning A + B sqrt(k), A,B Fractions.
"""
from fractions import Fraction as F
from math import gcd, isqrt


def floor_el(A, B, k):
    # floor(A + B sqrt k) exactly
    # approximate first
    import decimal
    decimal.getcontext().prec = 200
    approx = decimal.Decimal(A.numerator)/decimal.Decimal(A.denominator) + \
        decimal.Decimal(B.numerator)/decimal.Decimal(B.denominator) * \
        (decimal.Decimal(k.numerator)/decimal.Decimal(k.denominator)).sqrt()
    n = int(approx.to_integral_value(rounding=decimal.ROUND_FLOOR))
    # exact correction: test n <= x < n+1
    def ge(c):  # A + B sqrt k >= c ?
        lhs = c - A  # need B sqrt k >= lhs
        if B == 0:
            return 0 >= lhs
        if B > 0:
            return lhs <= 0 or B*B*k >= lhs*lhs
        return lhs <= 0 and B*B*k <= lhs*lhs
    while not ge(n):
        n -= 1
    while ge(n+1):
        n += 1
    return n


def inv(A, B, k):
    nrm = A*A-B*B*k
    return (A/nrm, -B/nrm)


def blazys(k, steps):
    A, B = F(0), F(1)
    out = []
    for _ in range(steps):
        b = floor_el(A, B, k)
        out.append(b)
        iA, iB = inv(A-b, B, k)
        A, B = b*iA, b*iB
    return out


# ---- C4 example 1
k1 = F(351, 11)
d1 = blazys(k1, 12)
print('sqrt(351/11) digits', d1)
assert d1[:6] == [5, 7, 9, 9, 10, 132] and all(x == 143 for x in d1[6:])

# ---- C3 identities on this genuine (rational-k) orbit
a, P, m, v, d, t, Q = 5, 7, 9, 9, 10, 132, 143
U = (P+1)*(m+1)-1; L = m+1; V = v*(m+1)+m; T = v*U+m*(P+1)
z = Q-t+1
x = 1+F(2*U*V, m)
Y = z*V-F(v*t, d)*L
R = z*T-F(v*t, d)*U
assert L*R == U*Y+m*z and L*T == U*V+m
J = z+F(2*U*Y, m)
B = (Q+2)*J-x
# direct row-4 entries via definitions W_{4,n} = [E^{-n} U_4 U_3]_r / P_3
# E = (Q+2+S)/2 with S = sigma sqrt k
sig2 = F(Q*(Q+4))/k1
sig = F(isqrt(sig2.numerator), isqrt(sig2.denominator))
assert sig*sig == sig2
Einv = (F(Q+2, 2), -sig/2)
def mul(p, q_):
    return (p[0]*q_[0]+p[1]*q_[1]*k1, p[0]*q_[1]+p[1]*q_[0])
U3 = (F(a*U), F(P*L)); U4 = (F(a*T), F(P*V))
P3 = a*P*m
W40 = mul(U4, U3)[1]/P3
W41 = mul(mul(Einv, U4), U3)[1]/P3
W42 = mul(mul(mul(Einv, Einv), U4), U3)[1]/P3
assert (W40, W41, W42) == (x, J, B), (W40, W41, W42, x, J, B)
assert mul(Einv, U4) == (a*R, P*Y)
assert x*B-J*J == Q*z-(z-1)**2
Z = k1*P*P*L*L-a*a*U*U
assert Z == (2*a*U)**2*(x-J*z)/((x-1)**2-(J-z)**2)
assert k1*P*P*(V*V-Y*Y) == a*a*(T*T-R*R)
b = x.denominator
j, h = b*J, b*B
assert j.denominator == 1 and h.denominator == 1
C = J*z+J*J-B-1
gam = 2*a*U*b*C/(x-1)
assert gam == F(a*(m//b if m % b == 0 else 0))*(j*b*z+j*j-b*h-b*b)/V or m % b
lhs = (gam-a*U*(h+b))**2
rhs = a*a*U*U*(h+b)**2-Z*((b*z+j)**2-(h+b)**2)
assert lhs == rhs
G0 = gcd(int(b*z+j), int(h+b))
C0 = (j*(b*z+j)-b*(h+b))/G0
Fv = V//gcd(V, int((m//b)*C0)) if C0 != 0 else 1
print('example1: x,J,B,b =', x, J, B, b, ' Z =', Z, ' gamma/G0 =', gam/G0, ' F =', Fv, '(a=5; k nonintegral so F|a need not hold)')

# trace / R1 data for example 1
def mats(word):
    A_, B_, C_, D_ = 1, 0, 0, 1
    for w_ in word:
        A_, B_, C_, D_ = A_*w_+B_, A_*w_, C_*w_+D_, C_*w_
    return A_, B_, C_, D_
A_, B_, C_, D_ = mats([5, 7, 9, 9, 10])
E_, G_, H_ = A_*D_+B_*C_, 2*B_*D_, 2*A_*C_
dl = abs(A_*D_-B_*C_)
W_ = E_*t+G_
assert W_ > 0 and (H_*G_*G_) % W_ == 0 and (W_-G_) % E_ == 0 and (W_-G_)//E_ == t
assert (H_*t*t) % W_ == 0 and H_*t*t//W_ == Q and dl*t != G_
assert F(A_*(A_*t+2*B_), C_*(C_*t+2*D_)) == k1
print('example1 R1.H2 Lean-shape hypotheses (except integral k) OK; (Q+4)/gcd =', (Q+4)//gcd(Q, 4))

# ---- C4 example 2 (distinguished length 8)
word2 = [7, 11, 12, 17, 52, 466, 949, 960]
t2, Q2 = 146221250990080, 146373404799704
A_, B_, C_, D_ = mats(word2)
E_, G_, H_ = A_*D_+B_*C_, 2*B_*D_, 2*A_*C_
dl = abs(A_*D_-B_*C_)
assert dl*t2 == G_ and Q2*(E_+dl) == H_*t2
k2 = F(A_*(A_*t2+2*B_), C_*(C_*t2+2*D_))
print('example2 k =', k2, float(k2))
d2 = blazys(k2, 12)
print('example2 digits', d2)
assert d2[:9] == word2+[t2] and all(x_ == Q2 for x_ in d2[9:])
print('(Q2+4)/gcd(Q2,4) mod 9 =', ((Q2+4)//gcd(Q2, 4)) % 9)
print('ALL OK')

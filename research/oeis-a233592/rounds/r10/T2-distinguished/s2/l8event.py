"""Exact data for the L = 8 genuine Pell-side event k = 13889389 (a = 3726), report s2 §3.8."""
from fractions import Fraction as Fr
from math import gcd, isqrt
k = 13889389
a = isqrt(k); gap = k - a*a
print('a', a, 'gap', gap, 'good?', (2*a*a) % gap == 0, 'square?', a*a == k)
X, Y, Z = 0, 1, 1; w = []; xs = []
for _ in range(9):
    b = (X + isqrt(k*Y*Y)) // Z; w.append(b)
    v = X - b*Z; X, Y, Z = -b*Z*v, b*Z*Y, k*Y*Y - v*v
    c = gcd(gcd(X, Y), Z); X//=c; Y//=c; Z//=c; xs.append((X, Y, Z))
print('digits', w)
pre = w[:7]
A, B, C, D = 1, 0, 0, 1; pi = 1
for b in pre:
    A, B, C, D = A*b+B, A*b, C*b+D, C*b; pi *= b
g = gcd(A, C); N, h = A//g, C//g; R = k*h*h - N*N
print('g', g, 'h', h, 'R = k h^2 - N^2 =', R, ' R | 4gcd(k,N^2):', (4*gcd(k, N*N)) % R == 0)
q = 4*N*N//R
z = Fr(pi, C)
beta = z*q/(2*A) - Fr(D, C)
print('z =', float(z), 'defect a-z =', float(a - z), 'z integral:', z.denominator == 1)
print('q =', q, ' (digits of q:', len(str(q)), ')')
print('beta = ', float(beta), 'beta denominator', beta.denominator, 'floor(beta)', beta.numerator // beta.denominator, 'actual w_7 =', w[7])
u, j, m, p = 1, 1, k, 2
while p*p <= m:
    e = 0
    while m % p == 0: m //= p; e += 1
    j *= p**(e//2); u *= p**(e % 2); p += 1
u *= m
c2 = q*(q+4)//u; c = isqrt(c2); assert c*c == c2 and c2*u == q*(q+4)
X7, Y7, Z7 = xs[6]
print('u', u, 'j', j)
print('P4 exact:', z*q/(4*A) - Fr(D, C) == Fr(X7, Z7) and z*c/(4*A*j) == Fr(Y7, Z7))

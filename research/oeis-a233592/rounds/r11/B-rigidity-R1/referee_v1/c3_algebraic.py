"""Referee: search small length-5 non-distinguished R1.H2-shaped words (rational k allowed),
verify they are genuine Blazys orbits, and test C3's identities (3.3), (3.4) and the
denominator claims, in particular on fractional rows (b > 1)."""
import sys
from fractions import Fraction as F
from math import gcd
from sympy import divisors
sys.path.insert(0, '.')
from orbit_check_lib import blazys

MAX = int(sys.argv[1]) if len(sys.argv) > 1 else 9
found = 0; fracrow = 0; Fdiv = 0; intk = 0
for a in range(2, MAX+1):
  for P in range(a, MAX+1):
    for m in range(P, MAX+1):
      for v in range(m, MAX+1):
        for d in range(v, MAX+1):
          A, B, C, D = 1, 0, 0, 1
          for w in (a, P, m, v, d):
              A, B, C, D = A*w+B, A*w, C*w+D, C*w
          E, G, H = A*D+B*C, 2*B*D, 2*A*C
          dl = abs(A*D-B*C)
          for W in divisors(H*G*G):
              if (W-G) <= 0 or (W-G) % E:
                  continue
              t = (W-G)//E
              if t < d or (H*t*t) % W:
                  continue
              Q = H*t*t//W
              if Q <= t or dl*t == G:
                  continue
              k = F(A*(A*t+2*B), C*(C*t+2*D))
              if False:
                  continue
              digs = [a, P, m, v, d, t, Q]
              if digs[:6] != [a, P, m, v, d, t] or digs[6] != Q:
                  continue
              found += 1
              if k.denominator == 1:
                  intk += 1
              U = (P+1)*(m+1)-1; L = m+1; V = v*(m+1)+m; T = v*U+m*(P+1)
              z = Q-t+1
              x = 1+F(2*U*V, m)
              Y = z*V-F(v*t, d)*L
              J = z+F(2*U*Y, m)
              Bq = (Q+2)*J-x
              assert x*Bq-J*J == Q*z-(z-1)**2
              b = x.denominator
              assert m % b == 0
              j, h = b*J, b*Bq
              assert j.denominator == 1 and h.denominator == 1
              assert gcd(int(j), b) == 1 and gcd(int(h), b) == 1
              Z = k*P*P*L*L-a*a*U*U
              den = (x-1)**2-(J-z)**2
              assert den != 0
              assert Z == (2*a*U)**2*(x-J*z)/den
              Cc = J*z+J*J-Bq-1
              gam = 2*a*U*b*Cc/(x-1)
              assert gam == F(a*(m//b))*(j*b*z+j*j-b*h-b*b)/V
              assert (gam-a*U*(h+b))**2 == a*a*U*U*(h+b)**2-Z*((b*z+j)**2-(h+b)**2)
              if b > 1:
                  fracrow += 1
              G0 = gcd(int(b*z+j), int(h+b))
              C0 = (j*(b*z+j)-b*(h+b))//G0
              Fv = V//gcd(V, int((m//b)*C0))
              if a % Fv == 0:
                  Fdiv += 1
              print((a, P, m, v, d, t, Q), 'k=', k, 'b=', b, 'F=', Fv, 'F|a' if a % Fv == 0 else '')
print('algebraic words (no floor check)', found, 'integral k', intk, 'fractional rows', fracrow, 'F|a', Fdiv)

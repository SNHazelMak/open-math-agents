"""E5: nu_{n,eps}(q) := N(Y)/de^2 on unit branches, where Y = ga x_L + de, x_L = t omega/q.
N(Y)/de^2 = 1 + (M-eps)/B - (M-eps)^2/(q B^2),  M = A_n + q B_n.
Then identity (I): a^2 P'^2 = N(Y) (a^2 al^2 - k ga^2).
"""
import sympy
q = sympy.symbols('q', positive=True)
A = [sympy.Integer(1)]; B = [sympy.Integer(0)]
for n in range(10):
    A.append(sympy.expand(A[-1]+q*B[-1])); B.append(sympy.expand(A[-2]+(q+1)*B[-1]))
for n in range(1, 9):
    for eps in (1, -1):
        M = A[n]+q*B[n]
        nu = sympy.factor(1 + (M-eps)/B[n] - (M-eps)**2/(q*B[n]**2))
        print('n=%d eps=%+d (L %s, n+L %s): nu = %s' % (n, eps, 'even' if eps == 1 else 'odd',
              'even' if (n % 2 == 0) == (eps == 1) else 'odd', nu))

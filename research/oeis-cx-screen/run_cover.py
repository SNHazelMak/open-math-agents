import sys
sys.path.insert(0, r'..\_toolkit')
from covering import search
which = sys.argv[1]; N = int(sys.argv[2])
Ls = [2, 4, 6, 8, 12, 16, 18, 20, 24, 36, 48, 60, 72, 120, 144, 180, 240, 360]
if which == 'a247341':   # 3*N = (3*2^n+1)*10^k - 1 ; q=3 never divides N
    fams = lambda n: [(3 * 2**n + 1, -1)]; b = 10
elif which == 'a213883': # (10^k - j)*10^n - 1, j = 1..9 (j=0 is 9...9, always composite)
    fams = lambda n: [(10**n, -(j * 10**n + 1)) for j in range(1, 10)]; b = 10
elif which == 'a229927': # (4^n-1)*2^k - 1
    fams = lambda n: [(4**n - 1, -1)]; b = 2
elif which == 'a133832': # 2^k + 2^n + 1
    fams = lambda n: [(1, 2**n + 1)]; b = 2
hits = search(fams, b, range(1, N + 1), Ls, exclude=(3,) if which == 'a247341' else (), report=lambda n, L: print(which, n, L, flush=True))
print(which, 'done', len(hits))


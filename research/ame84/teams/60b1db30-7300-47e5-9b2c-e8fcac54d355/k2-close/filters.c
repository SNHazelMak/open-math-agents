#include <stdint.h>

static int sites(int x) { return ((x | x >> 1) & 0x5555) * 3; }

// If x is selected, the root contains both P and x+P. Check the forced
// weight-four sides in that union for repeated sides or repeated diagonals.
static int compatible(int x, int *p, int n, int *wt) {
    int four[32], mask[32], k = 0, diag[16], count = 0;
    for (int i = 0; i < 2*n; ++i) {
        int y = p[i % n] ^ (i < n ? 0 : x);
        if (wt[y] < 4 && y) return 0;
        if (wt[y] != 4) continue;
        int m = sites(y);
        for (int j = 0; j < k; ++j) {
            if (mask[j] == m) return 0;
            if (!(mask[j] & m)) {
                int z = y ^ four[j];
                for (int h = 0; h < count; ++h) if (diag[h] == z) return 0;
                diag[count++] = z;
            }
        }
        four[k] = y;
        mask[k++] = m;
    }
    return 1;
}

__declspec(dllexport) int prune(int *p, int n, int *wt, int *sides, unsigned char *bad) {
    unsigned char inP[65536] = {0};
    for (int j = 0; j < n; ++j) inP[p[j]] = 1;
    for (int i = 0; i < 70*81; ++i) {
        int x = sides[i];
        if (!inP[x] && !bad[x] && !compatible(x,p,n,wt))
            for (int j = 0; j < n; ++j) bad[x ^ p[j]] = 1;
    }
    for (int i = 0; i < 35; ++i) {
        int *a = sides + i*81, *b = sides + (69-i)*81, ok = 0;
        for (int j = 0; j < 81 && !ok; ++j) if (!bad[a[j]]) {
            for (int k = 0; k < 81 && !ok; ++k) if (!bad[b[k]]) {
                int t = a[j] ^ b[k];
                if (bad[t]) continue;
                ok = 1;
                for (int h = 0; h < n; ++h)
                    if (wt[t ^ p[h]] < 4 && t != p[h]) { ok = 0; break; }
            }
        }
        if (!ok) return i+1;
    }
    return 0;
}

// Difference domains are independent of the chosen root.  For x in C+C,
// translate one endpoint to zero. On each side there is a weight-four y
// from that root, so y and x+y both belong to C+C.
static int has_pair(int x, int a, int domain[][243], int *size, unsigned char *bad) {
    int b = a < 70 ? 69-a : a;
    for (int i = 0; i < size[a]; ++i) {
        int y = domain[a][i];
        if (bad[y] || bad[x^y]) continue;
        for (int j = a < 70 ? 0 : i+1; j < size[b]; ++j) {
            int z = domain[b][j];
            if (bad[z] || bad[x^z] || bad[y^z]) continue;
            if (a >= 70 || !bad[x^y^z]) return 1;
        }
    }
    return 0;
}

__declspec(dllexport) int refine(int *p, int n, int *sides, int *low, int nlow, unsigned char *bad,
                                int *five, int pivots, int *pass) {
    int domain[126][243], size[126], order[126];
    for (int i = 0; i < nlow; ++i)
        for (int j = 0; j < n; ++j) bad[low[i] ^ p[j]] = 1;
    for (;;) {
        int changed = 0;
        ++pass[0];
        for (int i = 0; i < 126; ++i) {
            int len = i < 70 ? 81 : 243;
            int *list = i < 70 ? sides + i*81 : five + (i-70)*243;
            size[i] = 0;
            for (int j = 0; j < len; ++j) {
                int x = list[j];
                if (!bad[x]) domain[i][size[i]++] = x;
            }
            int quota = i < 70 ? 1 : 2;
            if (size[i] < quota) return i+1;
            if (n == 16 && size[i] == quota) {
                for (int a = 0; a < quota; ++a) {
                    int found = 0;
                    for (int j = 0; j < n; ++j) if (p[j] == domain[i][a]) found = 1;
                    if (!found) return i+127;
                }
            }
            int j = i;
            while (j && size[order[j-1]] > size[i]) { order[j] = order[j-1]; --j; }
            order[j] = i;
        }
        for (int x = 0; x < 65536; ++x) {
            if ((x & pivots) || bad[x]) continue;
            for (int i = 0; i < 126; ++i) {
                int a = order[i], need = a < 70 ? 1 : 2;
                for (int k = 0; k < size[a]; ++k) {
                    int y = domain[a][k];
                    if (!bad[y] && !bad[x^y] && !--need) break;
                }
                if (need) {
                    if (!x) return a+1;
                    for (int r = 0; r < n; ++r) bad[x^p[r]] = 1;
                    changed = 1;
                    break;
                }
            }
            if (bad[x] || !pass[1]) continue;
            // Only strengthen small domains; larger domains retain the basic quota.
            for (int i = 0; i < 126 && size[order[i]] <= 12; ++i) {
                int a = order[i];
                if (has_pair(x,a,domain,size,bad)) continue;
                if (!x) return a+253;
                for (int r = 0; r < n; ++r) bad[x^p[r]] = 1;
                changed = 1;
                break;
            }
        }
        if (changed) continue;
        if (pass[1] || n < 8) return 0;
        pass[1] = 1;
    }
}

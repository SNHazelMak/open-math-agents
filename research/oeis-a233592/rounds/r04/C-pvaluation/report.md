# C-pvaluation report (round r04) — p-adic obstruction on the distinguished branch

Status: FINAL for this round. Folder: `rounds/r04/C-pvaluation/`.

Target: board step `oeis-a233592.R1.H1` (distinguished branch, word length \(n=L\ge 5\)).
The goal was a uniform \(p\)-adic and \(2\)-adic lemma forcing \(m_0(\mathrm{den}\,\rho)>b_1\) on every distinguished word, so condition (ii) never holds.

**Honest summary.** The uniform lemma is proved for every even length on the part of \(\gamma\) that exceeds \(p\), and that already forces \(m_0>b_1\) for all ordered length-\(4\) words and for every even length with \(b_1=1\). It does not yet force \(m_0>b_1\) for every even word of length \(\ge 6\). For odd length the exact valuation of \(\mathrm{den}\,\rho\) at every prime, including \(2\), is proved; it does not by itself exceed \(b_1\). H1 is not closed.

Hypotheses are stated at each claim. Ordering \(b_1\le\cdots\le b_{L-1}\le t<q\) is used only where it is invoked. The nonsquarefree hypothesis of H1 is never used.

## 0. Inherited notation (not re-proved)

From `rounds/r03/B-distinguished/report.md` (NB10) and its referee, on the distinguished branch \(L\ge 2\), with continuants \(b_0=1\), \((\mathrm{al}_0,\mathrm{ga}_0)=(1,0)\), \((\mathrm{al}_1,\mathrm{ga}_1)=(1,1)\), and
\[
A=\mathrm{al}_L,\; g=\mathrm{ga}_L,\; \mathrm{al}'=\mathrm{al}_{L-1},\; \gamma=\mathrm{ga}_{L-1},\; p=b_1\cdots b_{L-2}.
\]

- Even \(L\): \(A\gamma-\mathrm{al}' g=p\), \(\Psi=\mathrm{al}' g+2p=A\gamma+p\), \(\rho=\mathrm{al}'\Psi/(g\gamma^2)\), \(q=2\mathrm{al}' g/p\), \(q+4=2\Psi/p\).
- Odd \(L\): \(\mathrm{al}' g-A\gamma=p\), \(\Phi=A\gamma+2p=\mathrm{al}' g+p\), \(\rho=A\,\mathrm{al}'^2/(\gamma\Phi)\), \(q=2A\gamma/p\), \(q+4=2\Phi/p\).
- (ii) holds if and only if \(m_0(\mathrm{den}\,\rho)\le b_1\) (r03 C3). Here \(m_0(D)=\prod \ell^{\lceil v_\ell(D)/2\rceil}\).
- C6 gives \(v_\ell(\mathrm{den}\,\rho)\) for every prime \(\ell\nmid 2p\). Re-ran `rounds/r03/B-distinguished/check_c6.py` on \((L,B)=(5,8)\) and \((4,8)\): 211 and 82 words, all match.

Determinant sign used below: for even \(L\), \(A\gamma-\mathrm{al}' g=p\); for odd \(L\), \(\mathrm{al}' g-A\gamma=p\). Both are the continuant identity (D1), not an extra floor condition.

Also used: \(b_1\mid\mathrm{ga}_j\) for every \(j\ge 2\). Proof: \(\mathrm{ga}_2=b_1\), and \(\mathrm{ga}_{j+1}=b_j\mathrm{ga}_j+b_{j-1}\mathrm{ga}_{j-1}\). Write \(F=\gamma/b_1\in\mathbb Z\) and \(p'=p/b_1=b_2\cdots b_{L-2}\).

## 1. Claims

### C1 (PROVED) Even length: the \(p\)-adic and \(2\)-adic bound on \(\gamma\)

Let \(L\ge 2\) be even and let the word be distinguished, so \(\rho=\mathrm{al}'\Psi/(g\gamma^2)\) with \(\Psi\) as above. Let \(\gamma/p=R/T\) in lowest positive terms, so \(R=\gamma/\gcd(\gamma,p)\) and \(v_\ell(R)=\max(0,v_\ell(\gamma)-v_\ell(p))\). Then for every prime \(\ell\), including \(\ell=2\),
\[
v_\ell(\mathrm{den}\,\rho)\ge 2 v_\ell(R),
\]
and if \(v_\ell(\gamma)>v_\ell(p)\) the valuation is exact:
\[
v_\ell(\mathrm{den}\,\rho)=2\bigl(v_\ell(\gamma)-v_\ell(\mathrm{al}')\bigr)\ge 2\bigl(v_\ell(\gamma)-v_\ell(p)\bigr).
\]
Hence \(R^2\mid\mathrm{den}\,\rho\) and \(m_0(\mathrm{den}\,\rho)\ge R\).

No ordering hypothesis. No nonsquarefree hypothesis.

*Proof.* Write \(v=v_\ell\), \(\gamma_v=v(\gamma)\), \(\pi=v(p)\), \(\alpha=v(\mathrm{al}')\), \(g_v=v(g)\), \(A_v=v(A)\), \(\psi=v(\Psi)\). The reduced-denominator identity
\[
v(\mathrm{den}\,\rho)=\max\bigl(0,\, g_v+2\gamma_v-\alpha-\psi\bigr)
\]
holds because \(v(\gcd(a,b))=\min(v(a),v(b))\). If \(\gamma_v\le\pi\) then \(v(R)=0\) and there is nothing to prove. Assume \(\gamma_v>\pi\). Then \(v(A\gamma)=A_v+\gamma_v>\pi=v(A\gamma-\mathrm{al}' g)\). The ultrametric inequality forces \(v(\mathrm{al}' g)=\pi\) and \(v(A\gamma)>\pi\). In particular \(\alpha+g_v=\pi\), so \(\alpha\le\pi<\gamma_v\).

Now \(\psi=\pi\), by the expression that does not cancel:

- If \(\ell\) is odd, use \(\Psi=A\gamma+p\). Then \(v(A\gamma)>\pi=v(p)\), so \(\psi=\pi\).
- If \(\ell=2\), use \(\Psi=\mathrm{al}' g+2p\). Then \(v(\mathrm{al}' g)=\pi\) and \(v(2p)=\pi+1>\pi\), so \(\psi=\pi\).

Therefore
\[
v(\mathrm{den}\,\rho)=g_v+2\gamma_v-\alpha-\pi=2(\gamma_v-\alpha),
\]
where the last step is \(\pi=\alpha+g_v\). Since \(\alpha\le\pi\), this is at least \(2(\gamma_v-\pi)=2 v(R)\). ∎

Checked by assertion (`verify_claims.py`) on every distinguished word in the boxes \((L,B,\mathrm{Blast})=(4,8,20)\) (304 words) and \((6,4,10)\) (219 words): \(R^2\mid\mathrm{den}\,\rho\), \(m_0\ge R\), \(R\ge 2\).

### C2 (PROVED) \(R\ge 2\) for even \(L\ge 4\), and the length-\(4\) closure

Keep the hypotheses of C1, and now assume \(L\ge 4\). The even-length ratio \(r_i=\mathrm{ga}_i/P_{i-1}\) satisfies \(r_1=r_2=1\) and \(r_{i+1}=r_i+r_{i-1}/b_i>r_i\) for \(i\ge 2\). Thus \(r_{L-1}=\gamma/p=R/T>r_2=1\), so \(R>T\ge 1\) and \(R\ge 2\). Combined with C1,
\[
m_0(\mathrm{den}\,\rho)\ge R\ge 2.
\]
In particular \(\rho\) is never an integer for even \(L\ge 4\).

If in addition the digits are nondecreasing and \(L=4\), then \(\gamma=b_1(b_2+1)\), \(p=b_1 b_2\), and \(\gcd(b_2+1,b_2)=1\), so \(R=b_2+1\). Nondecreasing means \(b_2\ge b_1\ge 1\), hence \(R=b_2+1>b_1\). Therefore
\[
m_0(\mathrm{den}\,\rho)\ge b_2+1>b_1,
\]
so (ii) fails for every ordered distinguished word of length \(4\).

This is sharp: \((b_1,b_2,b_3)=(2,2,2)\) has \(q=64\), \(\mathrm{den}\,\rho=9=3^2\), \(m_0=3=b_2+1\).

Length \(4\) is not H1 (H1 starts at length \(5\)). It is the same distinguished branch, and the same identities.

### C3 (PROVED) Even length, first inner digit \(1\)

Hypotheses of C1, \(L\ge 4\), and \(b_1=1\). No further ordering is required. By C2, \(m_0(\mathrm{den}\,\rho)\ge R\ge 2>1=b_1\). So (ii) fails for every even-length distinguished word with \(b_1=1\), at every length.

### C4 (PROVED) Odd length: exact valuation at every prime, including \(2\)

Let \(L\ge 3\) be odd and the word distinguished, so \(q=2A\gamma/p\) and \(q+4=2\Phi/p\) are positive integers. Then for every prime \(\ell\), including \(\ell=2\),
\[
v_\ell(\mathrm{den}\,\rho)=\max\bigl(0,\; 2\bigl(v_\ell(\gamma)-v_\ell(\mathrm{al}')\bigr)+v_\ell(q+4)-v_\ell(q)\bigr).
\]

No ordering hypothesis.

*Proof.* From the two expressions for \(q\) and \(q+4\),
\[
v(q)=v(2)+v(A)+v(\gamma)-v(p),\qquad v(q+4)=v(2)+v(\Phi)-v(p),
\]
so \(v(\Phi)=v(q+4)-v(q)+v(A)+v(\gamma)\). The denominator identity
\[
v(\mathrm{den}\,\rho)=\max\bigl(0,\; v(\gamma)+v(\Phi)-v(A)-2v(\mathrm{al}')\bigr)
\]
then simplifies to the displayed formula. The \(v(2)\) terms cancel, so the identity is the same at \(\ell=2\). ∎

Checked by assertion (`verify_claims.py`) on \((5,5,16)\) (318 words) and \((7,3,6)\) (81 words), every prime dividing \(\mathrm{den}\,\rho\cdot q\cdot(q+4)\cdot\gamma\cdot\mathrm{al}'\), including \(2\).

This extends r03 C6 from primes outside \(2p\) to all primes. It does **not** imply \(m_0>b_1\). The length-\(5\) word \((2,2,3,8)\) has \(q=968\), \(\mathrm{den}\,\rho=3^3\), and at \(\ell=3\)
\[
2(v(\gamma)-v(\mathrm{al}'))+v(q+4)-v(q)=2(0-1)+5-0=3,
\]
so \(m_0\ge 3^{\lceil 3/2\rceil}=9>b_1=2\), but the formula alone does not force the right-hand side to be that large.

### C5 (PROVED) What C1 already closes inside H1

On the distinguished branch, with digits nondecreasing:

- Every even length with \(R>b_1\) has \(m_0(\mathrm{den}\,\rho)\ge R>b_1\), so (ii) fails. This includes all of length \(4\) (C2) and all even lengths with \(b_1=1\) (C3).
- Equivalently, \(R=F/\gcd(F,p')\) with \(F=\gamma/b_1\). The open even words are exactly those with \(F\le b_1\cdot\gcd(F,p')\).

Computed illustration that the open set is nonempty: prefix \((2,2,5,5)\) has \(F=100\), \(p'=50\), \(R=2=b_1\), and the completion \(b_5=5\) is distinguished with \(q=6318\), \(\mathrm{den}\,\rho=5200\), \(m_0=260>2\). The extra factor is a prime \(13\nmid 2p\), which C6 already sees. I did not find an even word where both \(R\le b_1\) and the C6 new-prime test fail; see C7.

### C6 (COMPUTED) No (ii)-hit, and the size of the denominator

Scripts `den_size.py`, `verify_claims.py`, `witness.py`, `c6_surv.py`. Exact integer arithmetic.

| box | words | \(\min\mathrm{den}/b_1^2\) | (ii)-hits |
|---|---:|---|---:|
| \(L=5\), \(b_1..b_3\le 6\), \(b_4\le 30\) | 996 | \(27/4\) at \((2,2,3,8)\), \(q=968\), \(\mathrm{den}=27\) | 0 |
| \(L=6\), \(b_1..b_4\le 4\), \(b_5\le 16\) | 388 | \(25\) at \((1,1,1,1,1)\), \(q=128\) | 0 |
| \(L=7\), \(b_1..b_5\le 3\), \(b_6\le 10\) | 150 | \(449\) at \((1,1,1,1,1,8)\) | 0 |

C6 survivors (the part of \(\mathrm{den}\,\rho\) coprime to \(2p\) has \(m_0\le b_1\)) in \(L=5\), prefix digits \(\le 5\), last inner digit \(\le 24\): exactly the two r03 words \((2,2,3,8;968)\) with \(\mathrm{den}=3^3\) and \((3,4,4,14;4092)\) with \(\mathrm{den}=2^{12}3^3\). Both have \(m_0>b_1\), and the excess is a power of a prime dividing \(2p\). Round-3 `check_c6.py` re-ran as cited in section 0.

### C7 (CONJECTURED) The even dichotomy, not proved

On every even distinguished word with nondecreasing digits, either \(R>b_1\), or the part of \(\mathrm{den}\,\rho\) coprime to \(2p\) has \(m_0>b_1\). Together with C1 this would give \(m_0>b_1\) for every even length.

`dichotomy.py`: 0 failures on \(L=4\), \(B=10\), last \(\le 15\) (261 words) and \(L=6\), \(B=4\), last \(\le 20\) (500 words). This is not a proof. The dangerous shape is \(R\le b_1\), which forces every prime power of \(F=\gamma/b_1\) to satisfy \(v(F)\le v(b_1)+v(\gcd(F,p'))\); the new-prime excess of \(g\) then has to be shown larger than \(b_1\). I did not obtain a uniform estimate on that excess.

### C8 (CONJECTURED) Full statement, still open for \(L\ge 5\)

For every distinguished word of length \(L\ge 5\) with nondecreasing positive digits, \(m_0(\mathrm{den}\,\rho)>b_1\). Equivalently, (ii) never holds on the distinguished branch, so H1 holds without the nonsquarefree hypothesis.

Proved when \(L\) is even and \(R>b_1\) (C5), and for no other infinite family inside \(L\ge 5\) except the even \(b_1=1\) subcase. Not proved for odd \(L\), nor for even \(L\ge 6\) with \(R\le b_1\).

## 2. Dead ends

### D1 (DEAD END) Odd length is not the even shape

The even lower bound \(v(\mathrm{den})\ge 2\max(0,v(\gamma)-v(p))\) is false for odd \(L\), and so is \(v(\mathrm{den})\ge 2\max(0,v(\gamma)-v(\mathrm{al}'))\). Counterexample: \((1,1,1,1)\), \(q=48\), \(\gamma=3\), \(\mathrm{al}'=5\), \(v_3(\mathrm{den})=1<2\). Structurally the unreduced denominator is linear in \(\gamma\) for odd \(L\) and quadratic for even \(L\). Also \(R=\mathrm{al}'/\gcd(\mathrm{al}',p)\) need not divide \(\mathrm{den}\,\rho\): on \((2,2,3,8)\), \(R=5\) divides the numerator \(50\), not the denominator \(27\).

### D2 (DEAD END) Resultant bound at the last digit is too weak for length \(5\)

For \(L=5\), \(X=1/(\rho-1)\) has numerator \(\gamma\Phi\) and denominator \(A\,\mathrm{al}'^2-\gamma\Phi\), both linear in \(b_4\). Their resultant in \(b_4\) is
\[
-2 b_1^2 b_2 b_3\, F_2\, \mathrm{al}'^3,\qquad F_2=(b_2+1)(b_3+1)-1.
\]
Any common integer divisor of the two specializations divides this resultant, so \(\mathrm{den}\,\rho\ge \gamma\Phi/|\mathrm{Res}|\). The right side is \(\Phi/(2p\,\mathrm{al}'^3)<1\). The bound does not exceed \(b_1^2\). (`resultant.py`)

### D3 (DEAD END) A prime factor of \(\mathrm{den}\,\rho\) larger than \(b_1\) need not exist

Length \(4\), \((5,5,5)\), \(q=490\), \(\mathrm{den}=180=2^2\cdot 3^2\cdot 5\), every prime factor is \(\le b_1\). Here \(R=6>5\) supplies the strict inequality, which is why C1 is the right even-length statement and a "large prime factor" lemma is false. The odd word \((3,4,4,14)\) has \(\mathrm{den}=2^{12}3^3\), again no prime factor \(>b_1=3\); the powers are essential. An omitted floor or ordering hypothesis is not the issue: both words are ordered and distinguished.

### D4 Polynomial cancellation is not integer cancellation

Sympy reduction gives, for even \(L=4\) and \(L=6\), a polynomial denominator \(g\gamma^2/b_1=b_1^2 F^2 H\) (one factor of \(b_1\) cancels). Specialization can cancel further. The integer statement that survives is C1, not "\(F^2\) divides the reduced denominator". On \((2,2,2,2,2)\), \(F=22\) but \(\mathrm{den}=11^2\).

## 3. Scripts

All under this folder. Commands are `py -X utf8 <script> ...` from this folder.

- `verify_claims.py L B Blast` — asserts C1–C4 on the box.
- `den_size.py`, `witness.py`, `c6_surv.py`, `dichotomy.py` — the computations in C6–C7.
- `explore_val.py`, `factor_rho.py`, `one_word.py`, `symbolic.py`, `symbolic2.py`, `symbolic6.py`, `resultant.py` — exploratory; the dead ends above cite the ones that failed.

Round-3 check re-run (read-only, from `rounds/r03/B-distinguished`):
`py -X utf8 check_c6.py 5 8` and `check_c6.py 4 8`.

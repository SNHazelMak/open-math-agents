# Referee v1 — B-H1-n7

Adversarial check of `rounds/r09/B-H1-n7/report.md`. Re-ran `py -X utf8 -B verify.py` in that folder (identities OK; 20 pairs; coprime and `r=1` survivor lists match the prose). Independent exact checks: `rounds/r09/B-H1-n7/referee_v1/check.py` (`py -X utf8 -B check.py`).

Hypotheses of NB13 (A-global C4 sum bound), NB17 C1 (odd distinguished Pell form `q+4=4N_0^2/D_0`), NB19 C1/C3, and NB25 C3/C15 were checked against the cited reports, not only the notebook summaries. No claim assumes the conjecture. No float or mod-`p` screen is used as a proof; the single modular exclusion (C5) is an exact Euler-criterion argument and was recomputed.

## C1 — accept

The determinant cuts match the matrix product: after one inner digit, `X_1=c`, `P_1=c+1`, and `(X P_i-X_i P)/T` is `K'/(d b w)` and `1/b` at the first and third cuts. NB25 C3 supplies `d|z K'`, so `λ b w(c+1)` and `λ b w P_3` are integral. `F≡-1 (mod c+1)` gives `gcd(c+1,P_3)=g`, and Bézout yields `N=λ b w g∈Z`. The strict bound uses `S>w P` and `0<λ<H`, both true for positive digits, and `u z^2<k<c^2≤c d`. If `a/λ=N_0/Q_0` in lowest terms then `A=a/gcd(a,N_0)` divides both `a` and `N`, so `A^2|D_*`. Since `D_*` is a positive integer, `A^2≤D_*` and the displayed lower bound on `b` follows. (The case `A=1` is not a hole: `D_*≥1`.)

## C2 — accept

`e|z(c+1)(w+1)` is the middle-vertex clause of NB25 C3, so `r|g`. The second-cut identity `λ F-H X_2=-z(w+1)/(e w)` is the continuant determinant. Thus `λ w r F` and `λ w b g` are integral, and `gcd(F,g)=1` gives `gcd(w r F, w b g)=w r ℓ`. The reduced denominator of `λ` is `N_0/g_a`, so `L_0` is a positive integer. Inequality (1) is C1's defect with multiplier `w r ℓ`, multiplied through by `B^2=b^2/ℓ^2`; the algebra checks. The digit half of (2) uses strict increase (NB19 C3: an equal adjacent inner pair would divide `z` but is `≥c>z`) and `e≥(t_0+1)r`. The alternative half uses `z√u≤(H-1)√u<√k-1<a`. Both `7/2` and `3` consequences are the elementary comparisons checked in `verify.py` (`(t-2)(t+6)≥0`, `t^2+1≤t(t+1)`). Hence `4 u f^2≥49` forces `g_a>1`.

## C3 — accept

`e|z(w+1)` is exactly `r=1`. Then (1) and `u z^2<c d` give `D_0(A L_0 B)^2<2b/e≤4`. A positive integer strictly less than 4 with each factor at least 1 forces `A=L_0=B=1` and `D_0≤3`, hence `b|F` and `N_0=a b w`. The reduced form of `λ` is then `Q_0/(b w)` with `gcd(Q_0,b w)=1`, and `λ b P_3∈Z` from C1 forces `w|P_3`. Conditional, as stated; no existence claim.

## C4 — accept

NB17 C1 gives `q+4=4 N_0^2/D_0` and, from the same coordinate comparison (`A_L=z u c/2`, `C_L=W`), `q+2=2 H W/z`. The citation “C2” is slightly off (the identity is in the proof of C1), but the hypotheses match a genuine odd distinguished tail. Thus `D_0 H W=z(2 N_0^2-D_0)` and `c|W`. An odd prime with `v_p(H c)>v_p(z)` has `v_p(2 N_0^2-D_0)>v_p(D_0)`. If `p|D_0` then `v_p(D_0)=1` (`D_0|4u`, `u` squarefree, `p` odd), and both `p|N_0` and `p∤N_0` leave valuation not strictly above 1. So `2 N_0^2≡D_0≢0`, hence `(2 N_0)^2≡2 D_0` and `N_0^2+u Q_0^2≡0`, with `p∤Q_0`. The odd part of the `g_a` test is the same norm equation; at 2, `Q_0` odd gives `D_0+u≡0 (mod 4)`. If `D_0` is odd then `2 N_0^2-D_0` is odd, so `v_2(H c)≤v_2(z)`.

## C5 — accept

`verify.py` reproduces the table. `check.py` re-solved `x^2-u y^2=D` for every `D|4u` up to `y≤4 u S` (`S` the norm-1 unit coefficient), strictly past the author's cap `y^2≤D(R-1)/(2u)`. No extra primitive norm and no solution outside the cap, for every squarefree `u∈[2,24]`. The 20 pairs `(u,f)` with `u f^2<25` match. The coprime filter is exactly (2) at `L_0=B=g_a=1`, compared by squaring; `t_0≥4` gives bound `≤3<√(u f^2)` whenever `u f^2>9`. The `r=1`, `u f^2≥16` filter matches C3's `f√u<3+4/D_0`.

The length-seven exclusion `u=13`, `29|H` is correct, not just scripted. NB13 gives `f√13<5/√13<2`, so `f=1` and `29∤z`. C4 then requires `2 D_0` to be a nonzero square mod 29 for every admissible norm. Independent check: squares mod 29 include `1,4,13,23`, and `52≡23`, while `2 D_0≡2,8,26,17` are all nonresidues (`2^{14}≡-1`). The script records `2^{14}` and `10^2≡13` but not `52≡23`; that one residue was checked here and holds. No existence claim is made for the surviving tuples.

## C6 — accept

Assume `N_0|b w`. C1's defect with multiplier `b w`, plus `z√u<a`, gives `1≤D_0 j_0^2<2b/(c d e)`. NB25 C3 gives `b|z F`, and `z F/(c d)<c+2≤e`, so the same quantity is `<2`. Thus `D_0=j_0=1` and `b>c d e/2`. Combined with `b|z F` and `b>z F/2` one gets `z F/b=1`, so `b=z F` and `N_0=b w`. Then `c<2z`, and `z=1,2` contradict `c^2>u H^2≥2(z+1)^2≥4 z^2>c^2`. The third cut becomes `λ P_3=H X_3+1/F`. Expanding `a^2=u λ^2+2 u z λ/S` produces the stated integer
`I=u/F+2 u z λ F P_3^2/S`. The bounds `S>w^2 b P_3`, `P_3<2 H F`, `w≥b=z F` and `F>c^2>u H^2` give `0<I<1/H^2+4/z^2`. For `H>z≥3` this is `<5/z^2≤5/9<1` (worst `H=z+1` is `<0.507`). Contradiction. No coprimality hypothesis is used. This is new.

## C7 — accept

For odd `L`, NB25 C16's target is `B_0 t_0`, which is NB17's `P=(q+4)/gcd(q+4,c)=N_0`. C15 applies at `i=L-1=6`: ordered distinguished tail, final two truncated digits `b<w`. Its split is `N_0/(N_0,E')=r_1 r_2` with `r_1,r_2>1` coprime, `r_1|b`, `r_2|w` (via `b=L_0 e_{i-2}`, `w=L_0 H_{i-2}`). Thus `(N_0,E')=1` would give `N_0|b w`, contradicting C6. The quotient contributes at least two prime factors with multiplicity and two distinct primes; the forced extra factor in `(N_0,E')` raises the multiplicity count to three. This is the L=7 case that NB25 C17 left to a search. Not circular: C6 does not use C15.

## C8 — accept

`J=z F/b∈Z` by NB25 C3. The same defect as C6, without assuming `N_0|b w`, is `a^2/T_0<2 a^2 b/(c d e)`, hence (4). The cut `λ P_3=H X_3+J/F` expands to the integer (5). Inserting `J<2 T_0 z α_0/e`, `u H^2 α_0^2<e^2` (from `α_0 c<c+2≤e` and `k<c^2`) and `P_3/(c d e)<H/z` produces `F<4 T_0^2((z/H)^2+4 T_0)`. If `T_0≤1` then `F<20`, so `(c,d)=(3,4)`, `F=19`, `H=2`, `z=1`, and the same bound drops to `F<17`. Thus `T_0>1` and `F<20 T_0^3`, which is the sixth-root bound. The identity `g_a r/(L_0 B)=N_0/(b w)` is C2's definition of `L_0`. C15's quotient divides `b w`, so `(N_0,E')≥N_0/(b w)>1`. New, and it implies C6.

## C9 — accept

For odd `L≥7` the inner length `n=L-2` is odd, so the prefix before `e` has even length `n-3`. Independent matrix check: `X P_*-X_* P=T/b` holds for prefix lengths 2, 4 and 6 (it fails for odd prefix lengths, which do not occur here). NB25 C3's remote-continuant test gives `b|z F` with `F=P_{n-3}` at every such length, and NB25 C6's odd-parity formula is `λ P_*=H X_*+z/b`. The recurrence `ρ_k=ρ_{k-1}+ρ_{k-2}/d_k` with `ρ_0=1` yields `F/U≤∏(1+1/d_j)≤(c+n-3)/c≤e/c`, so `u H^2 α_0^2<e^2` still. Estimates (4)–(5) transfer with `c d` replaced by `U`. `F≥P_2≥19`, strictly if `n>5`, so the `T_0≤1` contradiction survives. C7 uses only the last two digits of the same full word, and C15 needs only `i≥6`. This correctly extends the obstruction; it does not close every odd length.

## C10 — minor

The dichotomy is right, but one divisibility is not fully written.

- `v_p(λ)=-v_p(r)-v_p(w)` at `p|r` follows from the second cut, because `p∤F` and the correction has negative valuation. So `r|h=N_0/g_a` and `(r,L_0)=1`. `B|z` is the usual `b/gcd(b,F)|z`.
- The full-division bookkeeping is correct: initial fraction `H N_0/Q_0`, `e_0=gcd(a,p)=g_a D'` with `D'=(a/g_a,H/J_*)`, penultimate state `b(w+1)/w` so `ℓ_{i-2}=γ=(b,w)`, `e_{i-2}=b/γ`, terminal factor `w`, and `N_0 z=J_* E' b w/γ`. Substituting `N_0/(b w)=g_a r/(L_0 B)` gives the displayed equation, and `(r,J_* D' L_0)=1`, so `r|E_3`.
- **Gap.** “`r|E_3`, proving the claim since `r|h`” does not by itself give `g_a r|(N_0,E')`. `gcd(g_a,N_0/g_a)` need not be 1, so `g_a` and `r` may share primes. Repair, from quantities already introduced: `E'=e_0 E_3=g_a D' E_3` and `r|E_3`, so `v_p(E')≥v_p(g_a)+v_p(r)`, while `v_p(N_0)≥v_p(g_a)+v_p(r)`. The product does divide. With that sentence the rest is fine: `g_a r>1` by C8, three prime factors force `(N_0,E')` prime, hence the dichotomy.
- If `u f^2≥16` then `4 u f^2≥64>49`, so C2 gives `g_a>1` and `r=1`. Then `f√u<3+2e/b` (first three continuant terms `<3`, last two `<2e/b`) forces `b<2e`, and C3 gives `N_0=a b w`. Distinctness `a<b<w` is the strict increase `a<c<d<e<b<w`. The norm list is C5's. `D_0=2` forces `N_0` even, hence one of `a,b,w` is 2; but `H>f` and `f√u≥4` give `√k>4`, so `a≥4`, and all three exceed 2. So only `u=23` remains. This last sentence is compressed (“all three primes are odd”) but recoverable.

## C11 — minor

The boxed inequalities are true. The proof is not yet the integral Lean transcript it claims to be.

`odd_norm` with `g=a s T` does give `P^2 R=k T^2` and `0<R<k`. `k T/P` is an integer: if `P_1=gcd(P,T)` then the cofactor of `P` squares into `k`. So `(√k-√R)^2=k+R-2 k T/P` is a positive integer, hence `≥1`. **Missing one comparison, and the offered substitute is false.** The text says this is “equivalently” the integral argument that if `a^2≤R<k<(a+1)^2` then `(k-R)^2=(k+R-2ρ)(k+R+2ρ)>4 a^2`. The two sides are identically equal (`verify.py` and `check.py`), so the product is not shown to exceed `4 a^2`. When `R=a^2` and `k=a^2+2a` it equals `4 a^2` and that sentence gives no contradiction. The good-case remark does not repair the algebra.

The correct one-line finish, using only what is already proved: if `R≥a^2` then `√k-√R<(a+1)-a=1`, so the positive integer is `<1`. Thus `R<a^2`, `a≥2`, and adjacent equals are impossible (`x|A_L,C_L` and `x≥a` would give `x^2|R<x^2`). An empty search for `a<30` found no integer tuple with `a^2≤R<k≤a^2+2a`, `ρ^2=k R` and `k+R-2ρ≥1`, consistent with the repaired comparison but not a substitute for it.

The `middle_dvd` instantiation is correct: `P=e w F+b P_*(w+1)`, and `row_dvd` on digits `e,b,w,s` with arbitrary initial row (the lemma allows this) gives the content hypothesis, so `b^2|R F^2` and `M=k T F/(P b)∈Z`. The gap identity `I=R F/b^2+Δ F P_*^2` was re-expanded and matches. `S>w P` and `X<P` give `V/b<2 T_0`, and `k F^2<V^2` gives `F<4 T_0^2(R/k+4 T_0)`. Clearing `R/k<1` is the second box. The `T_0≤1` analysis needs `R<a^2` (to get `R≤3` and `R/k<3/4` on `(c,d)=(3,4)`); with the repaired comparison it does prove `q+4>4(b w)^2`. Recovering C6 from NB17 is valid and is correctly labelled as an extra, not part of the polynomial argument.

So C11 is a correct necessary condition with a fixable hole in the one step that was supposed to avoid square roots. It does not, as written, drop into the existing Lean file unchanged.

## Not claimed, and not claimed here

The author does not assert that length seven is closed. The remaining gap (target supported on the final pair, with `g_a r` large) is stated accurately. C6–C9 do not silently assume that case away.

## Overall

Best new nontrivial claims are C6, C7, C8 and C9: complete, checked, and not already in the notebook or upstream. Overall verdict **accept**. C10 and C11 are minor and should be patched before formalisation; they do not pull the best claims down.

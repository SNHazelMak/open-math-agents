# L2 — Bounded dyadic histogram equivalence (prover round 1, claudeopus55)

**Status: proved (pure mathematics, no computer input).** The lemma is true as stated; no counterexample. The
saved script `sanity_claudeopus55_r1.py` (output `sanity_claudeopus55_r1_output.txt`) only cross-checks three
auxiliary facts by exact computation. It is **not** a premise of any step below.

| Claim | Status |
|---|---|
| Lemma A (cut structure of `atCut`), Lemma B (local consequences of H1), Lemma C (25 unary dimensions), Lemma D (dyadic vanishing), Lemma E (transposition) | proved |
| Theorem L2, both directions, with $M=2^{N-24}$ | proved |
| Cut structure over all of $S_8$; span dimension 25 on $Q^8$ and on the sum-zero code; remainder identity for $M\le8$ | computer-assisted exact, cross-check only |
| Numerical evidence | none used |

## 0. The objects (from the Lean source, treated as data)

From `FormalConjectures/OpenQuantumProblems/35.lean`: `Config n d := Fin n → Fin d`,
`permuteConfig π x := fun i => x (π i)`, and `combineFirst 4 a b j = a j` if `j < 4`, `= b (j-4)` otherwise.
From `reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean`, `def H1`:
`atCut π a b := permuteConfig π (combineFirst 4 a b)`, and H1 asks for `C`, `k > 0`, `|C| = 256k`,
the slice condition, and the **matched-rectangle condition**

> **MRC($C$).** There are a subgroup $L\le \mathbb Z^{(Q^8)}$ (`Config 8 4 →₀ ℤ`) and a homomorphism
> $g:L\to\mathbb Z/2$ such that for every $\pi\in S_8$ and every $a\ne a'$ in $Q^4$ there is a permutation
> $\sigma$ of $Q^4$ with, for every $b$, writing $x=\mathrm{atCut}\,\pi\,a\,b$, $y=\mathrm{atCut}\,\pi\,a'\,b$,
> $u=\mathrm{atCut}\,\pi\,a\,(\sigma b)$, $v=\mathrm{atCut}\,\pi\,a'\,(\sigma b)$:
> (1) $(x\in C\wedge y\in C)\iff(u\in C\wedge v\in C)$, and
> (2) if $x,y\in C$ then $r:=e_x-e_y-e_u+e_v\in L$ and $g(r)=1$.

Here $Q=\{0,1,2,3\}$ and $e_w$ is the basis vector of $w$.

**Lemma A (cut structure; proved).** For $\pi\in S_8$ put $S_\pi=\pi^{-1}(\{0,1,2,3\})$. Then
$w=\mathrm{atCut}\,\pi\,a\,b$ satisfies $w_i=a_{\pi(i)}$ for $i\in S_\pi$ and $w_i=b_{\pi(i)-4}$ for $i\notin S_\pi$.
Hence $\alpha_\pi:a\mapsto(a_{\pi(i)})_{i\in S_\pi}$ and $\beta_\pi:b\mapsto (b_{\pi(i)-4})_{i\notin S_\pi}$ are
bijections $Q^4\to Q^{S_\pi}$, $Q^4\to Q^{S_\pi^c}$, and $\mathrm{atCut}\,\pi\,a\,b=\alpha_\pi(a)\sqcup\beta_\pi(b)$, the word
whose restrictions to $S_\pi$ and $S_\pi^c$ are $\alpha_\pi(a)$ and $\beta_\pi(b)$. Every four-set $S$ equals some $S_\pi$.

*Proof.* Unfold the definitions: $w_i=(\mathrm{combineFirst}\,a\,b)(\pi i)$, which is $a_{\pi i}$ if $\pi i<4$ and
$b_{\pi i-4}$ otherwise. $\pi$ restricts to bijections $S_\pi\to\{0,..,3\}$ and $S_\pi^c\to\{4,..,7\}$, so
$\alpha_\pi,\beta_\pi$ are bijections. Given $S$, any $\pi$ mapping $S$ onto $\{0,1,2,3\}$ has $S_\pi=S$. $\square$

**Definitions.** $C\subseteq Q^8$ is *four-balanced (with multiplicity $k$)* if $\#\{b:\mathrm{atCut}\,\pi\,a\,b\in C\}=k$
for all $\pi,a$. By Lemma A this says: for every four-set $S$ and $\rho\in Q^S$, exactly $k$ words of $C$ restrict to
$\rho$. Summing over $\rho$ gives $N:=|C|=256k$; nonempty means $k\ge1$, so $N\ge256$. Summing further, for
$|J|=j\le4$ every assignment on $J$ has exactly $k4^{4-j}=N4^{-j}$ extensions in $C$ (choose a four-set $S\supseteq J$).

An *orientation* is a four-set $S$ (row sites; columns are $S^c$); there are 70, forming 35 complementary pairs
(cuts). For $\rho\ne\rho'\in Q^S$ let $B_S(\rho,\rho')=\{c\in Q^{S^c}:\rho\sqcup c\in C,\ \rho'\sqcup c\in C\}$ be the
common columns. Let $M=2^m$, $m\ge1$, and $z:C\to\mathbb Z/M$. Put
$D(c)=z(\rho\sqcup c)-z(\rho'\sqcup c)$ for $c\in B_S(\rho,\rho')$ and $h_{\rho,\rho'}(t)=\#\{c\in B_S(\rho,\rho'):D(c)=t\}$,
$t\in\mathbb Z/M$. Say $z$ **passes orientation $S$**, written $\mathrm H_z(S)$, if $h_{\rho,\rho'}(t)=h_{\rho,\rho'}(t+M/2)$
for all $\rho\ne\rho'$ in $Q^S$ and all $t\in\mathbb Z/M$. (Swapping $\rho,\rho'$ replaces $h(t)$ by $h(-t)$, and the
condition is invariant under $t\mapsto -t$, so it is a condition on unordered pairs.)

## 1. Statement

**Theorem L2 (proved).** Let $C\subseteq Q^8$ be nonempty and four-balanced, $N=|C|$, $M=2^{N-24}$, and let $\mathcal O$
be any set of 35 four-sets containing exactly one member of each complementary pair. The following are equivalent:

1. MRC($C$) holds.
2. There is $z:C\to\mathbb Z/M$ passing all 70 orientations.
3. There is $z:C\to\mathbb Z/M$ passing every orientation in $\mathcal O$.

Moreover every $z$ as in (3) already satisfies (2), and from it the proof below constructs $\sigma$, $L$, $g$ explicitly.
In fact the construction (2)⇒(1) and Lemma E work for every $M=2^m$, $m\ge1$, and the proof of (1)⇒(2) works for
every $m\ge N-24$; so (1)–(3) are also equivalent to the same statements modulo any $2^m$ with $m\ge N-24$.

(2)⇒(3) is trivial. (3)⇒(2) is Lemma E (§3). (2)⇒(1) is §4. (1)⇒(2) is §5.

## 2. Auxiliary lemmas

**Lemma B (local consequences of MRC; proved).** Assume MRC with data $L,g$. Fix $\pi$, $a\ne a'$, the given $\sigma$,
and $B'=\{b: x\in C,\ y\in C\}=\beta_\pi^{-1}(B_{S_\pi}(\alpha_\pi a,\alpha_\pi a'))$. Then
(i) $\sigma(B')=B'$; (ii) $\sigma b\ne b$ for $b\in B'$; (iii) for $b\in B'$ the four words $x,y,u,v$ are distinct,
so $r=e_x-e_y-e_u+e_v$ has exactly four nonzero entries $\pm1$ and Euclidean norm 2; (iv) $r$ is orthogonal (standard
dot product) to every function $f$ on words that depends on a single site, i.e. $f(w)=\varphi(w_i)$.

*Proof.* (i) By (1), $b\in B'\Rightarrow\sigma b\in B'$; $\sigma$ is injective and $B'$ finite, so $\sigma|_{B'}$ is a
bijection of $B'$. (ii) If $\sigma b=b$ then $u=x$, $v=y$ and $r=0$; but $g$ is additive so $g(0)=0\ne1$, contradicting (2).
(iii) By Lemma A, $x=\rho\sqcup c$, $y=\rho'\sqcup c$, $u=\rho\sqcup c'$, $v=\rho'\sqcup c'$ with $\rho=\alpha_\pi a\ne\rho'=\alpha_\pi a'$
and $c=\beta_\pi b\ne c'=\beta_\pi\sigma b$ by (ii); these are four distinct words. (iv) If $i\in S_\pi$ then
$f(x)=f(u)$ and $f(y)=f(v)$ (same row restriction), so $r\cdot f=f(x)-f(y)-f(u)+f(v)=0$; if $i\notin S_\pi$ then
$f(x)=f(y)$, $f(u)=f(v)$, again $0$. $\square$

**Lemma C (25 unary dimensions; proved).** Let $C$ be nonempty four-balanced and $W\subseteq\mathbb Q^C$ the span of the
32 functions $\chi_{i,s}(w)=[w_i=s]$ restricted to $C$. Then $\dim W=25$.

*Proof.* $\sum_s\chi_{i,s}=\mathbf 1$, so $W$ is spanned by $\mathbf 1$ and $g_{i,s}=\chi_{i,s}-\tfrac14\mathbf 1$ ($1\le i\le 8$,
$s\in\{1,2,3\}$): at most 25 vectors. Using the marginals of §0 ($N/4$ words with $w_i=s$, $N/16$ with $w_i=s,w_j=s'$ for
$i\ne j$): $\langle\mathbf 1,g_{i,s}\rangle=N/4-N/4=0$ and, for $i\ne j$,
$\langle g_{i,s},g_{j,s'}\rangle=N/16-N/16-N/16+N/16=0$. So $\mathbf 1$ (norm $N>0$) and the eight spaces
$W_i=\mathrm{span}\{g_{i,1},g_{i,2},g_{i,3}\}$ are mutually orthogonal, and it suffices that each $W_i$ has dimension 3.
If $\sum_{s=1}^3 c_s g_{i,s}=0$ on $C$: evaluating at a word of $C$ with $w_i=0$ (exists, $N/4>0$) gives
$-\tfrac14\sum c_s=0$; at a word with $w_i=s$ it gives $c_s-\tfrac14\sum c=c_s=0$. $\square$

(Cross-check, computer-assisted exact: rank 25 for $C=Q^8$ and for $\{x\in(\mathbb Z/4)^8:\sum x_i=0\}$, $k=64$.)

**Lemma D (dyadic vanishing; proved).** Let $M=2^m$, $m\ge1$, $\zeta=e^{2\pi i/M}$, and $h:\mathbb Z/M\to\mathbb Z$. Then
$\sum_{t\in\mathbb Z/M}h(t)\zeta^t=0$ iff $h(t)=h(t+M/2)$ for all $t$.

*Proof.* $\zeta^t$ is well defined on $\mathbb Z/M$ and $\zeta^{M/2}=-1$. (⇐) Pair $t$ with $t+M/2$ for $t=0,\dots,M/2-1$:
the sum is $\sum_t h(t)(\zeta^t+\zeta^{t+M/2})=0$. (⇒) Put $n=M/2$, $\Phi=X^n+1$, $P=\sum_{t=0}^{M-1}h(t)X^t\in\mathbb Z[X]$.
Since $X^{n+s}\equiv -X^s\pmod\Phi$, $P\equiv R:=\sum_{t=0}^{n-1}(h(t)-h(t+n))X^t\pmod \Phi$, and $\Phi(\zeta)=0$, so $R(\zeta)=P(\zeta)=0$.
$\Phi$ is irreducible over $\mathbb Q$: $\Phi(X+1)=X^n+\sum_{j=1}^{n-1}\binom njX^j+2$, where $n=2^{m-1}$ makes every
$\binom nj$ ($0<j<n$) even (in $\mathbb F_2[X]$, $(X+1)^{2^{r}}=X^{2^r}+1$ by the Frobenius), and $4\nmid2$; Eisenstein's
criterion at 2 applies, and $X\mapsto X-1$ preserves irreducibility. Being monic, irreducible and vanishing at $\zeta$,
$\Phi$ is the minimal polynomial of $\zeta$, of degree $n$; as $\deg R<n$ and $R(\zeta)=0$, $R=0$. Thus $h(t)=h(t+n)$ for
$0\le t<n$, and for $n\le t<M$ write $t=t'+n$: $h(t+n)=h(t')=h(t'+n)=h(t)$. $\square$

(Standard: $\Phi=\Phi_{2^m}$ is the $2^m$-th cyclotomic polynomial; e.g. S. Lang, *Algebra*, rev. 3rd ed., Ch. VI §3,
irreducibility of cyclotomic polynomials, and Ch. IV §3, Eisenstein's criterion. The self-contained argument above is
what is used. The remainder identity is cross-checked by exact integer arithmetic for $M\le8$ in the script.)

## 3. Transposition (proof of (3)⇒(2))

**Lemma E (proved).** Let $C$ be nonempty four-balanced with multiplicity $k$, $M=2^m$ ($m\ge1$), $z:C\to\mathbb Z/M$, and
$S$ a four-set. If $\mathrm H_z(S)$ then $\mathrm H_z(S^c)$.

*Proof.* Let $A$ be the $256\times256$ complex matrix with rows $\rho\in Q^S$, columns $c\in Q^{S^c}$,
$A_{\rho c}=\zeta^{z(\rho\sqcup c)}$ if $\rho\sqcup c\in C$ and $0$ otherwise. Then
$(AA^*)_{\rho\rho'}=\sum_{c\in B_S(\rho,\rho')}\zeta^{D(c)}=\sum_t h_{\rho,\rho'}(t)\zeta^t$ for $\rho\ne\rho'$, which is $0$ by
$\mathrm H_z(S)$ and Lemma D (⇐); and $(AA^*)_{\rho\rho}=\#\{c:\rho\sqcup c\in C\}=k$ by balance. So $AA^*=kI$ with $k>0$;
$A$ is square, hence invertible with $A^{-1}=k^{-1}A^*$, so $A^*A=kI$. For $c\ne c'$ in $Q^{S^c}$,
$0=\overline{(A^*A)_{cc'}}=\sum_{\rho:\ \rho\sqcup c,\ \rho\sqcup c'\in C}\zeta^{z(\rho\sqcup c)-z(\rho\sqcup c')}=\sum_t h^{S^c}_{c,c'}(t)\zeta^t$,
where $h^{S^c}_{c,c'}$ is exactly the histogram of the row pair $(c,c')$ in orientation $S^c$ (its common columns are
those $\rho$). Lemma D (⇒) gives $h^{S^c}_{c,c'}(t)=h^{S^c}_{c,c'}(t+M/2)$ for all $t$. $\square$

Applying Lemma E to each $S\in\mathcal O$ shows that a $z$ passing $\mathcal O$ passes all 70 orientations.

## 4. Construction (proof of (2)⇒(1))

Let $z$ pass all 70 orientations ($M=2^m$, $m\ge1$, any).

*Matchings.* For each four-set $S$ and $\rho\ne\rho'$ in $Q^S$, write $B=B_S(\rho,\rho')$ and $B_t=\{c\in B:D(c)=t\}$. For
each $t\in\{0,\dots,M/2-1\}$ choose a bijection $\tau_t:B_t\to B_{t+M/2}$ (possible: equal sizes by $\mathrm H_z(S)$). The
sets $B_t$ partition $B$, and $B_t\cap B_{t+M/2}=\varnothing$ since $t\ne t+M/2$ in $\mathbb Z/M$ ($M\ge2$). Define $\theta=\theta_{S,\rho,\rho'}$ on
$Q^{S^c}$ by $\theta=\tau_t$ on $B_t$, $\theta=\tau_t^{-1}$ on $B_{t+M/2}$ ($0\le t<M/2$), and $\theta=\mathrm{id}$ off $B$.
Then $\theta$ is an involution, $\theta(B)=B$, and $D(\theta c)=D(c)+M/2$ for every $c\in B$ (in the second case
$D(\theta c)=t=D(c)-M/2=D(c)+M/2$).

*Permutations.* Given $\pi$ and $a\ne a'$, put $S=S_\pi$, $\rho=\alpha_\pi a\ne\rho'=\alpha_\pi a'$ (Lemma A) and
$\sigma=\beta_\pi^{-1}\theta_{S,\rho,\rho'}\beta_\pi$, a permutation of $Q^4$. For $b$ with $c=\beta_\pi b$: $x,y\in C$ iff
$c\in B$; $u,v\in C$ iff $\theta c\in B$; and $c\in B\iff\theta c\in B$. This is (1). For $c\in B$,
$z(x)-z(y)-z(u)+z(v)=D(c)-D(\theta c)=-M/2=M/2$ in $\mathbb Z/M$.

*Subgroup and character.* Let $L$ be the subgroup of $\mathbb Z^{(Q^8)}$ generated by all the vectors
$r=e_x-e_y-e_u+e_v$ arising this way (all $\pi$, $a\ne a'$, $b$ with $x,y\in C$). By the universal property of the free
abelian group let $Z:\mathbb Z^{(Q^8)}\to\mathbb Z/M$ be the homomorphism with $Z(e_w)=z(w)$ for $w\in C$ and $Z(e_w)=0$
otherwise. Each generator has $Z(r)=M/2$, so $Z(L)\subseteq\{0,M/2\}$, the subgroup generated by $M/2$. Let
$\iota:\mathbb Z/2\to\{0,M/2\}$, $1\mapsto M/2$, an isomorphism, and $g=\iota^{-1}\circ Z|_L:L\to\mathbb Z/2$, a
homomorphism. Each generator $r$ lies in $L$ and $g(r)=1$. This is (2) of MRC, so MRC($C$) holds. $\square$

## 5. Labels from H1 (proof of (1)⇒(2)), with the bound $M=2^{N-24}$

Assume MRC with $L,g$ and permutations $\sigma_{\pi,a,a'}$. Let $\mathcal R$ be the finite set of all selected rectangles
$r=e_x-e_y-e_u+e_v$ ($\pi\in S_8$, $a\ne a'$, $b$ with $x,y\in C$). They are supported on $C$ (Lemma B(i)), so view them
in $\mathbb Z^C$; let $\Lambda\le\mathbb Z^C$ be the subgroup they generate. Then $\Lambda\le L$ and
$\psi=\iota\circ g|_\Lambda:\Lambda\to\mathbb Z/M$ is a homomorphism with $\psi(r)=M/2$ for $r\in\mathcal R$ and
$\psi(\Lambda)\subseteq\{0,M/2\}$. Let $u=\operatorname{rank}\Lambda$ (rank of the matrix $R$ whose rows are the elements of
$\mathcal R$, over $\mathbb Q$).

**Claim 1: $\psi$ extends to a homomorphism $\phi:\mathbb Z^C\to\mathbb Z/M$.** If $\mathcal R=\varnothing$ take $\phi=0$.
Otherwise:

* *Rank.* By Lemma B(iv) every row of $R$ is orthogonal to $W$ of Lemma C, so $u\le N-\dim W=N-25$.
* *Smith form.* By the elementary divisor (Smith normal form) theorem there are unimodular integer $U,V$ with
  $URV=\operatorname{diag}(d_1,\dots,d_u,0,\dots,0)$, $d_i$ positive integers (M. Newman, *Integral Matrices*, Academic
  Press 1972, Ch. II; N. Jacobson, *Basic Algebra I*, 2nd ed., §3.8). The gcd $\Delta_u(\cdot)$ of all $u\times u$
  minors is unchanged under multiplication by unimodular matrices (Cauchy–Binet expresses each minor of $XY$ as an
  integer combination of minors of $Y$, and of $X$, and the multiplication can be undone). The only nonzero $u\times u$
  minor of the diagonal form is $\pm d_1\cdots d_u$, so $d_1\cdots d_u=\Delta_u(R)$.
* *Hadamard.* Some $u\times u$ minor of $R$ is nonzero (rank $u$); $\Delta_u(R)$ divides it, so $d_1\cdots d_u\le|\det|$.
  By Hadamard's inequality (e.g. R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., §7.8) $|\det|$ is at most the
  product of the Euclidean norms of its rows, each a restriction of a row of $R$, of norm $\le2$ by Lemma B(iii). Hence
  $2^{v_2(d_i)}\le d_i\le d_1\cdots d_u\le 2^u$, i.e. $v_2(d_i)\le u\le N-25$ for every $i$.
* *Basis.* $\Lambda$ is the row lattice $\mathbb Z^{|\mathcal R|}R=\mathbb Z^{|\mathcal R|}UR=\mathbb Z^{|\mathcal R|}(URV)V^{-1}$, i.e.
  $\Lambda=\bigoplus_{i\le u}\mathbb Z\,d_if_i$, where $f_1,\dots,f_N$ (rows of $V^{-1}$) form a $\mathbb Z$-basis of $\mathbb Z^C$.
* *Solving.* For $i\le u$ write $d_i=2^{e}d'$, $d'$ odd, $e\le N-25=m-1$ where $M=2^m$, $m=N-24$. If $\psi(d_if_i)=0$ let
  $c_i=0$. If $\psi(d_if_i)=M/2$ let $c_i=2^{m-1-e}\,\bar d'$ with $\bar d'$ an inverse of $d'$ mod $M$; then
  $d_ic_i=2^{m-1}d'\bar d'\equiv M/2\pmod M$ because $d'\bar d'$ is odd. Put $\phi(f_i)=c_i$ ($i\le u$),
  $\phi(f_i)=0$ ($i>u$). Then $\phi(d_if_i)=\psi(d_if_i)$ on a generating set of $\Lambda$, so $\phi|_\Lambda=\psi$.

(The same works for any $m\ge N-24$. Note only $\gcd(d_i,M)\mid M/2$ is needed; no extension of $g$ to $\mathbb Z^C$
modulo 2 is assumed or obtained.)

**Claim 2: $z(w):=\phi(e_w)$ ($w\in C$) passes all 70 orientations.** Let $S$ be a four-set and $\rho\ne\rho'$ in $Q^S$.
By Lemma A pick $\pi$ with $S_\pi=S$ and $a\ne a'$ with $\alpha_\pi a=\rho$, $\alpha_\pi a'=\rho'$; let $\sigma$ be the given
permutation and $B'=\beta_\pi^{-1}B_S(\rho,\rho')$. For $b\in B'$, $r\in\mathcal R$, so
$z(x)-z(y)-z(u)+z(v)=\phi(r)=\psi(r)=M/2$, i.e. $D(\beta_\pi\sigma b)=D(\beta_\pi b)-M/2=D(\beta_\pi b)+M/2$. By Lemma B(i)
$\sigma$ maps $B'$ into $B'$, injectively, hence maps $\beta_\pi^{-1}(B_t)$ injectively into $\beta_\pi^{-1}(B_{t+M/2})$
for each $t$. So $h(t)\le h(t+M/2)\le h(t+M)=h(t)$, with equality throughout. $\square$

This completes the proof of Theorem L2. $\blacksquare$

## 6. Remarks (proved, minor)

* **Gauge.** If $z$ passes an orientation, so does $z'=z+\kappa+\sum_{i}\varphi_i(w_i)$ for any constant $\kappa$ and functions
  $\varphi_i:Q\to\mathbb Z/M$: for a row pair $(\rho,\rho')$ in orientation $S$, $D$ is shifted by the constant
  $\sum_{i\in S}(\varphi_i(\rho_i)-\varphi_i(\rho'_i))$, which permutes the bins and preserves the antipodal equalities.
  This is the 25-dimensional unary freedom of Lemma C, consistent with the plan's gauge for Lemma 3.
* **Where balance is used.** (2)⇒(1) uses no balance. Lemma E uses that rows of the tested orientation have exactly
  $k>0$ columns and the matrix is square. The value $N-24$ uses Lemma C; without it the argument gives $M=2^N$.
* **Scope.** L2 neither proves nor refutes H1 for any $k$; it only replaces the existential $(\sigma,L,g)$ by the explicit
  finite label test. It does not decide Lemma 3 (full support) or Lemma 4.

## 7. Files

* `sanity_claudeopus55_r1.py` — exact cross-checks: (1) for all $8!$ permutations, `atCut` places $a$ on
  $\pi^{-1}\{0,1,2,3\}$ and all 70 four-sets occur; (2) four-balance, span dimension 25, and orthogonality of 200 random
  rectangles to all 32 site indicators, on $Q^8$ ($k=256$) and the sum-zero code ($k=64$); (3) the remainder identity of
  Lemma D on all $h\in\{0,1,2\}^M$, $M\in\{2,4,8\}$.
* `sanity_claudeopus55_r1_output.txt` — its output (`ALL CHECKS PASSED`).

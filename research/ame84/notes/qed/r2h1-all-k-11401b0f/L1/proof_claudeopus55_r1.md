# L1 — Support filters for R2.H1 (prover claudeopus55, round 1)

**Verdict: the lemma is true as stated. Proof below.** No counterexample.

**Status labels.**

| Part | Status |
|---|---|
| (i) $k\ne 1$, $k\ne 255$, $k\le 256$, $k=256\Rightarrow C=Q^8$ | **proved** |
| (i) $k\ne 2$ | **computer-assisted exact** (cited, refereed: `notes/aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/draft_1.md`, accepted in `review_1.md` there) |
| (ii) even overlaps, support and complement, both orientations | **proved** |
| (iii) $k=3$: cut graphs are disjoint unions of $K_{4,4}-M$ | **proved** |
| (iv) $k=3$: minimum distance $\ge 3$ | **proved** |
| (v) $k=253$ / $254$: complement cut graphs are unions of $K_{4,4}-M$ / $K_{2,2}$ | **proved** |
| Numerical evidence | none used |

`check_arith_claudeopus55_r1.py` (output `check_arith_claudeopus55_r1_output.txt`) re-checks five
elementary arithmetic facts used below. It is redundant: each fact is also proved by hand.

## 0. The statement and conventions

The step is `def H1` of
[`reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean`](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean)
(the same text as the API step statement, SHA-checked in `a212cd40/draft_1.md` §1):

```lean
let e := fun x : Config 8 4 => Finsupp.single x (1 : ℤ)
let atCut := fun (π : Equiv.Perm (Fin 8)) (a b : Config 4 4) =>
  permuteConfig π (combineFirst (n := 8) 4 (by decide) a b)
∃ (C : Finset (Config 8 4)) (k : ℕ), 0 < k ∧ C.card = 256*k ∧
  (∀ π a, (Finset.univ.filter (fun b => atCut π a b ∈ C)).card = k) ∧
  ∃ (L : AddSubgroup (Config 8 4 →₀ ℤ)) (g : L →+ ZMod 2),
    ∀ π a a', a ≠ a' → ∃ σ : Equiv.Perm (Config 4 4), ∀ b,
      let x := atCut π a b; let y := atCut π a' b
      let u := atCut π a (σ b); let v := atCut π a' (σ b)
      ((x ∈ C ∧ y ∈ C) ↔ (u ∈ C ∧ v ∈ C)) ∧
      (x ∈ C → y ∈ C → ∃ h : e x - e y - e u + e v ∈ L, g ⟨_, h⟩ = 1)
```

From `FormalConjectures/OpenQuantumProblems/35.lean` (google-deepmind/formal-conjectures):
`Config n d = Fin n → Fin d`, `permuteConfig π x = fun i => x (π i)`, and
`combineFirst 4 a b` is the word whose sites $0..3$ carry $a$ and sites $4..7$ carry $b$.
Write $Q=\{0,1,2,3\}$, $\Phi_\pi(a,b):=$ `atCut π a b`. Then $\Phi_\pi(a,b)(i)=a(\pi i)$ if
$\pi i<4$ and $b(\pi i-4)$ otherwise. Hence:

* **(C1)** $\Phi_\pi:Q^4\times Q^4\to Q^8$ is a bijection; it reads the $a$-part on the row
  sites $S_\pi:=\pi^{-1}\{0,1,2,3\}$ and the $b$-part on $\bar S_\pi$. Every 4-set $S$ is $S_\pi$
  for some $\pi$, and for fixed $\pi$ the restriction $x|_{S_\pi}$ determines $a$ bijectively.
* **(C2) Transpose.** Let $\tau$ swap $j\leftrightarrow j+4$ ($j<4$). Then
  `combineFirst b a` $=$ `combineFirst a b` $\circ\,\tau$, so $\Phi_\pi(b,a)=\Phi_{\pi'}(a,b)$ with
  $\pi'=\tau\circ\pi$ (the permutation $i\mapsto\tau(\pi(i))$).

The **cut graph** $G_\pi(C)$ is the bipartite graph with row vertices $a\in Q^4$, column vertices
$b\in Q^4$ and an edge $ab$ iff $\Phi_\pi(a,b)\in C$. For rows $a\ne a'$ put
$T_\pi(a,a')=\{b:\Phi_\pi(a,b)\in C,\ \Phi_\pi(a',b)\in C\}$ (the common columns / overlap).

**(C3) Balance.** By (C1), for every 4-set $S$ and every $\alpha\in Q^S$,
$|\{x\in C:x|_S=\alpha\}|=k$ (take $\pi$ with $S_\pi=S$; the set is $\Phi_\pi(\{a\}\times\{b:\Phi_\pi(a,b)\in C\})$).
Summing over extensions, an assignment on $j\le4$ sites has exactly $k\,4^{4-j}$ extensions in $C$.
By (C2), column degrees of $G_\pi(C)$ are row degrees of $G_{\tau\pi}(C)$, so every cut graph is
$k$-regular, and the common rows of columns $b\ne b'$ in $G_\pi$ are exactly $T_{\tau\pi}(b,b')$.
For the complement $D:=Q^8\setminus C$, $G_\pi(D)$ is the bipartite complement of $G_\pi(C)$, and is
$(256-k)$-regular. Also $k\le 256$ since the filter is a subset of $Q^4$ ($|Q^4|=256$).

## 1. Even overlaps (part ii) — proved

**Claim.** If $(C,k,L,g)$ is an H1 witness, then for every $\pi$ and rows $a\ne a'$,
$|T_\pi(a,a')|$ is even; the same holds for $D$ (with overlaps $T^D_\pi(a,a')$ in $G_\pi(D)$).
Since $\pi$ ranges over all of $\mathrm{Perm}(\mathrm{Fin}\,8)$, (C2) gives both orientations.

*Proof.* Fix $\pi,a\ne a'$ and the $\sigma$ supplied by H1. Write $T=T_\pi(a,a')$. The
biconditional says $b\in T\iff\sigma b\in T$, so $\sigma(T)\subseteq T$; $\sigma$ is injective and
$T$ finite, so $\sigma|_T$ is a permutation of $T$. For $b\in T$ set
$\beta_b:=e_{\Phi_\pi(a,b)}-e_{\Phi_\pi(a',b)}\in\mathbb Z^{(Q^8)}$. The second clause says
$\rho_b:=\beta_b-\beta_{\sigma b}\in L$ and $g(\rho_b)=1$. Take a cycle
$b,\sigma b,\dots,\sigma^{\ell-1}b$ of $\sigma|_T$ ($\sigma^\ell b=b$). Then
$\sum_{j=0}^{\ell-1}\rho_{\sigma^j b}=\beta_b-\beta_{\sigma^\ell b}=0$ (telescoping), each summand
in $L$, so since $g$ is additive, $0=g(0)=\sum_j g(\rho_{\sigma^jb})=\ell\cdot1$ in $\mathbb Z/2$.
Thus every cycle of $\sigma|_T$ has even length (in particular $\sigma$ has no fixed point in $T$),
and $|T|$ is even.

For $D$: the rows $a,a'$ have $k$ columns each in $G_\pi(C)$ (by (C3)), so
$|T^D_\pi(a,a')|=256-|N(a)\cup N(a')|=256-(2k-|T|)$, which is even. $\square$

(The character is **not** transferred to $D$; only this parity is.)

## 2. Endpoints (part i)

**Lemma 2.1 (proved).** No set $E\subseteq Q^8$ has exactly one element over every 4-site
assignment (multiplicity one).

*Proof.* Such $E$ has $|E|=256$, and by (C3) with $k=1$ any assignment on 2 sites has 16
extensions and on 3 sites has 4. Fix $w\in E$ and two sites $i,j$; let $F$ be the 15 words of
$E\setminus\{w\}$ agreeing with $w$ at $i,j$. Double count pairs $(z,l)$ with $z\in F$, $l$ one of
the remaining 6 sites, $z_l=w_l$: for each $l$ there are $4-1=3$ such $z$, giving $18$. But each
$z\in F$ agrees with $w$ at most at one remaining site, else $z\ne w$ both extend the restriction
of $w$ to a 4-set, contradicting multiplicity one. So the count is $\le15<18$. $\square$

**Consequences.**
* $k=1$: impossible by Lemma 2.1 applied to $E=C$ (**proved**; this is also `a212cd40` §2).
* $k=255$: impossible by Lemma 2.1 applied to $E=D$, which has multiplicity $256-255=1$ by (C3)
  (**proved**; uses balance only).
* $k=2$: impossible by the accepted theorem of `a212cd40` (**computer-assisted exact**: a DRAT
  certificate for the rank-zero CNF; referee report `review_1.md`, "Verdict: accept").
* $k\ge257$ impossible by $k\le256$; $k=0$ excluded by `0 < k`.
* $k=256$: every row of every cut has all 256 columns, so $C\supseteq\Phi_\pi(Q^4\times Q^4)=Q^8$,
  i.e. $C=Q^8$. This endpoint is **not** excluded here.

Therefore any witness has $k\in\{3,\dots,254\}\cup\{256\}$.

## 3. Cut-graph structure (parts iii, v) — proved

**Lemma 3.1.** Let $G$ be a finite bipartite graph, $r$-regular on both sides, in which every
two distinct vertices on the same side have an even number of common neighbours.
(a) If $r=3$, every connected component of $G$ is $K_{4,4}$ minus a perfect matching.
(b) If $r=2$, every connected component of $G$ is $K_{2,2}$.

*Proof.* Common-neighbour counts are $\le r$, so they lie in $\{0,2\}$.

(a) Take a row $v$ with neighbours $b_1,b_2,b_3$. For $i<j$, columns $b_i,b_j$ share $v$, hence
exactly one further row $r_{ij}\ne v$. If $r_{12}=r_{13}$ (say), this row is adjacent to
$b_1,b_2,b_3$ and shares 3 columns with $v$ — odd; so $r_{12},r_{13},r_{23}$ are distinct, and the
same argument shows $r_{ij}$ is not adjacent to the third $b$. So $r_{ij}$ has a third neighbour
$c_{ij}\notin\{b_1,b_2,b_3\}$. Rows $r_{12},r_{13}$ share $b_1$ and not $b_2,b_3$, hence exactly
one more column, necessarily their remaining neighbour: $c_{12}=c_{13}$. Likewise
$r_{12},r_{23}$ share $b_2$, so $c_{12}=c_{23}$. Call it $c$. Now rows $\{v,r_{12},r_{13},r_{23}\}$
and columns $\{b_1,b_2,b_3,c\}$: $v\sim b_1,b_2,b_3$; $r_{ij}\sim b_i,b_j,c$; so all four rows have
degree 3 inside, and the columns $b_1\sim v,r_{12},r_{13}$; $b_2\sim v,r_{12},r_{23}$;
$b_3\sim v,r_{13},r_{23}$; $c\sim r_{12},r_{13},r_{23}$ also have degree 3 inside. The eight vertices
form a component, whose non-edges among rows×columns are exactly $vc,\ r_{12}b_3,\ r_{13}b_2,\
r_{23}b_1$, a perfect matching. Every vertex has degree $3>0$, so lies in such a component.

(b) Take a row $v$ with neighbours $b_1,b_2$, and the other neighbour $s$ of $b_1$. Then $s,v$
share $b_1$, hence both columns, so $s\sim b_2$; the degrees are exhausted, giving a component
$\{v,s,b_1,b_2\}\cong K_{2,2}$. $\square$

**Application.** By (C3) and §1, $G_\pi(C)$ is $k$-regular with even same-side co-degrees on both
sides (row pairs via $\pi$, column pairs via $\tau\pi$), and $G_\pi(D)$ is $(256-k)$-regular with the
same property. Hence: $k=3$ ⇒ every $G_\pi(C)$ is a disjoint union of $K_{4,4}-M$ (iii);
$k=253$ ⇒ every $G_\pi(D)$ is a disjoint union of $K_{4,4}-M$; $k=254$ ⇒ every $G_\pi(D)$ is a
disjoint union of $K_{2,2}$ (v). Lemma 3.1 uses only regularity and co-degree parity, so no
character on $D$ is needed.

## 4. Minimum distance at least three when $k=3$ (part iv) — proved

Assume a witness with $k=3$ and distinct $w_1,w_2\in C$ differing exactly on a site set $D_0$ with
$d=|D_0|\in\{1,2\}$. Put $E_0=\bar D_0$ ($n=8-d$ sites), $p=w_1|_{D_0}$, $q=w_2|_{D_0}$ ($p,q$ differ
at every site of $D_0$, in particular $p\ne q$), $r=4-d$, and
$$W=\{w\in Q^{E_0}:(p,w)\in C\text{ and }(q,w)\in C\},$$
nonempty since $w_1|_{E_0}=w_2|_{E_0}\in W$. Let $\beta_w=e_{(p,w)}-e_{(q,w)}$.
Write $t(w,w')$ for the number of sites of $E_0$ where $w,w'$ agree.

**Step 1 (fibres).** For an $r$-set $R\subseteq E_0$ and $\rho\in Q^R$ let $F_\rho=\{w\in W:w|_R=\rho\}$.
Take $\pi$ with $S_\pi=D_0\cup R$ (a 4-set) and the rows $a,a'$ reading $(p,\rho),(q,\rho)$ on
$S_\pi$; $a\ne a'$. By (C1), $b\mapsto$ (the context with restriction $\rho$ on $R$ and $b$ on
$E_0\setminus R$) is a bijection $T_\pi(a,a')\to F_\rho$. By §1, $|F_\rho|$ is even, and
$|F_\rho|\le\deg a=3$; so $|F_\rho|\in\{0,2\}$. In the size-2 case the $\sigma$ of §1 acts on
$T_\pi(a,a')$ without fixed points, so it swaps the two columns; the rectangle clause gives, for
$F_\rho=\{w,w'\}$, $\beta_w-\beta_{w'}\in L$ with $g(\beta_w-\beta_{w'})=1$ (and also
$g(\beta_{w'}-\beta_w)=-1=1$).

**Step 2 (bipartite transport).** Let $M_R$ be the perfect matching of $W$ pairing the two
elements of each nonempty $F_\rho$, and $\Gamma=\bigcup_R M_R$ (a multigraph on $W$). For a closed
walk $w_0w_1\cdots w_\ell=w_0$ in $\Gamma$, $\sum_j(\beta_{w_j}-\beta_{w_{j+1}})=0$ with every
summand in $L$ of $g$-value 1, so $\ell$ is even. Hence $\Gamma$ is bipartite. Fix a component $K$
with parts $X,Y$. Each $M_R$ maps $K$ into $K$ and $X$ to $Y$ bijectively (its edges lie in $K$
and cross sides), so $|X|=|Y|=:m\ge1$ and, since $M_R$ preserves restriction to $R$,
$$|\{x\in X:x|_U=\mu\}|=|\{y\in Y:y|_U=\mu\}|\quad\text{for all }U\subseteq E_0,\ |U|\le r,\ \mu\in Q^U\tag{M}$$
(any such $U$ lies in some $r$-set $R$ because $n\ge r$).

**Step 3 (agreement bounds).**
* (A1) Distinct $x,x'\in X$ satisfy $t(x,x')\le r-1$: agreement on an $r$-set $R$ puts both in one
  $F_\rho$ of size 2, making them $M_R$-adjacent, impossible within a part.
* (A2) Distinct $w,w'\in W$ satisfy $t(w,w')\le3$: agreement on a 4-set $U\subseteq E_0$ gives
  four distinct words $(p,w),(q,w),(p,w'),(q,w')$ of $C$ with the same restriction to $U$,
  contradicting multiplicity $3$ (C3). (Distinct since $p\ne q$ and $w\ne w'$; $n\ge6\ge4$.)

**Case $d=1$ ($r=3$, $n=7$).** Fix $x\in X$. For each of the $\binom73=35$ triples $R$, the
$M_R$-partner $y_R\in Y$ agrees with $x$ on $R$. If $y_R=y_{R'}$ with $R\ne R'$, then
$t(x,y_R)\ge|R\cup R'|\ge4$, contradicting (A2). So the $y_R$ are 35 distinct elements of $Y$ with
$t(x,y_R)=3$, whence $\sum_{y\in Y}\binom{t(x,y)}2\ge105$. On the other hand, counting agreeing
pairs of sites and using (M) with $|U|=2$:
$$\sum_{y\in Y}\binom{t(x,y)}2=\sum_{\{i,j\}}|\{y\in Y:y_{ij}=x_{ij}\}|=\sum_{\{i,j\}}|\{x'\in X:x'_{ij}=x_{ij}\}|=\sum_{x'\in X}\binom{t(x,x')}2\le\binom72+(m-1),$$
by (A1) ($t\le2$ for $x'\ne x$). By (A1), restriction to a fixed triple is injective on $X$, so
$m\le4^3=64$. Thus $105\le21+63=84$, a contradiction.

**Case $d=2$ ($r=2$, $n=6$).** For a pair $R$ and $\rho\in Q^R$, $X_\rho,Y_\rho\subseteq F_\rho$ have
equal sizes by (M) and total $\le2$, so $|X_\rho||Y_\rho|=|X_\rho|\in\{0,1\}$. Hence
$\sum_{X\times Y}\binom{t(x,y)}2=\sum_R\sum_\rho|X_\rho||Y_\rho|=15m$. Since $x\ne y$, (A2) gives
$t\le3$, and $\binom t2\le t$ for $0\le t\le3$. With $c_{is}=|\{x\in X:x_i=s\}|$ (equal for $Y$ by
(M)):
$$15m\le\sum_{X\times Y}t(x,y)=\sum_{i,s}c_{is}^2=\sum_{X\times X}t(x,x')\le6m+m(m-1)$$
by (A1). So $m\ge10$. By Cauchy–Schwarz $\sum_sc_{is}^2\ge m^2/4$ per site, so
$\tfrac32m^2\le m^2+5m$, i.e. $m\le10$. Thus $m=10$, and $\sum_{i,s}c_{is}^2\le150$. But four
non-negative integers summing to 10 have sum of squares $\ge26$ (if two differ by $\ge2$, moving
one unit from the larger $a$ to the smaller $b$ changes the sum by $2(b-a+1)<0$; the balanced
multiset is $\{3,3,2,2\}$), so $\sum_{i,s}c_{is}^2\ge6\cdot26=156>150$. Contradiction.

Hence two distinct words of $C$ differ in at least three sites. $\square$

## 5. Summary

If H1 has a witness $(C,k,L,g)$, then $k\in\{3,\dots,254,256\}$ ($k=2$ by the cited
computer-assisted exact theorem; the rest proved); all overlaps in all 70 orientations are even for
$C$ and for $Q^8\setminus C$; at $k=3$ every cut graph is a disjoint union of $K_{4,4}$ minus a
perfect matching and $C$ has minimum distance $\ge3$; at $k=253$ (resp. $254$) every complement cut
graph is a disjoint union of $K_{4,4}$ minus a perfect matching (resp. $K_{2,2}$). Nothing here
excludes $k=256$ ($C=Q^8$) or any $3\le k\le254$; those are L3/L4 of the plan.

# Review of `L4b/leaf_O5d_1_draft.md` (adversarial)

**Verdict: ACCEPT.** The draft is a complete informal proof of
`leaf_O5d_1`. It never uses `h : O5.apart w`, so the same proof closes
`leaf_O5d_2` and also the unsplit `leaf_O5`. That makes `split_O5` and
O5a–c redundant for the tree. No new open sub-branch is created.

## 0. Hypotheses actually used (explicit answer on O5.apart)

The proof uses only the following:

* `w` (the iso $f:M\to N$, $D=M\cap N$);
* `c.full` (the Case-2 quotients $M/D\simeq C_2^2$, $N/D\simeq C_4$);
* `hb` ($b=1$, i.e. $H_G\le H_N$ for the three $N<G<P$; `relIndex` is a raw index);
* `plane` ($H_M N=P$, which gives $H_MD=M$ by Dedekind);
* `hs` ($s\ge2$, i.e. $[S:S\cap U]\ge4$);
* `middle` ($[H_ND:D]=2$).

I checked the Lean definitions:

* `D = M ⊓ N`.
* `U = B M` and `SD = B D`, where `B X` = $\{z\in X: z^2=1,\ z\in C(X)\}=\Omega_1Z(X)$.
* `s = Nat.log 2 (U.relIndex SD)`, so $s\ge2$ iff $[S:S\cap U]\ge4$.
* `b = lineMax (HN.relIndex (cdH G))`.
* `imageN = D.relIndex (HN ⊔ D)`.

**`O5.apart`, `overIso`, minimality, `c.safe` and the rank values
$(r,d)=(1,1)$ are never invoked.** I searched every step for a hidden
use, in particular a use of the rank of $W$ or of $U\le D$; there is
none. The statement proved is a pure configuration statement about
these six hypotheses, all of which hold on the whole `leaf_O5` path.
Hence `leaf_O5d_2`, whose only difference is `¬ O5.apart w`, is closed
by the same argument.

## 1. Mechanical screen

GAP 4.16.1 was run in `-q -b` mode, each run under 10 minutes.

**`leaf_O5d_1_review_screen.g/.out` (pre-existing).**

* `conf` counts Case-2 markings $(P,M,N)$: $P$ nonabelian; $M,N\trianglelefteq P$ of index 4; $P/M$ cyclic; $P/N$ not cyclic; $[M:D]=4$.
* `iso` counts those markings with `IdGroup(M)=IdGroup(N)`.

Order 16 gives 0, because $P/D\simeq C_4\times C_2^2$ forces $D=1$ there, and then $P$ is abelian. The global counter `RvCounts` is **not reset between orders**, so each printed line is cumulative:

* order 32: 112/32;
* order-64 line: 4032/296 = (112+3920)/(32+264).

The per-order values 3920/264 agree with my independent recount
(`rv_o5d1/count.g`) and with the 264 markings of `L3/leaf_O1_tests.g`.
`plane` equals `iso`, while `hs`, `middle`, `pm`, `pmh`, `claimA` and
`full` are all 0. The order-128 part never printed, so it did not finish.

The screen is therefore **vacuous on the leaf**. It never reached the
claimA check (the one-sided replacement), because `hs` never holds.

**Independent order-128 completion (`rv_o5d1/lib.g`, `s128_*.g`).**
I ran all 2328 groups in five chunks: 1–582, 583–1164, 1165–1746,
1747–2037 and 2038–2328. The ordering of filters is:

1. Case 2;
2. iso;
3. `hs`;
4. `plane`;
5. claimA check;
6. `middle`;
7. `hb`.

Totals: conf = 109568, iso = 3172, **`hs` = 0**. So `plane∧hs`,
`middle` and `hb` were never reached, and no configuration has all
hypotheses at order ≤128. This is consistent with the theorem, which
says no such configuration exists. It provides no counterexample, but
it also gives no positive test of the composite proof.

**Draft test `leaf_O5d_1_gain.g`, rerun.** It reproduces the draft
exactly: plane markings 2/24/298/300 at orders 8/16/32/64(sel.),
gain-four cases 7 and 6, 2 covers, 21+12 intermediate optima, all
gain-four lines moving $S$, and the three optimal-pair shift controls
passed. This is a **non-vacuous** test of the one-sided replacement:
$A=H\cap D$, $C=K_M S$, $K_M\le A$, and $m(D)=m(M)$. Every case passed.

## 2. Step-by-step check

**§1 CD facts.** These are the standard Chermak–Delgado facts: mutual
centralizers, closure under meet and join (joins are products, via
$|Y\vee Y'||Y\cap Y'|\ge|Y||Y'|$), the order-reversing duality,
$K_X=C_X(H_X)$, and transport by isomorphisms. All are in F15
(CLOSED-VERIFIED). Correct.

**§2 equal maxima.** A maximizing pair of $G$ has both coordinates in
$\mathcal C(G)$, hence in $H_G\le J\le N$. So $m(G)\le m(N)$, and
$m(N)\le m(G)$ because $N\le G$. Also $m(N)=m(M)$ via $f$. Correct.

**§2 one-sided replacement.**

* $S=\Omega_1Z(D)$ is characteristic in $D\trianglelefteq M$, so $K_MS$ is a subgroup.
* $S\cap K_M=C_S(H)=C_S(HD)=C_S(M)=S\cap U$, using $S\le Z(D)$ and $S$ elementary.
* So $|A'||K_MS|=(|H|/4)|K_M|[S:S\cap U]\ge|H||K_M|$.
* Commutation holds: $A'\le H$ centralizes $K_M=C_M(H)$, and $A'\le D$ centralizes $S$.
* So $A'$ is a CD member. Then $K_M\le A'$, $m(D)=m(M)$ (the pair lies in $D$), $A\le H\cap D=A'\le A$, and $C=C_D(A)=K_MS$.
* $(A,C)$ maximizes in $N$ (it lies in $D\le N$ and $m(N)=m(D)$), so $K_N\le C\le A\le J$.

Index bookkeeping (1):

* $|J|=|H|$;
* $[J:J\cap D]=[JD:D]=2$;
* $[H:A]=[HD:D]=4$;
* $A\trianglelefteq N$, since $A$ is characteristic in $D$;
* $[D,H]\le H\cap D=A$.

Correct.

**§2 covers.** Suppose $A<Y<H$ with $Y\in\mathcal C(M)$.

* $C_M(Y)\le C_M(A)=C\le D$.
* $YD/D$ has order 2, so $G=NY$ is one of the three intermediate groups.
* The pair $(Y,C_M(Y))\subseteq G$ has weight $m(M)=m(G)$, hence $Y\in\mathcal C(G)$ and $Y\le H_G\le N$.
* But then $Y\le M\cap N=D$, contradicting $Y\not\le A=H\cap D$.

The interval $[C,A]$ of $\mathcal C(X)$ equals $\mathcal C(D)$ for $X=M,N$:

* duals of members of $[C,A]$ lie in $[C,A]\subseteq D$;
* weights are equal;
* duals in $X$ and in $D$ coincide.

Length additivity at a member $T$:

* The meet and join projections of a chain are monotone.
* $|Y\cap T||YT|=|Y||T|$, so a step equal in both projections has equal orders and is not strict.
* Hence ℓ ≤ the sum of the two interval lengths; concatenation gives ≥.

With duality $[K_X,C]\leftrightarrow[A,H_X]$,
$\ell\mathcal C(X)=\ell\mathcal C(D)+2\ell[A,H_X]$. Since $f$ preserves ℓ
and $H$ covers $A$, $J$ covers $A$. Correct.

**§3 escape exclusion.** Induction data: $(F_i,K_ML_i)$ maximizes in $M$, $L_i\le D$ is elementary, and $L_i\le S\,f(L_i)$.

* $AE=A(K_NE)$ is a join in $\mathcal C(N)$ lying in $[A,J]$, so it is $A$ or $J$.
* Escape ($AE=J$) case:
  * $J\not\le D$ gives $e\in E\setminus D$, with $e^2=1$ and $eD=t^2D$.
  * Dedekind gives $J\cap D=A(E\cap D)$, so some $\ell\in(E\cap D)\setminus A$.
  * $\ell\in Q$, because centralizing $E$ and $S\le Z(D)$ implies centralizing $L\le SE$.
* For $x\in Q$:
  * $f(x)$ is an involution of $N$ centralizing $E$.
  * Its image in $N/D\simeq C_4$ is $D$ or $t^2D$.
  * $f(x)e$ is again an involution centralizing $E$, since $f(x)$ commutes with $e$.
  * Hence $f(x)$ or $f(x)e$ lies in $Q$, and $f(Y)\le\langle Y,e\rangle\le YJ$, with $J$ normal (characteristic) in $N$.
* Index chain:
  * $f(Y)\cap J=f(Y\cap H)=f(Y\cap A)$, so $[Y:Y\cap A]=[f(Y):f(Y)\cap J]$.
  * That index is $\le[YJ:J]=[Y:Y\cap J]$.
  * And $[Y:Y\cap J]<[Y:Y\cap A]$ via $\ell\in Y\cap J\setminus A$.

  Contradiction. The argument uses the generated group $Y$; no "involutions form a subgroup" claim is made.
* Hence $E\le A$:
  * $L_{i+1}=SE$ is elementary abelian ($S$ central in $D$).
  * $L_i\le L_{i+1}\Rightarrow L_{i+1}\le Sf(L_{i+1})$.
  * Meet/join with $(A,C)$ in $\mathcal C(N)$ gives $(F_{i+1},CE)=(F_{i+1},K_ML_{i+1})$, inside $D$, hence maximizing in $M$.
  * $Af(F_i)\in[A,J]$ gives (2).

Correct.

**§4 terminal contradiction.**

Chains:

* $X_1=D$ and $F_1=A\cap J=A$.
* The chains are monotone by induction.
* $n\ge1$ is minimal with $F_{n+1}=F_n=:B_*$, so $B_*\le f(B_*)$ and therefore $B_*=f(B_*)$.

Invariants:

1. $X_{i+1}\cap H=A\cap f(X_i)=A\cap f(X_i\cap H)$, using $A\le J=f(H)$.
2. $|X_{i+1}|\ge|X_i|/4$, since $[f(X_i):f(X_i)\cap D]\le4$. Also $|X_i|=|F_i|[X_iA:A]\le(|H|/4^i)[D:A]=|M|/4^i$, using drops of exactly 4 for $i\le n$ and $|H|[D:A]=|M|$. So all drops are full and $X_iA=D$.
3. The base case is $[D,H]\le A$ and $H/A$ elementary. The step lands in $A$ ($A\trianglelefteq D$) and in $f(F_{i+1})$ (transport, $X_{i+2}\le f(X_{i+1})$, $F_{i+1}\le f(F_i)$), hence in $F_{i+2}$.

The map $g$:

* Kernel: $\ker g=f^{-1}(X_n\cap A)=f^{-1}(F_n)=B_*$.
* Onto: the orders match, $4|M|/|H|=4[D:A]=[N:A]$.
* $X_{n-1}=X_nF_{n-1}$ by orders ($X_n\cap F_{n-1}=F_n$, two full drops).
* The factor images commute and $g(F_{n-1})$ has exponent ≤2, so $\mathrm{Sq}(N/A)=\mathrm{Sq}(g(X_n))$.
* $g(X_n)\simeq X_n/F_n\simeq X_nA/A=D/A$, so the square sets of $N/A$ and $D/A$ have equal size. Since $\mathrm{Sq}(D/A)\subseteq\mathrm{Sq}(N/A)$, they are equal.
* But $t^2A\in\mathrm{Sq}(N/A)\setminus D/A$.

The case $n=1$ is covered ($X_0=M$, $F_0=H$). Correct.

## 3. Citation audit

The draft cites only:

* F15 (CD lattice basics; CLOSED-VERIFIED);
* the leaf hypotheses;
* the `c.full` quotient shapes;
* `L3/leaf_O1_draft.md` §§1–4 for the idea only.

The O5 version is re-proved in full here and does not depend on O1's
`hW`/strict gain. Nothing on the do-not-cite lists is used (CJ1, H8.4,
C8, H4.3/H1.4, r12/r8 steps, raw $b_v$ lift-independence), and no
order bound is used.

## 4. Remarks for Lean

The formalization needs:

* the F15 CD API (meet/join closure, duality, transport);
* Jordan–Dedekind-style length additivity via the product formula $|Y\cap T||YT|=|Y||T|$ — alternatively, avoid lengths by transporting the cover directly: show any $A<Y<J$ in $\mathcal C(N)$ pulls back under $f$ to a member strictly between $f^{-1}(A)$ and $H$, after first proving $f^{-1}(A)=A$; that is not given, so lengths are the safer route;
* the two recursive chains with invariants 1–3;
* a square-set cardinality argument.

`O5.apart` should be dropped from the lemma statement, so a single
theorem discharges `leaf_O5d_1`, `leaf_O5d_2` (and `leaf_O5`).

Scratch files from this review are in `L4b/rv_o5d1/`: `count.g`,
`lib.g`, `s128_*.g/.out` and `gain_rerun.out`.

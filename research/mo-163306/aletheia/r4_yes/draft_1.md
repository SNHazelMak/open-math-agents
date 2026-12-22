# MO 163306, round 4, YES track (construction): draft 1

**Status: no witness found.** This draft opens a family that no earlier search covers: configurations with a
**cycling automorphism that moves $M$**. Theorem 6 of `r2_yes/draft_2.md` only treats automorphisms that stabilise
both $M$ and $N$; its own scope note says cycling automorphisms that move $M$ are not covered. In this family
$G_1\cong G_2\cong G_3$ holds automatically, and the only remaining condition is $M\cong N$.

New in this draft:

* the reduction (Lemmas 1–3);
* two structural obstructions, for the direct cube (Lemma 4) and for the wreath family, where $N$ is forced (Lemma 5);
* a constraint on the split family from Proposition E and Theorem 6 (Lemma 7);
* a computer search over 1,804 groups $P$ of order 1024 built as $U\rtimes Q$ with an $A_4$-type symmetry. Every one
  of the 67,768 pairs $(M,N)$ it compared is separated by cheap invariants, and there is no witness.

Notation and standing results are as in `CONTEXT.md`. A *witness* is $(P,M,N)$ with $M\cong N$, $P/M\cong C_4$,
$P/N\cong C_2^2$ and $G_1\cong G_2\cong G_3$. $D=M\cap N$. I use the following without re-proof:

* Theorem 4 (Case 2 only);
* Theorem B ($|M'|=|N'|<|P'|$);
* Theorem 6 and its Lemma 6.0 (`r2_yes/draft_2.md`);
* Proposition E (`r3_no/draft_2.md`);
* the quaternion central-factor exclusion (`r1_yes/review_2.md`);
* the exhaustive exclusion of $|P|\le256$.

Conjugation is $x^g=g^{-1}xg$.

---

## 1. Cycling automorphisms that move $M$

### Lemma 1 (cycling criterion)
Let $P$ be a finite 2-group, $N\trianglelefteq P$ with $P/N\cong C_2^2$, and $\tau\in\operatorname{Aut}P$ with
$\tau(N)=N$ such that the induced map $\bar\tau$ on $P/N$ has order 3. Then $\tau$ permutes the three maximal
subgroups $G_1,G_2,G_3\supset N$ cyclically, and so $G_1\cong G_2\cong G_3$. Consequently, $(P,M,N)$ is a witness for
any $M\trianglelefteq P$ with $P/M\cong C_4$ and $M\cong N$.

*Proof.* The $G_i$ are the preimages of the three lines (order-2 subgroups) of $P/N\cong\mathbb F_2^2$. Since
$\tau(N)=N$, $\tau$ maps preimages of lines to preimages of lines, according to $\bar\tau\in\mathrm{GL}_2(2)\cong S_3$.
An element of order 3 of $S_3$, acting on the three lines, is a 3-cycle. Hence $\tau(G_1)=G_2$, $\tau(G_2)=G_3$ and
$\tau(G_3)=G_1$ after relabelling, and $\tau|_{G_i}$ gives the isomorphisms. $\square$

### Lemma 2 (when $\tau$ fixes $M$)
In the situation of Lemma 1, let $\tau$ have 3-power order and let $M=\ker F$ for an epimorphism
$F:P\to C_4$. Then $\tau(M)=M$ if and only if $F\circ\tau=F$.

*Proof.* If $F\circ\tau=F$, then $\tau^{-1}(M)=M$. Conversely, suppose $\tau(M)=M$. Then $\tau$ induces an
automorphism of $P/M\cong C_4$, of 3-power order, inside $\operatorname{Aut}C_4\cong C_2$, so it is trivial. Hence
$F\circ\tau=F$. $\square$

So the configurations of Lemma 1 split into two kinds:

* **$F$ $\tau$-invariant.** These are covered by Theorem 6. A witness then needs $9\mid|\operatorname{Aut}N|$,
  $d(N)\ge4$, and $\tau|_M,\tau|_N$ non-conjugate under any isomorphism $M\to N$.
* **$F$ not $\tau$-invariant** (*$\tau$ moves $M$*). Here $M,\tau(M),\tau^2(M)$ are three distinct $C_4$-kernels,
  all isomorphic to $N$. Theorem 6 says nothing about this case, and it is the new target.

### Lemma 3 ($\tau$ is not trivial on $N$)
In the situation of Lemma 1, with $\tau$ of 3-power order and $(P,M,N)$ a witness, $\tau|_N\neq\mathrm{id}$.

*Proof.* The proof of Theorem 6(b), first paragraph, applies verbatim. It uses only:

* $\tau(N)=N$;
* $\bar\tau$ has order 3 on $P/N$;
* $\tau$ has 3-power order;
* Theorem B;
* the quaternion central-factor exclusion, which uses $M\cong N$ but not $\tau(M)=M$.

The hypothesis $\tau(M)=M$ of Theorem 6 is not used in that paragraph. $\square$

---

## 2. Two natural symmetric families and their obstructions

### Lemma 4 (the direct cube is impossible)
Let $H$ be a finite 2-group and $\varepsilon:H\to C_2$ an epimorphism. Put $P=H^3$ and
$N=\{(a,b,c):\varepsilon(a)=\varepsilon(b)=\varepsilon(c)\}$, and let $\tau$ permute the coordinates cyclically. Then
$N'=P'$. Hence no $M$ makes $(P,M,N)$ a witness.

*Proof.* Write $E=\ker\varepsilon$ and fix $t\in H\setminus E$, so $H=E\langle t\rangle$ and $(t,t,t)\in N$.

* **Claim: $H'=\langle E',[E,t]\rangle=:W$.**
  * $E'$ is characteristic in $E\trianglelefteq H$, so it is normal in $H$.
  * For $e,e'\in E$, $[ee',t]=[e,t]^{e'}[e',t]$, so $[e,t]^{e'}\in W$.
  * From $[e,t^2]=[e,t][e,t]^t$ we get $[e,t]^t=[e,t]^{-1}[e,t^2]$, and $[e,t^2]\in E'$ because $t^2\in E$.

  So $W\trianglelefteq H$. Modulo $W$ the generators $E\cup\{t\}$ commute pairwise, so $H/W$ is abelian and
  $H'\le W\le H'$.
* **$N'$ contains $H'\times1\times1$.** For $e,e_1,e_2\in E$:
  * $[(e_1,1,1),(e_2,1,1)]=([e_1,e_2],1,1)$;
  * $[(e,1,1),(t,t,t)]=([e,t],1,1)$.

  So $N'\supseteq W\times1\times1=H'\times1\times1$.
* By symmetry $N'\supseteq H'^3=P'$, and so $N'=P'$, since $N'\le P'$.

This contradicts Theorem B ($|N'|<|P'|$). $\square$

*Remark.* The same computation applies whenever $N$ contains, in each coordinate, a full coset representative of
$H/E$ together with $E$ itself. A symmetric construction must therefore **glue** the coordinates (non-direct $P$) or
let the symmetry group act through **outer** automorphisms of the factors. The split family of §3 does the latter.

### Lemma 5 (the regular wreath product: $N$ is forced)
Let $X$ be a finite 2-group and $P=X\wr V=X^4\rtimes V$, with $V\cong C_2^2$ acting regularly on the 4 coordinates.
Let $\tau$ be induced by an element of order 3 of $A_4\le S_4$ normalising $V$; it fixes one coordinate and cycles the
other three. Then:

* the only $\tau$-invariant $N\trianglelefteq P$ with $P/N\cong C_2^2$ and $\bar\tau$ of order 3 is $N=X^4$;
* $N'=X'^4$;
* every $\tau$-invariant onto $F:P\to C_4$ restricts on $X^4$ to $(x_i)\mapsto\sum_ih(x_i)$ for one $h:X\to C_4$.

*Proof.* Use additive notation in abelian quotients.

* **The Frattini quotient.** The coinvariants of the regular module are $(X^{ab})^4/[X^{ab\,4},V]\cong X^{ab}$, via the
  sum. So $P^{ab}\cong X^{ab}\times V$ and $P/\Phi(P)\cong X/\Phi(X)\times V$. The element $\tau$ acts trivially on the
  first factor (it permutes coordinates, and the sum is permutation-invariant), and with order 3 on $V$.
* **$N$ is forced.** A $\tau$-equivariant surjection $P/\Phi(P)\to C_2^2$ with $\bar\tau$ of order 3 lands in the
  2-dimensional irreducible $\mathbb F_2\langle\tau\rangle$-module $\omega$. It kills the trivial isotypic part
  $X/\Phi(X)$, since $\operatorname{Hom}_\tau(\mathbf 1,\omega)=0$. So $N/\Phi(P)$ is the image of $X^4$. Since
  $\Phi(P)\le X^4$ (as $P/X^4\cong V$ is elementary abelian), $N=X^4$.
* **$N'$.** $N'=X'^4$ is clear.
* **Invariant $F$.** $F$ is constant on $V$-orbits of coordinates, because $F(x^v)=F(x)$. The action is transitive, so
  all coordinate restrictions are equal to one $h$.

$\square$

So in the wreath family Theorem B is not violated ($P'=X'^4[X^4,V]\supsetneq N'$ whenever $X$ is nontrivial). The
family is not excluded, but its smallest admissible member is large:

* $N=X^4$ must be nonabelian (restriction (B) of Round 1);
* $N$ must map onto $C_4$, so $X$ is nonabelian with a $C_4$ quotient, giving $|X|\ge16$ and $|P|\ge2^{18}$.

This is beyond the isomorphism tests used here. It is listed as open in §5.

---

## 3. The split $A_4$-family $P=U\rtimes Q$

### Lemma 6 (construction)
Let $H$ be a finite group of order $3|Q|$ with a normal Sylow 2-subgroup $Q$. Let $c\in H$ have order 3, let $U$ be a
finite 2-group, $\rho:H\to\operatorname{Aut}U$ a homomorphism, and $S=U\rtimes_\rho H$. Then:

* $P:=U\rtimes Q$ is the normal Sylow 2-subgroup of $S$;
* $\tau:=\iota_c|_P\in\operatorname{Aut}P$ has order dividing 3.

For every $\tau$-invariant $N\trianglelefteq P$ with $P/N\cong C_2^2$ on which $\bar\tau$ has order 3, Lemma 1 applies.
So $(P,M,N)$ is a witness if and only if $M\cong N$ for some $C_4$-kernel $M$ of $P$ (and then automatically $MN=P$,
by Theorem 4).

*Proof.* $U\rtimes Q$ is normal in $S$ of index 3, and it is a 2-group, so it is the unique Sylow 2-subgroup.
Conjugation by $c$ preserves it, and $c^3=1$. The rest is Lemma 1. $\square$

### Lemma 7 (necessary conditions in the sub-family $Q=\langle z\rangle\times V$)
Suppose $Q=\langle z\rangle\times V$ with $z$ of order 4 and $c$ centralising $z$, so that $H=\langle z\rangle\times
(V\rtimes\langle c\rangle)\cong C_4\times A_4$. Take $N=U\rtimes\langle z\rangle$ and $F$ the projection
$P\to\langle z\rangle\cong C_4$, so that $M=U\rtimes V$ and $D=U$. If this is a witness, then:

1. $z^2$ acts non-trivially on $U$;
2. $9$ divides $|\operatorname{Aut}N|$ and $d(N)\ge4$;
3. $[U,V]\not\le[U,z]\,U'$.

*Proof.*

1. $z^2$ is an involution lying in $N\cap\Phi(P)\subseteq N\cap K$ (where $K=M\Phi(P)$), with $F(z^2)=2$. So $z^2$
   lies in the coset $C(2,0)$ of Proposition E. It commutes with $V$, so it centralises $M=U\rtimes V$ iff it
   centralises $U$. Proposition E forbids this.
2. $F$ is $\tau$-invariant ($c$ centralises $z$ and normalises $U\rtimes V$), so $M$ is $\tau$-stable and Theorem 6(c)
   applies to $\tau$.
3. $N'$ is characteristic in $N\trianglelefteq P$, so $N'\trianglelefteq P$, and $N'\supseteq U'[U,z]$. If
   $[U,V]\le U'[U,z]$, then in $P/N'$ the images of $U$, $z$ and $V$ pairwise commute: $[U,U]$, $[U,z]$ and
   $[U,V]$ lie in $N'$, $[z,V]=1$, and $V$ is abelian. So $P/N'$ is abelian, $P'\le N'$, and $|N'|=|P'|$,
   contradicting Theorem B.

$\square$

By Lemma 2, every **other** $F$ (non-zero on the $U$- or $V$-part, and not $\tau$-fixed) moves $M$, and it is not
constrained by Theorem 6. The search below takes **all** $F$.

### 3.1 The search (`sym_body.g`; runs `r1`–`r6`)
Parameters:

* $H$ runs over the groups of order 48, 96 and 192 with a normal Sylow 2-subgroup $Q$ on whose Frattini quotient $c$
  acts non-trivially. There are 6, 19 and 72 such groups; the ids are printed in `t0.out`. Examples: $C_4\times A_4$
  = SG(48,31), $(C_4\times C_4)\rtimes C_3$ = SG(48,3), $C_2\times\mathrm{SL}_2(3)$ = SG(48,32).
* $U$ runs over the groups of order $64,32,16$ respectively, so that $|P|=1024$, $|N|=|M|=256$ and `IdGroup` is exact.

Method:

* $\rho$ runs over `AllHomomorphismClasses(H, Aut U)`, skipping $U$ with $3\nmid|\operatorname{Aut}U|$ or
  $|\operatorname{Aut}U|>10^5$ ($10^6$ in wave 1).
* For each $P$ with $d(P)\ge3$, every $\tau$-invariant $N$ with $\bar\tau$ of order 3 is found as $X\cap X^\tau$ over
  maximal subgroups $X$ (requiring $X^{\tau^2}\supseteq X\cap X^\tau$).
* $N$ is discarded if it is abelian or $|N'|=|P'|$ (restriction (B), Theorem B).
* Every $C_4$-kernel $M$ with $MN=P$ is compared with $N$ by $|M'|$, $M^{ab}$, and then
  $\bigl(M^{ab},|M'|,|Z(M)|,\exp M,\{\!\{(\text{order},\text{class size})\}\!\}\bigr)$, then `IdGroup`.

Results, with each run killed by its own `timeout 540`:

| run | $H$ | $\lvert U\rvert$ | $U$ completed | $U$ capped |
|---|---|---|---|---|
| r1 | 48_31 | 64 | ids 3–55 | 1 |
| r2 | 48_3 | 64 | ids 3–238 | 17 |
| r3 | 96_3, 96_68, 96_69 (partial, to id 26) | 32 | all for 96_3, 96_68 | 18 |
| r4 | 192_{3,4,188–198}, 192_199 (partial, to id 10) | 16 | all 13 ids per completed $H$ | 2 |
| r5 | 48_31 | 64 | id 56 (partial) | 1 |
| r6 | 48_32 | 64 | ids 3–56 | 1 |

Here "$U$ completed" counts only the $U$ with $3\mid|\operatorname{Aut}U|$; the others are skipped immediately.

**Totals:**

* 137 $(H,U)$ pairs finished;
* 1,804 groups $P$ of order 1024 built;
* 5,868 $\tau$-invariant $N$;
* 3,202 of those $N$ discarded by (B) or Theorem B;
* **67,768** pairs $(M,N)$ with $MN=P$ compared;
* **0** pairs agreeing even on the cheap key;
* **0** hits.

The 41 "CAP" lines mark $(H,U)$ where not all hom classes were processed within the per-$U$ guard. So this is a
**sample**, not a census of the family.

**Exact obstruction observed.** In every tested $P$, every $\tau$-invariant $N$ that survives (B)/Theorem B differs
from **every** $C_4$-kernel $M$ already in $|M'|$ or in $M^{ab}$. (These are the first two filters, and no pair
passed them to reach the cheap key.) Typical log lines are in `r2.out`, e.g.
`DONE 48_3 U=[64,64] ... stats=[112,496,236,8696,0]`.

### 3.2 Scored candidate
`cand_sym_1024.g` builds the first $P$ of the family $H=C_4\times A_4$, $U=$ SG(64,19) that has a $\tau$-invariant $N$
passing the filters, with $3\le d(P)\le5$. Evaluator (`cand_sym_1024.eval`):

* score 61.43;
* $|P|=1024$, $d(P)=5$;
* `Gmatch = 1` (all three overgroups agree on every evaluator invariant, as Lemma 1 predicts);
* `MNmatch = 0.14`: the best $M$ agrees with $N$ on only 2 of the 14 evaluator invariants.

This is the reverse of every earlier family, where $M\cong N$ was easy and the $G_i$ differed.

---

## 4. Interpretation

Earlier constructions (amalgams, product family) build $M\cong N$ in and then fail on $G_1\cong G_2\cong G_3$. The
symmetric family gets the overgroups for free (Lemma 1), and fails at $M\cong N$:

* **When $\tau$ fixes $M$.** Lemma 2 and Theorem 6 force $|C_M(\tau)|\ne|C_N(\tau)|$, together with non-conjugate
  restrictions.
* **When $\tau$ moves $M$.** In every tested case, $N$ (a kernel "transverse" to the symmetry) and the $C_4$-kernels
  differ already in derived length data or abelianisation.

I could not turn the second observation into a proof. A natural conjecture would make the search a proof.

**Conjecture 8.** If $\tau\in\operatorname{Aut}P$ has order 3, stabilises $N$ and cycles the $G_i$, then
$|M'|\ne|N'|$ or $M^{ab}\not\cong N^{ab}$ for every $C_4$-kernel $M$ with $MN=P$.

This is **not proved**. Note that Lemma 4′/Theorem B-type counting does not apply directly, because $M'\ne P'$ here.

---

## 5. What is proved, what is missing

**Proved.**

* Lemma 1: the cycling criterion.
* Lemma 2: a $\tau$-fixed $M$ is equivalent to a $\tau$-fixed $F$, which puts that case under Theorem 6.
* Lemma 3: Theorem 6(b) holds without $\tau(M)=M$.
* Lemma 4: the direct cube $H^3$ with parity-diagonal $N$ is never a witness, since $N'=P'$.
* Lemma 5: in the regular wreath family $N=X^4$ is forced, and $|P|\ge2^{18}$.
* Lemma 6: the construction.
* Lemma 7: in the $C_4\times A_4$ split sub-family with projection $F$, $z^2$ acts non-trivially on $U$,
  $9\mid|\operatorname{Aut}N|$, $d(N)\ge4$, and $[U,V]\not\le U'[U,z]$.

**Computational (sample).** None of the 1,804 order-1024 groups $P=U\rtimes Q$ with an $A_4$-type symmetry tested
gives $M\cong N$. All 67,768 $(M,N)$ pairs are separated by $|M'|$ or $M^{ab}$.

**Missing.**

* A census of the family: the capped $(H,U)$; $H$ of order 24 or 12 with $|U|=128$ or $256$; $U$ with
  $|\operatorname{Aut}U|>10^5$.
* Non-split symmetric $P$ (for example $Q\cap U\ne1$, or $Q$ with a quaternion layer).
* The wreath family ($|P|\ge2^{18}$).
* Conjecture 8.

**What would close the gap.**

* *YES:* a $P$ in this family with a $C_4$-kernel $M$ matching $N$ in $|M'|$ and $M^{ab}$, then `IdGroup`.
* *NO, for the whole symmetric family:* a proof of Conjecture 8. Combined with Theorem 6, it would show that no
  witness has an automorphism cycling the $G_i$. That would not by itself answer the question.

Files in `aletheia/r4_yes/`:

* `sym_body.g` (harness);
* `t0.g`/`t0.out` (list of $H$ and timing);
* `r1.g`–`r6.g` with `.out` logs;
* `cand_sym_1024.g`, `cand_sym_1024.eval`.

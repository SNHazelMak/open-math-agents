# MO 163306, round 7, NO track: draft 2

**Status: no complete proof, and no witness found. I do not claim the question is solved.** This is a set of
computer-free partial results about the trivial-action case and the centres. GAP checks support them.

## Step 0: mechanical screen (run this before reading the prose)

Run every command from `research\mo-163306` with the GAP command line in CONTEXT.md (`cd` into that directory, then
`gap -q -b <file> < /dev/null`).

| Driver | Content | Expected output (file in `r7_no`) |
|---|---|---|
| `aletheia/r7_no/check_r7.g` | draft-1 screen, orders 32–128, all Case-2 markings with $M\cong N$ | `check_r7.out`: `cfg := 6644`, `trivlines0/1/3 := 512/2468/3664`, no `trivlines2` |
| `aletheia/r7_no/run_c128.g` | `check_r7c.g`, strict $\nu=3$ markings at orders 64 and 128 | `check_r7c_128.out`: `128 [ 8, 8, 0 ]` |
| `aletheia/r7_no/run_c256a.g`, `run_c256b.g` | `check_r7c.g` on positions 1–1600 and 1601–3200 of the order-256 PAIR shortlist (`search/out/pair_8_w*.txt`) | `256 [ 40, 40, 0 ]` and `256 [ 32, 32, 0 ]` |
| `aletheia/r7_no/verify_1.g` | the reviewer's independent checker (round 7, review 1) | as reported in `review_1.md` |

- **Strict $\nu=3$ markings.** These are the markings with $X\ne F$ on which $Q$ acts trivially on $N^{ab}$. The 72
  at order 256 agree with `review_1.md`.
- **Order-256 coverage is conditional.** It covers only the PAIR shortlist, as in the review.
- **What `check_r7c.g` asserts.** On every strict marking it asserts Theorem 6 below: $R(G_v)=R(N)$,
  $R(P)=R(M)R(N)\le J$, $J=[D,M]$, $[F,P]=[F,N]$, $[X,N]\le[F,N]$ and $[H,P]\le J$.
- **Proposition 7 check is guarded.** It asserts Proposition 7's conclusion when $d(X)=d(F)=2$ and
  $[F,X]\le\Phi(F)$. That branch never fires: the third counter is 0.
- **The `Tally` record.** It shows that all 80 strict markings have $M'$ cyclic and $R(M)=R(N)=J$. So
  Proposition 7 has **no nonvacuous test** at orders $\le256$. A guard-free first version mis-fired on cyclic $F$, so
  it was discarded and replaced by the guarded version.
- **Benign warning.** Each run prints the unbound-`Candidate` warning from loading `evolve/evaluate.g`.

## Changes from draft 1 (review_1.md)

- **Issue 1 (major).** The cited round-6 result proves only $C_P(N)=Z(N)$. Lemma 1 now uses only this, and all
  $M$-side statements are in a separately labelled conditional Lemma 1′. I withdraw the unconditional claim
  "$Z(P)\le D$". What is proved is $Z(P)\le N$ and $\Omega_1(Z(P))\le D$, and Lemma 1(5) isolates exactly what is
  missing.
- **Issue 2 (major).**
  - The descent criterion is restated correctly: it needs one functor that gives the same subgroup in $M$, in $N$
    and in every $G_v$.
  - Both of the draft-1 candidate subgroups are shown to be **strictly smaller** than $J$ (Theorem 6, which proves
    the reviewer's computation in full), so that route is dead.
  - $[F,N]\le J$ is immediate, and draft 1's claim that it was unproved is withdrawn.
- **Issue 3.** The notation $b_v$, $s(v)$, $\bar c$ is corrected. The statement $c\ne0$ is made in $B$ and not in
  $B/2B$. The reviewer's "no zero defect" result is proved as Proposition 5A.
- **Issue 4.** Section 8 now states exactly what each script tests.
- **Issue 5.** The scope of minimality is stated correctly, and the round-6 YES Theorem 8 is listed as a dependency.
- **New.** Proposition 7: the structure of $P'$ in the trivial-action case with $d(M')=2$. That case lies inside focus
  (b), because $\Phi(M')\ne\Phi(N')$ there.

## Notation

Case 2 (CONTEXT.md): $P=MN$, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $N=D\langle t\rangle$, $M=D\langle x,y\rangle$.

- $Q=P/N\cong M/D\cong C_2^2$.
- $F=N'$, $H=M'$, $J=H\cap F$, $X=P'$, $B=N/F$ (written additively).
- $K=M\langle t^2\rangle=M\Phi(P)$.
- For a line $v\in Q^\#$ with lift $u_v\in M$: $G_v=N\langle u_v\rangle$ and $H_v=M\cap G_v=D\langle u_v\rangle$.
- $R(Y)=[Y',Y](Y')^2$. This is a characteristic subgroup, defined by the same formula in every group.
- $\varphi:M\to N$ is a fixed isomorphism. Commutators are $[a,b]=a^{-1}b^{-1}ab$.
- **Dependencies from CONTEXT.md:**
  - Theorem B: $|M'|=|N'|<|P'|$.
  - $C_P(N)=Z(N)$ (round 6 YES, `r6_yes/review_2.md`).
  - Strict inequality $R(N)<R(P)$ (`r6_yes/review_2.md`, re-proved in `review_1.md` of this round).
  - The round-6 descent theorem (YES Theorem 8).
  - No central involution of $P$ in $N\setminus M$ (re-proved in `review_1.md`).

## 1. Centres (only $C_P(N)=Z(N)$ is used)

### Lemma 1
Let $(P,M,N)$ be a Case-2 triple with $C_P(N)=Z(N)$. Then:

1. $Z(G_v)=C_{Z(N)}(u_v)$ for every $v$;
2. $Z(P)=Z(N)^Q$, the fixed points of $Q$ on the abelian group $Z(N)$, and $Z(P)\le N$;
3. $Z(G_v)\cap Z(G_w)=Z(P)$ for $v\ne w$;
4. in a witness, the three groups $Z(N)^{\langle v\rangle}=Z(G_v)$ are pairwise isomorphic, and $\Omega_1(Z(P))\le D$;
5. $Z(P)\le D$ unless $Z(P)$ meets the coset $Dt^2$. In a witness, every element of $Z(P)\cap Dt^2$ has order $\ge4$.

*Proof.*

1. $Z(G_v)\le C_P(N)=Z(N)$ because $N\le G_v$. An element of $Z(N)$ is central in $G_v=N\langle u_v\rangle$ if and
   only if it commutes with $u_v$.
2. $Z(P)\le C_P(N)=Z(N)$. Since $N$ acts trivially on $Z(N)$, $P$ acts through $Q$.
3. Any two of the $u$'s generate $P$ modulo $N$.
4. The first statement follows from items 1, 3 and $G_1\cong G_2\cong G_3$. For the second, $\Omega_1(Z(P))\le N$
   by item 2, and `review_1.md` (last section) proves that $P$ has no central involution in $N\setminus M$. So
   $\Omega_1(Z(P))\le M\cap N=D$.
5. $Z(P)D/D$ is a subgroup of $N/D\cong C_4$. If it is nontrivial, it contains the unique involution $t^2D$, so
   $Z(P)$ meets $Dt^2$. An involution in $Z(P)\cap Dt^2$ would contradict item 4. $\square$

### Lemma 1′ (conditional)
If in addition $C_P(M)=Z(M)$, then:

- $Z(P)=Z(M)\cap Z(N)=Z(M)^{\langle t\rangle}\le D$;
- $Z(K)=C_{Z(M)}(t^2)$.

*Proof.* Each of $Z(M)$ and $Z(N)$ lies in the centraliser of its own kernel. $MN=P$, and $K=M\langle t^2\rangle$.
$\square$

**Remark (what is missing for $Z(P)\le D$).** If $z\in Z(P)\cap Dt^2$, then $z\in K\setminus M$ centralises $M$.
In that case:

- $C_P(M)=Z(M)\langle z\rangle$ is abelian;
- $K=M\,C_P(M)$, $K'=M'$, and $Z(K)=C_P(M)$.

(A centralising element outside $K$ is impossible: it would give $P=M\,C_P(M)$, hence $P'=M'$, contradicting
Theorem B.) Excluding such a $z$ of order $\ge4$ would give $Z(P)\le D$. I could not do this, and `review_1.md`
records a non-witness, $\mathrm{SG}(64,61)$, in which $C_P(M)\ne Z(M)$ while $C_P(N)=Z(N)$.

## 2. Action of $Q$ on $N^{ab}$

### Lemma 3
For each $v$:

1. $G_v'=F[N,u_v]$;
2. $|G_v^{ab}|=2|C_B(v)|$;
3. $G_v'=F$ if and only if $v$ acts trivially on $B$.

The lines acting trivially on $B$, together with $0$, form a subgroup of $Q$. So $\nu\in\{0,1,3\}$, and a witness
has $\nu\in\{0,3\}$.

*Proof.* As in draft 1 (the reviewer checked it). $F[N,u]$ is normal in $G_v$, and $G_v/F[N,u]$ is abelian. The
image of $[N,u]$ in $B$ is $(v-1)B$, and $|B:(v-1)B|=|\ker(v-1)|$. If $\nu=1$, the abelianisation orders differ.
$\square$

### Lemma 4
If $[N,P]\le F$, then $X=F\langle[x,y]\rangle$ and $|X:F|\le2$. (Proof as in draft 1: $P/F$ has class $\le2$ with
$N/F$ central and $P/N\cong C_2^2$, and $[x,y]^2\equiv[x^2,y]\equiv1$ modulo $F$ because $x^2\in D$.)

## 3. The trivial-action case $\nu=3$

### Theorem 5
Let $(P,M,N)$ be a witness with $\nu=3$. Then:

1. $[N,P]\le F$, $X=HF$, $|X:F|=|X:H|=2$, $|F:J|=2$, and $c:=[x,y]F$ is an element of order 2 of $B$ with
   $c\ne0$ (in $B$);
2. $G_v'=F$ for all $v$;
3. $K'=H$, and $|K^{ab}|=|G_v^{ab}|=|P^{ab}|=2|N^{ab}|$;
4. $H_v'\le J$, $[D,M]\le J$, $Z(M/J)=D/J$, and $|(M/J)'|=2$;
5. put $b_v=u_v^2F\in B$ and $s(v)=b_v+2B\in B/2B$. These do not depend on the lift. For distinct nonzero $v,w$:
   $$s(v+w)=s(v)+s(w)+\bar c,$$ where $\bar c$ is the image of $c$ in $B/2B$. Also
   $$d(G_v)=1+\dim_{\mathbb F_2}\big((B/2B)/\langle s(v)\rangle\big).$$

*Proof.* As in draft 1, which the reviewer checked, with the notation corrected:

- For $n\in N$, $(u n)^2\equiv u^2n^2\pmod F$. Hence $b_v$ is well defined modulo $2B$.
- For lifts $u,u'$ of $v,w$: $(uu')^2\equiv u^2u'^2[x,y]\pmod F$. This holds because $P/F$ has class $\le2$ and
  $[u',u]\equiv[x,y]^{\pm1}\pmod F$ by bilinearity, and $c$ has order 2.
- The statement $c\ne0$ holds in $B$ because $[x,y]\notin F$ (item 1). Its image $\bar c$ in $B/2B$ may vanish. The
  reviewer's non-witness $(256,10313)$ is an example.
- The formula for $d(G_v)$ comes from $G_v/\Phi(G_v)\cong C_2\times (B/2B)/\langle s(v)\rangle$.

$\square$

### Proposition 5A (no zero defect; the reviewer's argument)
In a witness with $\nu=3$, all three $s(v)$ are nonzero, $d(G_v)=d(N)$, and
$$d(P)=d(N)+2-\dim\langle s(v):v\ne0\rangle .$$
If $\bar c=0$, then $d(P)=d(N)$.

*Proof.* The $d(G_v)$ are equal, so either all $s(v)$ vanish or none does.

Suppose all vanish, so $u_v^2\in\Phi(N)$ for every $v$. Then every element of $P=\bigcup_vG_v$ has its square in
$\Phi(N)$, because $(u n)^2\equiv u^2n^2$ modulo $F\le\Phi(N)$. For a 2-group, $\Phi(P)$ is generated by the squares,
so $\Phi(P)\le\Phi(N)\le\Phi(P)$. Next, $\Phi(M)\le\Phi(P)$ and $|\Phi(M)|=|\Phi(N)|=|\Phi(P)|$, so
$\Phi(M)=\Phi(P)$. Then $P/M\cong C_4$ is a quotient of the elementary abelian group $P/\Phi(P)$, which is a
contradiction.

So $s(v)\ne0$, and $d(G_v)=1+(d(N)-1)=d(N)$. Next, $\Phi(P)=\Phi(N)\langle u_v^2\rangle$ by the same square
computation, which gives the formula for $d(P)$. If $\bar c=0$, then $s(v+w)=s(v)+s(w)$ with all three values
nonzero, so the span has dimension 2. $\square$

## 4. The $R$-calculus in the case $\nu=3$ (issue 2)

### Theorem 6
Let $(P,M,N)$ be a Case-2 triple with $[N,P]\le F$ and $X\ne F$, as holds in a witness with $\nu=3$. Then:

1. $[F,P]=[F,N]$ and $[X,N]\le[F,N]$;
2. $R(G_v)=R(N)$ for all $v$, and $\gamma_3(G_v)=[F,N]\le R(N)$;
3. $J=[D,M]$;
4. $R(P)=R(M)R(N)\le J$, and $[H,P]\le J$.

If moreover $(P,M,N)$ is a witness, then $R(N)<R(P)\le J$, so $R(N)<J$, and $R(M)\ne R(N)$ with
$|R(M)|=|R(N)|$.

*Proof.*

1. $[F,N]$ is normal in $P$. Work in $\bar P=P/[F,N]$, where $\bar F$ is central in $\bar N$. Every $p\in P$ maps
   $n\in N$ to $n f$ with $f\in F$, because $[N,P]\le F$. So
   $$[a,b]^p=[af_1,bf_2]\equiv[a,b]\pmod{[F,N]}$$ for $a,b\in N$, since $f_1,f_2$ are central in $\bar N$. The group
   $\bar F$ is abelian ($F'\le[F,N]$) and generated by such commutators, so $P$ centralises $\bar F$. Hence
   $[F,P]\le[F,N]\le[F,P]$.

   Now $[[N,P],P]\le[F,P]=[F,N]$, so $\overline{[N,P]}$ is central in $\bar P$. For fixed $n\in N$ the map
   $p\mapsto[\bar n,\bar p]$ is then a homomorphism $\bar P\to\overline{[N,P]}$, because
   $[n,pq]=[n,q][n,p]^q=[n,q][n,p]$. Its target is abelian, so it kills $\bar X$. Hence $[X,N]\le[F,N]$.
2. $G_v'=F$ (Lemma 3, since $[N,u_v]\le F$). So $R(G_v)=[F,G_v]F^2$, and
   $[F,N]\le[F,G_v]\le[F,P]=[F,N]$. Hence $R(G_v)=[F,N]F^2=R(N)$ and $\gamma_3(G_v)=[F,G_v]=[F,N]$.
3. Lemma 4 gives $|X:F|=2$. As in Theorem 5(1), with Theorem B replaced by the hypothesis $X\ne F$, this gives
   $X=HF$ and $|H:J|=2$. In $M/[D,M]$ the image of $D$ is central and the quotient by it is $C_2^2$. So
   $(M/[D,M])'$ is generated by the image of $[x,y]$, which has order $\le2$ because $[x,y]^2\equiv[x^2,y]$ and
   $x^2\in D$. Hence $|H:[D,M]|\le2$. Finally $[D,M]\le J$: we have $[D,M]\le H$, and $[D,M]\le F$ because
   $[D,u_v]\le H_v'\le G_v'=F$ and $[D,D]\le F$. Together with $|H:J|=2$ this gives $J=[D,M]$.
4. $H/J$ and $F/J$ are normal subgroups of order 2 of $P/J$, so they are central. Also $[H,F]\le J$ and
   $H^2,F^2\le J$. So $X/J$ is central and elementary abelian, and $R(P)\le J$. In particular $[H,P]\le J$.

   For the product formula, use $[HF,P]=[H,P][F,P]$ for normal subgroups. Then
   $[H,P]=[H,M][H,N]$, $[H,N]\le[X,N]\le[F,N]$, and $[F,P]=[F,N]$, so $[X,P]=[H,M][F,N]$. Moreover
   $(hf)^2=h^2f^2[f,h]^f$ with $[f,h]\in[F,P]=[F,N]$. So $X^2\le H^2F^2[F,N]$, and $R(P)\le R(M)R(N)$. The reverse
   inclusion is clear.

For a witness: $R(N)<R(P)$ is the cited strict inequality. $|R(M)|=|R(N)|$ via $\varphi$. If $R(M)=R(N)$, then
$R(P)=R(N)$, which is a contradiction. $\square$

**Consequence for descent (corrected).** Round 2's Lemma 10 needs one isomorphism-invariant functor $W$ with
$W(M)=W(N)=W(G_v)=J$ for all $v$. Recognising $J$ in the $G_v$ alone is not enough. Theorem 6 rules out the natural
candidates:

- $R(G_v)=R(N)<J$ in a witness;
- $\gamma_3(G_v)=[F,N]\le R(N)<J$;
- $R$ also separates $M$ from $N$ inside $P$, since $R(M)\ne R(N)$.

Any descent through $J$ therefore needs a functor that is not built from $\gamma_3$, $R$ or Frattini terms of $Y'$.
$J=[D,M]$ is canonical only relative to $D$, which is not intrinsic in $M$.

## 5. New: the case $\nu=3$ with $d(M')=2$ (focus (b))

### Proposition 7
Let $(P,M,N)$ be a witness with $\nu=3$ and $d(H)=2$. Then:

1. $\Phi(H)=R(M)$ and $\Phi(F)=R(N)$. These are distinct subgroups of index 2 in $J$; in particular
   $\Phi(M')\ne\Phi(N')$.
2. $J=\Phi(H)\Phi(F)=R(P)=\Phi(X)$. So $d(P')=2$, and $P'/J\cong C_2^2$ has $H/J$ and $F/J$ as two of its three
   lines.
3. $[F,P]\le\Phi(F)$ and $[H,N]\le\Phi(F)$, $[H,M]\le\Phi(H)$.
4. $X/\Phi(F)\cong C_4\times C_2$ with $F/\Phi(F)=\Omega_1(X/\Phi(F))$, and $H/\Phi(F)\cong C_4$. Transporting by
   $\varphi$, the group $F$ has the cyclic quotient $F/\varphi(\Phi(F))\cong C_4$.

*Proof.*

1. $d(F)=d(H)=2$, because $F=\varphi(H)$. We have $\Phi(H)=H^2[H,H]\le H^2[H,M]=R(M)$. Theorem 6 gives
   $R(M)\le R(P)\le J$, and $|R(M)|=|R(N)|<|J|$. So $\Phi(H)\le R(M)<J<H$. Since $|H:\Phi(H)|=4$ and $|H:J|=2$,
   this forces $\Phi(H)=R(M)$, of index 2 in $J$. The same argument gives $\Phi(F)=R(N)$. They are distinct by
   Theorem 6.
2. Two distinct subgroups of index 2 in $J$ generate $J$. So $J=\Phi(H)\Phi(F)=R(M)R(N)=R(P)$ by Theorem 6(4).
   Since $H,F\trianglelefteq X$, we have $\Phi(H)\Phi(F)\le\Phi(X)$. In the other direction, $X/J$ is elementary
   abelian (proof of Theorem 6(4)), so $\Phi(X)\le J$.
3. $[F,P]=[F,N]\le R(N)=\Phi(F)$, and $[H,N]\le[X,N]\le[F,N]$ by Theorem 6(1). Finally $[H,M]\le R(M)=\Phi(H)$.
4. By item 3, $F/\Phi(F)$ is central in $X/\Phi(F)$, and the quotient $X/F$ is cyclic, so $X/\Phi(F)$ is abelian.
   Its order is $|X:F|\,|F:\Phi(F)|=8$, and its Frattini quotient is $X/J\cong C_2^2$. So $X/\Phi(F)\cong C_4\times C_2$,
   whose $\Omega_1$ has order 4 and therefore equals the elementary abelian group $F/\Phi(F)$. The subgroup
   $H/\Phi(F)$ has order 4 and is not contained in $\Omega_1$, so it contains an element of order 4 and is cyclic.
   Apply $\varphi$: $\varphi(\Phi(F))\le\varphi(J)\le F$, and $F/\varphi(\Phi(F))\cong H/\Phi(F)$. $\square$

**Meaning.**

- In the trivial-action case with $d(M')=2$, round 6's Theorem 8 never applies, because $\Phi(M')\ne\Phi(N')$. The
  case lies entirely inside the open focus-(b) region, and Proposition 7 pins down $P'/\Phi(N')$.
- What would close it is a contradiction from item 4 together with the M-side analogue. The M-side analogue would
  be $X/\Phi(H)\cong C_4\times C_2$ with $F/\Phi(H)\cong C_4$, but it needs $[H,t]\le\Phi(H)$, which I have not
  proved.
- If both hold, then $X/(\Phi(H)\cap\Phi(F))\cong C_4\times C_4$. That alone is consistent, so a further invariant
  would still be needed.
- **No nonvacuous test.** Every strict $\nu=3$ marking up to order 256 has $M'$ cyclic (`check_r7c_*.out`).

## 6. Descent and the minimal witness (focus (a))

### Proposition 8
A witness of minimal order has $H_1,H_2,H_3$ not all isomorphic.

*Proof.* This is round-6 YES Theorem 8. Otherwise the triple $(N,D,\varphi(D))$ is a witness of order $|P|/4$. Here
$N$ is the ambient group, $D$ is the kernel with $N/D\cong C_4$, and $\varphi(D)$ is the kernel with
$N/\varphi(D)\cong C_2^2$. The overgroups of $\varphi(D)$ are the $\varphi(H_v)$. Both patterns $2+1$ and $1+1+1$
for the $H_v$ remain allowed. $\square$

**Data and caution.**

- Through order 128 the $H_v$ always split $2+1$ (6,644 markings).
- In the order-256 shortlist the reviewer found 318 markings with three distinct $H_v$. So the $2+1$ pattern does
  not persist, and it cannot be used.
- The requested dichotomy ("a minimal witness has a cycling symmetry or isomorphic $H_v$") is **not proved**. I
  found no way to transport isomorphisms $G_v\cong G_w$, which need not preserve $N$, down to the $H_v$.

## 7. Other foci

- **(b)** Proposition 7 settles the structure of $P'$ modulo $\Phi(N')$ in the case $\nu=3$, $d(M')=2$. There is
  no progress for $\nu=0$.
- **(c)** No progress on Conjecture 6.
- **(d)** Lemma 3 reduces the abelianisation constraint to $\nu\in\{0,3\}$. Theorem 5, Proposition 5A, Theorem 6
  and Proposition 7 describe $\nu=3$. The faithful case $\nu=0$ is untouched.
- **YES track:** not attempted. No evaluator scores.

## 8. Proved, tested, missing

**Proved (computer-free):**

- Lemma 1 and Lemma 3–Proposition 8. These use only the dependencies listed under Notation.
- Lemma 1′ is conditional on $C_P(M)=Z(M)$, which is unproved.

**Tested:**

- `check_r7.g` tests Lemma 3(3), the distribution of $\nu$, $|X:F|\le2$ and $H_v'\le J$ when $\nu=3$, $K'=M'$ when
  $M'\ne N'$, and two centre identities on the 20 markings with both centraliser equalities. It does not test ranks,
  transport, or Corollary-type witness consequences.
- `verify_1.g` (the reviewer's) tests Lemma 1, Lemma 3 (actual fixed-point counts), Lemma 4, all of Theorem 5,
  Proposition 5A's identities and Theorem 6. It ran through order 128 and on the order-256 shortlist with no
  failure.
- `check_r7c.g` re-tests Theorem 6 on all 80 strict markings, and Proposition 7 vacuously.
- Witness-only conclusions (Lemma 1(4), Proposition 5A's nonvanishing, Theorem 6's strict part, Propositions 7
  and 8) have no nonvacuous test, because no marking up to order 256 has all three $G_v$ isomorphic.

**Missing (what would close each gap):**

1. $C_P(M)=Z(M)$, or just the absence of central elements of order $\ge4$ in $Dt^2$. This would give $Z(P)\le D$.
2. An isomorphism-invariant functor cutting out $J$ in $M$, in $N$ and in every $G_v$. With it, $\nu=3$ is closed by
   descent plus Theorem 11.
3. The M-side half of Proposition 7(4) and an invariant separating the resulting configuration.
4. Any handle on $\nu=0$, and the minimal-witness dichotomy of focus (a).

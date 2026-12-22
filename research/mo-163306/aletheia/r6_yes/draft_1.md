# MO 163306, round 6, YES track (construction): draft 1

**Status: no witness found. I do not claim the question is solved.** This round gives one new theorem: a
mod-3 Hom-count congruence (Theorem 4). It strictly extends round 5's Corollary 3 from "$D$ abelian" to
"$C_D(\tau)$ abelian" (Corollary 5). The round also contains an exhaustive sieve on the resulting fixed-point
groups (Proposition 6) and a capped census of the split $C_4\times A_4$ family over **nonabelian** bases of order 64
(§3). The census finds no pair in the open region. The best evaluator score this round is **10**, for
`cand_split_64_138.g` ($d(P)=6$, which is outside the evaluator's scope). That is not progress over the round-4 score
of 77.5. All files are in `aletheia/r6_yes/`.

Notation is as in `CONTEXT.md`. $(P,M,N)$ is in Case 2, $D=M\cap N$, $Q=P/D\cong C_4\times C_2^2$, $N/D\cong C_4$ and
$M/D\cong C_2^2$. A *cycling automorphism* is $\tau\in\operatorname{Aut}P$ with $\tau(N)=N$ that induces an
automorphism of order 3 on $P/N\cong C_2^2$. For a group $X$ put $c_k(X)=\#\{x\in X:x^{2^k}=1\}=|\operatorname{Hom}(C_{2^k},X)|$.

---

## 1. Reduction to a 3-element and coprime action

### Lemma 1 (3-part of a cycling automorphism)
Let $\tau$ be cycling, $|\tau|=3^b r$ with $3\nmid r$, and put $\sigma=\tau^r$. Then $\sigma$ has order $3^b$ and is
cycling, and $\sigma$ stabilises every subgroup that $\tau$ stabilises.

*Proof.* The image $\bar\tau\in\operatorname{Aut}(P/N)\cong S_3$ has order 3. Hence $\bar\sigma=\bar\tau^r$ has order
$3/\gcd(3,r)=3$. Clearly $|\sigma|=3^b$, and $\tau(X)=X$ implies $\sigma(X)=X$. $\square$

### Lemma 2 (fixed points)
Let $\sigma$ be a cycling automorphism of 3-power order with $\sigma(M)=M$. Then:
1. $\sigma(D)=D$, and $C_P(\sigma)\le N$. Hence $C_M(\sigma)=C_D(\sigma)=:D_0$.
2. $C:=C_N(\sigma)=C_P(\sigma)$ satisfies $C\cap D=D_0$ and $C/D_0\cong C_4$.

*Proof.* $\sigma(D)=\sigma(M)\cap\sigma(N)=D$. The groups $\langle\sigma\rangle$ (a 3-group) and $P$ (a 2-group) have
coprime orders. So for every $\sigma$-invariant normal subgroup $L$ of $P$ we have
$C_{P/L}(\sigma)=C_P(\sigma)L/L$ (Gorenstein, *Finite Groups*, Thm. 6.2.2(iv); Isaacs, *Finite Group Theory*,
Cor. 3.28).

*Case $L=N$.* $\sigma$ acts on $P/N\cong\mathbb F_2^2$ as an element of order 3 of $GL_2(2)$. Such an element has no
non-zero fixed vector, because its characteristic polynomial is $x^2+x+1$. So $C_P(\sigma)N=N$, that is
$C_P(\sigma)\le N$, and $C_M(\sigma)\le M\cap N=D$.

*Case $L=D$.* $\operatorname{Aut}(N/D)\cong\operatorname{Aut}(C_4)\cong C_2$, so $\sigma$ (of odd order) acts
trivially on $N/D$. Coprime action on $N$ then gives $C_N(\sigma)D=N$. Hence
$C/(C\cap D)\cong CD/D=N/D\cong C_4$, and $C\cap D=C_D(\sigma)=D_0$. $\square$

### Lemma 3 (orbit counting)
If a finite 3-group acts on a finite set $X$, then $|X|\equiv|X^{\sigma}|\pmod 3$. Here $X^\sigma$ is the fixed-point set.

*Proof.* Every orbit has size $1$ or a positive power of $3$. $\square$

## 2. The mod-3 Hom congruence

### Theorem 4 (fixed-kernel symmetric constructions)
Let $(P,M,N)$ be Case 2 with $M\cong N$. Suppose some cycling automorphism $\tau$ satisfies $\tau(M)=M$. Let
$\sigma$ be as in Lemma 1, and let $C$ and $D_0$ be as in Lemma 2. Then for **every** finitely generated group $\Gamma$,
$$|\operatorname{Hom}(\Gamma,C)|\equiv|\operatorname{Hom}(\Gamma,D_0)|\pmod 3.$$
The witness condition $G_1\cong G_2\cong G_3$ is not used. In such constructions it holds automatically, because
$\tau$ permutes the $G_i$.

*Proof.* $\langle\sigma\rangle$ acts on $\operatorname{Hom}(\Gamma,M)$ by $\varphi\mapsto\sigma\circ\varphi$, since
$\sigma(M)=M$. The fixed points are exactly the homomorphisms with image in $C_M(\sigma)=D_0$ (Lemma 2). By Lemma 3,
$|\operatorname{Hom}(\Gamma,M)|\equiv|\operatorname{Hom}(\Gamma,D_0)|$. In the same way,
$|\operatorname{Hom}(\Gamma,N)|\equiv|\operatorname{Hom}(\Gamma,C_N(\sigma))|=|\operatorname{Hom}(\Gamma,C)|$. Finally,
$|\operatorname{Hom}(\Gamma,M)|=|\operatorname{Hom}(\Gamma,N)|$ because $M\cong N$. $\square$

Useful special cases (all mod 3; note that $4\equiv1$ and that $|D_0|$ is a unit mod 3):
* $\Gamma=C_{2^k}$: $c_k(C)\equiv c_k(D_0)$. Equivalently, the elements $x\in C\setminus D_0$ with $x^{2^k}=1$
  number $\equiv0$.
* $\Gamma=\mathbb Z^2$: $|\operatorname{Hom}(\mathbb Z^2,X)|=|X|\,k(X)$, where $k$ is the number of conjugacy classes. Hence
  $k(C)\equiv k(D_0)$.
* $\Gamma=C_{2^a}\times C_{2^b}$: $\sum_{x^{2^a}=1}c_b(C_X(x))$ agree for $X=C$ and $X=D_0$.

### Corollary 5 ($C_D(\tau)$ must be nonabelian)
In the situation of Theorem 4, $D_0=C_D(\sigma)$ is **nonabelian**. In particular $|D_0|\ge8$, and $\sigma$ does not
act fixed-point-freely on $D$, nor on any $\sigma$-invariant abelian subgroup containing $D_0$. The same conclusion
holds with $\sigma$ replaced by $\tau$ when $|\tau|$ is a power of 3. This strictly contains round 5's Corollary 3:
$D$ abelian implies $D_0$ abelian.

*Proof.* Choose $a\in C$ mapping to a generator of $C/D_0\cong C_4$. For $q\in\{a,a^2,a^3\}$ let
$i_k(q)=\#\{x\in D_0q:x^{2^k}=1\}$. Then $c_k(C)-c_k(D_0)=i_k(a)+i_k(a^2)+i_k(a^3)$. The element $a^2$ has 2-power
order, so there is a least $j\ge1$ with $i_j(a^2)>0$.

We claim $i_j(a)=i_j(a^3)=0$. Let $x\in D_0a$. Then $x$ maps to an element of order 4 in $C/D_0$, so $x^2\ne1$; this
settles $j=1$. If $j\ge2$ and $x^{2^j}=1$, then $x^2\in D_0a^2$ and $(x^2)^{2^{j-1}}=1$, which contradicts the
minimality of $j$. Inversion maps $D_0a$ bijectively onto $D_0a^{-1}=D_0a^3$ and preserves the condition, so
$i_j(a^3)=0$ as well.

Hence $c_j(C)-c_j(D_0)=i_j(a^2)>0$. If $D_0$ were abelian, round 5's Lemma 1 (applied to $X=C$, the abelian normal
subgroup $D_0$, $s=a^2$ and $n=2^j$; note $s^n\in D_0$) would make $i_j(a^2)=|\ker T|$ a power of 2. That is not
divisible by 3, which contradicts Theorem 4 with $\Gamma=C_{2^j}$. $\square$

### Proposition 6 (computational sieve on $(C,D_0)$; `sieve.g`, `sieve_small.out`)
Every pair $(C,D_0)$ with $C$ a 2-group, $D_0\trianglelefteq C$ and $C/D_0\cong C_4$ was tested against the
congruences of Theorem 4 for $\Gamma\in\{C_{2^a}\times C_{2^b}\ (0\le a,b\le\log_2\exp C),\ \mathbb Z^2\}$.
* $|C|=16$: 19 pairs, none pass even the power counts. $|C|=32$: 97 pairs, 4 pass the power counts, **none** pass all.
* $|C|=64$: 653 pairs, 35 pass the power counts, and **13 pass all**. The 13 are
  $C\in\{\mathrm{SG}(64,67),\mathrm{SG}(64,91),\mathrm{SG}(64,199)\}$ with $D_0\cong\mathrm{SG}(16,11)=C_2\times D_8$ or
  $\mathrm{SG}(16,12)=C_2\times Q_8$.
* $|C|=128$ (partial, ids up to about 321, stopped by the timeout): passes exist, for example $C=\mathrm{SG}(128,127)$ with
  $D_0=\mathrm{SG}(32,8)$.
* Consistency with Corollary 5: **no** pair with abelian $D_0$ passed even the power-count test (`abelianpass=0` at
  every order).

**Consequence.** In a fixed-kernel symmetric witness, $|C_D(\tau)|\ge16$ (by computation). Moreover, if
$|C_D(\tau)|=16$, then $C_D(\tau)\cong C_2\times D_8$ or $C_2\times Q_8$, and $C_N(\tau)$ is one of the three groups
listed above. This is a necessary design constraint for any YES attempt in this family. Theorem 4 alone does
**not** rule the family out.

## 3. Split $C_4\times A_4$ family over nonabelian $D$ (`split.g`, `split_a.out`, `split_b.out`, `diag.out`)

### Construction
$S=D\rtimes_\rho(\langle z\rangle\times A_4)$, where $D=\mathrm{SG}(64,i)$ is nonabelian and $3\mid|\operatorname{Aut}D|\le2\cdot10^6$.
Set $P=D\rtimes(\langle z\rangle\times V)$ ($|P|=1024$), $N=D\rtimes\langle z\rangle$ and $M=D\rtimes V$. The element $c$ of order 3 in $A_4$
fixes $M$, $N$ and $D$ and cycles the three lines of $V$, so $G_1\cong G_2\cong G_3$ holds automatically. **Only
$M\cong N$ is needed.** The actions $\rho$ range over $\varphi\in$ `AllHomomorphismClasses`$(A_4,\operatorname{Aut}D)$
and over class representatives $z$ of order dividing 4 in $C_{\operatorname{Aut}D}(\varphi(A_4))$, with a
**count-based cap of 60 actions per $D$** in GAP 4.16.1 order. This order is reproducible, but the run is not
exhaustive. The open-region filters (Rounds 1–5) are applied first: $|M'|=|N'|\ge8$, $|M'|<|P'|$, $J\ne1$, not
(class $\le2$ with $M'$ elementary abelian), and not ($d(M')\le2$ with $\mho_1(P')$ cyclic). These are followed by equality of the order statistics,
cheap invariants and `IsomorphismGroups`.

### Result
There were 24 bases $D$ with $3\mid|\operatorname{Aut}D|$ (ids 19, 56, 57, 60, 64, 65, 73, 74, 76, 77, 80, 82, 126, 138, 139, 185,
193, 194, 197, 198, 200, 201, 202, 209) and **1,360 actions**. Coverage: ids 1–140 are complete; the run for ids 141–267 hit its 570 s timeout after id 209, so ids 210–267 are **not covered**. **Every one fails the open-region filters**, so none reaches
the order-statistic test and there is no key match. The diagnostic run (`diag.out`, seven bases, 364 actions)
gives the exact obstructions:

| observed $[\,|M'|,|N'|,|P'|\,]$ | obstruction |
|---|---|
| $[8,8,8],[4,4,4],[16,16,16],[2,2,2]$ | $|M'|=|P'|$: Theorem B (round 1) |
| $[2,8,8],[4,8,8],[8,16,16],[4,16,16],[2,4,4],\dots$ | $|N'|=|P'|$ and $|M'|\ne|N'|$ |
| $[16,4,16]$ | $|M'|=|P'|$, $|M'|\ne|N'|$ |

### Lemma 7 (why the split family fails so uniformly)
In the split family, $P'=D'[D,z][D,V]$, $N'=D'[D,z]$ and $M'=D'[D,V]$.
1. If $c$ acts trivially on $D$, then $V$ acts trivially on $D$, and no witness arises.
2. Every witness in this family has $C_D(c)$ nonabelian of order $\ge16$ (Corollary 5 and Proposition 6). So
   $|D:C_D(c)|\le4$ when $|D|=64$.

*Proof.* The formulas hold because $\langle z\rangle\times V$ is abelian and $D$ is normal, so
$P'=D'[D,\langle z\rangle V]$, and similarly for $M$ and $N$.

(1) The kernel of $A_4\to\operatorname{Aut}D$ is a normal subgroup containing $c$. The normal closure of $c$ in $A_4$
is $A_4$, so the kernel is $A_4$ and $V$ acts trivially. Then $M=D\times V$ and $M'=D'$. Now $|M'|=|N'|$ together with
$D'\le N'$ forces $N'=D'$, so $P'=D'=M'$, which contradicts Theorem B ($|M'|<|P'|$).

(2) is Corollary 5 together with Proposition 6. $\square$

In `diag.out`, most actions have $C_D(c)=D$ (case 1). The rest have $C_D(c)\in\{C_4,C_2^2,C_{16}\}$, which is abelian
and so excluded by Corollary 5. So at $|D|=64$ the surviving actions must have $|D:C_D(c)|=4$ with $C_D(c)$
nonabelian of order 16. None of these appeared within the cap.

### Candidate file
`cand_split_64_138.g` is the first action on $D=\mathrm{SG}(64,138)$ with $c$ non-trivial. The evaluator returns
`{"score":10,"summary":"d(P)>5 too many N","size":1024}` (`cand_split_64_138.eval`). $P$ is outside the evaluator's
scope. In any case the pair is dead by Lemma 7(2), since $C_D(c)\cong C_2^2$ is abelian.

## 4. Families and their exact obstructions

| family | status | obstruction |
|---|---|---|
| cycling $\tau$ fixing $M$, $C_D(\tau)$ abelian (includes $D$ abelian and $\tau$ fixed-point-free on $D$) | **dead, proved** | Theorem 4 + Corollary 5 |
| cycling $\tau$ fixing $M$, $C_D(\tau)$ nonabelian of order 8 | dead **by computation** | Proposition 6 (no $(C,D_0)$ with $|C|=32$ passes) |
| split $D\rtimes(C_4\times A_4)$, $|D|=64$, 1,360 capped actions | none in the open region | Theorem B / $|M'|\ne|N'|$ (Lemma 7) |
| cycling $\tau$ moving $M$ with $\tau(D)=D$ (round 5, Proposition 4) | open | Theorem 4 does not apply, since $\operatorname{Hom}(\Gamma,M)$ is not $\tau$-stable |
| cycling $\tau$ moving $D$ (orbit length $3$) | open | no constraint proved |
| no cycling symmetry, $d(M')\ge3$ | open | not attempted this round (time) |

## 5. What is proved, what is missing

**Proved:** Lemmas 1–3, Theorem 4 (for every $\Gamma$), Corollary 5 and Lemma 7. Together they show that every
symmetric construction in which a cycling automorphism fixes the $C_4$-kernel needs a **nonabelian centraliser**
$C_D(\tau)$, and that $C_N(\tau)$ satisfies all the mod-3 Hom congruences of Theorem 4.

**Computational:** Proposition 6 (exhaustive for $|C|\le64$, partial at 128) and the capped split census of §3.

**Missing.** (a) A construction realising one of the 13 admissible pairs, for example $C=\mathrm{SG}(64,67)$ with
$D_0=C_2\times D_8$, as $C_P(\tau)$ with $|D:D_0|$ large enough to give $|M'|=|N'|<|P'|$. The natural shape is
$D=D_0\cdot[D,\tau]$ with $[D,\tau]$ a $\tau$-fixed-point-free normal subgroup (for example $C_2^{2m}$ or $Q_8^m$),
and $|P|\ge2048$. (b) An analogue of Theorem 4 for moved kernels: there $\tau$ does not act on
$\operatorname{Hom}(\Gamma,M)$, and only the triple $M,\tau M,\tau^2M$ is stable. (c) Any approach to the asymmetric
case. No witness has been found.


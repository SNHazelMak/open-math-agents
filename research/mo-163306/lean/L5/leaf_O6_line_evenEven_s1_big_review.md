# L5 review: `leaf_O6_line_evenEven_s1_big`

**Verdict: minor.** I accept the one claimed closure, **imgMixed ∧ Sat**, and the corrected residual split below. The leaf remains **OPEN**. Several auxiliary assertions are false or unjustified, but none is needed for the closure. In fact the argument rules out `imgMixed` with just $n_{\rm out}(i)=0$, and forces an extra **elementary abelian** CD member otherwise.

## Mechanical screen

- I reran `o6big_cdcount_small.g` and `o6big_cdcount.g`. They enumerate actual CD members and compare both counts in Lemma CD. Both exited with code 0: `tested 65 bad 0` and `tested 332 bad 0` (the latter includes orders 16, 32 and 64). These scripts only test Lemma CD, not the line-specific formulas.
- Independently, I enumerated the three nonzero vectors of each of $E/B_v$ and $H_v/A$, testing centralization by the commutator table below. With offsets in $\mathbf F_2^4$, $z_1=1,z_2=2,z_0=3$ in binary, $a\ne0$ and $c_l\notin\langle z_l\rangle$, all 2,940 input triples gave the stated counts. All 96 mixed test triples ($j=2,\ c_2=a\notin Z,\ c_1\notin Z+\langle a\rangle$) gave $(2,1,2)$; all 48 equal-count triples satisfied the Sat* constraints on $a,c_1,c_2$.
- I also extended the L4b review's GAP screen in memory on the L3 `s1` and `s2` controls. Direct enumeration in $E$ gave $n_E=(2,1,2)$ and $(2,1,1)$ respectively. On `s1`, the three commutator image orders for $(e,h_v,h_ve)$ were $(2,2,4),(2,4,4),(2,4,2)$, contradicting the order-at-most-two explanation on draft line 64. The square-root formula held in every $E$-coset of every top; for the coset $E$ itself there were 1,023 and 511 elements of order **exactly** two, not 1,024 and 512. Both controls have $[D:A]=2$ and are not witnesses. These are local tests, not an exhaustive test of this leaf.

## Scope and sources

`Skeleton.lean` (`O6.bothEven`, `leaf_O6_line_evenEven_s1_big`) requires a minimum witness, `Branch 1 1`, $b=2$, independent bottoms, the both-even line, $s=1$ and $[D:A]\ge4$. I used only the two residual cells specified in `CASETREE.md` under L4b results and the L4b review JSON.

The inputs are Case 2 and Lemma A in `aletheia/CONTEXT.md`, r2 Lemma 10 (descent), c4 H2.1 and H2.7 (CD calculus and distinct-character case), and the reviewed consequences in L3 §§1, 2, 5, 6 and L4b §1, Lemmas 1–7. In particular the latter two rounds, not `CONTEXT.md` alone, supply the specialized line package. I checked the uses against those drafts and reviews. No prohibited result from `CONTEXT.md` or `CASETREE.md` is needed. The claim about preserving intermediate subgroups in F2 is **not** among these results. Lemma C in the hints follows by subtracting the common count in $N$ from the equal counts in the $G_v$ and partitioning $P\setminus N$.

## Check of the proof

**§§0–1.** The necessary package is valid: the maxima agree, $A,E$ are mutual optimal partners, $E=BC$ is elementary abelian, $H_v/A$ is a Klein four, $B_v=Z(H_v)$ has index four in $E$, and $C_E(e)=B$. Indeed the normalized lifts square into $A$, commute modulo $A$, and represent independent directions there. In the mixed case use L4b Lemmas 3–5 with their choice of $k$; $r\in R$ implies the two vanishing characters. “Exterior” here must mean **not contained in $N$**, not merely not contained in $D$. L3 §6 proves the stronger statement: if all largest elementary subgroups on one line lay in $N$, equal counts and inclusion would give the same family in every overgroup and then in $M$ by localization in $H_M\le G_0$, contradicting descent. The near-witness is excluded: the `cand_10` control in L4b has $[D:A]=2$ and one odd lift.

**§2.** F1 follows from the index-two even subgroup and $f(H_M)=H\le D\langle e\rangle$. F2's numerical identities hold **by subtraction**, not by the asserted transports:

$$
\iota(h_0A)=\iota(H_M)-\iota(A)=\iota(H)-\iota(A)=\iota(eA),\qquad
\iota(h_vA)+\iota(h_veA)=\iota(H_v)-\iota(H).
$$

In fact $f(A)=A$ would give $M/A\simeq N/A$, impossible since these quotients are $Y\times C_2^2$ and $Y\times C_4$ (L3 §6), whose square subgroups have different orders. Nor is $H\mapsto H$ under arbitrary overgroup isomorphisms established. Delete both assertions. In F3 the square expansion is correct since $E$ is elementary and $A$ centralizes it. The fiber count is for $x^2=1$; subtract one when $xa\in E$ if counting exact involutions.

**§3, Lemma CD.** Correct. Each CD member lies between $K$ and $H$, with $K=Z(H)$. For $c\in H\setminus K$ with $c^2\in K$, the subgroup $K\langle c\rangle$ has weight $2|K||C_H(c)|$. Thus the test is exact, and duality gives the index-two count. “Minimal member” here means an order-$2|K|$ member, not the least CD member $K$. The partition by containment in $E$ is well defined because $B_v\le E$; **only its sum** is automatically isomorphism-invariant.

**§3, inside counts.** Replace the explanation on line 64 by the following calculation. Take representatives $w,k$ for a basis modulo $B_v$, set $c_0=0$, and use additive notation on $E$. The differences on these representatives are

| acting element | $w$ | $k$ |
|---|---|---|
| $e$ | $0$ | $a$ |
| $h_v$ | $z_v$ | $c_v$ |
| $h_ve$ | $z_v$ | $c_v+a$ |

Here $e$ fixes $I$, and all three maps vanish on $B_v$. They are maps **from** $E/B_v$ **to** $E$, not tests of the induced action on the quotient. Each is nonzero and has rank one or two. There is no common nonzero fixed coset in this sense since $C_E(H_v)=B_v$. Each rank-one map therefore contributes a different single nonzero coset, hence one CD member; rank two contributes none. L4b (2) gives $c_l\notin\langle z_l\rangle$ for $l=1,2$: otherwise $C_C(h_l)$ has index two and adjoining $h_l$ to $H_M$ contradicts maximality of that top. This proves both formulas, including the possible third member at $v=0$. The undefined $\lambda'_j$ can be omitted: $C_E(h_je)=B_j\langle k\rangle$ when $c_j=a$.

**Proposition 3.1 and Corollary 3.2.** In imgMixed, $a\notin F\supseteq Z$ and $r\notin T_N\supseteq F+\langle a\rangle$. The table gives $(n_E(0),n_E(i),n_E(j))=(2,1,2)$. The isomorphisms give

$$
n_{\rm out}(i)=n_{\rm out}(0)+1=n_{\rm out}(j)+1.
$$

This proves the asserted closure. For any such outside generator on $i$, the two exterior cosets have fixed index four on $E$, so $c\in H\setminus E$. Since $Z(H)=B\le E$ and $C_P(A)=E$, both the $H$- and $A$-classes of $c$ already have size two, hence equal its $H_i$-class. This proves stabilization and $A\not\le X'=C_{H_i}(c)$. Both $X'$ and $A$ are CD members of $G_i$; duality sends their meet to the join of $B_i\langle c\rangle$ and $E$, proving the last centralizer assertion. Moreover the two distinct elementary CD members $B,C$ on line 0 transport to two distinct elementary members on $i$, at most one inside $E$. Thus one can insist on **$c^2=1$** for at least one extra generator.

**Proposition 3.3.** For imgEven define Sat on **all three** lines as stated there. Equality forces the common count to be two since $n_E(0)\ge2$ and $n_E(l)\le2$. Thus $a\notin\langle z_0\rangle$ and $c_l\in a+\langle z_l\rangle$. These offsets are central, so $[k,y]=c_1+c_2\in Z$. Correct $k$ by an element of **$I$** using $[I,y]=Z$; an arbitrary correction in $B$ need not stay in $C$. If $g(Y)\subseteq T_N$, then $[I,M]=F\le T_N$, $c_1,c_2\in T_N$ and $[k,h_0]=1$ give $T_M\le T_N$ by normality, impossible by descent. The correction does not affect this test since $[I,D]=F$.

**§§4–6.** The module remark needs precise actions. As a $Y$-module $B=I\oplus\langle w\rangle$. In imgMixed choose $u\in U\setminus R$ and a complement $C'$ to $\langle u\rangle$ containing $T_M\le R$; then $C'$ is $V$-stable. Transport along $\bar f^{-1}|_{DH/H}:Y\to L\le V$, not along the original inclusion of $Y$ in $V$, before canceling the trivial summand. The order identity follows from $f(U)=W$, $f(T_M)=T_N$ and $W\cap I=R$. No module assertion is necessary here. The proposed intersection in §5 cannot be $E$: even a single order-$2|B_v|$ member is smaller than $E$, and $B$ always supplies one. The sibling remark is unsupported: the abstract CD lemma transfers, but the plane-equal branch has $q\ge4$ rather than two, and the strict branch lacks equal CD maxima and even has $B\not\le D$. The line table does not transfer verbatim.

## Disposition

- **Closed:** imgMixed ∧ Sat as defined in Corollary 3.2, more generally imgMixed with $n_{\rm out}(i)=0$.
- **Open:** imgMixed.extraMember with the count difference above and an outside involutory generator in $(A\setminus E)\cup eA$, retaining the L4b mixed constraints.
- **Open:** imgEven.Sat* with all three outside counts zero and the conditions of Proposition 3.3; imgEven.nonSat with at least one positive outside count. The Sat* equalities alone need not define a disjoint split.

No Lean change is warranted. The argument does not establish that any of the new open cells is occupied.

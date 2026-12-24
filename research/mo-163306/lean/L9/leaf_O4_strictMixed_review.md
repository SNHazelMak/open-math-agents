# Adversarial review: L9 `leaf_O4_strictMixed`

**Verdict: no_proof.** No complete L7 residual cell closes. The binary restriction can be repaired, **including** the draft's purported exception 5b-i. This does not exclude the normalized binary case. Keep `Skeleton.lean` 16606–16608 open.

## Mechanical screen

There is no L9 GAP script for this leaf. I reran the supplied `r2check.py`: `hyperplane cases {2: 4} failures 0`. I also reran `L7/leaf_O4_strictMixed_check.g` in GAP 4.16.1; it completed, including 552 lift checks, 20,672 fourth checks and four binary rank-one restrictions.

Independently in GAP, with $y,z,z_*$ the first three coordinate vectors of $\mathbb F_2^4$, I varied both $Zb_i$ freely. I stacked the three output vectors of (17) over a basis of the image of $(c,e_1)|_L$. For the independent and $e_1=0$ images the rank was always three. For the diagonal image the histogram at ranks 1, 2, 3 was 4, 84, 168. With rank $h$ and image size $d$, I tested $2^{h+1}\le a$ and, when $a>d$, $(a/d)2^{h+1}<4a$ for $a=4,8,16,32$. Of 3,072 configurations, none passed outside the diagonal rank-one case. Here $2^{h+1}=[I\Sigma:I]$ by $C_B(L)=IU$ and $[IU:I]=2$. For the four rank-one choices I also varied $\alpha(q+\epsilon p),\alpha(r_*+\delta p)$ independently in $\{0,z\}$; the numbers passing both injectivity tests at $(\epsilon,\delta)=00,01,10,11$ were $0,0,1,1$. These are local checks, not witnesses or a proof.

## Scope and dependencies

The setting matches the leaf and `O4.strictMixed` (lines 7597–7599). In particular **do not** assume $I=R$ or $D=FL$ on the partial row. `CONTEXT.md` supplies Case 2, r2 Lemma 10, r6 on $C_P(N)$, minimum-witness c2 H2.5 and c4 H3, and the ambient CD result c4 H2.1 (`CASETREE.md` F16). The leaf-specific facts are not themselves in `CONTEXT.md`; they are from L4b mixed review §2, L5 mixed draft §§1,4 and review §3.1, and the certified part of L7 mixed §11 and its review. No prohibited r12/r13 claim, withdrawn symmetric centralizer assertion, raw-square lift independence, rejected L4b square claim or Lemma FF is needed.

In detail, $H,B$ and $J,C$ are ambient optimal pairs, $B$ is normal abelian, $M=DB$, $P=M\langle t\rangle$ with $t\in J$ odd, $[B:T]=4$, $[T:I]=[L:X]=a$, and $[U:R]=2$. The index equalities follow from $|H|=|J|$, both projecting with order four, and optimality of $(HJ,I)$ giving $[B:I]=[J:X]$. An element in $U\cap I$ centralizes both $M$ and $t$, and $R\le U\cap I$; hence $U\cap I=R$. For $H<K\le M$, equality of weight with $B$ replaced by $C_B(K)$ would put $K$ above the CD top of $M$, impossible. Applied to $HL$, this bounds $|C_B(L)|<4|I|$, so $C_B(L)=IU$ by inclusion and orders.

## Audit of §§1–2

1. **Source fixes (lines 27–44).** Use $c,e_1$ on **$D$**, restricting to $L$ as needed, and $D_1=\ker c\cap\ker e_1$ in $D$. L7 (17) holds on $D$. The L7 reviewer already accepted the independent-case intersection; R2 concerned the product order and ensuing inequality. Independence of $y,z,z_*$ is from **L7 §11**, not L5 §4 alone: $0\ne y\in K(D)$ and $z,z_*$ are independent modulo $K(D)$. Also $c|_L\ne0$: otherwise $p\in C_B(L)=IU$ gives $z_*=\alpha p\in\langle z\rangle$, since $t$ fixes $I$ and $\alpha U=\langle z\rangle$.

2. **Lemma 2.1 checks out.** Both cases admit $(c,e_1)=(1,0)$ on $L$. Equation (17) therefore kills all three coefficients of an $L$-fixed vector modulo $U$. Thus $\Sigma\cap IU=U$, $\Sigma\cap I=R$ and $|I\Sigma|=16|I|$.

3. **Lemma 2.2 needs a repair at lines 63–68.** The centralizer inclusion and relative index for $K=H(D_1\cap L)$ are correct. Strict CD applies only for $[K:H]>1$, excluding independence for $a>4$ and $e_1|_L=0$ for every $a\ge4$. For $a=4$ the missing containment is immediate: $U\le B\cap D$ and $[B,P]\le B\cap P'\le B\cap D$ by normality of $B$ and the two abelian quotients. Thus $\Sigma\le T$ on **every** row. Since $I\le T$, independence at $a=4$ would give $16|I|=|I\Sigma|\le |T|=4|I|$. Delete 5b-i from the open list. We now have $e_1|_L=c|_L\ne0$ without exception.

4. **Corollary 2.3.** Here $[K:H]=a/2>1$, so $|I\Sigma|\le4|I|$. Since $[IU:I]=2$ and $U\le\Sigma$, this gives $[\Sigma:\Sigma\cap IU]\le2$. Some $i\in L$ moves $p$ by $y$, so equality holds and $p$ represents the nonzero class. The two bits and the displayed $Z$ identities follow. If the characters were dependent on $D$, they would coincide there; then (17) would make $q+\epsilon p$ central in $DB=M$, impossible since $p,q,r_*$ are independent modulo $U$.

5. **Injectivity and normalization (lines 86–93).** L5 §5 item 3 is a different row; use its ambient argument, not its special hypotheses. Both $x=t^2,t^2w$ ($w\in W-R$) lie outside $M$ and fix $T$ by the binary cut $[T,P]\le R$ and $w\in Z(N)$. Their differences on $B$ are $\Delta=2\alpha+\alpha^2$ and $\Delta+Z$ with $Zb=[b,w]$ central. Neither vanishes since $C_P(B)=H$. A kernel line on $B/T$ would give $[B:C_B(x)]=2$ and make $(\langle H,x\rangle,C_B(x))$ ambient optimal, contradicting F16 because $C_B(x)$ projects to just one line. Thus both are injective.

   Line 87 does not directly force $(\Delta+Z)b_0=0$: if $\epsilon=0$, then $q\in IU$, so $\alpha q\in\{0,z\}$. Hence $\Delta b_0=z+\alpha q$ is either zero (already impossible) or $z=Zb_0$ (then $\Delta+Z$ kills $b_0$). Thus $\epsilon=1$. If $\delta=1$, replace $b_1$ by $b_1+b_0$; then $p$ changes by $u_0\in U$, $r_*$ by $q$, $z_*$ by $z$, and $\delta$ toggles. In normalized coordinates $r_*=i+u\in IU$ and $(\Delta+Z)b_1=\alpha u\ne0$, so $u\notin R$. This verifies the repaired restrictions, not a contradiction.

## Remaining attempts and residuals

Line 97 misidentifies the unknown: $C/C_0$ has order two, so the induced action there is trivial; one needs the actual differences on lifts and on $C_0$. In §3 the Lemma X application is invalid. `L6/xcut_review.md` §2 requires faithfulness and involution fixed indices at least four. In `fullEight`, $\Sigma/U=T_0/U$ is fixed by $P$, so the proposed fixed index is **one**. On $B/I$ the nontrivial $wX$ acts trivially since $[B,w]\le R=I$ and $W\cap H=R$. Strict CD controls $B$, not these quotients. On $B$ itself one gets $\exp(L/X)^2\le4a$, compatible with exponent four. Lemma C follows by subtracting the common $N$ counts, but L7 §13 is a dimension argument, not a proof of sharp involution counts. L5 §2's fourth-term test asks for one exterior lift annihilated by all triple differences, not a second binary witness. Neither observation closes a cell.

All five L7 residuals in `CASETREE.md` line 563 remain: the three `fullEight` zero-doubling, non-elementary, $a>8$ choices of $V$ with their L7 §§13,16 restrictions; `fullLarge` with $[U[B,M]:U]\ge4$; and `partial` with that same inequality **or** the normalized binary restrictions above, retaining (16), (17), $K(M)=K(N)=K(D)$ and independence of $z,z_*$ modulo $K(D)$. No new whole-cell closure or Lean discharge follows.

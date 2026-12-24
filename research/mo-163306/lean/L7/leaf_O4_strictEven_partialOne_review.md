# L7 review — `leaf_O4_strictEven_partialOne`

**Verdict: no_proof.** The draft correctly reports no new closed cell. The four earlier cyclic exclusions stand. The main transvection and beta calculations are valid, but the depth assertion on all of $I$, the extension to subquotients, and the large-$a$ power cut must not be recorded as proved. Keep `Skeleton.lean` 16584–16587 open.

## Mechanical screen

* Reran `leaf_O4_strictEven_partialOne_T.g`: exit 0, **0 failures in 138131 tests**. The unbound-global warnings concern variables assigned before the callbacks run. The script counts conjugacy representatives, not all elements; its counters are **cumulative** (355, 7407, 138131), so the per-order counts at 16, 32 and 64 are 355, 7052 and 130724. It tests centrality, the image/kernel size identity and both double differences, not the transport, the depths, or a witness.
* The separately named `_b.g` also completed: quotient chains 868, stable 1535, drops 1935, cyclic 91; boundary products 15134, nontrivial diagonal 4310; planes 3072, moving conflicts 36864, lifts 768, one high 512. These are not tests of this draft's §5.
* Independent binary beta controls: take an elementary central $J$ of rank four, $C/J$ with basis $t,u,w,c$, $I/J=\langle t,u\rangle$, $2t,2c$ distinct basis vectors of $J$, $2u=2w=0$. In bit coordinates on $J$, let $q_x-1$ send $t,u$ to $(x\ll1,x)$ for $0\le x<8$, vanishing on $J,w,c$. Take $\xi=q_1$. Its kernel is $J\langle w,c\rangle$, its image on $I$ has order four and the action fixing $J$ is faithful elementary abelian. For the three maps on $w,c$ given by $p_1,p_2,p_1+p_2$, vanishing on $I$, tested 54 ordered triples with all three maps injective. All 1296 image and centralizer checks passed; only 8 triples had equal multisets. No line isomorphism was assumed in this control. The mixed-module depth test is below.

## Hypotheses, citations and old exclusions

Checked `CONTEXT.md`, `CASETREE.md`, the actual `row`, the L4 §§4.1–4.4 deductions, the L4b review, L5 §§1–2, 4–5 and its review, and L6 plus its review. No banned CONTEXT result is needed. The L4–L6 lemmas are not themselves CONTEXT theorems. The ambient inputs are Case 2, Lemma A, round 2 descent, round 6 $C_P(N)=Z(N)$, and c4 H2.1, together with the minimum-witness and branch hypotheses. In particular this does not use $C_P(M)=Z(M)$, kernel rigidity, or line isomorphisms preserving $N$.

Here `plane` gives $BN=P$, not merely $MN=P$. The singleton CD tops give $B,C$ abelian and characteristic in the kernels, $f(B)=C$. Since $m(P)=m(N)=|C|^2=|B|^2$, both are self-centralizing in $P$, and the commuting pair $(BC,I)$ attains this product, giving $C_P(I)=BC$. Each line has the same maximum by sandwiching between $N$ and $P$; `hb` gives top $C$ (L4b review), hence it is intrinsic. The elementary line centres are the fixed spaces on $W$, all $R$ by the branch indices. Thus $C_P(w)=N$, and $[B,w]\le R$ has kernel $B\cap D$ on $B$. At $a=1$ this kernel is $I$, of index four. Also $[B,P]\le B\cap D=I$, $C_0=IW$, and $C/I$ is elementary since $[c^2,b]=[c,b^2]=1$ for $c\in C,b\in B$.

Now $N\cap BC=C$, $M\cap BC=BW$, so the projection after $\bar f^{-1}$ has kernel $\langle\xi\rangle$ of order two, central by normality; $\xi\in Q_0$ by Lemma A. The action on $I$ is faithful, $Z(M)=C_I(D)$ by $M=BD$ and $C_B(w)=I$, and $Z(N)\cap I=Z(P)$ by $BN=P$. Transport gives $[C,N]\le I^*$, $C_C(\xi)=I^*\ne I$ and $Z(N)\le I^*$. The centre-index and epsilon split is the corrected L4b review split; alpha's elementary centres use the common centre-square descent, not the rejected L4b quotient.

L6 Corollary Z uses only $V=\Omega_1 I$: $\xi$ moves $V$ since $w\notin I$ is fixed in $\Omega_1 I^*$ of order $|V|$. On a stable cyclic group through $\xi$ the generator goes to an odd power of its square, hence $d\le\lceil d/2\rceil+1$ on $V$, excluding order at least eight. This proves the three old `aOne_*_Qcyclic` exclusions. L5 §2 for `aLarge_Q_cyclic` is separate: the last pre-odd cut on $N$ reaches $DC$ by squaring; the affine three-line identity forces the even cuts on the lines. Transport of the cut centres gives $[C_I(t^4):U]=2$, with $C_I(t^4)$ elementary, so their commutators with the five groups coincide in the nontrivial line $[U,t]$, giving descent. This does not require the rejected L5 §2.1 or §5.2.

## Audit of the new arguments

**§2.** T1–T4 and T6 hold. The commutator map on abelian $C$ is additive, and $f([B,w])=f(Z)$ is already central in $N$ since $Z\le R\le Z(M)$. Both double differences vanish, one by centrality, the other by $[C,N]\le I^*$. For T5 use $[I,\xi]\le f(Z)\cap I\le W\cap I=R$ uniformly. In beta, containment of *all* $f(Z)$ in $I$ needs §3, not just T3. The order is $[I:I\cap I^*]\in\{2,4\}$.

Delete T5's last sentence about subquotients. L6 X uses a **subgroup** $V\le I$, not arbitrary sections. On $A/L$ the fixed points are $\{a\in A:[a,\xi]\in L\}/L$. Already on $I/R$ every coset is fixed, whereas $(I\cap I^*)/R$ is proper ($R\le Z(N)\le I^*$). Stability of the acting group does not fix this.

**§3.** Correct. In beta $C=IZ(N)=II^*$, whence both indices over $J_0$ are four; thus $[I,\xi]=f(Z)\le R$. The two quotient actions are trivial. For $q$ fixing $J_0$, the differences factor through $I/J_0$ into $J_0$ and all pairwise compositions vanish, proving the asserted elementary embedding by faithfulness. The last inclusion follows from $D$ mapping onto $Q_0$ and $f(D)\le N$; write $f(D)C/C\le Q$, not $f(D)C\subseteq Q$.

**§4.** Correct with two details. Each $b_v$ fixes $I$, and its fixed points on $Z(N)$ are $Z(G_v)=Z(P)$, so $|\Pi_v|=4$. On $C=IZ(N)$ the differences for $b_vx$ give $[I,q]$ and $\Pi_v$ independently on the two factors. This proves the sum formula (not automatic for sums of maps), and dividing $4|I|$ by its image order gives the stated centralizer size. Compare the intrinsic histogram on **all** of $G_v$, subtract the identical histogram on $N$, then divide by $|C|$ per exterior coset. The same subtraction works with $[C,y]\le Z(G_v)$ since the centres coincide and $\Pi_v\le Z(P)$. No preservation of $N$ is needed.

**§5. Major scope error.** Put $m=2^{k-1}$ and $d_V(x)=d(x,\Omega_1 I)$. The correct proof is

$$
m<d_V(g)\le d_V(\phi g)+1\le m+1.
$$

The first inequality uses $(g-1)^m=\xi-1\ne0$ on $V$; the next is L6 Y, the last uses $(\phi g)^m=1$ in characteristic two. Thus the two depths on $V$ are exactly $m+1,m$. Iterating Y gives $d_V(\phi^j g)\ge m+1-j>m/2$ for $1\le j\le m/2$; since those orders divide $m$, they are exactly $m$. This proves the order claims. On $I$ itself, $d(\xi)=2$ follows from T4 and movement, but the two exact depths do **not** follow by layer bookkeeping.

Local countercontrol to the inference: let $Q=C_4\times C_2=\langle g,h\rangle$, $\phi(g)=h,\ \phi(h)=g^2=\xi$. Take $I=\mathbb F_2^3\oplus\mathbb F_2^2\oplus C_{16}\oplus C_8$. Let $g$ act by a single unipotent Jordan block on the first summand and inversion on the third; $h$ by a single unipotent Jordan block on the second and inversion on the fourth; otherwise identity. Enumerating all 4096 elements and eight operators confirms faithfulness even on $\Omega_1 I$, both T4 identities and the Y inequality for every element on both modules. Depths for $(g,h,\xi)$ are $(3,2,2)$ on $\Omega_1 I$ but $(4,3,2)$ on $I$. Inversion has difference $-2$, invisible on the elementary layers. This is not a witness. Even “elementary $Q$ gives depth at most two” needs the elementary **module** qualifier.

The beta stable-action test is L5 **§5**, not §4. For an intrinsic rule defining $S$ on the line quotients as $S(Q)\times1$, full invariance and $\xi\notin S$ imply $\phi(S)=S$. Then $J=[C,S_N]=[I,S_N]=[I,S_M]$ has $f(J)\le J$, hence equality by finiteness. Descent and faithfulness give $S=1$. This validates the Frattini and derived tests.

**§6.** L5 §5 explicitly restricts the power cut to $a=1$, $j\ge1$. At $a>1$, $[C_0:I]=2a$ and $C_0=IW$ is false. For $1\le j$ and $2^j<\exp C$ one gets only

$$
2\le [B^{2^j}:I^{2^j}]=[C^{2^j}:I^{2^j}]\le 2a
$$

by common-power descent for the lower bound and factoring the power map through $C/IW$ for the upper bound. At $j=0$ the index is $4a$. Keep the accepted L5 half-weight bounds with their hypotheses, not the boundary assertions.

## Additional narrow cut (reviewer, not a closure claimed by the draft)

For $a=1$ exclude the conjunction $g^2=\xi$, $\phi(g)=\xi$, and $\langle\xi\rangle\times1$ characteristic in $Q\times C_2$. Indeed $G_v/C=Q\times C_2$ using $b_vC$ for the extra factor, by $[B,N]\le I$ and $b_v^2\in I$. With $E=\Omega_1 C$, $V=\Omega_1 I$, the nonzero $J=(\xi-1)E$ is intrinsic on every line: take the commutator of $E$ with the preimage of the characteristic subgroup. The identifications can be chosen identical on $Q$, so these values are the same actual subgroup. Also $J\le I$ since $g^2$ fixes $C/I$ (the action fixes $wI$ in a binary plane). Now $(g-1)E\le f(V)$ by $[C,N]\le I^*$ and

$$
J=(g-1)^2 E\le (g-1)f(V)=f((\phi(g)-1)V)=f((\xi-1)V)\le f(J).
$$

Thus $f(J)=J$ by finiteness. Line characteristicity gives normality in $P$; $J\le I\le D$ gives minimum-witness descent. This proof does not assume $\phi(\xi)=\xi$. GAP and Python checked the intertwining step on $E$ with one size-three Jordan block and a fixed fourth coordinate, $V$ the first block: all eight embeddings intertwining $\xi$ on $V$ with $g$ on $E$ preserved $J$ of order two. Without the characteristicity condition the line descent is not established by this argument.

**Still open:** `aOne_alpha_eps0_Qnoncyclic`, `aOne_alpha_eps1_Qnoncyclic`, `aOne_beta_Qnoncyclic`, `aLarge_Q_noncyclic`. The proposed elementary/Frattini split in beta is exhaustive by the stable-action test; neither side is proved impossible.

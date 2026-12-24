# L6 adversarial review: `xcut_draft.md`

**Verdict: no_proof.** The draft correctly reports zero closures. `xcut` is a cross-leaf assignment, not a theorem in `Skeleton.lean`. Lemma X is valid, and the specific LC existence table reproduces, but neither proves an L5 residual cell impossible. The suggested transport argument starts with a containment that is impossible for the paired exit.

## 1. Mechanical screen

I reran all three `xcut` scripts under GAP 4.16.1. All exited normally.

* `xcut_local.g` found `[4,1]` and `[4,2]` in dimensions 4 and 5, `[8,2]` in 6 and 7, `[8,3]` in 5 and 6, `[16,3]` in 6 and 7, and `[16,4]` in 6. The warning about the global `P` in the generator lambda is harmless: it is assigned before evaluation.
* `xcut_c23b.g` gave hits/trials `0/2306`, `45/2565`, `191/2742` in dimensions 5, 6, 7. The zero is not a nonexistence proof. Independently enumerating the 64 row vectors for the three printed matrices gives a commuting independent involution triple. Fixed indices for subgroups of orders 2, 4, 8 respectively are `[4,4,4,8,8,8,8]`, `[8,8,8,16,16,16,16]`, `[16]`.
* `xcut_c23.g` gave zero models. Its lower-left shear is meant for columns, but `cdim` tests rows: the first four row coordinates alone already give a fixed space of dimension four. This exploratory script is not evidence against the other two.

The two successful scripts use `cdim`, not the unused `codim`: stacking transposes of generator differences computes the codimension for **row** vectors. Fixing the generators suffices; conjugate subgroups have isomorphic fixed spaces. The matrix group itself acts faithfully. Random sampling can establish these positive examples, not exhaustiveness.

For an independent GAP screen of X I took each abelian group $V$ of orders 2 through 64 (powers of two), a Sylow 2-subgroup of $\operatorname{Aut}(V)$, and every nonidentity element $g$ thereof. I counted fixed points directly for $g$ and $g^{|g|/2}$, testing $|g|^2\le 2[V:C_V(g)]$ when the latter automorphism had fixed index at least four. The numbers tested/qualifying were `0/0`, `2/0`, `17/2`, `179/62`, `2857/1186`, `91221/47834`; **zero failures**. Sylow conjugacy suffices for this single-element test.

## 2. Lemma X and its application

The norm estimate is not itself in `aletheia/CONTEXT.md`. It is in L4b equalEven §3, checked in L4d §3, and can be verified directly. For $m\ge2$, put $T=V_{m-1}$. It has order at least four and is inverted by $g^{2^{m-1}}$. If cyclic, inversion on it would be a square automorphism, impossible modulo four. Thus $\Omega_1(T)$ has dimension at least two. On this space $1+g$ is nilpotent, so its kernel has dimension at least one and the kernels of its powers $2^i$ for $i\ge1$ have dimension at least two. This space is inside every $V_i$, and there $1+g^{2^i}$ restricts on it to $(1+g)^{2^i}$. Consequently $V_i\to V_{i+1}$ has kernel of size at least 2 for $i=0$ and at least 4 thereafter. Multiplying gives $|V_0|\ge4\cdot2\cdot4^{m-2}=2^{2m-1}$. The image/kernel formula, $m=1$ case and passage to the exponent are correct: a nontrivial finite 2-group attains its exponent as an element order. The trivial group satisfies the conclusion separately.

The CD inputs come from `CONTEXT.md` c4 H2.1, `CASETREE.md` F15–F17, the reviewed L2 equal-weight setup and `Skeleton.lean` (`O4.fixedRestriction`, `equalEven`, `equalMixed`). No do-not-cite result is needed. The application checks as follows:

* Equal ambient weights preserve the centralizers of optimal pairs, hence $C_P(B)=H$, $C_P(C)=J$. Their intersections with $L,F$ respectively are $X$. For $X<Y\le L$, the pair $(HY,C_B(Y))$ in $M$ cannot attain the maximum since $HY>H$. Thus $[B:C_B(Y)]>[Y:X]$. Use the **preimage** of $S\le L/X$ for $Y$, not a presumed splitting $SX$. For $f\in F-X$, adjoining $f$ to $J$ in a line containing it gives the same strict inequality on $C$, hence fixed index at least four.
* In equalEven, $[B:I]=4a$, $[L:X]=2a$ and $C_B(L)=I$. Thus $\exp(L/X)^2\le8a$; the examples, rounding and cyclic consequence are correct. In equalMixed, $[IU:I]=2$, since $U\cap I=R$ and $[U:R]=2$. Hence $[B:IU]=2a=2|L/X|$ **exactly**, not just $\le4a$. The draft's proposed replacement of LC(ii) by $\le2|Q|$ does not follow from $\le4a$ alone; it is unnecessary. The sharper bound is $\exp(L/X)^2\le4a$.
* On the $C$ side for $a>1$, $[IW:I]=2$ and $C_C(F)=IW$, giving $\exp(F/X)^2\le4a$ in both leaves. Do not use that centralizer equality for equalEven $a=1$: then $F=X$, $C_C(F)=C$ and the exponent bound is trivial.

## 3. Theorem O and the extrapolations

The table proves existence for the **listed** actions with LC(i)–(ii). It does not test all local witness conditions. For example, in equalEven $U\le I$, $[U:R]=2$, and $|R|\ge4$ by the injection $H/F\to R$ in L4b §1. Thus $|I|\ge8$, whereas the displayed dimension-six elementary rank-three model has only four global fixed points. Adding trivial summands can increase that size, but does not establish a witness. The only justified negative conclusion is that **LC alone** cannot give a contradiction for those groups. The proposed list of necessary further methods is not exhaustive.

There are **two**, not three, noncyclic abelian groups of order eight. The table omits the quaternion group. For completeness, the missing LC example can be supplied: over $\mathbb F_4$ with $\omega^2+\omega+1=0$, take the upper unitriangular matrices with entries $(a,\omega,a^2)$ in positions $(12,13,23)$ for $a=1,\omega$. Both generators and their product square to $1+E_{13}$, and the generators commute modulo this central involution but not with each other. They generate $Q_8$. On the three-dimensional row module (binary dimension six) the central involution has fixed index 4 and every order-four element has fixed index 16, fixing the last coordinate axis. GAP independently gave indices `4; 16,16,16; 16` for the nontrivial subgroups.

The opening “every noncyclic quotient order” statement also needs an argument beyond the finite table. If it means **one LC example per order**, there is a uniform repair. For $r\ge2$ take $K=\mathbb F_{2^{r+1}}$, a primitive $\omega$, and an additive hyperplane $Q\le K$. Let $a\in Q$ act on $K\oplus\mathbb F_2^2$ by adding $(\operatorname{Tr}(ax),\operatorname{Tr}(\omega ax))$ to the last two coordinates, leaving $x\in K$ unchanged. By nondegeneracy of the trace pairing the fixed codimension for $0<S\le Q$ is $\dim(S+\omega S)\ge\dim S+1$, since no nonzero proper subspace of $K$ is $\omega$-stable. This gives faithfulness and equality at $S=Q$. GAP checked all 4, 15, 66, 373 nonzero subspaces for ranks 2–5. This does **not** give every group: for example $C_{16}\times C_2$ violates X under LC(ii).

## 4. Paired exit and residual status

The draft's §4 assertion $Y_N=XA_+\le L$ contradicts L4b equalEven §§1–2 and L5 equalMixed §§1–2. The exit gives a CD member $X<Y_N\le J$. If it lay in $L\le D$, its dual would lie in $C_P(X)=E\le D$, so it would be optimal in $D$, contradicting $H_D=X$. In equalMixed the proved containment is in $J_2$, not $L$. Also $Y_N\le J$ fixes $C=Z(J)$ pointwise. One cannot apply LC to $Y_N/X$ as proposed or infer a nontrivial action on $C$.

No O6 application is established or claimed. No new residual split is required: EE1r, EE2s, EE2t, EE2l, EE3s, EE3l and EM-ext-res, EM-ker-conf, EM-ker-mov remain open by this draft, as do the other L5 rows. Record X only as a necessary bound.

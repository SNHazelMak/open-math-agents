# L9 adversarial review — `leaf_O4_equalMixed`

**Verdict: no_proof.** The draft says "Partial, not a closure of the Lean leaf". Its §6 table leaves all six L7 cells open: C/M × {line, plane, double}, i.e. R1–R10. I checked every step. The new necessary conditions are correct, with two small wording gaps (§4 below). None of them closes a whole L7 residual cell, so the leaf stays open. Leave the `leaf_O4_equalMixed` `sorry` in `Skeleton.lean` unchanged.

## 1. Mechanical screen

I reran all four submitted scripts with GAP 4.16.1. Outputs are in `L9/*_ver.out`. All exited normally with no `Assert` failures, and every counter matches the draft's §5 and the saved `_rev.out` files.

* `labels.g`: `through 128: [214,5721,17,0,424,5642,16,33667,0,0]`. This checks the diamond identity $[BY,C(Y)]=[B,C(A)]$ and the index equality on 33,667 diamonds. Index-two labels have order 2. The 17 noncentral labels (16 at index two) confirm the draft's warning that labels need not be central in the top.
* `quadratic.g`: `through 64: [2156,18,444]`. In quadratic CD intervals over an abelian dual, $X S^2$ and the preimage of $A[2]$ are always CD members, and $S/X$ and $C/C_0$ have equal abelian invariants.
* `rows.g`: `[2,8,4]` and `[4,48,16]`. These are the binary operator models for the rank-two-row lemma, covering both $r\in Z$ and $r\notin Z$.
* `transfer.g`: `through 128: [336,0,132,100,32,256]`. This is the local exterior transfer: $C_A(y)=A_*$, $|[A,y]|=2$, the D-maxima images, and identities (3).

**Independent check** (`L9/leaf_O4_equalMixed_rev_check.g`, output in `.out`). For every nonabelian group of order 8–64 whose CD lattice has 3–40 members, I enumerated up to 200 maximal chains from the CD bottom to the CD top. I compared the multisets of labels (index, actual subgroup), and checked that each dual cover $C(B)<C(A)$ carries the same label as $A<B$. Result: 1,953 chains, 2,946 covers, 0 chain mismatches, 0 dual failures. This confirms the chain independence in §2, the claim the leaf's label calculus depends on.

These are local checks of lemmas, not witness searches.

## 2. Citation audit

The draft uses:

* the reviewed L7 §§1–5, 7–9 setup with its review: CD tops and bottoms, the projection rules, $C_P(J_2)=CU$, the fixed-index rule, the L7 §2 transposition and paired exits, and $[y,\Omega_1E]=1$ in the confined cell;
* L7 §4: a detached even vertex exists, and its exterior involution centralizes $K_0$ (Equal-plane and Double);
* L7 §6: $[x,m]=f^{-1}(z)^{\lambda(m)}$;
* L7 §7: $H/X$ is elementary at FULL $a=4$;
* CASETREE F13 descent;
* the c5L8 test1 transfer dichotomy, with the referee's correction $[x,A_1]$;
* c5L8 test2 T2, which is only mentioned for compatibility and never used as an arrow assertion.

All of these are accepted sources. The draft uses none of the do-not-cite items: raw squares $b_v$, H8.4, C8, CJ1, the r12 steps, H4.3, H1.4, Lemma FF, $C_P(M)=Z(M)$, $Z(P)\le D$, or the conditional class-3 power descent. It correctly treats $V_N=UW$ as a constraint, not a closure.

## 3. Step check

**§2 labels.**
* The label is nontrivial, since $B\le A^{**}=A$ otherwise.
* The dual cover has the same label, because $[A^*:B^*]=[B:A]$ by equal weight and $[A^*,B^{**}]=[A^*,B]$.
* Diamond identity: $[yb,c]=[b,c]=[b,dc]$, so the generated subgroups $[K_1,Y^*]$ and $[B,A^*]$ are equal. Chain independence then follows by modular-lattice induction. **Correct.**
* (1) is correct: end intervals are dual, and centralizers are unchanged by the weight equality.
* Labels in $\mathscr H$ lie in $C$, since $A^*\le BC$ and $[\cdot,bc]=[\cdot,c]$ inside $H$. Labels in $\mathscr J$ lie in $B$.
* Cut 1 is correct. The odd-multiplicity subgroup is the same subgroup of $X$ for $H$ and $J$. It is characteristic in $H$ and $J$, hence normal in $P$ and preserved by all allowed maps, so it descends.
* Cut 2 is correct. $A_C,A_B\le Z(X)$, so $T_H'=T_J'=T_X'$ is common, and type multiplicities agree between $\mathscr H$ and $\mathscr J$ via $H\simeq J$.
* The index bound $\le2a$ uses the J-side chain through $J_2$. **Correct.**
* Anchors: $(2,\langle z\rangle)$ comes from $J_2<J$ with $C_P(J_2)=CU$. The first exit label contains $Z$ via $w\in E$. Index-two labels of $\mathscr H$ lie in $[F,C]$ by Dedekind. **Correct.**

None of this yields a contradiction. The draft notes this itself.

**§3 transfer.**
* Case $y\in K_0$: $A=A_1$ and $f(K_0)=K_0$, so $|C_M(K_0)|=|C_D(K_0)|<|C_N(K_0)|$. **Correct**, given the involution $n$ from L7 §4.
* Case $y\in D-K_0$: if $b\in K_1-D$, then $A_1=(A\cap A_1)\times\langle b\rangle$ forces $|\Omega_1Z(A\cap A_1)|=|K_0|/2$, against $K_0\le\Omega_1Z(A\cap A_1)$. **Correct.**
* Exterior case:
  * $A_1=A_*\times\langle y\rangle$, $A=A_*\times\langle q\rangle$ and $[A,y]=\langle[q,y]\rangle$ hold, and D-maxima have image exactly 2 in $N/D_1$. **Correct.**
  * Equal-plane is excluded because $f^{-1}$ of a D-maximum is a line-projecting M-maximum. **Correct.**
* (2) holds: the equal displacement $[Xf(E):X]=[E:E\cap f(X)]=[Xf^{-1}(E):X]$ follows from duality and weights, then $Xf^{-1}(E)D=M$, $[E,y]=Y$, and $Y\le B\cap W=R$ because $w\notin B$.
* (3) is verified directly: $y$ inverts $d$; $[q,ny]=[q,y][q,n]^y=\alpha$; $(qd)^2=d^2\alpha$; and $d^2\ne1\ne(qd)^2$ because neither commutes with $q$.
* (4) is **correct**: $\beta(d')$ is even, $x=f^{-1}(u)\in V_M$ centralizes every involution of $N$, and $x\notin UW$ because $V_M\cap UW=U$.
* The Double statements are **correct**: $n\equiv q \bmod D_1$ would give $\gamma=\alpha$.

**§4.**
* The quadratic pairing $S/X\times C/C_0\to C_0$ has trivial radicals, and $|K|\le[V_0:K^\perp]$ with equality exactly for optimal preimages (using $B\cap K^{\perp}$-preimage $=I$). Applying this to $A[2]$ and $2A$ makes the inequalities equalities. Then $XS^2\le F$ and the projection rule give $2A=0$. **Correct.**
* $IC^2\le C_0$, $P=SN$ and $N=DJ$ give the common image on $C^2$. **Correct.**
* Dichotomy: an intersection of order two would give a commutator with fixed index 2 on $C$. **Correct.**
* Rank-two rows:
  * $h$ normalizes $C_0$: otherwise $BC_0W$ is optimal with dual inside $F$, which forces $[C:C_0]=2$.
  * $h$ normalizes $S$.
  * $D_hD_k(C)\le\langle r\rangle$ and $D_kD_h(C)=\langle z_v\rangle$.
  * $[h,k]\in S\cap F$ acts nontrivially.
  * Counting the stabiliser of the action gives $p\ge16$ when $r\notin Z$.
  * At $a=e=4$, $P/J\simeq H/X$ is abelian.
  * The subgroup $\{g:[C,g]\le R\}$ lies in $N$.

  All **correct.**
* Application: $f(E)\not\le X$ alone gives (2), hence $y\notin X$, and $[C,f(y)]=f^2(Z)$. **Correct.**
* The binary quotient: $[y,N]=f([w,M])\le R$ gives $yH\in Z(M/H)$. The computation $D_kD_n=D_{n^k}-D_n+D_{n^k}D_k$ shows that $\psi_v$ kills $[C,N]$. The rank-one exclusion gives injective $\psi$, $\lambda\ne0$, and $\chi\notin\mathrm{span}$. **Correct.**
* Confined cell: $h$ kills $\Omega_1C\supseteq[C,S]$, so $\psi=0$, a contradiction. **Correct.**
* The $h\in FJ$ remark: $W-R$ meets $[C,F]\le M'$, so every kernel map sends $w$ into $WN'\le D$. **Correct.**

## 4. Minor issues

1. **§4, $|R|=8$ and $|R|=4$.** The draft invokes "descent by the line centres" for a subgroup ($R$, or $Z=R$) fixed by **one** kernel map $f$. §1 states descent only for subgroups fixed by all forward comparisons. The step is valid, but the draft must say why. $R=Z(P)=Z(G_v)$ is preserved by every line isomorphism, and one kernel isomorphism with $f(R)=R$ already makes $P/R$ a smaller witness.
2. **§3, (4).** The notation $\beta(d')$ for $d'\in D\le M$ means $f(d')D$. Spell this out. Also note that $x\in V_M$ uses $U\le V_N$.
3. **§4.** The general $2^i$ "identical abelian types" remark is unproved, though harmless because it is unused.

## 5. Disposition

* **Closed whole leaf:** none. **Closed whole L7 cells:** none.
* **Valid new necessary conditions, recordable as filters:**
  * fixed type is impossible in Equal-plane and Double;
  * exterior type is impossible in Equal-plane;
  * every allowed exterior map satisfies (2), and also (3)–(4) when $n$ exists, so $V_N\ne UW$;
  * paired exits are elementary;
  * $w\notin IC^2$;
  * every confined one-step exit with $f(w)\in D$ has $f^2(Z)\le R$, $f^2(w)J\in Z(P/J)$ and $[y,\Omega_1B]=1$;
  * $|R|=4$ excludes every one-step exit, and $|R|=8$ forces $f(Z)=Z$, after the item-1 fix;
  * the label cuts of §2.
* **Still open:** all six cells, as in the draft's §6 table:
  * C-line / M-line (R1, R6): fixed only if $C_N(K_0)\le D$, interior, or exterior with (2)–(4).
  * C-plane / M-plane (R2, R3, R7, R8): strict interior only.
  * C-double / M-double (R4, R5, R9, R10): strict interior, or exterior with (2)–(4) and a common exterior involution in all M-maxima.

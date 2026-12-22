# Round 10 NO — sceptic audit of review 2

**Model:** grok-4.7

**Scope.** Independent re-derivation of the three claims in `review_2.md` that later rounds will actually quote, plus a search for anything that review missed. Not a new attack on rows 1–8. The existence question is not solved; the review already says so, and this audit agrees.

**Claims audited**

1. Lemma 1: the exponent-8 sentence. At order 4096 with \(Y\cong C_8\times C_2^3\), one has \(D/H\cong C_8\times C_2\).
2. Theorem 8: no witness of order 4096 has \(N/N'\cong C_8\times C_2^3\).
3. Review sections I–III, which are not in the draft: at order 4096, rows 9–11 and every \(|Q|=8\) case are impossible.

**Verdict on these claims: minor.** All three survive and may be cited. Nothing the review certified was found false. One sentence is missing in Theorem 8 A5–A6 (\(2U=2Y_M\)); it is true, and a GAP check confirms it, but neither write-up contains it. Section V names monotonicity and then says "by equal order"; the inclusion that makes the descent work should be written before that section is quoted. The review's local "wrong" on the last parenthesis of Corollary 7a(c) is correct and does not touch Theorem 8.

Notation is the draft's. Case 2 throughout. Standing inputs, used and not re-proved: (F1)–(F8), Round 9 Proposition 17 except the type of \(D/H\), and the plane structure of Round 9 Lemma 4. GAP spot-checks are in `audit_spot.g` / `audit_spot.out` (CPU via `Runtime()`, 1468 ms, completion line present). No process was stopped.

---

## 1. Lemma 1

Re-derived. The statement is true, and it is exactly the sentence the Round 9 audit said was missing from Proposition 17.

Proposition 17 already has \(|D/H|=16\), \(D/H\) abelian, and exponent at least 8, before the isomorphism type is used. The exponent-\(\le 4\) alternative is a contradiction on its own, and does not need the type:

- \(A/H=2Y_M\le 2U+\Delta U\), and \(2Y_M\cong C_4\).
- \(2Y_M\) is characteristic, so \(\tau\) preserves it. \(\operatorname{Aut}(C_4)=\{1,-1\}\), both odd, so \(2(\tau-1)\) kills \(2Y_M\).
- Every element of \(Y_M\) of order at most 4 is a square plus an involution: in \(C_8\times C_2^3\) the elements of order \(\le 4\) are the even powers of the \(C_8\) factor, times an involution. `audit_spot.g`: 32 such elements, all of that form.
- Thus \(\Delta\) of such an element is \(2\Delta(\text{half})+\Delta(\text{involution})\). The first summand lies in \(\langle 4Y_M\rangle\) by the odd-scalar sentence; the second lies in \(\Omega_1\). Both summands are elementary, so \(2U+\Delta U\) is elementary and cannot contain \(2Y_M\).

The embedding \(D/H\le Y_M\) forces the exponent to be exactly 8, not 16. An abelian group of order 16 and exponent 8 is \(C_8\times C_2\): the only other group of order 16 with an element of order 8 is \(C_{16}\), and \(C_{16}\) has exponent 16. `audit_spot.g`: the only abelian group of order 16 and exponent 8 is `SmallGroup(16,5)`, invariants \([2,8]\).

The rest of Proposition 17 uses this type (the plane of involutions \(\langle 4(dH),e\rangle\), the bound \(|\Delta U|\le 4\), the exclusion of the regular action, and \(H/J\to S\) an isomorphism). Those steps were accepted in the Round 9 audit once this sentence is supplied. Lemma 1 supplies it. No circularity: the exponent-\(\le 4\) contradiction does not use the type.

---

## 2. Theorem 8

Re-derived, parts A–D. The theorem stands. The opening bullet \(F/J\cong C_2^2\) is not known until the end of A5; the review's issue 2 is the right repair, and A1–A5 use only \(|F/J|=4\). The false parenthesis in Corollary 7a(c) is not an input.

**The missing sentence, used in A5 and A6.** After Lemma 1, \(U\cong C_8\times C_2\le Y_M\cong C_8\times C_2^3\). The subgroup of squares \(2Y_M\) is cyclic of order 4 and characteristic. Any element of order 8 squares to a generator of \(2Y_M\) (odd coefficient on the \(C_8\) factor). Hence \(2U=2Y_M\), and the fourth-power line of \(U\) is the ambient line \(4Y_M\). Every subgroup of \(U\) of order 4 contains that line: the cyclic ones contain it as their subgroup of squares, and the unique elementary one is \(U[2]\). `audit_spot.g`: all 28 subgroups of \(Y_M\) of type \(C_8\times C_2\) satisfy \(U^2=Y_M^2\), and every order-4 subgroup of each contains \(4Y_M\).

With that sentence, A5 is the following. \(FH/H=\Delta U\) has order 4, so \(4Y_M\le FH/H\). A3 puts \(t^4H\) in \(2Y_M\). A4 puts it outside \(FH/H\), hence outside \(4Y_M\). The only elements of \(2Y_M\cong C_4\) outside \(4Y_M\) generate it, and \(\tau\) fixes \(t^4H\), so \(\Delta(2Y_M)=0\). Then \(\Delta Y_M=X/H\le U[2]\), both ends of \(\Delta U\le\Delta Y_M\le U[2]\) have order 4, and \(X=HF\), \(FH/H=U[2]\).

A6's choice of \(d\) is then immediate: \(t^4H\) generates \(2Y_M=2U\). The two congruences \(d^2F=t^4F\) and \(d^2\equiv t^4\pmod J\) are the unique nonzero double in \(Z\cong C_4\times C_2^2\) together with \(t^4H\in FH\). The review's acceptance of A uses the order-4 containment and does not derive \(2U=2Y_M\). The step is true.

**B.** The plane fixes \(S\) pointwise and \(HF/F\to S\) is injective, so \([H,M]\le F\). Combined with \([H,N]\le J\) and \([F,M]\le H\) (since \(F\le M\)), both commutators land in \(J\). Rank-one nilpotence is not needed for that. On \(U=\langle dH\rangle\oplus\langle e\rangle\), \(\tau\) fixes \(4(dH)\) and sends \(e\) into \(U[2]\setminus\{0,4(dH)\}\) or to itself; \(\Delta U=U[2]\) of order 4 forces \(\Delta e=4(dH)\) and \(\Delta(dH)\notin\langle 4(dH)\rangle\). Dedekind gives \(T/J\) the line \(4Y_M\), \(f=[d,t]\) generates \(F/T\), and \(T=JK\) with \([K:C]=2\).

For \(|K|=2\), \(F\) and \(H\) are elementary, \([F,D]=[J,N]=1\), and \(F/K\) is generated by \(fK\) and the commutators of \(H\) with \(d\) and \(t\). Those commutators generate \(J\) because \(J\cap K=1\) and \(f\notin T\). They are fixed by \(M\): \(M\) moves \(H\) by central factors in \(J\) and moves \(d,t\) by factors in \(X=HF\), and \(H\) centralizes \(X\). So \(J\), hence \(T\), is central elementary. This is the generating-commutator argument. It does not need \(F/J\cong C_2^2\) beyond the order, which A5 has already given.

Modulo any normal \(C_0\le J\) with \(T/C_0\) central elementary, \([X,P]\le T\) is central, so commutation with an element of \(X\) kills \(P'=X\). Thus \(X\) is abelian of exponent at most 4. The collection identity \([t^4,u]=[t,u]^4[[t,u],t]^6\) is the standard expansion of \([a^4,u]\) when \([[a,u],a]\) is central: the binomial coefficient \(4\cdot 3/2=6\) is even, and both \([t,u]^4\) and a square of an involution are trivial. So \(t^4\), and by \((*)\) also \(d^2\), is central modulo \(C_0\).

**C.** Working modulo \(C_0\Phi(H)\), \(H\) has exponent 2, so \([d^2,u]=[d,u]^2[[d,u],d]\) collapses to \([[d,u],d]=1\). The \([d,u]\) span \(H\) modulo central \(J\), hence \([H,d]=1\). The same square gives \([f,d]=f^{-2}\). The basis lifts may be corrected by \(d\) so that \([t,x],[t,y]\in HT\); additivity of \(p_v\) is for those three lifts, not for arbitrary ones. Inverting \(hf^{\kappa_v}z\) cancels \(f^{-2\kappa_v}\) against \([f,d]^{\kappa_v}\). The resulting rank-at-most-one maps are \(\ell_v\otimes\kappa_v p_v\), the three nonzero functionals on a plane sum to zero, and a common nonzero value of \(\kappa_v p_v\) contradicts \(p_x+p_y=p_{xy}\). Thus every \(b_v=0\), so \([H,M]=1\) in this quotient. That is the claim \(K_M\le C_0\Phi(H)\).

If \(|K|=2\), then \(K_M=1\), excluded by the Round 4 kernel-class theorem. If \(|K|=4\), the claim at \(C_0=1\) needs \(T\) central elementary, which follows because \(J\) is generated by the two normal lines \(C\) and \(\Phi(H)\), \(M\) fixes \([F,N]\) and \(\Phi(F)\) (changes to \(F\) are central involutions, changes to \(N\) lie in the abelian group \(X\)), and transport from \(K_M=J\) makes \(K\) elementary and centralized by \(N\). Then \(J\le\Phi(H)\), contradicting \(|\Phi(H)|\le 2\). The use of \(C_0=1\) is justified. This is the same tensor cancellation as Round 9 Lemma 8, with \((*)\) replacing the old square condition.

**D.** For \(|K|=4\), \(K_M=J\). Every nonzero alternating form on a 4-space with a nonzero radical has rank 2, and \(FA/A\) is such a radical because \([F,M]\le J\). The form through \(F/T\) has radical \(S\). Two independent rank-2 forms whose sum has rank 2 cannot have disjoint radicals (the sum would have rank 4) or equal radicals (the forms would coincide), so the radicals meet in a line. The central square modulo \(K\) gives \(q(h_v)=\beta(dB,h_v)\). Exactly one line \(I_v=\langle h_v\rangle\) lies in the common radical, so exactly one \(R(G_v)\) equals \(K\).

For \(|K|=2\), B5 and the square make \(D\) abelian. Every scalar form of \(N\) vanishes on \(E\), so every scalar form of \(M\) vanishes on a common hyperplane \(Y_0\). A 3-dimensional isotropic subspace for a rank-2 form contains the radical, so \(FA/A\le Y_0\). The common orthogonal of \(dA\) under the two forms through \(H/J\) is \(D/A\), of dimension 2, so \(dA\notin Y_0\) and \(Y_0\) maps onto \(V\). Thus \([f,M]\le K_M\). On the other side, \(F/K\) is generated by \(fK\) and \([H,t_0]K\), the latter has order 4, and \([f,u]\equiv[[d,u],t_0]\pmod K\) because \([t_0,u]\in F\) is central in \(N/K\) and \(D\) is abelian. Those commutators span a group of order 4. Contradiction.

No step was found false. The theorem does not depend on the computer screen, as the draft says; the screen only checks that A5 is compatible with the earlier row count.

---

## 3. Sections I–III (rows 9–11 and all \(|Q|=8\))

Re-derived. These are new, and they stand. They may be cited as exclusions at order 4096. They are not a classification of the remaining rows.

Two identities used throughout, both correct: \(P=MN\) gives \(X/F=Q+\Sigma_Y\), and the third isomorphism theorem gives \(D/X_0\cong Z/Q\cong U/\Delta U\). The endomorphism \(\Delta\) induces a surjection \(U/\Delta U\to\Delta U/\Delta^2 U\), and likewise one step later. In particular the table pair \((4,8)\) is impossible in rows 10 and 12, where \(\Sigma_Z=\Sigma_Y\) has order 4 and \(Q\) of order 4 cannot grow to order 8 after adding \(\Sigma_Y\). This does not kill the pairs with \(|Q|=8\).

**I. Rows 10–13, \(|Q|=8\).** Issue 1 deletes the \(C_4\times C_2\) branch, correctly. `audit_spot.g`: in \(C_4\times C_2^2\), each of the 4 elementary planes missing \(2Z\) lies in a unique subgroup of order 8, and that subgroup is elementary. So \(Q=Z[2]\). The table then forces \(U\cong C_4^2\) and \(\Delta U\cong C_4\times C_2\), with \(|J|=2\).

Here \(2U=2Y_M\) by equal order: both have order 4, and squares of a subgroup are squares of the ambient group. The review writes the equality without this sentence. It is the same identification as in Theorem 8, and it is easier. Rank one on \(Y_M/2Y_M\) gives \(\Delta^2 U\le 2U\). The surjection from a group of order 2 forces \(|\Delta^2 U|\ge 4\), hence equality, and \(|K|\ge 4\). Pointwise fixing of \(S\) puts \(K_M\le H\cap B\). Orders give \(|H\cap B|=4\), so \(K_M=H\cap B\). Since \(M\cong N\), \(K\) maps isomorphically onto the elementary plane \(2U\), and \(K_M\) is elementary.

\(\Phi(F)J/J=\Phi(F/J)\ne 1\) and \(|\Phi(F)|\le 2\), so \(\Phi(F)\) misses \(J\). Also \(F/J\) is abelian, so \(F'\le J\). Thus \(F'\le J\cap\Phi(F)=1\). The same count gives \(F,H\cong C_4\times C_2^2\) and \(\Phi(H)=J\). Commutation with a fixed \(h\in H\) is a homomorphism \(N\to J\), and \([H,N]\le J\), so \([H,F]=1\). Hence \(X\) is abelian.

In rows 10, 12 and 13 the plane fixes \(S\), and \(Q\) maps onto \(S\), so \((\sigma_v-1)Q\le 2Y\). Also \((\sigma_v-1)Q\le\Sigma_Z\), and \(\Sigma_Z\) injects into \(W\) (order 4, image \(S\)), so \(\Sigma_Z\cap 2Y=0\). Differences on \(Q\) vanish. Then \([H,M]\le J\), and \(|K_M|\le|J|=2\), contradicting \(|K_M|=4\).

In row 11, \(|(\sigma_v-1)Y|=4\) by the coinvariant order, the image lies in \(Q\), and the kernel of the map onto \(I_v\) is \(2Z\). The three lines in \(S\) are distinct. Since \(K_M\) is elementary and contains \(\Phi(H)\), \(H/K_M\) is elementary of order 4, so \(H\) has three index-2 subgroups containing \(K_M\). Exactly one is \(H[2]\). In the abelian group \(X\), the squares of \(FH_v\) are \(F^2\) or \(F^2 J\), of orders 2, 4, 4, because \(F^2\) misses \(J\). This contradicts \(G_x\cong G_y\cong G_{xy}\).

**II. Row 9.** \(E\) is 4-dimensional and \(S=[E,V]\) is 3-dimensional, so \(E/S\) is the trivial module of dimension 1. Lift a generator \(v\) of \(E/S\) and let \(M_0=\mathbb F_2[V]v\). Then \(E=S+M_0\). The augmentation ideal \(I\) of \(\mathbb F_2[C_2^2]\) satisfies \(I^3=0\), and \(S=IE=IS+IM_0=I^2E+IM_0=IM_0\). Hence \(E=M_0\). A cyclic module of dimension 4 over an algebra of dimension 4 is the regular module. On \(S=I\), each non-identity element acts with image the socle line \(\langle pq\rangle\). `audit_spot.g`: the three images on the augmentation ideal are the same line.

Every automorphism of \(C_4\times C_2^4\) is trivial on \(Y/\Omega_1(Y)\cong C_2\), so \(\Delta U\) is elementary. The table gives \(|\Delta U|=8\) and \([U:\Delta U]=2\). The two surjections give \(|\Delta^2 U|\ge 4\) and \(|\Delta^3 U|\ge 2\) (if \(\Delta^2 U=\Delta U\), the next quotient is trivial only if \(\Delta^3 U=\Delta^2 U\), which is still nontrivial). The common socle line is \([H,M]J/J\). Since \(H/J\) maps isomorphically onto \(S\), it is elementary, so \(\Phi(H)\le J\) and \(K_M\le[H,M]J\), of order at most 4. Thus \(|K|=|K_M|=4\), \(K\cap J=1\), and \(\Phi(F)\le K\cap J=1\). So \(H\) and \(F\) are elementary and \([F,D]=1\).

\(K_M\) is central in \(M\). For \(h\in H\) and \(d\in D\), \([h,d]\in J\) and \(J\) is central (normal of order 2). Since \(H\) is elementary abelian, \(h^m=h[h,m]\) and \([h[h,m],d]=[h,d][[h,m],d]\), while \([h,d]^m=[h^m,d^m]=[h^m,d]\) because \(d^m\in dX\) and \(H\) centralizes \(X\). Thus \([[h,m],d]=1\). Each exterior involution inverts \([h,g_v]\) and therefore fixes it. Those commutators fill the common line modulo \(J\), so each \(g_v\) centralizes \(K_M\). Also \(t^2\) centralizes \(H\), because \([H,t]\le J\) has exponent 2. Adjusting \(g_v\) by \(t^2\) if needed gives lifts in \(M\) which, together with \(D\), generate \(M\) and centralize \(K_M\). Transport would make \(K\) central in \(N\). But \(K\cong\Delta^2 U\) and \([K,N]\) maps onto \(\Delta^3 U\ne 0\). Contradiction.

**III. Row 10, \(|Q|=4\).** Now \(Q=\Sigma_Z=\Sigma_Y\) is elementary of order 4 and injects into \(W\), so \(Z/Q\cong C_4\). Hence \(U/\Delta U\cong C_4\). An element mapping onto a generator has order exactly 4, because \(\exp U\le\exp Y=4\), and its cyclic subgroup meets \(\Delta U\) trivially. So \(U=\langle d\rangle\times\Delta U\), and \(\Delta U\) has order 4. The two cases are \((U,\Delta U)=(C_4^2,C_4)\) and \((C_4\times C_2^2,C_2^2)\). In both, the fixed plane gives \([H,P]\le J\) and \(K_M\le J\). The map \(v\mapsto h_v=[d,x_v]J\) is an isomorphism \(V\to H/J\), and \(G_v'=FH_v\) with \(H_v/J=\langle h_v\rangle\).

Cyclic \(\Delta U\): \(F/J\cong C_4\) forces \(F,H\cong C_4\times C_2^2\) as in I, and \(J\) is elementary. The pairing \(H/J\to\operatorname{Hom}(F/J,L_0)\) has a 1-dimensional target. If it is nonzero, exactly one \(G_v'\) is abelian. If it is zero, all three are abelian, but the squaring map \(H/J\to L_0=\Phi(H)\) vanishes on one line, and \(F^2\) misses \(J\), so the square orders are \(2,4,4\). Either way is impossible. This is the caution against identifying \(F/J\) with \(H/J\): here one is cyclic and the other is elementary.

Elementary \(\Delta U\): \(\Delta\) kills \(2Y_M\), the rank on \(Y_M/2Y_M\) equals the rank on the image of \(U\), and \(\ker(\Delta|_U)=2Y_M\). Rank-one nilpotence gives \(\Delta^2 U=\Delta U\cap 2Y_M\), a line, and \(T=JK\) with \(f\) generating \(F/T\). If \(|K|=4\), the scalar pencil is the Theorem 8D pencil: unique common radical line in \(S\). Either \(q=0\) and the \(R(G_v)\) separate, or \(J\) is central elementary, generated by two normal lines, and the squaring map on \(H/J\) separates the three derived square orders. If \(|K|=2\), the B5 argument makes \(J\) central, \(H\) and \(F\) elementary, and \([F,D]=1\).

The centralizer count in that last case is a proof, not only a GAP check. The identity used is \([d^2,u]=[[d,u],d]\) when \(c=[d,u]\) is an involution and \([c,d]\) is central: \(c d=d c[c,d]\) gives \((dc)^2=d^2 c^2[c,d]=d^2[c,d]\), so \(d^{-2}(d^u)^2=[c,d]\). `audit_spot.g` checks this in the class-2 group \((\mathbb Z/8)\times(\mathbb Z/2)\times(\mathbb Z/2)\) with the corresponding cocycle: \((dc)^2 d^{-2}=[c,d]\), and that commutator is central of order 2.

On \(N/B\), a scalar restricting to \((r,s)\) on \(J\), with a free value on \(fK\), has cross rows \(ra\) and \(rc+sb\). Exactly two rank-4 forms occur only when \(a,b\) are independent: if \(a=0\), or if \(b\in\langle a\rangle\) and \(c\in\langle a\rangle\), there are none; if \(b\in\langle a\rangle\) and \(c\notin\langle a\rangle\), the free value on \(fK\) produces four; if \(a,b\) are independent, exactly one of \(c,c+b\) lies outside \(\langle a\rangle\), and the free value produces two. The \(M\)-side count is two for the same reason (second row \(b\), first row running through all four functionals). Matching the counts forces \(a,b\) independent.

\(C_N(F)=D\langle t^2\rangle\): \(t\) does not centralize \(F\), and \(t^2\) does, because \([F,t]=K\) is a central line. The subgroup generated by \(H,F,d^2,t^2\) is abelian of index 2 (the cross commutators are central involutions, so their squares vanish). An alternating form with an isotropic hyperplane has rank at most 2. So every scalar form of \(C_N(F)\) has rank at most 2. On \(C_M(H)\), which maps onto \(V\) by adjusting lifts by \(d\) (using \(a\ne 0\)), the same identity pairs \(d^2\) by \(a\) and \(f\) by a row whose second coordinate is \(b\). For a scalar on \(H\) extending \((1,s)\) on \(J\), the two rows are \(a\) and \(c+sb\). Some \(s\) makes them independent, because otherwise both \(c\) and \(c+b\) would lie in \(\langle a\rangle\), hence so would \(b\). The resulting Gram matrix has rank 4 on four vectors of \(C_M(H)\). Impossible.

Row 10 is closed. Together with I and II, rows 9–11 and every \(|Q|=8\) case at order 4096 are impossible.

---

## What the verifier missed

1. **Theorem 8 A5–A6, the sentence "\(2U=2Y_M\)".** Both the draft and the review use it. A5's claim that every order-4 subgroup of \(U\) contains the ambient line \(4Y_M\), and A6's choice of \(d\) with \(2(dH)=t^4H\), require it. It follows from Lemma 1: any order-8 element of \(C_8\times C_2^3\) squares onto the unique square subgroup, and \(|2U|=4\). The GAP check above confirms it on all 28 copies. It is not circular. One sentence closes it. The review's line-by-line acceptance of A does not mention it.

2. **Section I, the same identification in rows 10–13.** There \(U\cong C_4^2\), so \(2U=2Y_M\) is the equal-order case of the same fact. The review writes \(2U=2Y_M\) with no sentence. The nilpotence step \(\Delta^2 U\le 2U\) needs it. True, and shorter than the order-8 case.

3. **Section V, "by equal order".** The review correctly says that \(\Phi\circ R\) and \([R(-),-]\) are monotone and isomorphism-invariant. The reason monotonicity applies is the inclusion, not equal order alone: if \(A\le B\) then \(\Phi(A)\le\Phi(B)\), because \(\Phi=G'G^p\), and \(R(N)\le R(G_v)\) because \([N',N]\le[G_v',G_v]\) and \(\Phi(N')\le\Phi(G_v')\). Equal order is only the last step, after the image has been forced into the line \(C\). The conclusion (a necessary condition, not an exclusion of rows 12 and 13) survives once this sentence is inserted. Do not cite the extra conditions in V as fully written.

No certified statement failed. The review's issue 1 is real: the parenthesis in Corollary 7a(c) is false, the deletion is right, and the two central lines in that branch are unconditional. Issue 2 is real and is the right place to move \(F/J\cong C_2^2\). Issues 3 and 4 are scope remarks, not errors in the exclusions above. This audit did not rerun the module screens or the pencil enumeration; the rank-4 count in III was re-derived by hand, and the collection identity was checked on one class-2 group, not on a witness.

---

## What is proved, and what is not

Proved, and safe to cite in later rounds:

- Lemma 1. At order 4096 with \(N/N'\cong C_8\times C_2^3\), one has \(D/H\cong C_8\times C_2\).
- Theorem 8. No witness of order 4096 has \(N/N'\cong C_8\times C_2^3\). Cite it with the sentence \(2U=2Y_M\).
- At order 4096, rows 9, 10 and 11 are impossible, and so is every case with \(|Q|=8\). In rows 10, 12 and 13 the only order-8 subgroup of \(Z\) containing \(\Sigma_Z\) and projecting onto \(S\) is \(Z[2]\).

Not proved:

- Order 4096 is not closed. Rows 1–8, 12 and 13 remain. In rows 12 and 13 the review's further necessary conditions are \(|Q|=|K|=4\), \(R(M)=J\), \(U/\Delta U\cong C_4\), and \(|X/F|\) equal to 4 or 8 respectively. Section IV, which forces \(|K|=4\) there, was not one of the three claims re-derived in full; do not treat it as audited here. Section V is a descent test, not an exclusion.
- Neither \(|P|\ge 8192\) nor a global answer follows.

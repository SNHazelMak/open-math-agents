# Audit of r8_yes review_2.md (draft_2.md)

Model id: grok-4.7

Independent sceptic audit. The three load-bearing stamps in the review's `proved_partial` list are Lemma 2, Lemma 3, and Lemma 5b together with the consequence \(d(D)\ge 6\) when \(Y=D/D'\) is elementary. Each is re-derived below. GAP spot-checks are in `audit_spot.g` (completed; `ALLDONE`; no process was stopped). The long enumerations were not rerun. The review's own caveat on those exclusions stands and is not restamped here.

**Verdict on those stamps: minor.** All three conclusions survive in the scope the review stated. The draft's one-line proof that \(E(M)=D\langle c\rangle\) does not check the cosets \(bz^2D\) and \(bz^2cD\). That justification is incomplete, and the verifier marked Step 3 correct without noting it. The claim itself is true: the coset calculation is supplied below and matches the chain models. No stamped conclusion is false.

Standing hypotheses, used and not re-proved: a witness has \(M\cong N\), so \(|M'|=|N'|\), and \(|M'|\ge 16\) (round 6). Round 1 Theorem B is re-derived inside Lemma 2 rather than cited as a black box. Notation is the draft's: \(P=D\langle z,b,c\rangle\), \(N=D\langle z\rangle\), \(M=D\langle bz^2,c\rangle\), \(z^4=d\), \(\alpha\) the action of \(z\), \(V=\langle b,c\rangle\), \(t\) of order 3 cycling \(V\), \(Y=D/D'\) additive, \(W=D/N'\).

## 1. Lemma 2 — re-derived, stands

**Derived formulas.** \(D\trianglelefteq N=D\langle z\rangle\), so \(L:=D'[D,z]\) is \(z\)-invariant, \(D/L\) is abelian and centralised by \(z\), and \(N/L\) is abelian. Thus \(N'=D'[D,z]\) and \(N'/D'=(\alpha-1)Y\). The same generating argument with the two outside generators of \(M\), using that \(b\) commutes with \(z\) so conjugation by \(bz^2\) is \(b\circ\alpha^2\), gives \(M'/D'=(b\alpha^2-1)Y+(c-1)Y\). Both derived subgroups lie in \(D\): \(D\) is normal, and \(b,c,z\) commute, so \([bz^2,c]=1\).

**Faithfulness.** \(\alpha\) acts trivially on \(W\), because \([D,z]\le N'\). The normal subgroups of \(A_4\) are \(1\), \(V\) and \(A_4\), so a nonfaithful action has kernel containing \(V\). Then \(b\) and \(c\) centralise \(W\), \(z\) centralises \(W\), and \(b,c,z\) commute, so \(P/N'\) is abelian and \(P'\le N'\). In a witness \(|M'|=|N'|\), and \(M'\le P'\le N'\), so \(M'=N'=P'\). The three overgroups \(H_i\) of \(E=N/P'\) in \(A=P/P'\) are the abelianisations of the \(G_i\), which Lemma 1 identifies by the cycling automorphism.

Write \(L=\Omega_1(A)\). For finite abelian 2-groups, \(|A:X+\Omega_k(A)|=|2^kA:2^kX|\), and the right side depends on \(X\) only through its isomorphism type. Since \(X=M/P'\cong E\), the indices for \(X\) and \(E\) agree. \(A/X\cong C_4\), so at \(k=1\) the index equals 2. Hence the image of \(\Omega_1(A)\) in \(A/E\cong C_2^2\) has order 2, and \(E+\Omega_1(A)\) is exactly one of the three \(H_i\). That one contains \(\Omega_1(A)\); the other two meet it in \(\Omega_1(E)\). So \(|\Omega_1|\) separates the three abelianisations, contradicting Lemma 1. The action is faithful.

The draft's phrase "a normal subgroup containing a three-cycle also contains nontrivial commutators with \(V\)" is informal. The normal-subgroup list above is the complete case split. The conclusion does not depend on the informal sentence.

**Order of \(W\).** \(|A_4|=12\) must divide \(|\mathrm{Aut}(W)|\), and \(W\) is an abelian 2-group. GAP (`audit_spot.g`): \(|\mathrm{Aut}\,C_2|=1\), \(|\mathrm{Aut}\,C_4|=2\), \(|\mathrm{Aut}\,C_2^2|=6\), \(|\mathrm{Aut}\,C_8|=4\), \(|\mathrm{Aut}(C_4\times C_2)|=8\), \(|\mathrm{Aut}\,C_2^3|=168\). No abelian group of order less than 8 works. At order 8 only \(C_2^3\) works. GAP finds two conjugacy classes of embeddings \(A_4\hookrightarrow\mathrm{GL}(3,2)\). Thus \(|W|\ge 8\), with equality only for \(W\cong C_2^3\).

**\(Z(M)\le D\).** Inner automorphisms act trivially on \(Y\), hence on \(W\). Every element of a fixed coset of \(D\) in \(M\) therefore acts on \(W\) as the corresponding element of \(V\). Conjugation by \(bz^2\) is \(b\circ\alpha^2\), and \(\alpha\) acts trivially on \(W\), so \(bz^2\) acts as \(b\). Faithfulness makes each nonidentity element of \(V\) nontrivial on \(W\). No element of \(M\setminus D\) centralises \(D\), so \(Z(M)\le D\).

Spot-check, not a witness: faithful \(A_4\) on \(D=C_2^3\) with \(\alpha=1\), \(d=1\) gives \(|P|=128\), \(|M'|=2\), \(|N'|=1\), and \(Z(M)\le D\). The centre claim does not need \(M\cong N\), only faithfulness on \(W\).

## 2. Lemma 3 — re-derived, stands

Assume \(D\) abelian, \(V\) faithful on \(W\), and \(F\trianglelefteq M\) abelian with \(M/F\cong C_4\).

If \(DF<M\), then \(DF/F\cong D/(D\cap F)\) is a proper subgroup of \(C_4\). It is not trivial: \(D\le F\) would make \(M/F\) a quotient of \(M/D\cong C_2^2\), and \(C_4\) is not a quotient of \(C_2^2\). The draft never writes this sentence. It is why \(F\not\le D\). So \(|D:D\cap F|=2\), and \(F\setminus D\) is nonempty. The image of \(c\) in \(C_4\) has order at most 2, hence lies in \(DF/F\). Thus \(bz^2\) maps to a generator and \((bz^2)^2=d\) generates \(DF/F\), so \(D=\langle D\cap F,\,d\rangle\). Elements of \(F\) centralise \(D\cap F\) (\(F\) abelian) and centralise \(d\) (\(d\) is fixed by \(z,b,c\), and \(D\) is abelian). So \(F\) centralises \(D\). An element of \(F\setminus D\) lies in \(M\setminus D\) and acts nontrivially on \(W\), a contradiction.

Hence \(DF=M\). Then \(D/(D\cap F)\cong C_4\) and \(F/(D\cap F)\cong C_2^2\). Both factors abelian and normal give \(M'=[D,F]\le D\cap F\). For \(x\in D\cap F\), \(d\in D\) and \(f\in F\), \((df)^{-1}x(df)=x\), so \(D\cap F\le Z(M)\). The pairing is biadditive on \(C_4\times C_2^2\) with central values. If \(f^2\in D\cap F\) and \([g,f]\) is central, the Hall identity gives \([g,f]^2=[g,f^2]\). The right side is 1 because both arguments lie in the abelian group \(D\). The two involution generators of \(F/(D\cap F)\) therefore pair with a generator of the \(C_4\) to give two elements of order at most 2, and these generate \(M'\). So \(M'\) is elementary abelian of order at most 4.

GAP: among 1201 central commutators \([x,a]\) with \(a\) an involutory member of a small generating set, in every nonabelian group of order 32 or 64, none had order greater than 2. This is the identity, not a census of the family.

In a witness, transport of \(D\) along \(N\cong M\) supplies such an \(F\). Then \(|M'|\le 4\), contrary to \(|M'|\ge 16\). Even the round-5 bound \(|M'|\ge 8\) is enough. No witness in this family has abelian \(D\).

## 3. Lemma 5b and \(d(D)\ge 6\) — re-derived, stands

Assume a witness with \(Y\cong C_2^5\).

**Rank bookkeeping the draft omits.** \(\alpha^4\) is inner, so \(\alpha^4=1\) on \(Y\) and \(X^4=(\alpha-1)^4=0\). The polynomial \(s^2+s+1\) is irreducible over \(\mathbb F_2\), so every nonfixed \(\mathbb F_2[C_3]\)-summand has dimension 2. Thus \(\dim U\) is even. Lemma 4, re-derived in outline below, gives \(\dim T\ge 3\) and \(t\) nontrivial on \(Y\). The only possibility in dimension 5 is \(\dim T=3\), \(\dim U=2\). The same arithmetic kills elementary ranks 1 through 4 before Lemma 5b is used: rank 4 cannot split as an even positive number plus an integer at least 3. Lemma 5 is not needed for the elementary bound.

**Lemma 4, the part used here.** The involution \(c\in M\setminus D\) and \(M\cong N\) give an involution in \(N\setminus D\), because \(|\mathrm{inv}(M)|-|\mathrm{inv}(D)|=|\mathrm{inv}(N)|-|\mathrm{inv}(D)|\) and \(D\) is the same subgroup, not because \(D\) is characteristic. Odd cosets of \(D\) in \(N\) contain no involution: \((zx)^2=z^2 x^\alpha x\notin D\). So the involution is \(z^2x\), and \(d\,x^{\alpha^2}x=1\). In characteristic 2, \(\alpha^2+1=X^2\), so \(\bar d\in X^2T\). If \(Y\) is elementary and \(d\in D'\), then \(M^{ab}\) has exponent at most 2, while \(N/N'\) surjects onto \(N/D\cong C_4\). So \(\bar d\ne 0\). A nilpotent operator on a space of dimension less than 3 has square zero, so \(\dim T\ge 3\).

**Step 1.** \(X\) has a single Jordan block of size 3 on \(T\): choose \(x\) with \(X^2x=d\), \(y=Xx\). On the irreducible \(U\), maps commuting with \(t\) are \(\mathbb F_4^\times\), whose 2-primary part is trivial, so \(\alpha=1\) on \(U\). Writing \(x^v=x+a_vy+e_vd+u_v\), the coefficient of \(x\) is 1 because \(X^2x^v=d\). Then \(y^v=y+a_vd\). The coefficient \(a_v\) is additive and \(t\)-invariant, hence zero on \(V\). The same for \(e_v\) once \(a=0\). The action of \(A_4\) on \(\ker X/\langle d\rangle\cong U\) cannot be injective into \(\mathrm{GL}(2,2)\), so \(V\) acts trivially there: \((c-1)U\subseteq\langle d\rangle\). But \((c-1)U\subseteq M'/D'\), and \(d\notin M'\), so \((c-1)U=0\). Rotation gives that \(V\) fixes \(U\). The intertwiner \(v\mapsto u_v\) is nonzero by faithfulness on \(W\) (a quotient of \(Y\)) and is therefore an isomorphism. Direct expansion then gives
\[
N'/D'=\langle y,d\rangle,\qquad M'/D'=\langle u_c,\,u_b+d\rangle,
\]
using \(\alpha^2=1+X^2\) and \((b\alpha^2-1)x=u_b+d\).

**Step 2.** In \(D/K_0\), \(K_0=[D',D](D')^2\), squares and commutators define an alternating form \(\beta\) and a quadratic map \(q\) with polar form \(\beta\), both equivariant. The fixed space is spanned by \(h=\beta(x,y)\), \(i=\beta(x,d)\), \(j=\beta(y,d)\) and \(k=\beta(u_b,u_c)\); cross terms with \(U\) die under \(1+t+t^2\) because that operator kills \(U\). Equivariance gives \(\Delta h=i+j\), \(\Delta i=j\), \(\Delta j=\Delta k=0\), and \(q(d)=i+aj\). Since \(\alpha\) fixes \(d\), \(\Delta q(d)=j=0\). Replacing \(x\) by \(x^v=x+u_v\) and using that \(V\) fixes \(i\) and \(q(y)\) gives \(\beta(U,d)=\beta(U,y)=0\). Then \(q(x+u_v)=q(x)\) forces \(q(u)=\beta(x,u)=:p(u)\) and \(\beta(U,U)=0\). So \(A=\langle h,i\rangle\oplus p(U)\), \(V\) fixes \(A\), and \(\Delta A\subseteq\langle i\rangle\).

If \(p=0\), Step 1 gives \(R(M)\le D'\) but \(R(N)\not\le D'\): \((b\alpha^2-1)\) and \(c-1\) kill \(M'/D'\), while \(Xy=d\ne 0\) is a commutator of \(N'\) with \(z\). Also \(K_0\le R(N)\) and, modulo \(K_0\), both \(h\) and \(i\) are commutators of \(N\) with lifts from \(N'\), so \(D'\le R(N)\). Thus \(|R(N)|>|R(M)|\), impossible. So \(p\) is injective.

**Step 3, including the missing cosets.** \(E(B)=\{g\in B:g^2\in B'\}\) and \(L(B)=[E(B)',B](E(B)')^2\) are characteristic.

The draft checks only \((bz^2)^2=d\notin M'\). The full cosets are as follows. For \(x\in D\), the image of \((x\cdot bz^2)^2\) in \(Y\) is \((b\alpha^2-1)\bar x+d\in\{d,\,u_b\}\). Neither lies in \(M'/D'=\langle u_c,u_b+d\rangle\), because \(u_b\) and \(u_c\) are independent. For \(w=bz^2c\), the factors commute, \(w^2=d\), and \(c\circ b\circ\alpha^2\) sends \(x\) to \(x+u_b+u_c+d\), so the square image lies in \(\{d,\,u_b+u_c\}\), again outside \(M'/D'\). Every element of \(D\langle c\rangle\) squares into \(M'\), because \((xc)^2\) has image in \(\langle u_c\rangle\). Thus \(E(M)=D\langle c\rangle\). For \(N\), squares of odd cosets of \(D\) land in \(z^2D\), which misses \(D\) and therefore misses \(N'\); squares of \(D\langle z^2\rangle\) land in \(\langle d\rangle D'\subseteq N'\). Thus \(E(N)=D\langle z^2\rangle\).

So \(E(M)'/D'=\langle u_c\rangle\) and \(E(N)'/D'=\langle d\rangle\), and \(K_0\) lies in both \(L\)'s. In \(N/K_0\), a generator of the extra line differs from the element \(d=z^4\) by a central element of \(A\). Its square is \(i\), and its commutators with \(D\) and with \(z\), together with \(\Delta A\), land in \(\langle i\rangle\). Hence \(|L(N)/K_0|\le 2\).

The commutator \(\lambda(v,u)=[\tilde u,v]\bmod K_0\) is well defined because \(V\) fixes \(A\) and \((v-1)U=0\), so the value lies in \(A\). The lift \(x^{-1}x^v\) of \(u_v\) is inverted by \(v\), and its commutator with \(v\) is the inverse of its square. Exponent 2 in \(A\) identifies the two, so \(\lambda(v,u_v)=p(u_v)\). Polarising gives \(\lambda(b,u_c)=\lambda(c,u_b)=:\delta\), and \(\delta^t=\delta+p(u_c)\). Since \(t-1\) is invertible on \(p(U)\), the nonfixed component of \(\delta\) is \(p(u_b)+p(u_c)\). Commutators of \(U\)-lifts with \(z^2\) land in \(\Delta A\subseteq\langle i\rangle\) and are \(t\)-equivariant into a fixed line, hence trivial. A lift of \(u_c\) chosen in \(E(M)'\) therefore contributes both \(p(u_c)\) and \(\delta\) to \(L(M)/K_0\). The four elements \(0\), \(p(u_c)\), \(\delta_{\mathrm{fix}}+p(u_b)\) and their sum are distinct, because \(p(u_b)\) and \(p(u_c)\) are independent and a nonzero fixed component cannot cancel that. Thus \(|L(M)/K_0|\ge 4\).

\(K_0\le L(M)\) and \(K_0\le L(N)\), so equal orders of \(L\) would give equal indices over \(K_0\). They are  at least 4 and at most 2. Contradiction. This is an order comparison. It does not require \(K_0\) to be characteristic in \(M\) or in \(N\).

**Consequence.** Elementary \(Y\) forces \(d(D)=\dim Y\), because \(D^2\le D'=\Phi(D)\). Ranks at most 4 are impossible by the dimension count above. Rank 5 is Lemma 5b. So \(d(D)\ge 6\).

**Spot-check of the separation, not a proof of the universal claim.** On the chain models, which realise this \(Y\), an independent recomputation gives \(E(M)\) equal to the unique good coset closure, with both bad cosets squaring entirely outside \(M'\):

| chain | \(Y\) | \(|L(M)|,\|L(N)|\) | \(|R(M)|,\|R(N)|\) |
|---|---|---|---|
| 22 | \(C_2^5\) | 1, 1 | 1, 2 |
| 24 | \(C_2^5\) | 4, 1 | 4, 2 |
| 44 | \(C_2^5\) | 4, 1 | 4, 4 |

Chain 22 is the \(p=0\) branch (\(|R(N)|>|R(M)|\)). Chains 24 and 44 are the \(|L|\) branch. These agree with the draft's table and with `vrf2_chainL.out`, and they were recomputed here rather than copied. They are not witnesses: chain 22 has abelian \(D\), and chains 42 and 44 have no involution in \(N\setminus D\).

## What the verifier missed

1. **Step 3, \(E(M)=D\langle c\rangle\).** The text checks one element. The two nontrivial cosets outside \(D\langle c\rangle\) are unchecked. The calculation in §3 closes it, and GAP confirms it on all three chain models. The lemma stands; the written proof does not, until that paragraph is added. This is the only gap that a future citation of the draft alone would inherit.

2. **Lemma 3, \(DF<M\).** The text does not show \(F\not\le D\). Without that, \(F\setminus D\) may be empty and the faithfulness contradiction does not start. It follows from \(C_4\) not surjecting onto \(C_2^2\). The lemma stands.

3. **Step 1, dimensions.** "Indeed \(\dim T=3\), \(\dim U=2\)" uses that nonfixed summands are even-dimensional. Omitted, and true. This is also what kills elementary rank 4 before Lemma 5b.

4. **Rank-4 paragraph, wording only.** "Unipotence" is the wrong word. On the irreducible summand the commuting group is \(\mathbb F_4^\times\), whose 2-part is trivial. On a fixed \(C_2^2\) the Sylow 2-subgroup of \(\mathrm{GL}(2,2)\) has exponent 2, so \(\alpha^2=1\). The conclusion (the fixed summand has exponent at least 4, otherwise Lemma 5a applies) survives. The review already called this paragraph terse. It is safe to cite only with the exponent-2 clarification.

5. **Coverage, already partly disclosed.** The review's configuration harness did not finish at \(|D|=64\), and its single \(p=0\) hit is at \(|D|=32\), which cannot be a nonabelian group with \(Y\cong C_2^5\). The \(|L|\ge 4\) half is supported by the hand proof and by the chain models, not by an exhaustive configuration test. That does not refute the lemma. The \(|D|=128\) exclusion remains computational and conditional, as the review's issue 1 says; it was not rerun here.

Nothing in the stamped list is false. Lemma 5a's parity argument, which was not one of the three stamps, also survives: \(\mathbb F_2[C_3]\) is semisimple because \(s^2+s+1\) is coprime to \(s-1\) in characteristic 2, so doubles of the two mod-4 abelianisations have dimensions of opposite parity once the norm supplies \(d=0\) in \(Y/4Y\). The missing involution hypothesis in the statement is real, and it holds in every witness by the count in §3. The idempotent \((1+t+t^2)/3\) is a projection in characteristic 2 as well, because \(3=1\) and \((1+t+t^2)^2=1+t+t^2\). No division-by-3 failure.

## Safe to cite

- Lemma 2, including \(Z(M)\le D\) in this family. Not \(C_P(M)=Z(M)\), and not \(Z(P)\le D\).
- Lemma 3: no F1/F2 witness has abelian \(D\), given \(|M'|\ge 8\).
- Lemma 5b, with the coset paragraph of §3 included: no F1/F2 witness has \(Y\cong C_2^5\). Hence \(d(D)\ge 6\) when \(Y\) is elementary.
- None of the seven scored candidates is a witness. That rests on the review's evaluator rerun, which was not repeated here.

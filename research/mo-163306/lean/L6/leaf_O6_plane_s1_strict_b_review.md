# Adversarial review: `leaf_O6_plane_s1_strict` (attempt B)

**Verdict: accept for the claimed sub-branch closures.** The draft does **not**
close the named skeleton leaf: the four residual rows in §6 remain open, with
the stated sharpenings. The eliminations actually claimed in §§2–4 are proved.

## 1. Mechanical screen

I ran both GAP files left by the draft under GAP 4.16.1, without assertion
failure.

* `lean/L6/o6strict_b.g` printed:
  * `second-centre tests: [197,834,337,54,2,28,0,0]`;
  * the class-three control
    `[2048,3,64,64,128]`; and
  * `bottom action tests: [63,22,122,115,160648,2776]`.
* `lean/L6/o6strict_b_full.g` printed:
  * `full-row local checks: [21,28612,0,28612,0]`;
  * `UT4 nontrivial cut and transfer passed`; and
  * `index-two operator tests: [640,80]`.

As the draft says, these are local identity controls, not an exhaustive
small-group witness search. In particular the large count in the bottom
action script does not prove the corresponding global inclusion by itself.

## 2. Citation audit

The structural input is the accepted L5 draft and review for this same leaf,
principally L5 §§2.1, 5.1 and 5.4–5.6, together with the reviewed L3 O6
reductions and the F13 minimum-witness descent principle. These are proved
items available in this project and do not occur on the `CONTEXT.md`
do-not-cite list.

The draft does not use the disallowed H3.4/H4.3 items, the refuted c3 C8
argument, lift-independence of raw squares, or the refuted r12 statements.
The only occurrence of `D Z_2` is an inline proof of the full-centre estimate,
not a citation to an unproved centrality claim. Its second-centre
CD-coordinate step is justified by the accepted optimal pair
\(( (H_M\cap D)W,TW)\): this pair is optimal in \(D\), so its centralizer
coordinate contains \(Z(D)\), hence \(Z(D)\le TW\). Since \(W\) centralizes
\(D\), \(Z(D)\cap T\le Z(M)=U\), and \(Z(D)=S=UW\).

## 3. Second-centre obstruction

The proof in §2 is correct.

Put \(A=\Phi(D)\) and \(J=C_D([D,-] \bmod R)\). With the accepted binary facts
\(N'\le AW\) and \(A\cap S\le R\), one gets

\[
 Z_2(N)\cap D=J.
\]

The two inclusions use respectively \(D'\cap W\le R\) and
\(N'\le AW\) plus \(A\cap Z(D)\le R\). The latter follows from the CD
argument above. If \(tD\) is odd, no odd element lies in \(Z_2(N)\);
the accepted class-three binary profile puts \(t^2\in Z_2(N)\). Thus
\(Z_2(N)=J\langle t^2\rangle\). Every square centralizes \(Z_2(N)\), and
therefore
\[
|Z(Z_2(N))|=2|Z(J)|.
\]

Kernel isomorphism transports the second centre and its centre. The image of
\(Z_2(M)\) modulo \(D\) must be nontrivial by the displayed order equality.
It cannot be the whole plane: then \(M=DZ_2(M)\), every generator's square
and commutator needed for \(\Phi(M)\) lies in \(AU\), and the accepted
Frattini identities give the strict inequality
\[
|\Phi(M)|=|A(\Phi(N)\cap W)|<|\Phi(N)| .
\]
Hence the image is a line and \(Z_2(M)\cap D=J\). Since \(w\in Z(J)\) but
every exterior element of \(Z_2(M)\) moves \(w\), its centre lies properly in
\(Z(J)\), contradicting the transported order formula.

The hypotheses of this obstruction are supplied in the binary layer by the
L5 equalities \(A\cap\Lambda=A\cap R\), \(A\le H_M\), \(W\cap H_M=R\), and
the class-three square calculation. Consequently the entire
\([\Lambda:U]=2\) layer is eliminated in all four residual rows. This is a
real sub-branch closure.

## 4. Fixed-bottom functor

Section 3 defines \(E_X,V_X,J_X\) only from \(H_X,K_X,Z(X)\), so it is an
isomorphism-invariant rule. The kernel identities
\(E_{G_i}=E_NH_i\), \(V_{G_i}=V_N\cap B_i\), \(V_N=V_{G_i}W\) follow from
\(B=B_iW\), \(H_i\cap N=H\), and \(H_i\subseteq C_{G_i}(B_i)\). They imply
\(J_{G_i}=J_N\). Since \(V_M\ge\Lambda>U\), isomorphism gives \(J_M\ne1\);
the common-intrinsic-subgroup descent is therefore available exactly where
the text uses it.

The local test \(V_M=I,V_N\le IW\) is also valid. The equality of kernel
orders and \(I\cap W=R\) give \([I:I\cap V_N]=2\). An odd element of \(E_N\)
moves \(u\in U-R\), which gives \(I=(I\cap V_N)U\); writing \(I_*=
I\cap V_N\) then gives
\[
 [I,D]=[I_*,D]=[V_N,N].
\]
This subgroup is a nontrivial common intrinsic descent, so the claimed
contradiction is valid.

In the abelian-action calculations, \(B_D\le E_M\), the formulas
\(\Lambda,\Delta\le V_M\le T_0\), and the centralizer \(C_C(B_D)=T_0\)
are all justified. The centralizer step uses \(C_P(w)=N\) to put its input
in \(T\), followed by the accepted fixed-index bound in \(N\). The index-two
argument also correctly shows \(T\le E_N\) when \([N:E_N]=2\): the
operator on \(B\) is an involution, so it fixes its own commutator image;
the latter is fixed by all of \(N\), and is therefore in \(W\).

For the full self-centralizing slice \(H_M=C\), the proof of
\([C,B_D]\le R\), \(C_B(T)=IW\), and the odd/even alternatives is sound.
In the odd case the equal-order calculation gives
\[
 V_N=W\bigl(C_I(D_N)\cap C_I(h)\bigr),
\]
with the displayed intersection having index two in \(V_M\). If
\(D_M=D_N\), this yields \(J_M=J_N\); if the two index-two subgroups
of \(D\) are distinct, the listed fixed-value arguments put
\([I,D]\le R\). In the even case, \(V_N\cap I\le U\) contradicts the
kernel-order lower bound. Thus the whole
\[
H_M=C,\quad Q_M\text{ abelian},\quad n=2,\quad a=2,\quad k=1
\]
slice is eliminated. In particular the L5 \([M:C]=8\) residual is closed at
all orders, not only under the original order cap.

## 5. Full rows

For \(D=FL\), the inclusions \(T_0,B_0\le X\), \(T_0\cap B_0=I\), and
\([B_0:I]=k\) give \([X:I]\ge k^2\). Together with
\([T_0:I]=k\) and \(a\ge k\), this justifies the displayed order estimate
\[
|P|=64na^2[X:I]|I|/j\ge64nk^4|I|/j.
\]

If \(V_M=T_0\), the identity \(E_M=H_MB_D\) and kernel isomorphism give
\([N:E_N]=2k/j\). The claimed \(Z_M^0\ne Z_N^0\) is a valid descent
obstruction: the former contains \([C,B_D]\), and the latter contains the
common plane \(Z\); equality, or containment of the former in the latter,
would provide a common rule. The direct-product argument modulo \(H\) and
the two exterior lifts supplies (3) whenever \([C,B]\le R\) and
\([C,N]\le H\). This proves \(V_M<T_0\) for \(j=4\).

For \(j=2,k=4\), the two cases in §4 exhaust the location of \([C,B]\):
central values, or a nonzero value \(u'\in U-R\). In the first case the
group \(Q_N/Z(Q_N)\) has order at most four, hence the derived image is at
most order two, and the commutator character has a kernel of index at most
two. In the second case the action parity puts the exterior lifts in the
even coset and allows normalization into \(M\); then the inverse image of
\(E_N/H\) supplies the same index-two subgroup \(C_*\). The
fixed-index calculations correctly yield that \([B,t]\) centralizes all of
\(C\), then
\([C,t]\le H\), and finally \([C,B]\le R\). This puts the configuration
back into (3), a contradiction.

Thus:

* \(j=2,n=1,k=4\) is closed, sharpening S2-full to \(k\ge8\);
* \(j=4,n=1,k=8\) is closed, sharpening S4b-full to \(k\ge16\).

The resulting orders \(2^{21}\) and \(2^{23}\) follow from the L5 lower
bounds \(|U|\ge16\) and \(|R|\ge8\), respectively.

## 6. Status of the leaf

The named Lean theorem still has its intended `sorry`. The accepted
closures are strict refinements, not a complete proof. The remaining rows
are exactly:

* S2-full: \(j=2,n=1,I=U,8\le k\le a\);
* S2-partial: \(j=2,n\ge2,U\le I,1\le k\le a\);
* S4b-full: \(j=4,n=1,I=R,16\le k\le a,V_M<T_0\);
* S4b-partial: \(j=4,n\ge2,U\cap I=R,2\le k\le a\).

All four retain the draft's other necessary conditions, including the
negation of the new second-centre obstruction, \(J_M\ne J_N\), and the
stated fixed-bottom conditions.

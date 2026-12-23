# Review: `leaf_O3_II_na` (L3, cycle 2)

**Verdict: `accept` for the claimed split and closure of II.na.1.** The normal-intersection branch
is proved completely. The original leaf is not closed: II.na.2, where
\(D_0=D\cap f^{-1}(D)\) is not normal in \(P\), remains open.

## Mechanical screen

I ran the submitted `L3/o3IIna_lemma.g` unchanged, appending only a call to `O3Test`.
Using GAP 4.16.1:

* `O3Test(32,1,51)`: 32 configurations, 64 Case-II instances, `Xfail=0`, `I1fail=0`,
  64 normal \(D_0\), 0 normal instances with all three exterior directions, and 0
  non-normal instances.
* `O3Test(64,1,267)`: 264 configurations, 936 Case-II instances, `Xfail=0`, `I1fail=0`,
  936 normal \(D_0\), 0 normal instances with all three exterior directions, and 0
  non-normal instances.
* `O3Test(128,1,300)`: 72 configurations, 240 Case-II instances, `Xfail=0`, `I1fail=0`,
  240 normal \(D_0\), 0 normal instances with all three exterior directions, and 0
  non-normal instances.

The completed runs reproduce the draft's table. The script's universe is a superset of a
witness: it enforces the quotient and isomorphism shape, but not the CD path conditions.
Thus the zero failures are useful local checks, not a proof that II.na.2 is empty.

The screen directly checks Lemma 3 as \(X=[D,M]D^2\le D_*\), the “all involutions of \(M\)
lie in \(DD_*\)” consequence, and the Key Lemma's conclusion that normal \(D_0\) cannot
coexist with exterior involutions in all three overgroups.

## Sources and branch hypotheses

The statement matches `Skeleton.lean`'s `leaf_O3_II_na` and `CASETREE.md`'s middle-transport
branch. The only imported theorem in the closure is F4:
in a minimum witness, every \(G_v\setminus N\) contains an involution. F4 is marked
`CLOSED-VERIFIED` in `CASETREE.md`, sourced to c2/test2 H2.5 and c4/test1 H2.10, and the
supporting c3 H6 L0 argument is explicitly accepted by its referee. Its counting argument
and common-\(T\) descent are sound.

All remaining inputs are the witness quotients, the kernel isomorphism, minimality through
F4, and elementary subgroup calculations. No item on the `Do not cite` list is used.
The optional remark about O3.II.ab cites only the accepted O3.4–O3.7 facts in the L2 O3
review; it is not needed for the new closure.

## Structure and preliminary lemmas

Write \(D_*=f^{-1}(D)\), \(E=f(D)\), and \(N_2=D\langle t^2\rangle\).
Case II gives \(DE=N_2\). Transporting back gives \(DD_*=f^{-1}(N_2)\), of index two in
\(M\); it is therefore one of the three \(H_v\), denoted \(H_{v_0}\). Since
\([M:D]=[M:D_*]=4\), this also gives

\[
[D:D_0]=[D_*:D_0]=2,\qquad H_{v_0}/D_0\cong C_2^2.
\]

The two normal subgroups \(D,D_*\) of \(M\) yield \(D, D_*\), and hence the third subgroup
\(C\), as the three order-two subgroups of this quotient. These index calculations and
subgroup descriptions are complete.

### Lemma 1

Since \(M/D_*\cong N/D\cong C_4\), an element outside \(H_{v_0}=DD_*\) has order-four
image in this quotient. Its square is outside \(D_*\), while all squares of \(M\) lie in
\(D\), because \(M/D\) is elementary. Thus \(m_v^2\in D\setminus D_0\) for \(v\ne v_0\).
For \(m_{v_0}\in D_*\setminus D_0\), its square is in \(D_*\) and also in \(D\), hence in
\(D_0\).

Because \(D_0\triangleleft M\) and \(|D/D_0|=2\), \(D/D_0\) is central in \(M/D_0\).
Consequently, for \(d\in D\),
\((m d)^2\equiv m^2d^2\equiv m^2\pmod{D_0}\). Thus the square values used below do not
depend on the representative. All three parts are correct.

### Lemma 2

In \(P/D\cong C_4\times C_2^2\), the cosets \(tD,t^3D,tm_vD,t^3m_vD\) have order four
and cannot contain involutions. Hence the only possible involution cosets of \(N\) are
\(D,t^2D\), and the only possible exterior involution cosets of \(G_v\) are
\(m_vD,t^2m_vD\). This is exact.

### Lemma 3

The transport identity is
\[
f([D,M]D^2)=[E,N]E^2.
\]
Because \(N/D\) is cyclic, \([E,N]\le N'\le D\). Also \(E\le N_2\), whose quotient by \(D\)
has order two, so \(E^2\le D\). Therefore \(X=[D,M]D^2\le D_*\), and it is already
contained in \(D\), whence \(X\le D_0\).
It is normal in \(P\): both \(D,M\) are normal, and \(D^2\) is characteristic in \(D\).
The lemma is sound.

## Key Lemma: II.na.1

Assume \(D_0\triangleleft P\).

1. Since \(D\triangleleft P\) and \(D/D_0\) has order two, \(D/D_0\) is central in
   \(P/D_0\). Moreover \(P'\le D\) because \(P/D\) is abelian, so
   \([P,P']\le[D,P]\le D_0\). Thus \(P/D_0\) has class at most two.

2. In that class-two quotient,
   \[
   [t^2,y]=[t,y]^t[t,y]\equiv[t,y]^2\equiv1\pmod{D_0}.
   \]
   Hence \(t^2\) is central modulo \(D_0\). Also \(t^4\in D\). If \(s=t^2d\) with
   \(d\in D\), then \(s^2\equiv t^4d^2\equiv t^4\pmod{D_0}\), since \(D/D_0\) has
   exponent two. This verifies the draft's \(\sigma=t^4D_0\in D/D_0\).

3. Let \(\lambda:D\to\mathbf F_2\) have kernel \(D_0\). For
   \(x\in t^2m_vD\), the centrality just proved and Lemma 1 give
   \[
   \lambda(x^2)=\lambda(\sigma)+\lambda(m_v^2).
   \]
   Lemma 1 also gives \(\lambda(m_v^2)=1\) for \(v\ne v_0\) and value zero for
   \(v=v_0\).

4. If \(\lambda(\sigma)=0\), choose \(v_1\ne v_0\). Both \(m_{v_1}D\) and
   \(t^2m_{v_1}D\) have nontrivial square value, so both contain no involution. By
   Lemma 2, \(G_{v_1}\setminus N\) has no involution, contradicting F4.

5. If \(\lambda(\sigma)=1\), then \(t^2D\) has no involution. Lemma 2 therefore puts
   every involution of \(N\) in \(D\). Applying \(f^{-1}\) puts every involution of
   \(M\) in \(D_*\). In particular every involution of \(D\) lies in \(D_0\), so
   \(i(D)=i(D_0)\). Since \(f\) restricts to an isomorphism \(D_*\cong D\),
   \[
   i(D_*)=i(D)=i(D_0).
   \]
   As \(D_0\le D_*\), this proves \(D_*\setminus D_0\) has no involution.
   The third subgroup \(C\le H_{v_0}\) is disjoint from \(D_*\) away from \(D_0\);
   because all involutions of \(M\) lie in \(D_*\), \(C\setminus D_0\) has none.
   Thus
   \[
   m_{v_0}D=H_{v_0}\setminus D
   =(D_*\setminus D_0)\cup(C\setminus D_0)
   \]
   has no involution. The displayed square value is also one on
   \(t^2m_{v_0}D\). By Lemma 2, \(G_{v_0}\setminus N\) has no involution, again
   contradicting F4.

The contradiction covers both values of \(\lambda(\sigma)\), so II.na.1 is closed.

## Equivalent forms and residual

The equivalence
\[
D_0\triangleleft P\iff [D,t]\le D_0\iff [D,t]\le D_*
\]
is valid: modulo \(X=[D,M]D^2\), \(D\) is an elementary \(\mathbf F_2[\langle t\rangle]\)-module,
\(D_0/X\) is a hyperplane, and the unipotent action is trivial on the one-dimensional
quotient exactly when \((t-1)D\le D_0\). The alternatives (c)–(g) follow from this and
the normality/Frattini containments stated in the draft. They are useful sufficient tests
but do not remove the residual.

The reformulation of II.na.2 is reasonable but unproved. In particular the GAP evidence
only says that the non-normal branch was absent in the tested SmallGroups; it is not an
exhaustion of possible witness orders. Therefore the case
\(D_0\not\triangleleft P\), equivalently \([D,t]\not\le D_*\), remains an open
sub-branch.

## Disposition

Close `leaf_O3_II_na` only in the sub-branch \(D\cap f^{-1}(D)\triangleleft P\).
Record a new residual
`leaf_O3_II_na_non_normal_D0` with the same leaf hypotheses plus
\(\neg(D\cap f^{-1}(D)).\mathrm{Normal}\). No do-not-cite violation or error was found in
the claimed II.na.1 proof.

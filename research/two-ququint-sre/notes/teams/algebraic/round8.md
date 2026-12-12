# Algebraic team, round 8

**Verified unconditional lower bound: \(1/13\), unchanged.** There are three
exact exclusions: no cyclic Weyl SIC in dimension 25 can also be covariant
under the elementary-abelian Weyl group (even after unitary conjugacy);
no SIC in dimension 25 has a nontrivial involutive projective **unitary**
symmetry; and no elementary-abelian SIC fiducial is fixed by an order-three
projective unitary Clifford with a nonzero symplectic fixed subspace.
The last class has a quantitative bound, but none of these exclusions
cover an arbitrary state. No numerical optimization was used.

## 1. Audit of cyclic SICs, without assuming the full group is Clifford

[Scott–Grassl, §3](https://ar5iv.labs.arxiv.org/html/0910.5784) use the
cyclic displacement group with labels in \((\mathbb Z/d)^2\); the
[Scott follow-up](https://ar5iv.labs.arxiv.org/html/1703.03993) likewise
searches ordinary cyclic Weyl orbits. Their numerical searches alone
cannot certify the full symmetry groups. The following argument
applies to every **actual** cyclic Weyl SIC in dimension 25, regardless
of how its fiducial is specified, and does not assume that a
catalogue is exhaustive.

1. Write \(D=(\mathbb Z/25)^2\) for the projective cyclic displacement
   group, \(K=5D\), and \(G\) for the full projective unitary symmetry
   group of its SIC. The 625 SIC projectors have Hilbert–Schmidt Gram
   matrix with diagonal 1 and off-diagonal \(1/26\); it is positive
   definite, so they form an operator basis. A projective unitary
   fixing them all is scalar (it commutes with the operator basis).
   Thus \(G\) acts faithfully on the lines and is finite. \(D\)
   acts regularly, since its orbit has 625 lines.
2. Choose rephased displacements \(W_z\) satisfying
   \(W_zW_w=\eta^{[z,w]/2}W_{z+w}\) for \(\eta=e^{2\pi i/25}\), where
   \([z,w]=v u'-u v'\) for \(z=(u,v),w=(u',v')\) and \(1/2=13\bmod25\).
   This follows from \(ZX=\eta XZ\) and
   \(W_{u,v}=\eta^{uv/2}X^u Z^v\). For any projective unitary \(U\)
   normalizing \(D\), its action has the form
   \(U W_z U^\dagger=\chi(z) W_{Fz}\). Here \(F\) is an invertible
   matrix over \(\mathbb Z/25\) since it is an additive automorphism;
   preservation of the commutator \(\eta^{[z,w]}\) gives
   \(F\in\mathrm{SL}_2(\mathbb Z/25)\). Multiplying two such
   conjugation equations shows that \(\chi\) is a character.
   If \(F=I\), this character is induced by conjugation by a
   displacement, by nondegeneracy of the alternating pairing.
   After removing that displacement the unitary is scalar, because
   the 625 Weyls are an operator basis (distinct shifts and Fourier
   orthogonality).
3. Suppose \(U\) has projective order 5 and fixes a line of this SIC.
   If it normalizes \(D\), then \(F^5=I\). Modulo 5,
   \(N=F-I\) satisfies \(N^2=0\): \(F^5=I\) forces both eigenvalues
   to be 1 in characteristic 5, and Cayley–Hamilton applies.
   Thus \(N^2\) has entries divisible by 5 over \(\mathbb Z/25\).
   The binomial expansion gives \(0=F^5-I=5N\bmod25\)
   (the terms \(5N^4,10N^3,10N^2,N^5\) vanish). Therefore
   \(F=I+5M\) and \(\sum_{j=0}^4F^j=5I\bmod25\).
   Iterating the unitary conjugation five times gives
   \(\chi(5z)=1\). In particular \(U\) commutes, with no phase
   difference, with every \(W_k\), \(k\in K\).
4. The commuting \(W_k\), \(k\in K\), multiply without a phase.
   Each of their 25 characters occurs once: the character
   projection is \(25^{-1}\sum_{k\in K}\overline{\gamma(k)}W_k\),
   and its trace is 1 since only \(W_0\) has nonzero trace.
   Index the joint eigenbasis by \(x\in\mathbb F_5^2\) with the
   eigencharacters linear in \(x\). \(U\) is diagonal there, and
   after scalar rescaling its diagonal entries are \(\omega^{f(x)}\),
   with \(f:\mathbb F_5^2\to\mathbb F_5\). Each \(W_z\) translates
   \(x\) by \(h(z)\), since its commutators with \(K\) give the
   translating character. The kernel of \(z\mapsto h(z)\) is
   \(K\) (pairing against both generators of \(K\) tests divisibility
   of both entries by 5), so all translations occur. Since
   \(W_{Fz}\) is proportional to \(W_z W_{5Mz}\), applying the
   conjugation equation on basis vector \(x\) shows that
   \(\omega^{f(x+h(z))-f(x)}\) is a constant times the eigencharacter
   of \(W_{5Mz}\) at \(x\). Evaluating at \(x=0\) shows that the
   constant is also a fifth root. Thus both coordinate increments
   of \(f\) are affine-linear. To reconstruct \(f(a,b)\), first
   sum the first increment along \((j,0)\) for \(0\le j<a\), then
   the second increment along \((a,j)\) for \(0\le j<b\).
   The sums use \(a(a-1)/2\) and \(b(b-1)/2\) in \(\mathbb F_5\),
   so \(f\) is a polynomial of total degree at most two.
   It is nonconstant because \(U\) is projectively nontrivial.
   Every level has at most 10 points: for \(f-c\) of degree \(j\)
   in the second coordinate, the leading coefficient has degree
   at most \(2-j\) in the first coordinate. At its at most \(2-j\)
   zeros allow all five points; elsewhere allow at most \(j\)
   roots, giving a bound of 10.
5. For any SIC line, let \(p_x\) be its probabilities in the joint
   basis of \(K\). The Fourier coefficients are its expectations
   of \(W_k\), of squared modulus 1 at zero and \(1/26\) elsewhere
   by regularity and the SIC property. Parseval gives
   \(\sum_x p_x^2=(1+24/26)/25=1/13\), so any SIC vector has
   support at least 13 by Cauchy–Schwarz. A line fixed by \(U\)
   would lie in one of the level spaces from step 4, with support
   at most 10. Thus the stabilizer in \(N_G(D)\) of any line
   has no order-five element.
6. The normalizer contains transitive \(D\), so its order is
   \(625\) times the order of a line stabilizer. By Cauchy's
   theorem and step 5, its 5-part is exactly 625. For completeness,
   a proper subgroup \(H\) of a finite 5-group \(P\) has
   \(N_P(H)>H\): let \(H\) act on \(P/H\) by left multiplication.
   The number of fixed cosets is \([N_P(H):H]\), congruent to
   \([P:H]=0\bmod5\) because all other orbit sizes are multiples
   of 5. Taking \(P\) to be a Sylow subgroup containing \(D\)
   now gives \(P=D\). Any other order-625 subgroup of \(G\)
   is therefore conjugate to \(D\) by Sylow's theorem. A group
   of exponent 5 cannot be conjugate to \(D\), which contains
   order-25 elements. This last step compares *all* regular
   subgroup candidates of the required order, not just the
   two named Weyl representations.

## 2. Even projective order and a rational eliminant

There is an independent proof for arbitrary unitary symmetries
of any dimension-25 SIC. Write \(P_j\) for its projectors. As
the \(P_j\) are an operator basis, the equalities
\(\operatorname{tr}((\sum_i P_i)P_j)=1+624/26=25\) imply
\(\sum_i P_i=25I\). Suppose a nontrivial projective involution
preserves the SIC. Rescale its representative \(U\) to
\(U^2=I\). Then \(U\) is Hermitian and \(\operatorname{tr}U\)
is an odd integer (there are 25 eigenvalues in \(\{1,-1\}\)).
For each fixed line \(\operatorname{tr}(UP_j)=\pm1\); for each
nonfixed line this real expectation is \(\pm1/\sqrt{26}\).
Summing all expectations gives \(25\operatorname{tr}U\).
By irrationality of \(\sqrt{26}\), the nonfixed signs sum to
zero, so \(25|\operatorname{tr}U|\) is at most the number
of fixed lines. Conjugation by \(U\) permutes the operator
basis \(P_j\), hence its trace is exactly that fixed count.
In an eigenbasis of \(U\) its trace is
\(|\operatorname{tr}U|^2\). Thus
\(|\operatorname{tr}U|\ge25\), which forces \(U\) scalar.
This excludes every nontrivial even-order projective unitary
symmetry by taking its involutive power. It does not concern
antiunitaries.

Here is also an exact polynomial elimination of the parity
subsystem of the elementary-abelian SIC equations. For an
order-two projective Clifford, its linear symplectic action
\(F\) is an involution, nontrivial since a Clifford with trivial
linear action is a displacement projectively. The latter
kernel statement follows from the same phase-character argument
as in §1, over \(\mathbb F_5\). Write the conjugation action as
\(W_z\mapsto\omega^{\ell(z)}W_{Fz}\) with \(\ell\) linear;
its square gives \(\ell((I+F)z)=0\). On the \(+1\) space
\(\ell=0\), and on the \(-1\) space \(I-F\) is invertible,
so conjugation by a displacement cancels \(\ell\) by the
nondegenerate pairing. The two eigenspaces are orthogonal for
that pairing, and both are nondegenerate. Choose their respective
symplectic bases. Such a change is implemented by a unitary
because it permutes the Weyl basis preserving multiplication
and adjoint, giving a matrix \(*\)-automorphism (images of
matrix units in an adapted orthonormal basis are matrix units).
In the resulting tensor coordinates \(U\) is parity \(J\)
on the \(-1\) factor, identity on the other, up to scalar.
The factor dimension \(d\) is 5 or 25. Parity sends
\(|x\rangle\) to \(|-x\rangle\) and conjugates \(W_z\)
to \(W_{-z}\), which characterizes the implementer up to scalar.

An eigenstate of this parity has reduced density \(\rho\) on
the inverted factor with \(\operatorname{tr}(\rho J)=\epsilon\)
for \(\epsilon\in\{1,-1\}\), and \(J\rho J=\rho\).
Consequently \(c_z=\operatorname{tr}(\rho W_z)\) is real and
\(c_z=c_{-z}\); at an exact zero of the notebook's full
product-column residual, \(c_z^2=1/26\) for each nonzero
label on that factor. Summing the modulations in the rephased Weyls
gives \(\sum_z W_z=dJ\): the character sum for a fixed shift \(u\)
sets \(x+u/2=0\) and sends \(x\) to \(-x\).
Thus \(S=\sum_{z\ne0}c_z=\epsilon d-1\). There are
\(m=(d^2-1)/2\) independent opposite pairs. Each value on
a pair is \(+1/\sqrt{26}\) or \(-1/\sqrt{26}\); hence
\(S^2=4k^2/26\) for
\(k=0,2,\ldots,m\) (both values of \(m\) are even).
This is an eliminant in the single rational variable \(Y=S^2\):
\[
  \prod_{k=0,2,\ldots,m}(26Y-4k^2)=0,\qquad Y=(\epsilon d-1)^2.
\]
These univariate polynomials generate the unit ideal over
\(\mathbb Q\), since substituting the second equation leaves a
nonzero integer: vanishing of any factor would make \(\sqrt{26}\)
rational. This is both an exact case proof and a Euclidean
elimination certificate for the compressed subsystem; it is
not a Gröbner basis for the unspecialized amplitude ideal.
The replay verifies all four remainders are nonzero.

## 3. Order-three class with a fixed plane

Let a nontrivial order-three projective Clifford fix the state
line, and write its action on the Weyls as
\(W_z\mapsto \omega^{\ell(z)}W_{Fz}\). Its symplectic matrix
\(F\) satisfies \(F^3=I\) and is not \(I\), by the kernel
calculation above. The projection
\((I+F+F^2)/3\) gives an orthogonal decomposition into its
fixed space and \(\operatorname{im}(I-F)\) (orthogonality follows
from invariance of the alternating pairing). Each summand is
nondegenerate. The cube condition forces \(\ell\) to vanish
on the fixed space, and \(I-F\) is invertible on the other
summand, so a displacement cancels \(\ell\).
If the fixed space is nonzero it must have dimension two.
In coordinates adapted to the two symplectic planes, the
unitary is \(I\otimes U_2\) up to a phase. Choose \(U_2^3=I\).
Its conjugation permutes the single-ququint Weyl basis and
has only the identity basis vector fixed. Thus
\(|\operatorname{tr}U_2|^2=1\). If \(m_i\) are the multiplicities
of the three cube roots, then \(\sum_i m_i=5\) and
\(\left|\sum_i m_i e^{2\pi i i/3}\right|^2
=(3\sum_i m_i^2-25)/2=1\), so the multiplicities are
\(1,2,2\) in some order. The state belongs to the tensor
product of the first factor with one such eigenspace.
Consequently its first marginal has rank at most two and
purity at least \(1/2\) (Cauchy–Schwarz on its eigenvalues).
But on an elementary SIC, single-factor Weyl Parseval gives
purity \((1+24/26)/5=5/13<1/2\). This is a contradiction.

In fact, for states in this symmetry class the 24
nonidentity Weyls on the first factor have
\(\sum(q-1/26)\ge 5/2-1-24/26=15/26\).
Cauchy–Schwarz on these 24 residuals, and the global identity
\(P-1/13=\sum_{z\ne0}(q(z)-1/26)^2/25\), prove the
**restricted** bound \(P\ge 1/13+3/5408\).

## 4. Fixed-point-free order three: exact negative screen

Tested the position-permutation representative
\(A(a,b)=(-b,a-b)\), acting on Weyl labels as
\((u,v)\mapsto(Au,A^{-\top}v)\). It has order three and no
nonzero fixed labels. For the trivial amplitude eigenmode it
has an origin and eight length-three cycles; for either
nontrivial mode the origin must vanish. Enumerate the
quartic equations of the notebook's full unweighted
product-column Gram target (13 diagonal and 156 ordered
off-diagonal entries), with \(\|\psi\|^4=1\). In the
symmetry coordinates, each \(\psi(A^j x)\) is the orbit
variable times a cube root to the power \(j\), with the
inverse power for its conjugate. Complexify by treating the
variables and their conjugates independently, then free the
distinct bihomogeneous quartic monomials. The resulting
linear systems over \(\mathbb Q\) and
\(\mathbb Q(e^{2\pi i/3})\) each have rank 57 and are
consistent; an exact RREF solution is checked by substitution
into every original row. Conjugation of the field handles
the other nontrivial eigenmode. Thus no contradiction comes
from scalar linear combinations of these quartic rows with
the quartic normalization alone. The witness need not
factor into amplitude products. Neither this representative
nor all fixed-point-free classes are excluded.

Replay from the research directory:
`py -m analysis.team_algebraic_r8_exact`.
The script and output are saved as `analysis/team_algebraic_r8_exact.py`
and `analysis/team_algebraic_r8_exact.out`.

## 5. Next step and scope

Most immediate: test amplitude-product consistency at higher
degree for the fixed-point-free order-three representative
(8 or 9 complex amplitude parameters), starting with
degree-six multiplication by bidegree \((1,1)\) and the
quadratic normalization. Any modular indication should be
lifted and checked as an exact rational or cyclotomic
coefficient identity; quartic-span consistency is not a reason
to abandon the nonlinear system. Even excluding all symmetries
would not prove that an arbitrary elementary Weyl SIC cannot
exist: no Zauner assumption was justified for that group.
The unconditional bound remains \(1/13\) by Weyl Parseval and
Cauchy–Schwarz on the 624 nonidentity coefficients.

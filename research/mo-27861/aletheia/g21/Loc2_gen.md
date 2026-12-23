# Loc2 — the Sato/González-Sánchez–Jaikin-Zapirain family is not a \(p\)-group tower seed

## Claim

Let \(\mathfrak s=\langle e,f,h\rangle\) be the split \(sl_2(\mathbf Q)\) in
Sato's 41-dimensional \(\mathbf Q\)-Lie algebra
\[
  M=\mathfrak s\ltimes N
\]
with non-zero centre \(\langle x_5\rangle\), whose radical \(N\) has basis
\(x_1,\ldots,x_{38}\), multiplication table as in T. Sato, “The derivations
of the Lie algebras”, Tôhoku Math. J. 23 (1971), 21–36, §4, and
\(\operatorname {Der}_{\mathbf Q}M=\operatorname {ad}M\).

For every odd prime \(p\) there is a \(\theta\)-stable uniform
\(\mathbf Z_p\)-Lie lattice \(L_p\subset M_{\mathbf Q_p}\), and a
uniform pro-\(p\) group \(U_p=\exp L_p\), with the following properties:

1. for \(G_{p,i}=U_p/U_p^{p^i}\), \(|G_{p,i}|=p^{41i}\), and
   \[
     \frac{|\operatorname{Aut}G_{p,i}|}{|G_{p,i}|}\longrightarrow0;
   \]
   in particular \(|\operatorname{Aut}G_{p,i}|<|G_{p,i}|\) for all
   sufficiently large \(i\);
2. \(\operatorname{Aut}G_{p,i}\) is **never a \(p\)-group**; it contains an
   automorphism \(\theta\) whose order is exactly divisible by \(2\), for
   every \(i\ge1\).

Consequently these natural González-Sánchez–Jaikin-Zapirain shrinking
groups are not members of an odd-prime automorphism cycle, even though
they provide a strict order-decreasing first edge.  Any constructive
search for leaf \(L_{\rm odd}\) using the Sato family must additionally
destroy the order-two action on the radical; with the Sato semisimple
part retained, that is impossible.

## Proof

We use Lie brackets \([x,y]_{\rm Lie}\) as in Sato.  His table gives a
perfect algebra \(M=[M,M]\), has \(\dim M=41\), and has
\(\dim Z(M)=1\).  The last assertion and Sato's Proposition 10 give
\(\operatorname{Der}_{\mathbf Q}M=\operatorname{ad}M\); this is also
Propositions 3.1–3.2 in J. González-Sánchez and A. Jaikin-Zapirain,
“Finite \(p\)-groups with small automorphism group”, Forum Math. Sigma 3
(2015), e13, arXiv:1406.5772.

The formula
\[
\begin{aligned}
 \theta(h)&=-h,&\theta(e)&=-f,&\theta(f)&=-e,\\
 \theta(x_1)&=-x_2,&\theta(x_2)&=x_1,&
 \theta(x_3)&=-x_4,&\theta(x_4)&=x_3
\end{aligned} \tag{1}
\]
determines a unique linear endomorphism of \(M\), since
\(x_1,x_2,x_3,x_4\) generate \(N\).  The entries of Sato's table show
directly that (1) respects every displayed bracket.  Thus \(\theta\) is a
Lie automorphism.  It satisfies
\[
 \theta^2|_{\mathfrak s}=1,\qquad
 \theta^2|_N=-1,\qquad \theta^4=1. \tag{2}
\]
The direct table check in `Loc2_check3.g` below also verifies (2).

For the lattice, start with any full \(\mathbf Z_p\)-lattice
\(A_0\subset M_{\mathbf Q_p}\).  Put
\[
 A=A_0+\theta(A_0)+\theta^2(A_0)+\theta^3(A_0).
\]
This is a full \(\theta\)-stable \(\mathbf Z_p\)-lattice.  It is finitely
generated, so some \(s\ge0\) satisfies
\[
   [p^sA,p^sA]\subset 2p\,(p^sA).
\]
Indeed \(p^s[A,A]\subset2pA\) for all sufficiently large \(s\).  Hence
\(L_p=p^sA\) is a uniform \(\mathbf Z_p\)-Lie lattice and is
\(\theta\)-stable.  Lazard's correspondence therefore gives a uniform
pro-\(p\) group \(U_p=\exp L_p\).  We have
\(\dim_{\mathbf Q_p}\log U_p=41\), and, because \(L_p\) is uniform,
\[
 |G_{p,i}|=|L_p/p^iL_p|=p^{41i}. \tag{3}
\]

The proof in González-Sánchez–Jaikin-Zapirain applies to this scaled,
uniform lattice without change.  More explicitly, their Propositions
2.4 and 2.6 give a constant \(D_p\) such that
\[
 |\operatorname{Aut}G_{p,i}:\operatorname{Inn}G_{p,i}|\le D_p.
\]
The centre of \(M_{\mathbf Q_p}\) has dimension one, and
\[
 |\operatorname{Inn}G_{p,i}|\le
 p^{(41-1)i}=p^{40i}.
\]
Using (3),
\[
 \frac{|\operatorname{Aut}G_{p,i}|}{|G_{p,i}|}
 \le \frac{D_p}{p^i}\xrightarrow[i\to\infty]{}0. \tag{4}
\]
This proves the first assertion, and is the argument of §§2–3 and
Corollary 3.4 of the cited paper, not merely an asymptotic heuristic.

Finally \(\theta\) preserves \(L_p\), so it preserves \(p^iL_p\) and
induces an automorphism \(\bar\theta_i\) of \(G_{p,i}\).  By (2),
\(\bar\theta_i^4=1\).  If \(\bar\theta_i^2=1\), then \(a\equiv-a\bmod
p^iL_p\) for every \(a\in L_p\cap N_{\mathbf Q_p}\).  Since
\(N_{\mathbf Q_p}\) has positive \(\mathbf Q_p\)-dimension and \(2\) is a
unit for odd \(p\), this would force every element of the corresponding
rank nonzero lattice to lie in \(p^iL_p\), impossible for \(i\ge1\).
Thus \(\bar\theta_i^2\ne1\), so \(\bar\theta_i\) has order four, or an
order-two power \(\bar\theta_i^2\).  In either case
\(\operatorname{Aut}G_{p,i}\) contains a nontrivial \(2\)-element and is
not a \(p\)-group.  This completes the proof.

## Computational checks

All scripts and transcripts are in
`C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\aletheia\g21`.
Every GAP invocation used the requested 900-second `timeout`.

* `Loc2_check1.g`/`Loc2_check1.out` transcribes the entire Sato
  multiplication table, checks all Jacobi triples for the 38-dimensional
  radical and the 41-dimensional semidirect sum (both `0` failures), and
  constructs the first explicitly nonabelian class-two truncations of
  the plainly scaled lattice: order \(3^{123}\) at \(p=3\) and
  \(5^{164}\) at \(p=5\).  Both have a 41-dimensional root layer and a
  PC presentation with respectively 123 and 164 generators.
* `Loc2_check3.g`/`Loc2_check3.out` verifies (1), the Lie homomorphism
  equation on all \(41^2\) pairs, and lifts the resulting order-four map
  by the class-two BCH correspondence to the explicit \(3\)-group.
  GAP reports `maphom=true`, `injective=true`,
  `fourth-power?=true`, and `square-nontrivial?=true`.  Thus the first
  explicit truncation itself has a non-\(3\)-power automorphism.
* `Loc2_check2.g`/`Loc2_check2.out` attempted exact
  `AutomorphismGroupPGroup` on the \(3^{123}\) example.  GAP 4.16.1's
  `PCover` failed at
  `Collector not large enough to define generators for the next class`
  before returning an automorphism order.  Therefore no false exact
  finite “gain” is claimed: the strict-gain assertion is supplied by the
  cited theorem and (4), while the computationally checked statement is
  the strong obstruction that prevents the seed from being an odd
  \(p\)-tower member.

## Relevance

Cycle 1's verified `Loc` lemma requires every odd-prime tower member to
have \(p\)-group automorphism group (its incoming successor is the
preceding member's full automorphism group).  The González-Sánchez–
Jaikin-Zapirain family does give arbitrarily strong order drops, but the
Sato semisimple part supplies an unavoidable finite Weyl automorphism of
order four.  Thus the usual small-automorphism family fails the sharper
necessary condition, not merely because its dimensions are large.  A
counterexample search must use an all-inner-derivation Lie algebra whose
finite quotients also have no nontrivial prime-to-\(p\) Lie-lattice
automorphism, or use a construction outside this Lazard family.

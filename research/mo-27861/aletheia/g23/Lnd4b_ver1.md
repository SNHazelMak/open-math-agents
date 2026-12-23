# Lnd4b — verifier report 1 (independent)

**Verdict: correct.** No fatal or serious gap. Two points need a sentence
of extra justification (fixable/minor), plus cosmetic wording.

## Step-by-step audit

* **§1, formula (1).** Checked by hand. If Δ(x) ∈ H⁺ then x ∈ N, and
  Δ([x,y₁,…,y_k]) = 1 gives [x,y₁,…,y_k] ∈ C ≤ Z(P). So x ∈ Z_{k+1}(P)
  and W ≤ H. Also C ≤ W and Δ(N) ∩ H⁺ = Δ(W), so
  |Δ(N)H⁺/H⁺| = |N:W|. Then |N⁺/H⁺| = |M|[H:W][N⁺:Δ(N)H⁺]. The
  argument for M ∩ Z(D) = 1 is correct.
* **(5)–(6).** W = H is exactly the statement Δ(H) ≤ H⁺, so the map
  D → D⁺ is well defined and injective. Surjectivity follows from
  P⁺ = Δ(P)N⁺ = Δ(P)H⁺. In the change of base, injectivity uses
  M ∩ Z(D) = 1. The commutator identity [(1,f),Δ(x)] = Δ(f(x)x⁻¹)
  gives H⁺ ⊆ T_D(P). Both quotient maps agree on Δ(P)H⁺, so the
  kernel of T_D(P) → D is H⁺. All correct.
* **(7)–(9).** I checked these points:
  * Δ(L) is normal in P⁺.
  * The "hypercentral-by-nilpotent ⇒ nilpotent" step holds.
  * On periodic orbits, L ∩ C = 1, and therefore L ∩ H = 1 by the
    normal-subgroup argument.
  * |D ×_B U| = |P|.
  * T_D(P) → T_B(U) is surjective, and its kernel is Δ(L).

  All correct.
* **Application of Lnd3b** (verified claim, g22). This is applied to
  U → B with d_p(B) = d_p(D) ≥ 2. ker σ ≅ H is nilpotent, so a
  nontrivial H_p meets Z(U). The local decomposition of T_B(U) by
  Sylow subgroups is correct, and so is the cyclic/graph description.
  This gives U ≅ B × H over B and P ≅ D × H over D. See finding 1 for
  the relabelling issue.
* **§3.**
  * The extension α × id lies in N⁺. Via (6) it gives α = c_d with
    d ∈ M.
  * The diagonal D → T_Q(D) is an isomorphism.
  * The cocycle automorphism x ↦ u(ρx)x is a homomorphism (I checked
    the identity). It fixes M pointwise, so it is c_m with
    m ∈ Z(M). Hence H¹ = 0.
  * The formulas in (4) follow, using M ∩ Z_∞(D) = 1.
* **(10).** Every automorphism of D × H over D has the form
  (d,h) ↦ (d, u(d)θ(h)) with u : D → Z(H). This is correct, and the
  decomposition into Sylow factors is correct.
* **Bullets of §4.** All three are correct:
  1. If p | |A|: β fixes the central elements of order p. The
     displacement x ↦ z_x is a homomorphism into Z(X), so β^ℓ = 1
     forces β = 1.
  2. If X is nonabelian with p ∤ |A|: the shift x ↦ x z^{χ(x)} is an
     automorphism of order p. Using χ∘β⁻¹ = χ gives β(z) = z.
  3. If X is abelian and noncyclic: the two shears do not commute,
     because ιπ ≠ 0. For odd p, inversion on V does not commute with
     the shear. For p = 2, the conjugated shift has displacement set
     {1, β(z)}, so β fixes all involutions.

  The largest-prime argument is correct: only Aut(C_{q^b}) with
  q > p can feed p, and |Aut(C_{p^a})|_p = p^{a−1} strictly decreases.
  The odd e = 1 case (an involutory automorphism of F_A(X) when the
  module is nontrivial) is correct. The p = 2, e = 1 case correctly
  invokes Ltw3 (verified correct, g22). Its hypotheses are: A has
  even order, a cyclic Sylow 2-subgroup (since e = 1), and a periodic
  F_A-orbit of 2-groups (by prime separation).
* **§5.** I checked:
  * The equivariant endomorphisms are aI + bJ, which acts as a scalar
    on V.
  * The cocycle computation u′(g)_{gi} = w_{gi} + w_i.
  * The parity argument that forces λ = 0.

  Independently, Shapiro's lemma gives H¹(A₅, F₂⁵) = Hom(A₄, F₂) = 0.
  Since E = V ⊕ ⟨1⟩, this implies H¹(A₅, V) = 0. Similarly
  H¹(S₃, F₂³) = Hom(C₂, F₂) = H¹(S₃, F₂), so H¹(S₃, V) = 0. The
  coinvariant argument is correct, and so is the successor formula
  D × F_{D^ab}(X), including the section that centralizes the kernel.
  The converse over A₅ holds, using D^ab = 1 and the fact that X is
  recovered as the relative hypercentre.

## Findings

1. **(fixable, minor)** Lnd3b is stated for a return "up to
   isomorphism over Q". In (9), a return of U is only up to an
   automorphism λ of B (here inner, induced by M). The text says only
   that m_p is invariant under isomorphism. The missing sentence is
   T_B(U, λσ) = relabelling by λ of T_B(U, σ), since
   (b,f) ↦ (λ⁻¹b, f). Together with the invariance of |V|, m_p and d
   under relabelling, this makes the chain of inequalities in Lnd3b
   go through. This is true and easy, but it should be stated.
2. **(cosmetic)** §4, odd e = 1: the contradiction is with bullet 1
   (F_A(Y) is a p-group when p | |A|), not with "prime separation" as
   such.
3. **(cosmetic)** §4, bullet 2: "taking χ = 1 in additive notation"
   should say "evaluating at x with χ(x) = 1, using χ∘β⁻¹ = χ".
4. **(cosmetic)** The well-definedness of D → D⁺ in (5) uses
   Δ(H) ≤ H⁺, i.e. W = H. This is implicit, and worth one clause.
5. **(remark)** The "iff" over A₅ reduces the problem to ordinary
   p-group towers. It does not produce an example. The claim says
   this correctly.

## Computations (all mine, GAP 4.16.1; time-limited; files `Lnd4b_v1*`)

* **`Lnd4b_v1lib.g`** is my own successor construction. It does not
  use U2_lib. It builds the group generated by Δ(P) and the relative
  automorphisms R, which are computed as the kernel of the action of
  Stab_{Aut P}(N) on the elements of Q. On **every** edge it asserts
  the following, and raises an error otherwise:
  * the successor order is |Q||R|;
  * ker pr = R and ker Δ = N ∩ Z(P);
  * W ≤ H;
  * **formula (1)**.
* **Exhaustive edge scan.** The scan covers every SmallGroup P and
  every normal subgroup N for orders 1–31, 33–53, 65–79, 81–95 and
  97–127, and partially for orders 32, 54, 80 and 96. That is about
  9,000 covers (`Lnd4b_v1_{a,b,d,e,g,i}.out`). Results:
  * Formula (1) never failed.
  * I looked for periodic covers under the *weaker* criterion of
    return as a pair, (P⁺,N⁺) ≅ (P,N), with period 1 or 2. The period-2
    search only followed successors of order ≤ 600 (≤ 200 in the later
    runs). It found 485 fixed covers, including N = 1. About 180 have
    nontrivial H, for example H = C₂ with e = 1, and H = D₈ with
    e = 0 at 2 (e.g. C₃×D₈, C₅×D₈, C₁₁×D₈, C₁₃×D₈).
    No period-2 orbit was found.
  * For every periodic cover the following predictions held, with
    **0 failures**: M ∩ Z(D) = 1; H is nilpotent; H is a direct factor
    of P with a normal complement that centralizes H; the table in
    (3); C = Z(H); |Z(N)| = |Z(M)||Z(H)|; rigidity
    |Aut_Q(D)| = |M|; and |H⁺| = |Hom(A,Z(H))|·|Aut H|.
* **§5 families (`Lnd4b_v1_f`).**
  * Rigidity was confirmed for S₄ → S₃, 2⁴:A₅ → A₅ and S₃×S₃ → S₃×S₃.
  * For X nilpotent with |X| ≤ 16 (≤ 8 for 2⁴:A₅), the successor of
    D × X had order exactly |D|·|Hom(D^ab,Z(X))|·|Aut X| in every
    case.
  * The fixed X were exactly: {1, C₂} over S₄/S₃ (e = 1); {1, D₈} over
    2⁴:A₅ (e = 0); and {1} over S₃×S₃ (e = 2). This is what (3)
    predicts.
  * The "FAIL hyper" lines in that log are a defect in my own test,
    not in the claim. When Aut X is not nilpotent, F_A(X) is not
    hypercentral, so H⁺ ≠ F_A(X). The claim only asserts H⁺ = F_A(H)
    on periodic orbits.
* **Author's check.** `Lnd4b_check1.g` was rerun and gave identical
  output ending `Lnd4b CHECK1 PASS` (`Lnd4b_v1_rerun_check1.out`).
* **Screen.** The screen passed and the one-off mutant was rejected.
  This is consistent with the exhaustive check of (1) above.


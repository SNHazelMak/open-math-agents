# U1 — verifier report 1 (independent)

**Verdict: correct.** Every step of §§1–8 was re-derived by hand; no gap
found beyond cosmetic points. Independent GAP checks and a brute-force check
of the §8 counting found no counterexample.

## Step-by-step audit (summary)

* §1: Z(M⋊B)=M^B×(Z(B)∩C_B(M)) ✓. The displacement f of ρ∈W is a central
  homomorphism killing Z[m]; the displacement of ρ² is f²·(f∘f), and induction gives
  |ρ| ≤ exp f(G) ✓. If E ≤ m then |M| ≥ |Z| and |H|/|G| = |M||Out G|/|Z|; the
  product round the cycle forces Out=1. The automorphism v↦v w^{λ(v)} is
  well defined because w∈W⊂Z(H), and it is not inner ✓. Abelian with trivial
  Aut forces C₂, giving a constant sequence ✓. So E>m, exp W=E, 1≤c<r, and
  every member is nonabelian ✓.
* §2: j_z is an injective endomorphism, since 1+π(z) is a unit ✓. Commuting
  with j_z gives f(z)=z^c with c even ✓. The repeated-squaring exponent
  ∏(1+(1+c)^{2^i}) is divisible by 2^j ✓. 4|d (else α^{E/2}=1, using E≥4) ✓.
  h^c=f^d gives 4|c ✓. Involutions give f²=1 ✓. (3): K contains Inn G, α and all
  j_z, because π kills Z[m] ✓. Involutions in C satisfy E/2 | c, hence m | c,
  hence they lie in K ✓.
* §3: N∩Z(X)=U₀ and C∩Z(X)=W₀. The involution test gives N∩βN = N∩βC = 1 ✓.
  δ is C-equivariant and δ(N) centralises N ✓. The shear has s^k(v)=vδ(v)^k,
  so s^m=1 and s(u)=uw ✓.
* §4: in the trivial case, m=2 gives Y=C₂²×B, whose Aut has an element of
  order 3 ✓. τ=x↦x u^{λ} lies in W and its displacement takes the value
  u∉Z(X)^m, so τ is not an m-th power (fact 2) ✓.
  In the nontrivial case, (2) was checked for the identity and the swap ✓. The
  shift t has [t,b]=ρ^{χ(b)}, because displacements in S_X that kill S_X add
  under composition ✓. Uniqueness: ψ(M)=0, a witness for w is v·b with
  b∈W central, and v∈{u,uw} ✓. The final shift moves s (with s^m=1), so by
  fact 2 it is not an m-th power ✓.
* §5: Y/L embeds in Hom(S/D,D/D₂) ✓. W[2]=S_Y∩Z(Y)^m because c(W)=0 ✓.
  This forces g to be an automorphism ✓. δ(S) lies in C, so its involutions
  lie in K by (3) ✓. q is a B-intertwiner (q∘b = g(b)∘q), and pβ(M) ≤ C_B(S) ✓. So L is characteristic ✓.
* §6: a mover of u_M exists because c(T)=1 makes S_Y^{Aut Y} one-dimensional ✓.
  Rerunning §3 in Y gives C_B(K) ≤ K, and hence transport on all of M ✓.
  The determinant over Z/4 is invariant, and ι inverting N gives det −1 when
  |U₀|≥4 ✓.
  Coinvariants: with D=J, every mover agrees modulo D₂ with its shear,
  because g₀|_J=β|_J and β^{-1}(j)≡j mod D₂ ✓. A cyclic H would have
  dim coker(b−1) = dim ker(b−1) = 1 ✓.
  Stabiliser lift: p₀βs^{-1}=g₀p₀ was checked on both factors. γ̂ agrees
  with γ on S_X because J is characteristic ✓.
  The stabiliser is proper because N is noncyclic while N^C is cyclic ✓.
  The module coinvariant count was checked in both cases (|U₀|=m and |U₀|<m) ✓.
* §7: λ is the reduction mod 2 of π for G=Y, and it kills involutions because
  E≥4 ✓. θ and λ are independent ✓. δ_θ(u) and δ_λ(u) span W'[2] ✓.
  D=W'[2], and the shears of order 2 generate the image on S_T/D₂. Then §5,
  applied at T→P_{i+3}→P_{i+4}, gives c_{i+4}≥2 ✓.
* §8: the unit-assignment argument works ✓. For n≥2 the two sources of a
  unit are distinct ✓. h+j≥2a+3b gives 2h+5j≥2(h+j)≥4a+6b≥3a+6b ✓.

## Findings

1. (cosmetic) §3: injectivity of δ needs N∩β^{-1}(N)=1, not N∩β(N)=1. This
   is the same argument, since β^{-1} also moves u (β^{-1}(u)=uw).
2. (cosmetic) §6 "Extra generator": the claim that the movers generate B
   needs at least one mover. That holds because S^B ⊂ J. The text says this,
   but only implicitly.
3. (cosmetic) §8: the step from h+j≥2a+3b to 2h+5j≥3(a+2b) is left to the
   reader. It is immediate, because 2(h+j) ≥ 4a+6b.
4. (cosmetic) The claim "m>2" in the trivial-action case is an orbit-level
   statement (Aut Y would not be a 2-group), not a local one. My local GAP
   test flags it on 4 inputs of order 128 with m=2 (SmallGroup(128,46),
   (128,54), (128,62) and (128,70)), where Y=C₂²×Aut X. These are not
   counterexamples, and c(Y)≥3 still held there.
5. (informational) The computational evidence is local or model-based. No
   census chain satisfies the edge hypotheses on both X→Y and Y→T
   (chainHyp=0 in my run). The proof does not rely on the computations.

## Independent computations (this verifier)

* `U1_v1.g`/`U1_v2.g` (`.out`):
  * Checked the §1 order bound on all 2-groups of order 8–64 with a
    2-group Aut, plus the order-128 groups that have rank-two centre and
    exp Z>m (812 inputs for m=2,4).
  * Checked facts 1 and 2 and (3a–c) on the 13 inputs that satisfy E>m and
    exp W=E. All 216 elements of the centralisers C were tested, and every
    test passed.
  * Rank-two local chains: computed Y and Aut Y for 79 inputs. Whenever
    hypX held and the action was nontrivial with a mover s of order
    dividing m, the universal-character test found exactly one nonzero row,
    θ. It is Aut Y-invariant, kills Z(Y) and the module, and detects s;
    there were no failures. The only VFAIL lines are the expected items in
    finding 4 and my own non-claim test "Aut Y is a 2-group".
* `U1_v_count.py`: enumerated all cyclic (r,c) patterns satisfying the local
  implications. It confirms Σr ≥ 5n/2 for n≤8 and Σr ≥ 13n/5 for n≤12. Both
  bounds are attained: 5n/2 at n=4 and 8, and 13n/5 at n=5 and 10.
* Reran the author's `U1_check4.g` and `U1_check6.g`: both PASS, with the
  same counts as recorded.

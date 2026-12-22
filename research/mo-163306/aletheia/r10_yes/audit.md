# Audit of r10_yes review_2 (proved claims)

Model id: grok-4.7

Independent sceptic audit of the three load-bearing claims that `review_2.md` lists as proved. The draft's random search, the relator-closure failures, and the "kernel class" summary were not re-run; those are already marked wrong by the review and are not cited below. No witness is claimed. GAP 4.16.1 spot-checks are in `audit_spot.g`.

Claims selected, in order of dependence:

1. Proposition A(1–4), for every Case 2 group with `d(P)=3`.
2. The review's additional theorem: no rank-3 K-moved witness at `|P|=4096`.
3. Corollary B: a standard F1/F2 pair with the round-9 commuting lifts cannot have `d(P)=3` unless `P` is abelian.

All three survive. Two compressed sentences in the review are filled below; neither is a counterexample.

## Claim 1. Proposition A — accepted

Let `P` be a finite 2-group, `P/M ≅ C4`, `P/N ≅ C2²`, `MN=P`, and `d(P)=3`. Write `Φ=Φ(P)`, `D=M∩N`, `K=MΦ`, and `ε_K: P→P/K≅C2`.

**Part 1.** `P/N` is elementary abelian, so `Φ≤N`. Then `|P:Φ|=8` and `|P:N|=4` give `|N:Φ|=2`. If `N≤K` then `P=MN≤K`, which is impossible, so `N∩K=Φ`. Let `φ:P→C4=ℤ/4ℤ` have kernel `M`. Case 2 gives `φ|N` surjective, so `|N:D|=4`. Elements outside `K` have odd `φ`-value, hence `D≤N∩K=Φ`. Since `Φ≤N`, `D=M∩Φ` and `|Φ:D|=|N:D|/|N:Φ|=2`.

**Part 2.** The free-group identity `[x,y]=x^{-2}(xy^{-1})^2 y^2` holds with the convention `[x,y]=x^{-1}y^{-1}xy`: the right-hand side expands to `x^{-1}y^{-1}xy`. Thus every commutator is a product of squares, so `Φ=⟨x²:x∈P⟩` in a finite 2-group. Then `φ(x²)=2φ(x)∈{0,2}` depends only on `φ(x) mod 2=ε_K(x)`. So `θ_K=(1/2)φ|Φ` is the unique homomorphism `Φ→C2` with `θ_K(x²)=ε_K(x)`, and `ker θ_K=M∩Φ=D`. Any other `C4`-kernel inside `K` has the same maximal `M'Φ=K`, so the same `D`.

**Parts 3–4.** The review's recovery `K={x:x²∈D}` is the same statement: `x²∈D` iff `θ_K(x²)=0` iff `ε_K(x)=0`. Different index-2 subgroups `K` therefore give different `D`. For `σ∈Aut(P)`, `σ(K)={y:y²∈σ(D)}`, so `σ(K)=K` iff `σ(D)=D`.

GAP (`audit_spot.g`): the commutator identity failed on 0 of 1625 trials in `SmallGroup(32,6)`. On every rank-3 group of order 32 or 64, all 1584 Case 2 pairs satisfied `N∩K=Φ`, `D=M∩Φ`, `|Φ:D|=2`, and `x²∈D ⇔ x∈K` (0 violations, 75 groups). Equivariance `σ(D)=D ⇔ σ(K)=K` failed on 0 of 1280 sampled automorphisms of `SmallGroup(32,26)`, `(64,138)` and `(16,10)`.

## Claim 2. No rank-3 K-moved witness at order 4096 — accepted

Hypothesis, exactly as scoped by the review: `d(P)=3`, Case 2, and some automorphism fixes `N` and cycles the three `G_i` while moving `K`. This does **not** close the K-fixed branch, nor a rank-3 witness with no such automorphism.

The image in `GL(P/Φ)` already has order 3. In a basis adapted to `L=N/Φ`, a lift is `(1,v; 0, A)` with `A³=1` and `A≠1` in `GL(2,2)`. Then `1+A+A²=0` because `x²+x+1` is the irreducible quadratic over `𝔽₂` (GAP: it is its own factor), so the cube is the identity. The kernel of `Aut(P)→GL(P/Φ)` is a 2-group: it acts freely on the `|Φ|^d` ordered lifts of a fixed basis, all of which generate `P` by Burnside's basis theorem, so its order divides a power of 2. This is the review's proof of Lemma C(i), and it is correct. A power `τ` of the original automorphism therefore has order 3, induces `A` or `A²`, still cycles the `G_i`, and still moves `K`.

`K/Φ` complements `L` by Proposition A(1). The three orbit forms `ε_i` are distinct and each restricts to the unique nonzero functional on the line `L`. Over `𝔽₂`, no pair sums to zero, and the triple sum is that same nonzero functional, so the three forms are a basis of `(P/Φ)*`. Transporting `φ` along `τ` gives `ψ:P→C4³` which is surjective modulo `Φ(C4³)`, hence surjective. If `M=ker φ`, then `ψ(M)={0}×C4×C4`.

Round 9 Corollary 5 and Theorem 16, as stated in `r9_no/draft_2.md`, give `d(N)≥4` and, at order 4096, `|N'|=16`, so `|N^{ab}|=64`. Those two round-9 statements are used as cited; they were not re-proved here. A quotient `C4²`, order 64 and at least four invariant factors force `N^{ab}≅C4²×C2²`. (Without `d(N)≥4` the group `C4³` would remain, `|R∩2B|` would be 4, and the trivial-action step below would fail. The rank hypothesis is essential.) Since `P=MN`, the exponent of `P^{ab}` divides 4. Combined with a surjection onto `C4³` and `d(P)=3`, one gets `P^{ab}≅C4³`.

`P/N` abelian gives `P'≤N`, which the review uses silently and which should be written down. Thus `|N/P'|=|P^{ab}|/4=16` and `|P'/N'|=4`. The subgroup `N/P'` is the preimage of the line `L` under `C4³→C2³`. GAP: every one of the 7 lines, including the diagonal line `⟨(1,1,1)⟩` cut out by the three equal restrictions, has preimage `SmallGroup(16,10)≅C4×C2²`, whose square subgroup has order 2. For `B≅C4²×C2²` one has `|2B|=4`, so every subgroup `R` with `B/R≅C4×C2²` satisfies `|R∩2B|=|2B|/|2(B/R)|=2`. GAP found 42 such subgroups and 0 exceptions. Hence `τ` preserves a line in `R` if `R≅C2²`, and preserves the unique order-2 subgroup if `R≅C4`. `Aut(C4)` has order 2, and the stabiliser of a line in `GL(2,2)` has order 2 (GAP). Neither contains an element of order 3, so `τ` acts trivially on `R=P'/N'`.

Put `T=(P')²[P',P]`. In `P/T` the derived subgroup is central of exponent 2, so `[x²,y]=[x,y]²=1` and every square is central. Thus `Φ/T` is central. Here `|N:Φ|=2`, so `N/T` is abelian and `N'≤T`. The action of `τ` on `P'/T` therefore factors through the trivial action on `R`. The commutator pairing `P/Φ×P/Φ→P'/T` is bilinear, alternating and `τ`-invariant, and it vanishes when the first variable lies on `L`. The induced map on `V/L` is equivariant into a trivial module. That plane is the irreducible nontrivial `𝔽₂C3`-module, so the pairing is zero on `L` and factors through `V/L` in both variables. The image of `M` fills `V/L` because `MN=P` and `Φ≤N`; the index `|MΦ:Φ|` is 4, not 2, since `Φ` is not contained in `M`. Commutators of `M` therefore generate `P'` modulo `T`, i.e. `M'T=P'`.

If `M'≠P'`, a maximal proper `P`-normal subgroup `J` of `P'` containing `M'` has `P'/J` minimal normal in the 2-group `P/J`, hence central of order 2. Then `T≤J`, contradicting `M'T=P'`. So `M'=P'`. But `|M'|=|N'|=|P'|/4`, which is absurd.

The same argument rules out all three abelianisation types still open at order 4096, including `C8×C2³`. It does not use the unfinished exponent-8 step of round 9 Proposition 17. It is independent of the random trials.

**Further consequence, reduction accepted, terminal citation not re-proved.** If in addition `D` is abelian, the three conjugates `D_i=τ^i D` are distinct abelian maximals of `Φ`. Their characters `θ_i` are independent because a relation among them would evaluate on squares to a relation among the `ε_i`. Three elements of `Φ` mapping to the standard basis of `C2³` pairwise lie in a common `D_i`, so they commute; their common kernel is abelian and commutes with all three. Thus `Φ` is abelian. Under `d(P)=3`, `Φ` is maximal in `N`. A witness has `|N'|≥16`, so this is an abelian maximal of the kind excluded by `cosci/c1/test3/report.md` lines 75–77 (line numbers checked: that is the stated theorem, and isomorphic overgroups supply equal character-degree multisets and equal element-order profiles). The reduction to that citation is proved here. The cosci theorem itself was not re-derived.

## Claim 3. Corollary B — accepted

Assume Case 2, and assume there exist lifts `z,b,c` of a generating set of `P/D≅C4×C2²` such that `z` commutes with `b` and with `c`, while `b` and `c` are commuting involutions, as in round 9 YES §2. If `d(P)=3`, Proposition A(1) gives `D≤Φ`. Then `⟨z,b,c⟩Φ=P`, so the Frattini property yields `⟨z,b,c⟩=P`. Three pairwise commuting generators form an abelian group. So `P` is abelian.

Abelian `P` is already impossible, so no witness of standard F1/F2 type has `d(P)=3`. The involution hypothesis is not used beyond the round-9 description; pairwise commutation is what enters. This does not exclude a member of the Eisenstein family that merely matches the outer-action data of round 9 Theorem 5. The draft already says that comparison was not made. The review's issue 6 correctly refuses the stronger wording "rank at least four for arbitrary commuting lifts".

## What the verifier missed

- Lemmas 1–2 are true, but the review's reason is one clause short. Each projection being surjective does not make the product `P→C4×C2²` surjective. Surjectivity holds because the concrete images satisfy `a u^{-α}↦(0,e_1)`, `b↦(0,e_2)` and `u↦(1,0)`, for `α` even and for `α` odd. Rank 3, and then `N=⟨u⟩Φ`, follow from that isomorphism. Future citations of Lemma 2 should use this calculation, not the review's "since" clause alone.
- The 4096 writeup omits `P'≤N` and the three-coefficient check that the `ε_i` are independent. Both are elementary and both hold; they are not counterexamples.
- `propA_small.g` never tests part 4. The review's own screen is described as testing the square identity, not equivariance. The identity and the equivariance were both re-checked here on the ranges above. That does not extend the review's order-256 screen.
- Do not cite the new obstruction as "no rank-3 witness at order 4096". It needs a cycling automorphism that moves `K`. The K-fixed branch, and every group with no such automorphism, stay open. The obstruction also depends on round 9 Corollary 5 and Theorem 16; if those are reopened, this argument falls with them.
- The header comment in `sym_search_k.g` still says `a↦2` while the code uses `PHIA`. It did not affect the proofs above.

## Not claimed

The K-fixed branch at order 4096 is open. So is every group of rank 3 with no cycling automorphism, every group of rank at least 4, and every order above 4096. The random search remains incomplete. The question is not solved.

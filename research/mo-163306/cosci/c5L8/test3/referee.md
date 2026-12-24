# H4 referee — crossed central siblings

**Overall: accept** for the sibling rigidity and the transport obstruction, not for a disproof. **Zero whole leaves and zero named L7 residual cells closed.** No witness. The bundled escape-index claim is not proved.

## Mechanical screen

Replayed every author script from the problem root under GAP 4.16.1, timeout 480, logs in `referee/`. Original scripts were not modified. No submitted `.g` file defines `Candidate`; there was no evaluator input.

Content matches the author logs (leading blank line only on `siblings` and `base`):

| Script | Replay |
|---|---|
| `gen1/siblings.g` | Y0=(256,27002); deletions 24 to (128,1019), 1 to (128,2151); centre quotients (256,6739) and (256,26991), not isomorphic |
| `gen1/base.g` | S order 16; quotients (128,1019), (128,2151), (256,6825), (256,6748), (256,6823); kernel centres nonisomorphic; line centres isomorphic |
| `screen.g` | marked data as stated; cyclic elementary kernels, pairs, odd squares = [16, 2048, 1024]; derived-line multiplicities 2 vs 1 for d=0,1,2 |
| `first.g` | line data as stated; kernel counts 16 and 11; generating pairs [48 with max C4-count 1, 80 with max 2] |
| `unmarked.g` | square map and the three signatures as stated; projection types [[8,8],2], [[8,16],12], [[16,16],1] |
| `deficit.g` | 32 tested, 9 retained, all with the w-component of [x,t] zero |
| `small.g`, `escape.g`, `gamma.g` | the six-order count rows match, including transport 12,99,362,250,268,320 and escape 9,27,9,11,17,23 |
| `inspect.g`, `mark.g`, `directions.g` | byte-identical to the author logs |

Independent checks, also not witnesses:

* `cert.g`: Frattini orders 8 and 4, derived orders 4 and 2. Of 31 central involutions of Y0, 24 delete to (128,1019) and exactly one to (128,2151). That unique kernel lies in both Y0' and Φ(Y0), so the N-side deletion does not split. For d=0,1,2 the normal index-4 cyclic-quotient subgroups number 16, 32, 64, and **none is abelian**.
* `split.g`: each of the 24 central lines outside Φ(Y0) has a direct complement. Any two have a common maximal complement, and both quotients are (128,1019).
* `table.g`: the square map is `0 2 3 7 0 5 3 0 8 15 15 14 11 11 12 10`, with zeros at inputs 0, 4, 7. The even hyperplane is (256,27002), Frattini order 8, signature (1/8,1/8,1/8). The run then calls `IdGroup` on an order-512 preimage; this smallgrp build has no identification at order 512. That is a library limit, not a failed row. `unmarked.g` already completed the table without that call.

`deficit.g` assumes δ=b−c and screens scalar tuples. It does not prove the identity.

## Proof audit and verdicts

**H4.1 — accept.** |Φ(M-bar_d)|=8 and |Φ(N-bar_d)|=4 force |Φ(X)|=8. A central line outside Φ splits by the maximal-complement argument, checked in `split.g`. Thus S/U splits and X≅Y0×C2^d, with S∩Φ(M)≤U. The N-side kernel is the unique deletion to (128,2151); it lies in Φ(Y0), as the order comparison requires, and in Y0' because |M-bar'|=4 and |N-bar'|=2. No kernel isomorphism preserving R is used.

**H4.screen — accept.** The deletion counts, the 16 elementary cyclic kernels, the 2048 pairs and the 2-versus-1 derived-line multiplicities all replay. These are structural tests of the seed, not a witness.

**H4.2 — accept.** The transport lemma uses its stated hypothesis S∩M'≤U: [x,M]≤S∩M'≤U≤Z(M), so the commutator map kills Φ(M). The conjugation identity then lands in C_U(N)=R. Screen data give D-bar elementary, [D-bar:D-bar∩Z(Q)]=2 and N'≤Φ(M), so D/W is abelian of index 4 with cyclic quotient and squares in X'. `cert.g` finds no such abelian normal subgroup for d≤2. The same centre-quotient rank three, with every first-coordinate vector commuting only with its own span, extends the nonexistence to every d. This kills the prescribed two-layer template. It does not kill a residual cell.

**H4.3 — accept.** Scope is the prescribed marking, not every sibling pair. `first.g` shows line 2 has abelianization C2^2×C4^2, so the lifted abelianization surjects onto a group with noncyclic square subgroup. Line 3 meets M in the involutions listed in `inspect.out`; after the split of H4.1 their lifts square into ⟨u⟩, so that abelianization has cyclic square subgroup. Stabilization does not change either square subgroup. The 48 generating pairs with maximum C4-count 1 are outside this marking; the report does not claim them.

**H4.4 — accept.** For r=d=1, F8 and F12 give C_W(x)=R, hence C_S(x)=U, and K centralizes U. The commutator identities put [x,K] in U. That map kills Φ(K), so Φ(K) centralizes x and S∩Φ(K)≤U. The central line then splits. The Frattini comparison with N/W≅M/U is the same deletion argument. `escape.g` only samples the identity.

**H4.5 — accept.** New, but only for P/S≅Q×C2^j in the r=d=1 regime. F4 plus the three involution images in V force an exterior central involution, so H4.4 applies. Direct product with a central elementary group preserves Frattini order and the three class fractions, because the extra factor is central of exponent two. Every remaining row of the replayed table then fails the Frattini or signature test. This is not a leaf closure. The original marking already has Z(Q_d)≤N-bar, so F4 fails there separately.

**H4.6 — minor.** The conditional statement is proved. With [U,N]≤γ3(N)=J, the generators of γ3(N⟨x⟩) land in J, line isomorphism spreads the equality, and H4.4 makes the adjunction to K preserve the third term. Then γ3(M)=γ3(N)≠1 by c1 H4.4, and F13 applies. The expansions "x fixes N' modulo J" and "adjoining x does not change the third term" are the standard central-commutator expansions; they should be written out, but they are correct.

The sentence including the mixed and |Y|=4 residuals is not a closure and is not derived from CASETREE or CONTEXT. It imports T_M≤U, C_I(D)=U and a≠1 from the L6/L7 line package. Those are not listed facts for the open residuals. The report correctly does not claim those cells closed.

**H4.7-8 — no_proof.** Split the bundle.

H4.7, as a separate lemma, is correct. If [U,N]≤[Φ(N),N], the same adjunction with Θ(X)=[Φ(X),X] contradicts F13. Thus S∩Φ(N)≤W and the second deletion splits. Two central involutions outside Φ have a common maximal complement, so the line quotients agree; `split.g` checks that cancellation on Y0. The γ4 and Φ∘γ3 adjunctions, using [S,P]≤R≤Z(P), give class exactly three. The same inclusion-and-order descent on Φ∘Φ gives Φ(P) elementary, hence exponent four, since N/D≅C4. `gamma.g` only samples these identities.

H4.8 is not proved. The identity δ=log2[Φ(P/S):Φ(N/S)]=b−c is true, but the writeup omits the step: line isomorphism preserves Φ∩R, so those denominators cancel and the modular identification (Φ(H)R∩S)/R≅(Φ(H)∩S)/(Φ(H)∩R) gives the difference. The case [x,t]∉U does not then yield a contradiction. t^2 is a square in N, so its image lies in Φ(N/S)=Φ(N)S/S. It is zero in Φ(P/S)/Φ(N/S). Counting it as a new direction, and concluding δ≥2 or δ≥3, is invalid. `deficit.g` assumes the identity and does not replace this count. The claims [x,P]≤U, x^2∈R, index exactly two, and exactly one exterior central direction remain open.

## Skeleton disposition

No whole leaf is closed. In `O6_line_evenEven_s1_big` the L7 residuals remain open: imgMixed.extraMember M-b; imgEven.Sat* with |Y|≥16; imgEven.nonSat N0.1, N0.2 and N1 at |Y|≥8; one-full(i) dim4 with a=z∉F; two-full dim4 with q in {z_j,z_0}; two-full dim3 with (q,s') not (z_i,z_0). The same holds for the other ten open leaves. H4.2 and H4.3 exclude only the prescribed seed stabilization. H4.5 excludes only the quotient Q×C2^j. There is no evaluator score and no Lean closure.

# L6 — leaf_O4_strictMixed — draft (generator, uniform-proof direction)

**Status: leaf NOT closed.** One new sub-cell closed (Lemma A); one negative
meta-result (Proposition B) showing that the remaining (2,2)-split a=8 cell
cannot be closed by any combination of the "robust order invariants" used in
L4b/L5 (Q, K, γ3, QK, Φ(G)Z(G), G'Z(G), Φ(G')) plus F13 descent. All other L5
residual cells are untouched in this round and remain OPEN.

Notation is that of L4b/L5 (`H=H_M`, `J=H_N`, `B=Z(H)`, `T0=B∩J`, `R=Z(P)`,
`U=Z(M)`, `E=T0/U`, `ρ, d, μ_i, ν, Z, Δ`, …), see
`L5/leaf_O4_strictMixed_draft.md` §0 and `L4b/..._review.md` S1–S7.

## 0. Residual cells inherited from L5 (review §5)

| cell | this round |
|---|---|
| fullEight (0,0) exponent four | open (not attacked) |
| fullEight (1,1) dρ=0, a>8 | open (not attacked) |
| fullEight (2,1) a=8, p=v, A1=1 subcase | open (not attacked) |
| fullEight (2,1) a=8, p≠v, p_i span E | open (not attacked) |
| fullEight (2,2) split b1=c1=1, a=8 | **partially**: Lemma A closes `z=y_p+y_q`; Prop. B: rest not closable by robust invariants |
| fullEight (2,2) split b1=c1=1, a>8 | open |
| fullEight (2,2) field a>8, z∉Y, Y=[B,W] | open |
| fullLarge, partial | open |

## 1. Exact model of the split cell at a=8

Setting: fullEight, (j2,r)=(2,2), split pencil, b1=c1=1, a=k=8, so `T=T0`,
`B/T` a plane, `XC0=X⟨w⟩`, `Z=[·,w]: B/T→R` injective.
Choose `b_p,b_q∈B` with `ρ(b_p)=p, ρ(b_q)=q`, put `p̃=2b_p, q̃=2b_q` (the
doubling section `s:E→T0/R` is additive since `2Σ≤R` and B is abelian),
`y_p=2p̃, y_q=2q̃`, `Y=⟨y_p,y_q⟩≤R`, `u∈U−R`, `z=[u,t]`.

Exact actions (from the split-pencil normal form, L5 §4):
`D_g p̃=y_p, D_g q̃=0, D_h p̃=0, D_h q̃=y_q, D_g u=D_h u=0, αu=z,`
`αp̃=a1·y_p+y_q, αq̃=y_p+d1·y_q`.
Write `σ_g,σ_h,σ_t : B/T→F2` for the U/R-components of `D_g b, D_h b, αb`
after subtracting the s-lifts. Then, on `B/T` (coordinates `b=e1 b_p+e2 b_q`):

* `g², [g,h]` act trivially; `[g,t]`, `[h,t]` act by `dOρ+σ_g z`,
  `dOρ+σ_h z` (O = swap); these are nonzero, so `Z` is this operator and
  `σ_g=σ_h`: `Z(e)=e1 y_q+e2 y_p+σ_g(e) z`;
* `t²` acts by `Δ(e)=e1 y_p+e2 y_q+ε(e1 y_q+e2 y_p)+σ_t(e) z`, `ε=1+a1+d1`;
* Z, Δ, Δ+Z must be injective (S-facts: elements of `Φ(J)−D` act injectively;
  `Z` injective by a=k=8).
* Mod R, in `V̄=⟨p,q,u⟩=T0/R`: `D_g b=(e1,0,σ_g(e))`, `D_h b=(0,e2,σ_g(e))`,
  `αb=(a1e1+e2, e1+d1e2, σ_t(e))`, `2b=(e1,e2,0)`.

## 2. Lemma A (closed): `z = y_p + y_q` is impossible.

Proof. In basis `(y_p,y_q)`, with `σ_g=(s1,s2)`, `σ_t=(t1,t2)`:
`Δ(b_p)=(1+t1)y_p+(ε+t1)y_q`, `Δ(b_q)=(ε+t2)y_p+(1+t2)y_q`, so over F2
`det Δ = (1+t1)(1+t2)+(ε+t1)(ε+t2) = (1+ε)(1+t1+t2)`;
`det Δ = 1` iff `ε=0` and `t1=t2`. Then with `t:=t1=t2`, the matrix of `Δ+Z`
has columns `(1+t+s1)(y_p+y_q)` and `(1+t+s2)(y_p+y_q)`, both multiples of
`y_p+y_q`, so `Δ+Z` has rank ≤1 on the plane `B/T`, contradicting
injectivity of `Δ+Z` (`[g,t]t² ∈ Φ(J)−D` acts by `Δ+Z`). ∎

(The script `split_model3.py` confirms: no parameter tuple with
`z=y_p+y_q` passes the three injectivity conditions; 32 tuples with `z∉Y`,
8 with `z=y_p`, 8 with `z=y_q` do.)

## 3. Proposition B (negative meta-result)

For each of the 48 injectivity-admissible tuples `(z-position, a1, d1, σ_g,
σ_t)` there is an assignment of the unknown N-data
`Π̄=(Φ(N)R∩T0)/R ⊆ V̄`, `Ñ ⊆ Π̄` (image of N'), and Y⁺-parts
`Q_Y, K_Y, G3_Y ⊆ Q_Y, QK_Y ⊇ Q_Y+K_Y, P2_Y ⊆ K_Y`, satisfying all known
constraints (`λ_g, λ_h, α(Π̄) ⊆ Q_Y`; `2Π̄ ⊆ K_Y`; `λ(Ñ)⊆G3_Y`; `2Ñ⊆P2_Y`),
such that on the three lines `G_v=N⟨b⟩` (`e∈{p,q,p+q}`) the invariants

* `Φ(G_v)Z ↔ Π̄+E_b`, `G'_vZ ↔ Ñ+E'_b`,
* `Q(G_v)=Q(N)+⟨Zb,Δb⟩+[E_b,N]`, `K(G_v)=K(N)+2E_b`,
  `γ3(G_v)=γ3(N)+⟨Zb⟩+[E'_b,N]`, `QK`, `Φ(G'_v)=Φ(N')+2E'_b`

all have equal orders on the three lines **and** none of them is constant
equal to its N-value on all lines (so F13 descent does not fire).
Witness example (z∉Y, a1=d1=0, σ_g=0, σ_t=(0,1)):
`Q_Y=K_Y=G3_Y=QK_Y=⟨y_q, y_p+z⟩`, `Π̄=Ñ=⟨q+u⟩`.
Full list: `python split_model3.py`.

Consequence: closing the remaining split a=8 cell needs a genuinely
different input (e.g. exact squaring-map/involution-count data on the lines
with the R-parts of first differences, or a structural constraint on Π̄,
such as whether `U ≤ Φ(N)R`), not more of the robust-order bookkeeping.
Caveat for the reviewer: the line-rule formulas above were re-derived
in this round from L5 §§2–4 and should themselves be checked.

## 4. Suggested refinement for the next round (split, a=8)

Exhaustive sub-branches (from the screen):
1. `z=y_p+y_q` — **closed** (Lemma A).
2. `z=y_p` (8 tuples) / `z=y_q` (8, symmetric by p↔q, g↔h): open.
3. `z∉Y` (32 tuples; σ_g ∈ {0,(1,1)} ⇒ 4 tuples each for given σ_t∈{(0,1),(1,0)},
   σ_g ∈ {(1,0),(0,1)} ⇒ 2 each): open.
In every open tuple the witness has `Π̄ ≠ 0`; a proof that `Φ(N)R∩T0 ≤ R`
(i.e. `Π̄=0`) would be worth testing first — rerun the script with
`Pis=[frozenset({0})]` to see which tuples then die. **Done** (`split_model_pi0.py`):
under `Π̄=0` all z∈Y tuples and all but 8 z∉Y tuples die; survivors are exactly
`z∉Y, σ_g=(1,1), σ_t∈{(0,1),(1,0)}`, any `(a1,d1)`. So the lemma
"`Φ(N)R∩T0 ≤ R`" would reduce the cell to that 8-tuple family.

## Files
* `split_model.py`, `split_model3.py` (final), `split_model_pi0.py` (Π̄=0 variant) — F2 linear-algebra screen.


# L6 — `leaf_O2`, generator b (uniform-proof direction)

**Status: leaf NOT closed.** New results: an intrinsic *square-class map*
λ_i (Lemma Λ) and a general *absolute separation principle* (Lemma S★). They close
new, explicitly described sub-cells of every L5 residual (γ)-cell of R1.2a/R3.2a
(orthogonally to the (m,p) split of the L5 review) and give sharp necessary conditions
on survivors. The eight other L3 rows are listed but not attacked.
Nothing below uses a do-not-cite item; no nilpotency-length inference; no
assumption that overgroup isomorphisms preserve N, M, D or A*.

## 0. Setting and notation (as in L2/L3/L5 + L5 review repairs)

Minimum Case-2 witness in `Branch 2 1`, (r,d)=(2,1), H=H_P ≰ N, H ≤ K.
B=H_M (not H∩M), I=H∩M, [I:B]=2, A=H_D, F=H_N=H∩N, B_i=H_{G_i}=H∩G_i,
K_i=K_{G_i}=C(W∩K_i), C=K_P=Z(H), q=[B:A]∈{2,4}, Q=P/H≅N/F≅G_i/B_i, n=log₂|Q|,
ξ=α(x)F (x∈I∖B), Q₀=K/H, X=ξ−1, Y=y−1 on C, E=[K_M,x], e'=dim L=dim[K_M,M].

**Structure in R·2a (L5 review §2, proved).** A*:=H∩D ⊴ P, [D:A*]=2, HD=K,
P/A* ↪ P/D×P/H is abelian of type C4×C2³, so P' ≤ A*. Fix t=α(x)∉K, d∈D∖A*.
Then t²∈F∖A*, F/A*=⟨t²A*⟩, and

* (Sq1) g∉K ⇒ g² ∈ t²A* (in particular g²∉A*, g²≠1);
* (Sq2) g∈K ⇒ g² ∈ A*.

G_i/A*=⟨t⟩×⟨d⟩×⟨h_{v_i}⟩≅C4×C2², B_i/A*=⟨t²,h_{v_i}⟩≅C2², so B_i/A* is
elementary and Φ(B_i) ≤ A*. Q_i:=G_i/B_i≅C2² has the three non-trivial classes
y=dB_i ⊂ K, ξ=tB_i, ξy=tdB_i (both outside K). Also K_i ≤ C ≤ A*.

**Structure-preserving isomorphisms.** By the L5 review, the overgroup isomorphisms
φ: G_i→G_j used in the quotient proof carry B_i→B_j (tops are intrinsic) and K_i→K_j
(CD kernels intrinsic), hence preserve the fixed-space codimensions 2,2,e' on K_i: they
fix the class ξy and permute {y,ξ}. **Closure rule (L5 review, "stronger closure"):**
if every such φ maps the y-class to the y-class, then φ([K_i,⟨B_i,d⟩])=φ(YC)=YC and the
quotient proof with J=YC (1≠J≤R∩D, J⊴P, α(J)=J) contradicts minimality.
Call a pair (G_i, short class c) **y-type** if c is the y-class.

## 1. Complete list of OPEN cells of `leaf_O2`

Closed so far: C1–C9 (L2/L3); in R1.2a and R3.2a: (α) Ω₁(N)⊄F, (β) some G_i has an
involution off B_i, γ1 (Lemma 3.1 + quotient proof), γ2b (impossible by Sq1), aligned
single-short orientation, any short-class-swapping automorphism of some G_i,
e'=3 ∧ E⊄R, e'=3 ∧ E≤R ∧ E∩YC=XC∩YC.

Open (before this draft):

| # | row | description |
|---|---|---|
| O2.1 | R1.1 | q=2, [T,T_N]=1, n=1, a≥16 |
| O2.2 | R1.2a(γ) | q=2, commuting, n=2, ξ∉Q₀, c(y)=2, all involutions of ∪G_i in H; residual (m,p) cells below |
| O2.3 | R1.2b | q=2, commuting, n=2, ξ∈Q₀ |
| O2.4 | R1.3 | q=2, commuting, n≥3 |
| O2.5 | R2.2 | q=2, [T,T_N]≠1, ξ∈Q₀, n=2 |
| O2.6 | R2.3 | q=2, [T,T_N]≠1, ξ∈Q₀, n≥3 |
| O2.7 | R3.1 | q=4, n=1, not C7/C8 |
| O2.8 | R3.2a(γ) | q=4, n=2, ξ∉Q₀, c(y)=2, (γ); residual (m,p) cells below |
| O2.9 | R3.2b | q=4, n=2, ξ∈Q₀ |
| O2.10 | R3.3 | q=4, n≥3, not C1/C2/C6 |

Residual (γ)-cells of O2.2 and O2.8 (L5 review table at the common minimal level k₀;
p=1_{U_i>0}, m=#{positive among D_i,T_i}), each crossed with
{e'=4} ∪ {e'=3, E≤R, E∩YC≠XC∩YC}, all under "genuine 2+1 orientation split, no
short-class-swapping automorphism":

* (γ-ξy) (m,p)=(0,1): only ξy hit;
* (γ-swap) m=1, p∈{0,1}: the unique hit short class differs across the G_i;
* (γ-both) m=2, p∈{0,1}: both short classes hit.

That is 5 (m,p)-cells × 2 e'-types × 2 rows = 20 residual cells, plus 8 untouched rows.

## 2. Lemma S★ (absolute separation principle)

**Lemma S★.** Let Π be a property of pairs (G_j, c) (c a short class of G_j) defined
from (G_j, B_j, K_j) only, hence invariant under structure-preserving isomorphisms.
Assume (a) Π(G_j, ξ-class) fails for every j, and (b) Π(G_i, y-class) holds for
some i. Then every structure-preserving isomorphism between overgroups maps the
y-class to the y-class; hence the configuration descends (quotient proof, J=YC).

*Proof.* Let φ: G_i→G_j. φ maps the y-class c of G_i to a short class c' of G_j
(the ξy class is fixed). Π(G_i,c) holds, so Π(G_j,c') holds, so c'≠ξ by (a); thus c'
is the y-class. For ψ: G_j→G_k, ψ∘φ: G_i→G_k and φ both preserve y-classes, hence ψ
does. Apply the closure rule of §0. ∎

(Remark: (b) is then automatically true in **every** G_j. So S★ is a statement about
one overgroup, and it is uniform in i — no orientation bookkeeping is needed.)

The whole point is that (Sq1)/(Sq2) give *absolute* asymmetries between y and ξ
(y ⊂ K squares into A*, ξ squares into t²A*), and any isomorphism-invariant shadow
of these closes the configuration.

## 3. Lemma Λ (square-class map)

Put Ψ_i := Φ(B_i)·K_i·G_i' (normal in G_i: Φ(B_i) char B_i ⊴ G_i, K_i ⊴ G_i).

**Lemma Λ.** (1) Ψ_i ≤ A*.
(2) λ_i : Q_i → V_i := B_i/Ψ_i, gB_i ↦ g²Ψ_i, is a well-defined group homomorphism
into an elementary abelian 2-group.
(3) λ_i(ξ), λ_i(ξy) ∉ A*/Ψ_i (in particular ≠0), λ_i(y) ∈ A*/Ψ_i.
(4) λ_i is natural: φ structure-preserving ⇒ φ(Ψ_i)=Ψ_j and φ̄∘λ_i = λ_j∘φ̄.

*Proof.* (1) Φ(B_i)≤A* since B_i/A* is elementary; K_i≤A*; G_i'≤P'≤A*.
(2) Q_i is elementary (C2²), so g²∈B_i for g∈G_i. For b∈B_i:
(gb)² = g²·b^g·b = g²·b²·[b,g]^b with b²∈Φ(B_i), [b,g]∈G_i' ≤ Ψ_i; so
(gb)² ≡ g² (mod Ψ_i). Since G_i/G_i' is abelian and G_i'≤Ψ_i,
(gh)² ≡ g²h² (mod Ψ_i). V_i is elementary because Φ(B_i)≤Ψ_i.
(3) is (Sq1)/(Sq2) with Ψ_i ≤ A*. (4) φ preserves B_i, K_i, hence Φ(B_i), G_i', Ψ_i. ∎

Note λ_i(ξ)+λ_i(ξy)=λ_i(y), and im λ_i = Φ(G_i)Ψ_i/Ψ_i.

**Corollary Λ1 (closes).** If d² ∈ Ψ_i for some i (equivalently λ_i(y)=0, equivalently
λ_i not injective), the configuration descends.
*Proof.* Π(G,c): λ(c)=0. (a) by Λ(3), (b) by hypothesis; Lemma S★. ∎

**Corollary Λ2 (closes).** Let T_j ≤ B_j be any family of subgroups defined from
(G_j,B_j,K_j) (so φ(T_i)=T_j) with T_j ≤ A* for all j. If some element of the y-class
of some G_i has its square in T_i, the configuration descends.
*Proof.* Π(G,c): some g∈c has g²∈T. (a): ξ-squares lie in t²A*, disjoint from A*. ∎
(Λ1 is T=Ψ. Any further intrinsic subgroup of B_i that is provably inside A* can be
added to Ψ.)

**Corollary Λ3 (closes).** If [B_i:Ψ_i] = 4 then Ψ_i = A* (by (1) and [B_i:A*]=4), d²∈Ψ_i, closed by Λ1.
So survivors have [B_i:Ψ_i] ≥ 8, i.e. rank(B_i/Φ(B_i)K_iG_i') ≥ 3.

**Corollary Λ4 (Frattini comparison, closes).** For a short class c let
Y_c := B_i ∪ c (index-2 subgroup of G_i). If Φ(Y_y) ≤ Φ(Y_ξ) in some G_i, the
configuration descends.
*Proof.* Π(G,c): Φ(Y_c) ≤ Φ(Y_{c'}) (c' the other short class). Y_y = G_i∩K and
Y_y/A* is elementary (Sq2 and B_i/A* elementary, Y_y/A* abelian), so Φ(Y_y) ≤ A*;
but t² ∈ Φ(Y_ξ) ∖ A*. Hence Φ(Y_ξ) ≤ Φ(Y_y) is impossible: (a) holds. S★. ∎
Note: modulo Ψ_i, Φ(Y_c)Ψ_i/Ψ_i = ⟨λ_i(c)⟩ (Y_c' ≤ G_i' and squares of Y_c lie in
B_i² ∪ c², so Λ4 refines Λ1 only through the part of Φ(Y_c) not containing Ψ_i).

**Remark Λ5 (lines in V_i; does not close by itself).** Let Σ_i ≤ V_i be intrinsic
(φ̄(Σ_i)=Σ_j). Π(G,c): "λ(c)∈Σ" satisfies S★(a) only if λ_j(ξ)∉Σ_j for all j, e.g.
when Σ_j ≤ A*/Ψ_j (this is Λ2). If Σ_i ∩ im λ_i = ⟨λ_i(y)⟩ in G_1 but
⟨λ_3(ξ)⟩ in G_3, this is exactly what a swap produces; so intrinsic lines in V_i
without absolute (A*-) control cannot close a swap.

## 4. What a swap must look like (necessary conditions for survivors)

Let φ: G_1→G_3 be structure-preserving with φ(y₁)=ξ₃, φ(ξ₁)=y₃ (the 2+1 split).
By Λ(4):

* (N1) φ̄(λ_1(y)) = λ_3(ξ): φ maps d₁²Ψ_1 (inside A*₁) to t²Ψ_3 (outside A*₃);
  hence φ(A*₁) ≠ A*₃ — A* is **not** intrinsic in G_i (consistent with the review:
  overgroup isomorphisms need not preserve N or D).
* (N2) λ_i injective for all i (else Λ1), so im λ_i is a plane, [B_i:Ψ_i] ≥ 8,
  A*/Ψ_i ∩ im λ_i = ⟨λ_i(y)⟩.
* (N3) Φ(Y_y) and Φ(Y_ξ) are incomparable in every G_i (Λ4; one direction is automatic).
* (N4) No intrinsic T_i ≤ A* (as in Λ2) contains a square of the y-class.
* (N5) For every k: |{g∈dB_i : g^{2^k}=1}| and |{g∈tB_i : g^{2^k}=1}| are swapped between
  G_1 and G_3 (L5 review), and (γ) gives no involution in dB_i (dB_i ∩ H = ∅).
  So y-class and ξ-class of G_1 have the same element-order *multiset* as the
  ξ-class and y-class of G_3 respectively.
* (N6) In (γ-swap): hits at level k₀ only in dh_{v1}F, dh_{v2}F, th_{v3}F (with the
  labelling of L5), c_{k₀}(dF)=c_{k₀}(tF)=0 (L5 review §§4–5).

(N1)–(N4) are new; they hold in all 20 residual cells.

## 5. Refined residual list for O2.2 / O2.8

The 20 cells of §1 survive only in the sub-cells where (N2)–(N4) hold, i.e.:

(γ-ξy | γ-swap | γ-both) × (e'=4 | e'=3∧E≤R∧E∩YC≠XC∩YC) × (q=2 | q=4)
∩ { d²∉Ψ_i, rank B_i/Ψ_i ≥ 3, Φ(Y_y)⊄Φ(Y_ξ), (N4) } .

Closed this round (sub-cells of all 20 cells): d²∈Ψ_i (Λ1, includes [B_i:Ψ_i]=4,
Λ3); Φ(Y_y)≤Φ(Y_ξ) (Λ4); y-square in an intrinsic T≤A* (Λ2).

I could not close the remaining part. The obstruction is exactly an abstract
group G (≅ all G_i) with top B, kernel K_G and two index-2 overgroups Y, X of B,
no automorphism swapping them, carrying **two** realisations of the (A*, d, t) data
with the roles of Y and X interchanged (A*₁ ⊇ Φ(Y)Ψ, A*₃ ⊇ Φ(X)Ψ, A*₁ ≠ A*₃ as
subgroups of B). Any intrinsic invariant distinguishing the pair (B ⊂ Y) from
(B ⊂ X) *in a direction forced by (Sq1)/(Sq2)* closes the cell (S★); invariants
that only separate them without a forced direction (e.g. |Φ(Y)|≠|Φ(X)|, order
multisets) do not.

Suggested next attack: a level-two analogue of λ (c ↦ g⁴ modulo a suitable intrinsic
subgroup). It needs an analogue of (Sq1)/(Sq2) one level down (t⁴ versus d⁴ in A*),
which requires information about A*/Φ(A*) that is not yet available. Alternatively (unverified idea) combine (N1) with the α-transport α(YC)=YC,
α(E)=XC: a swap φ maps [K_1, Y_y] = YC onto [K_3, Y_ξ], the commutator of the
ξ-line in G_3 (computed as XC + (K_3-correction)); comparing dimensions with
e'=3 ∧ E≤R might contradict E∩YC≠XC∩YC. Not checked.

## 6. GAP screen (`leaf_O2_b_lambda.g` / `.out`)

All non-abelian groups of order 64, all markings (M,N normal of index 4, P/M cyclic,
P/N non-cyclic, MN=P; K ⊃ M maximal, D=M∩N, G_i the three maximals ⊃ N) and all
normal H≤K of index 4 with P/H non-cyclic, HN=P, H∩N⊄D; A*=H∩D, B=H∩G_i.
Checked, with Ψ := Φ(B)[B,G]G' (no CD data, so K_i omitted — the K_i-part of Λ(1) is
the proved K_i ≤ C ≤ A*):

* S1 Ψ ≤ A*; S2 (Sq1)/(Sq2) on every coset of B in G; S3 g² mod [B,G]B²·(normal
  closure) constant on cosets; S4 λ a homomorphism mod Ψ.

Result: 3920 markings, 10752 H, 32256 (H,G_i) instances, **bad=0** (230 s).
The y-class square lies in Ψ (Λ1 closes) in 31680 instances, not in 576; in all
31680 such instances λ(ξ)=λ(ξy) (consistency check). These small orders are far
below real witnesses (|P| ≥ 2^15 in O2) — the screen only validates the group
theory of Lemma Λ, not existence of survivors.

## 7. Five-line status

1. Proved: Lemma S★ (absolute separation ⇒ quotient proof), Lemma Λ (intrinsic
   square-class homomorphism), closures Λ1–Λ4.
2. Closed: in each of the 20 residual (γ)-cells of R1.2a/R3.2a, the sub-cells
   d²∈Φ(B_i)K_iG_i', [B_i:Ψ_i]=4, Φ(Y_y)≤Φ(Y_ξ), y-square in intrinsic T≤A*.
3. Reduced: those 20 cells to their sub-cells satisfying (N1)–(N4).
4. Untouched: R1.1, R1.2b, R1.3, R2.2, R2.3, R3.1, R3.2b, R3.3.
5. Failed: leaf_O2 is not closed.

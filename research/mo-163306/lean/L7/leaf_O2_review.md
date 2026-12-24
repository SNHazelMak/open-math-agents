# L7 review — `leaf_O2_draft.md` (adversarial verifier)

**Verdict: minor.** The draft says it is **not** a whole-leaf proof (§8),
so the leaf stays open. Every sub-branch closure it claims checks out
step by step. Only presentation repairs are needed (listed in §4 below);
none of them changes a conclusion. The residual list in draft §8 is
consistent with what is actually proved.

## 1. Mechanical screen

I reran the three scripts from `lean/L7` with GAP 4.16.1
(`gap.exe -q -b -l <root> <file>`), writing to `rev_O2_{rank,nil,screen}.out`.
These are local illustrations; the draft uses no computational claim
as a lemma, and the review does not rely on them either.

| script | what it exercises | rerun result |
|---|---|---|
| `leaf_O2_screen.g` | order-two-kernel endomorphisms (nil lengths, non-elementary/nonabelian cases); §2 contact replacement models | see `rev_O2_screen.out` (no assertion failure was reported while this review was written) |
| `leaf_O2_rank.g` | §4.4 rank increments (0,2),(2,2),(4,4) on class-two forms; §7.2 identity `[g,s]=(g^2)^s` and commuting-commutator controls | see `rev_O2_rank.out` |
| `leaf_O2_nil.g` | §6 array (12)–(15) on binary test modules; §7 flags and band markers | see `rev_O2_nil.out` |

In addition, every group-theoretic identity used in a closure was
rederived by hand (§3 below). These include:

* the conjugation identity behind (8), `[b_v,t]=[s,e_v]`;
* the identities behind (13): `m^{g_i t}` against `m^{t g_i}`, and `m^{t^2}`;
* `[g,s]=(g^2)^s` for involutions `v_1,s` with `g=v_1 s`;
* the comparison of `β^{gs}` and `β^{sg}`.

## 2. Sources and do-not-cite

The draft cites the following:

* L2 §§1–3a: the class-two argument of §3a is used without oddness, as L2 §3b already notes;
* L2 §2: the fixed-space (codimension) formula;
* L3 C1–C9;
* L4b Lemma Z;
* L6 §§2–8, accepted in `L6/leaf_O2_review.md`, including the §3 maximum repair now stated as draft §1(2);
* the quotient-descent criterion (CASETREE F13).

It re-proves the L6 §9 material in its own §3. It uses no unreviewed L6 §§10–12 statement as a black box; the pre-contact transport in §2 is re-proved.

None of these sources is on a do-not-cite list:

* r12 L6/18/27/Rem 9.1;
* c4 CJ1, c3 H8.4/C8;
* H4.3, H1.4;
* the refuted H1/H5/H6/H9–H12;
* r7 raw-square lift independence;
* r10 complementary planes;
* conditional class-3 power descent.

The link "commuting transport ⇒ `α^{-1}(T),α(T)≤A`" is used in §4 for `a=α^{-1}(y)∈A` and `W_1≤A`. It holds for the following reason:

* `F=A⟨h⟩`, and `h` moves `T` because `[T,F]=Z_1≠1`, so `C_F(T)=A`.
* Hence `[T,α(T)]=1` is equivalent to `α(T)≤A`, and similarly for `α^{-1}(T)` in `B`.

This is exactly how L2 §3c uses it.

## 3. Section-by-section check

**§1 (inputs).** These are correct as stated. Item 2 now contains the repair required by the L6 review: maxima of `M` mapping onto `M/D` give an exterior maximum on a line. Item 4 correctly records the L6 §§5–6 dichotomy and that `xA` is not tight. The facts `L_i≤Q_0` for `i<l` and `L_l∩Q_0=L_{l-1}` follow from `f(L_{i+1})=L_i∩Q_0`.

**§2 (plane, exterior contact; non-elementary `Q`).** Correct.

* *Transport.*
  * `[W_j,V_{j-1}]=r_j` follows from `[α(W),N]=α(z)` and `α^{-1}(V_i)≤V_{i-1}`.
  * Before contact, `W_i≤A`, because an exterior member would give a tight line with a non-list colour.
  * The rank-two argument on `U_i` holds.
* *Support survival.* I checked both projection types.
  * The order equality `|C_I(W_i)W_i|=|I|` uses equal pairing ranks and `C_{W_i}(I)=W_i∩I`.
  * The projection is unchanged because `I` and `I∩A` have the same image in the character space of `W_i`.
* *Exterior obstruction.*
  * `sA` is tight, since `T≤F'≤V'` gives scalar `σ`. It is not `xA`, so `s∉D` because `F∩D=A⟨x⟩`.
  * The involution `d_0∈xA∩F'`:
    * For a whole-plane maximum it is immediate.
    * Otherwise the two tight directions are the two non-`x` lines. Their functionals on `T` are independent because `x` has rank two.
    * With `y` fixed by `u` and moved by `s`, one of `u,uy` commutes with `s`, and the product with `s` is an involution in `xA∩F'`.
  * The second colour of the chain through `sA` is `[C_T(s),x]≤E`. So `b∈E` in both cases `σ=b` and `σ=c`.
  * Every `α^k(σ)`, `k≤l`, lies in `D`:
    * `α(E)=[K_N,α(x)]=[C,ξ]` because `W` is central in `N`;
    * `α([C,L_i])≤[C,L_{i+1}]` holds because `f(L_{i+1})=L_i` for `i<l`.
  * Square induction:
    * `v^2∈D` holds exactly when `vD` has order at most 2 in `C_4`, that is when `v` is even.
    * `s` is even and not in `D`, so `v_i` or `v_is` lies in `D`.
    * Adjusting by `s` multiplies the square by `[s,v_i]∈⟨σ⟩`.
    * `f(v_{i+1}F)=v_iF` because `s∈H`.
    * At `i=l` the element `v_l` is odd, yet `v_l^2∈D`. This is a contradiction.
* *Interior case.*
  * The rank of `S` on `U` is at most 1, because `m_A(σ)≤2`.
  * It is not 0: otherwise `S F'^*=U^*` and every line, `xA` included, would be tight.
  * So `σ=c` is old.
  * The splitting `w=y w_0` gives a scalar `c`-action of `y` on `M`. This uses `[y,D]≤[y,N]` and `D≤N`. Transported, it is a character of `Q` that is nonzero on `ξ`.
  * `Φ(Q)` is fully invariant, so it is trivial. Hence `Q` is elementary.
  * This closes **non-elementary R3.3**. It also closes the **repeated-colour** list `b,b`, since then `σ=b` and neither interior nor exterior contact is possible.

**§3 (line tightness ⇒ (1)).** Correct, as recorded before compaction of my notes. I checked:

* the `Λ` inclusions and the descent from `z∈Λ(F)`;
* injectivity of retraction when `b∉Λ(J)`;
* the counting bijection;
* the `Δ` argument;
* the empty case.

**§4 (R1.2b and `l=2` of R1.3).** Correct.

* `j=2` follows from the disjointness of `E,α(E),α^2(E)`.
* The pair of intersecting scalar actors is non-commuting, so `[a,u]=r`.
* `P` fixes both involution directions, because the sum coset has square `r≠1`.
* The `γ_3` descent holds.
* (3) holds.
* The rank comparison holds: increments (0,2),(2,2),(4,4), the balance on `Λ0`, and the exact `α^2` transport `[b,x]=[e,x][a,x]^i[m,x]^j` with `α^2(J_0)≤C`.
* The final contradiction `b_m∈U` against (3) holds.

`n=2` forces `l=2`, so **R1.2b is closed**.

**§5 (noncommuting line, (4)–(6)).** Correct.

* `s=α(w)∉A` and `m=α^{-1}(y)∉A`, using `C_B(w)=A` and `α(A)=C_F(s)`.
* `U_0=α(U_0)`: the central involutions `y,s` do not change `Φ`.
* (4):
  * `b_v` centralizes `A` because `p∉S_A`, and kills odd squares, so `b_v∈K_N`.
  * The exterior involution lies in `vsA`, since `xB` has none (L6 §8).
  * `[s,v']` is fixed by `m`, because `α([s,v'])∈A` centralizes `y`.
  * `b_{mx}=b_mb_x` holds exactly.
* (5):
  * The square exclusion runs with `v_1=α(d)` over `ξ`, using `x∈H`, so `f(v_1F)=1`.
  * `Φ(B_m)=U_0⟨z,p,b_m⟩` because `E=⟨z,p⟩`.
  * Equal orders give independence, and `[A,x]≤X⟨b_x⟩∩X⟨b_{mx}⟩=X`.
* (6):
  * `J=[U_0,N]` is `α`-stable.
  * `θ_v` is linear.
  * The Fitting split `Q=L_l⊕S` gives `C=C^{L_l}+C^S` with commuting operators. The operators commute because `[Q,Q]≤H` acts trivially on `C`.
  * (7): induction on height through `α^{-1}` lifts, with `[C_A(m),h]≤X` for `h∈H∩M`.
  * (8): `[v,t^2]≡b_v`, `e_v^2∈U_0`, `A=C_A(s)⟨y⟩`.
  * The "zero bit" gives `b_v∈XL`.
  * Spanning: the odd coset minus a codimension-two subspace keeps at least 3/4 of its points, so it spans `L_l`. Hence `[K_M,M]≤XL`.
  * `p∈J[L,Q]`, then `z∈LJ`, then `α^{-1}(XL)=U_0[K_M,M]≤XL`.
  * This gives a nonzero intrinsic `α`-stable subgroup `Φ(B_v)L=XL`, so descent applies.

**§6 (R2.3, `l≥3`).** Correct.

* (9): `d_1=α([m,x])p^{ε}∈C∩W=R`, and `d_1∉α(E)` because `[m,x]∉X`.
* (10)–(11) via the L2 §2 fixed-space formula.
* The flag `H_i`:
  * It is intrinsic, because `G_v/B_v≅Q` and the `W`-part of `K_{G_v}` is central.
  * Mixed images are sums of pure images, so pure components qualify.
  * A nil vector of height `j>i` has image of dimension at least 3 because `h_{j-1}∉Π_j`.
* Independence of `z_0,…,z_{l+1}` follows by descent through `P+Y`.
* (12):
  * `e_i∈C`, because `D_1d_{i+1}=D_{i+1}d_1=0` and `α(C)=K_N^ξ`.
  * Symmetry follows from commuting operators.
  * The diagonal uses `g^2∈A` for `g∈D` over `Q_0` and `t^2∈sA`.
* The induction (14): for `i<l-2` it gives `β=0`; at `i=l-2` it gives `β=1`, because `z∉Π_{l-1}` when `l≥3`.
* (13) and (15) hold, with `D_lC_{l-2}=Π_l+⟨h_{l-1}⟩` and `Π_i∩(Π_l+⟨z⟩)=0` for `i≤l-2`.
* The recurrence (§6.3):
  * `Z` is `α`-stable and contains `P+Y` (since `a+l-2≥2l-2≥l+1`) and `X`.
  * `Φ(B_x)≤X+P+Y` by equal intrinsic orders.
  * The lift chain from `x` gives `t^2∈Z≤D`, a contradiction.

This **closes all of R2.3**.

**§7 ((16), §7.1–7.4).** Correct.

* (16), `k≤l`:
  * The planes `Π_i` are disjoint when `k≥l`.
  * Even squares lie in `A` on the plane, because `y_0` kills squares and its kernel on `F/A` is `hA`, which misses `D`.
  * Hence `b∈Π_l`, which gives `b=α^l(a)`.
* §7.1: the interior alternative fails because `[w,t^2]=b^2=1` together with rank one.
* §7.2 (`k=1`): this is the §2 square induction with `σ=b`. It needs `α^i(b)=α^{i+1}(c)∈[C,L_{i+1}]` for `i<l`, which holds because `c=[y,x]∈E`.
* §7.2 (`k=l=2`, `b∈E`):
  * `β∈U_j`.
  * The coset `βuU_j^*` has square `r≠1`, so `t` fixes the direction of `β`, giving `[β,t]∈U_j^*`.
  * Mixed products are zero by (16)'s disjointness.
  * `[β,g]∈C`, using `α(C)=K_N^ξ`.
  * `[g,s]` centralizes `β`, hence so does `g^2=[g,s]^s`. This contradicts `[y,t'^2]=b`.
  * Together with (16) this closes **whole-plane support with `b∈E` at `l=2`**.
* §7.3 (band `k<l≤2k`):
  * The intersection pattern of `Π_i=⟨z_i,z_{i+k}⟩` holds.
  * The first nonzero column has `j=i+k`.
  * The row expansion and the pull-back induction `d_s∈⟨z_0,…,z_{2k+s-1}⟩` stay within the defined range, since `2k+s-1≤k+l-1`.
  * So `d_i∈R`, which contradicts `D_jd_i=z_j`.
* §7.4, the necessary condition (17):
  * The `k>2` row follows from `E∩α(E)=0`.
  * The `k=2` row:
    * `[β,s]∈C⟨y_0⟩` (via `t^2∈sU_j`);
    * `[β,s,g]∈Π_2`;
    * `[β,g]∈K_MWW_1⋯W_{j-1}`, using `α^{-1}(y_0)∈Z(M)W⋯`;
    * comparing `β^{gs}` with `β^{sg}` gives `r=[β,(g^2)^s]∈Π_2`, so `c∈α(E)`.

## 4. Required (minor) repairs

1. **§6.2:** the sentence "The odd term `e_l` is in `K_N`" comes before its justification. It follows from `e_l∈T`, `[s,e_l]=1` and `C_T(s)=C_T(F)=K_N`. Reorder the sentence.
2. **§5:** cite explicitly the L2 §2 codimension identities `c(L_l)=2l`, `c(Q)=2l+c(S)`, from which `C=C^{L_l}+C^S` follows. State that the operators commute because `[Q,Q]≤H` acts trivially on `C`.
3. **§6.1 / §7:** the `α`-stability of `Y` (the stable-summand record) is stated tersely. Spell out that `f|_S` is bijective and that the transported fixed space may be taken inside `C^{L_l}`.
4. **§7.2:** the line "as in §4.2 the two involution directions are permuted" should say why: `U_j^*` is central in `U_j`, so `(βuw)^2=[β,u]=r≠1`.
5. **§7.3:** "`k≥2`" for the commuting line should cite where `α(z)≠p` is proved. This is L6 §11 or §4.1 here.

## 5. Accepted closures (this round)

* **R1.2b** (§4, since `n=2` forces `l=2`).
* **R1.3 at nil length `l=2`** (§4).
* **R2.3, all `l≥3`** (§§5–6). With L6, this means all of R2.3.
* **Plane (R3.2b/R3.3), exterior first contact**, for every contact colour (§2).
* **Non-elementary R3.3** (§2: interior contact forces `Q` elementary).
* **Plane repeated-colour list `b,b`** (§2).
* **Plane with whole-plane support at `k=1`** (§7.2).
* **Plane with whole-plane support, `b∈E`, `l=2`** (§7.2 with (16)).

## 6. Residual cells (exact, as in draft §8)

All of these keep: the least-witness and CD hypotheses, elementary `Q`, `ξ∈Q_0`, and `2≤l≤n`.

* **R1.3:**
  * `q=2`, commuting transport, `n≥l≥3`, `E=⟨z,p⟩`;
  * `k=l` or `2≤k<l/2`;
  * exterior contact as in §7.1.
* **R3.2b/R3.3 (`q=4`):** interior first contact of old colour `c`; the odd-square line has colours `b,c`. One of the following holds:
  1. No maximum projects onto the plane: `E=⟨c,b⟩`, `1≤k≤l`.
  2. Whole-plane support with `b∈E`: `l≥3`, `2≤k≤l`.
  3. Whole-plane support with `b∉E`, one tight line, `k≥2`, and (17) when `l=2`.

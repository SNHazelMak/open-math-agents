# leaf_O4_equalEven — L7 REVISER draft

**Status:** not proved. This round closes two more EE2 sub-cells at b_0 = 8 (type (0,0) fails the certificate); the open residual list is in §5.
**Builds on:** `L4b/leaf_O4_equalEven_draft.md` (with the L4d repairs), `L5`, and `L6/leaf_O4_equalEven_draft.md` plus `_review.md`. The L6 review verdict was "accept".
**Notation:** as in L6 §1–§3. a = 2, e = 4, I = U, M = HL, D = FL. H/X and J/X are elementary of rank 3, with J/X = Λ ⊕ ⟨s⟩ and s = t²X. The pairings are θ : (J/X)×(B/U) → U and β : (H/X)×(C/U) → R, and b_0 = |E/C|·… ∈ {4, 8} (L6 §6).

## 0. Repairs required by the L6 review (now incorporated)

1. **L6 §4 (EE2s cuts).** After "Z ∩ P_0 is …", add:
   *Since f is injective on Z, f(Z∩P_0) = f(Z) ∩ f(P_0) = P_0 ∩ P_1 = ⟨α⟩, so Z∩P_0 is a line.*
   The rest of §4 is unchanged.
2. **L6 §1.** The tests used by the cell sieve are exactly these three:
   - the displacement test (1);
   - the growth bounds (3);
   - the singleton-family bound p_f^{2(k−1)}.
   No other §1 statement is used.

## 1. Closed so far

These cells are closed and are cited, not re-proved:
- L4b: §2 (paired exit), §6 (inclusions), §7 (large image), §8 (the |[C,N]| = 4 cut).
- L4d: repairs to the L4b cuts.
- L5: the sub-cells listed in CASETREE (L5 rows).
- L6: EE2t-cover, the full-cover tensor certificate (`L6/leaf_O4_equalEven_tensor.py`, output `268 248082 0`).

## 2. New theorem: full pairing at b_0 = 8 without the cover hypothesis

**Theorem A.** In any EE2 configuration with b_0 = 8, the pairing β is isometric to the transpose of θ. Explicitly:
- H/X ≅ B/U and C/U ≅ J/X;
- β(h, c) = θ(j(c), b(h)).

This holds whether or not [X,H] is a cover.

*Proof.*
1. b_0 = 8 = [H:X], so the subgroups A_± of the L4b §2 word satisfy XA_- = H and XA_+ = J.
2. The L4b §2 word identifies (A_-, E) with (E, A_+). It therefore induces the quotient isomorphisms H/X → E/C = B/U and C/U = E/B → J/X.
3. For b ∈ B, c ∈ C and a ∈ A_± we have [bc, a] = [c, a], because B = Z(H) and the commutator is bilinear modulo the relevant kernels.
4. Hence the two commutator pairings coincide under the identifications in step 2.

The cover hypothesis was used in L6 only to obtain b_0 = 8. ∎

**Corollary A′.** The L6 §3 line-test certificate applies verbatim to every b_0 = 8 row. That test uses only generic EE2 facts:
- R = Ω1 Z(G_v);
- G_v/J is elementary;
- 2C ≤ R;
- C_C(F) = UW;
- the f0 row has rank 2 with kernel w;
- the kernel pencil is ≅ θ|Λ;
- the strict fixed index gives line-tensor rows of size ≥ 4.

None of these uses the cover hypothesis. The only change is that the tensor tests on θ must be relaxed to the following list (CD), which is valid for every b_0 = 8 row:

- **(CD1)** Rows l, m, l+m (Λ) have rank ≥ 2. Reason: strict fixed index on B for M − H, since L ≤ M.
- **(CD2)** Every non-zero combination of columns has rank ≥ 2. The columns of θ are the rows of β (H/X). Reason: strict fixed index on C for P − J.
- **(CD3)** There is no zero row or zero column. Reason: C_P(E) = X, and faithfulness.
- **(CD4)** There is no (plane × plane) zero block. Otherwise the weight would be 2|X||E| > m.

The cover condition is the extra requirement "every row has rank ≥ 2". In the non-cover case, CD1 and CD3 force **exactly one** rank-one row j0. This row lies outside Λ. It produces:
- a J-side member X⟨j0⟩;
- an H-side plane Y/U = ker θ(j0, ·).

### Equivariance and the norm identity (encoding used by the certificate)

Let t act on the outputs by (t−1)e = α·c(e), where c(e) is the u-coordinate of e. On the bases:
- rows: tl = l, tm = m + e_L·l, ts = s;
- columns: ty = y, tx = x, tv = v + e_B·y;
- each basis pair satisfies θ(tj, tb) = θ(j, b) + α·c(θ(j, b)).

The norm identity says that the s row, evaluated on t-fixed columns, lies in ⟨α⟩. Here e_L, e_B ∈ {0, 1} record whether t moves Λ and whether t moves B/U.

### Hand-closed action types

- **e_B = 0 ⇒ e_L = 0.** Apply equivariance at (m, ·): with every column t-fixed, it reads θ(l, b) = α·c(θ(m, b))·(…). So the l row lies in ⟨α⟩, which contradicts CD1.
- **(e_L, e_B) = (0, 1) is impossible.** Equivariance at (·, v) puts the Λ-entries of column y in ⟨α⟩. The norm identity puts θ(s, y) in {0, α}. Then column y has rank ≤ 1, which contradicts CD2.

Both cases were also confirmed by the enumerator, which returned 0 θ for each.

### Certificate runs (`L7/leaf_O4_equalEven_b8.py`, `L7/run_b8.py`)

| (e_L, e_B) | θ classes passing CD | marked pairs | equal valid triples |
|---|---|---|---|
| (0,1) | 0 | — | **0** |
| (1,0) | 0 | — | **0** |
| (1,1) | 332 | 291,826 | **64** |
| (0,0) | 124 (mod GL(Λ)×GL(B/U), s row normalised) | 1,017,981 | **85,869** (466 s; `out_b8_00.txt`) |

**Validation.** With e_L = e_B = 1 and the old strict tests (all rows rank ≥ 2), the new enumerator reproduces exactly the 268 θ of L6 `ee()`. The L6 cover result 0 is therefore reproduced as a special case.

**Structure of the (1,1) survivors** (raw count before the line test: 2380 CD-valid θ). Of these:
- 1996 are cover;
- 192 have a unique rank-one row s;
- 192 have a unique rank-one row s + l.

In both non-cover families the rank-one row has image ⟨α⟩. Every one of the 64 line-test survivors is non-cover. Every survivor has f0 ∉ Y (`chk_f0.py`), so the "f0 ∈ Y" cut does not apply.

Example survivor: A = ((1,0,2),(2,4,2),(0,1,1)), with the s row image ⟨α⟩. In group terms the survivors have:
- [B, t²] = ⟨α⟩, or [B, t²·l̂] = ⟨α⟩;
- a J-side member X⟨t²⟩ (or X⟨t² l̂⟩) of index 4 in J;
- |[B, L]| = 8 and image dimension 3.

These are exactly the EE2t conditions, so the survivors are consistent with EE2t.

## 3. Consequences for the residual cells

- **EE2t-moveΛ, b_0 = 8.** Now reduced to the 64 tensor types (W8n): non-cover, with the rank-one row j0 ∈ {s, s+l}, θ(j0, ·) = ⟨α⟩, and f0 ∉ Y. The L6 description ("unique H-side intermediate member, f(E) ≤ X, [X:E] ≥ 64, no J-side plane member containing s") is still valid. It is now joined to the explicit tensor list.
- **EE2t-fixΛ, b_0 = 8.**
  - With t moving B/U: closed (types (0,1) and (1,0) above).
  - With t trivial on both Λ and B/U, type (0,0): **not closed**. There are 85,869 equal valid triples (cell W8f). The first survivor class has s row (0,0,8), which is rank one, so it is non-cover. The line test alone is far too weak here, and a new invariant is needed.
- **b_0 = 4 (all of EE2s, and EE2t with b_0 = 4).** Untouched this round. Theorem A does not apply here: the pairing is only partial, a 2-dimensional subspace of H/X.

### Ideas tried, not completed (for W8n)

- **Lattice comparison.**
  - M has a coatom Y of index 2 below H and an atom B⟨c0⟩ of index 2 over B.
  - N has X⟨j0⟩ of index 4 below J, so N must have a coatom K of index 2 with KX = J.
  - To use this, one needs a proof that the lattice isomorphism respects these indices. Not done.
- **Descent.** Since ⟨α⟩ = [E, j0], pass to G/⟨α⟩ and apply the e = 3 leaves. Blocked: the descent does not preserve equalWeight.

## 4. Reproduction

All commands run from `lean/L7`:
- `py run_b8.py 1 1` takes about 35 s and gives 64 survivors.
- `py run_b8.py 0 1` and `py run_b8.py 1 0` each give 0.
- `py run_b8.py 0 0` reduces to 124 classes in about 75 s; the line test takes several more minutes.
- The validation (strict tests reproduce L6's 268) is the `strict=True` flag in `enum` with `cd_ok`.
- `chk_f0.py` is the f0 ∈ Y filter on the (1,1) survivors.

## 5. Updated residual list for leaf_O4_equalEven

| cell | status |
|---|---|
| EE1r | open (unchanged from L6) |
| EE2l | open (unchanged) |
| EE3s | open (unchanged) |
| EE3l | open (unchanged) |
| EE2s-fix | open; b_0 = 4 (unchanged predicate) |
| EE2s-move | open; b_0 = 4 (unchanged predicate) |
| EE2t-fixΛ | b_0 = 8 with t moving B/U: **closed**; b_0 = 8 type (0,0): open, W8f (85,869 line-test survivors); b_0 = 4: open |
| EE2t-moveΛ | b_0 = 8: **reduced** to W8n (64 explicit non-cover tensor types, rank-one row s or s+l with image ⟨α⟩); b_0 = 4: open |
| EE2t-cover | closed (L6) |


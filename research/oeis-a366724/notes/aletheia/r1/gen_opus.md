# R1.H3 — round 1 generator (opus): a complete elementary proof

Status: **complete proof of H3, no known gaps.** Every lemma below is marked PROVED (informal proof given)
and was checked numerically for all k ≤ 40 (all 2 968 170 arithmetic progressions with ≥ 2 points, every
lemma, 0 failures; see §5). No step uses a finite computer check; the only arithmetic facts are
inequalities between natural numbers.

Route: we prove the refined invariant of context §4.1 in the equivalent form

> **Theorem A.** If indices a_0 < a_1 < … < a_L of points of Q_k form an arithmetic progression of
> positions, then a_L ≥ T(L) = L(L+1)/2, and more precisely L + 1 ≤ r⁺(a_L) (row of the last point).

The key new ingredient is a **stay budget** (Lemma 9): the total number of "stays" (steps that do not
change the row) is at most r_0 − 1, where r_0 is the row of the first point. Its proof needs only three
structural facts about rows that contain two AP points and are entered from earlier rows (Lemmas 6–8),
each proved by comparing the step counts of "transition" steps (Lemma 5), which are strictly increasing.

Scripts (next to this file): `check_lemmas.py` (every lemma, all APs, k ≤ 40; output
`check_lemmas_k40.txt`), `h3_direct.py` (H3 exactly as stated in Lean, brute force, plus the
reformulation identities, k ≤ 16), `tightness.py` (non-vacuity / sharpness statistics),
`check_stays.py` (stay budget on maximal APs, k ≤ 40), exploration scripts `explore*.py`, `crude1.py`.

---

## 0. Notation and conventions

Everything is a natural number. Fix k ≥ 2 and put

* K := k + 1, T(n) := n(n+1)/2 (so T(n) − T(n−1) = n), N := T(k−1) + 1;
* G_r := K − r for 1 ≤ r ≤ k (so G_r ≥ 2 for r ≤ k−1 and G_k = 1);
* S(r) := Σ_{s<r} s·(K − s) (this is the Lean `∑ s ∈ Finset.range r, s * (k + 1 - s)`).

**Gaps.** For 1 ≤ m ≤ N let ρ(m) be the unique r ≥ 1 with T(r−1) < m ≤ T(r) (so ρ(N) = k because
T(k−1) < N ≤ T(k) as k ≥ 2), and g(m) := K − ρ(m) = G_{ρ(m)}. Row r (r ≤ k−1) consists of the r gaps
m ∈ (T(r−1), T(r)], all equal to G_r; row k consists of the single gap N, equal to 1.

**Points.** p(m) := g(1) + … + g(m) for 0 ≤ m ≤ N ("position of index m").

**Row of a point.** For 0 ≤ m ≤ N let r⁺(m) be the unique r ≥ 1 with T(r−1) ≤ m < T(r)
(r⁺(N) = k). R_r := {m ≤ N : r⁺(m) = r}; for r ≤ k−1 this is the interval [T(r−1), T(r)−1] of r
indices, and R_k = {T(k−1), N}. Note g(m+1) = G_{r⁺(m)} for m < N (the gap right after a point
belongs to the row of that point).

**Progressions.** An *AP* is L ≥ 0 and indices a_0 < a_1 < … < a_L ≤ N with p(a_i) − p(a_{i−1}) = d
for 1 ≤ i ≤ L, where d ≥ 1. Step i has *count* n_i := a_i − a_{i−1} and *window* the gaps
a_{i−1}+1, …, a_i (their sum is d). Put

* r_0 := r⁺(a_0), G_0 := G_{r_0}, R := r_0 − 1, μ := ⌈d / G_0⌉ (so μ·G_0 ≥ d > (μ−1)·G_0, μ ≥ 1);
* P_y := #{i ≤ L : r⁺(a_i) = y}; row y is *heavy* if P_y ≥ 2; s_y := P_y − 1 if y is heavy, else 0;
* a heavy row z is *entered* if a_0 < T(z−1) (some AP point lies before R_z); otherwise z = r_0.

Since the a_i increase and each R_y is an interval, the AP points in R_y are consecutive terms of the
AP (a block a_i, a_{i+1}, …).

**Transitions.** If R_y contains an AP index and some AP index is ≥ T(y) (lies after R_y), let λ_y be
the largest AP index in R_y, ν_y the next AP index (the least AP index ≥ T(y)), and τ_y := ν_y − λ_y
("the transition out of row y").

---

## 1. Reformulation

**Lemma 0 (structure of Q_k). PROVED.**
(a) g is nonincreasing on [1, N] and g ≥ 1; (b) p is strictly increasing and
p(b) − p(a) = Σ_{a<i≤b} g(i) for a ≤ b; (c) for 1 ≤ r ≤ k−1 and 0 ≤ s ≤ r,
p(T(r−1) + s) = S(r) + s·G_r, and p(N) = S(k) + 1; (d) the sum of the gaps of row r ≤ k−1 is r·G_r;
(e) the Lean point set
Pt := {0} ∪ {S(j') + (r+1)(K − j') : 1 ≤ j' < k, r < j'} ∪ {S(k) + 1} equals {p(m) : 0 ≤ m ≤ N};
(f) for 2 ≤ j ≤ k−1, S(j) + (j−1)(K−j) = p(T(j) − 1); for j = k, S(k) + (k−1)·1 ≥ S(k) + 1 = p(N).

*Proof.* (a) ρ is nondecreasing, so g = K − ρ is nonincreasing; ρ ≤ k gives g ≥ 1. (b) by definition.
(c) Induction on r: p(T(0)) = p(0) = 0 = S(1); inside row r the s gaps after T(r−1) all equal G_r, so
p(T(r−1)+s) = p(T(r−1)) + s·G_r; and p(T(r)) = S(r) + r·G_r = S(r+1) (definition of S), which is the
value at T((r+1)−1) + 0. Finally p(N) = p(T(k−1)) + g(N) = S(k) + 1. (d) r gaps equal to G_r.
(e) By (c), the points with indices T(j'−1) + (r+1), 1 ≤ j' ≤ k−1, 0 ≤ r < j', are exactly the second
family; together with p(0) = 0 and p(N) = S(k)+1 these are all indices 0..N (every m with 1 ≤ m ≤ T(k−1)
is T(j'−1) + s with 1 ≤ s ≤ j' for j' = ρ(m)). (f) By (c) with r = j, s = j−1:
p(T(j−1) + j − 1) = p(T(j) − 1). For j = k use k − 1 ≥ 1. ∎

**Reformulation of H3. PROVED (given Lemma 0).** H3 for (k, j, t, m) says: there is no t ≤ B(k, j) :=
S(j) + (j−1)(K−j) and m ≥ 1 such that all t − i·m (0 ≤ i ≤ j) lie in Pt (with i·m ≤ t). Writing
q_i := t − (j − i)·m (i = 0..j), these are j+1 points of Pt with common difference m, increasing in i, and
q_j = t. Let a_i be the index with p(a_i) = q_i (Lemma 0(e), unique by 0(b)); then a_0 < … < a_j is an AP
with L = j steps and d = m. Since p is strictly increasing and t ≤ B(k,j), Lemma 0(f) gives
a_j ≤ T(j) − 1 if j ≤ k−1, and a_j ≤ N = T(k−1) + 1 < T(k) if j = k (as T(k) − T(k−1) = k ≥ 2). So

> H3 ⟸ **Theorem A**: every AP satisfies a_L ≥ T(L).

(Theorem A is also equivalent to the refined invariant of context §4.1: the point (R', s') has index
T(R'−1) + s', and Lemma 10 gives L ≤ r⁺(a_L) − 1, which is R' − 1 if s' < R', R' = s' if s' = R'
(index T(R'), r⁺ = R'+1), and k − 1 for the point (k, 1) = index N.)

Numerically: `h3_direct.py 16` checks (e), (f) and brute-forces the Lean statement of H3 itself for all
k ≤ 16 (no counterexample).

---

## 2. Lemmas

All lemmas are about one fixed k ≥ 2 and one fixed AP a_0 < … < a_L with difference d.

### Lemma 1 (strict window comparison). PROVED.
Let a < b ≤ c < e ≤ N with p(b) − p(a) = p(e) − p(c) = d and g(a+1) > g(c+1). Then b − a < e − c.

*Proof.* Put n := e − c ≥ 1 and suppose b − a ≥ n. For 1 ≤ i ≤ n we have a + i ≤ c + i, so
g(a+i) ≥ g(c+i) by Lemma 0(a), with strict inequality for i = 1. Hence
p(a+n) − p(a) = Σ_{i=1}^{n} g(a+i) > Σ_{i=1}^{n} g(c+i) = d. As a + n ≤ b and p is increasing,
d = p(b) − p(a) ≥ p(a+n) − p(a) > d, a contradiction. ∎

### Lemma 2 (heavy rows). PROVED.
Let z ≤ k−1 and suppose R_z contains two consecutive AP indices a_{i−1} < a_i. Then d = (a_i − a_{i−1})·G_z.
Consequently, if P_z ≥ 2: all consecutive AP indices in R_z differ by the same v_z := d/G_z, G_z | d,
s_z·d ≤ (z − 1)·G_z, and d ≤ (z − 1)·G_z.

*Proof.* The window gaps a_{i−1}+1, …, a_i lie in (T(z−1), T(z) − 1], i.e. in row z, so each equals G_z.
If P_z ≥ 2 the AP points in R_z form a block a_i < … < a_{i+s_z} of consecutive AP terms (R_z is an
interval), each consecutive difference equal to v_z = d/G_z, and
s_z·v_z = a_{i+s_z} − a_i ≤ (T(z) − 1) − T(z−1) = z − 1. Multiply by G_z: s_z·d ≤ (z−1)·G_z; and
d = v_z·G_z ≤ s_z·v_z·G_z ≤ (z−1)G_z since s_z ≥ 1. ∎

### Lemma 3 (the last row and d = 1). PROVED.
(a) If d = 1 then L ≤ 1. (b) If d ≥ 2 then P_k ≤ 1; hence every heavy row z satisfies z ≤ k−1 and G_z ≥ 2.

*Proof.* (a) A window with sum 1 is a single gap equal to 1; the only such gap is g(N) (all other gaps are
G_r ≥ 2). So every step uses the gap N, and there is at most one step. (b) R_k = {T(k−1), N} and
p(N) − p(T(k−1)) = 1 ≠ d, so not both are AP indices. ∎

### Lemma 4 (no skipping of long rows). PROVED.
Let 1 ≤ y ≤ k−1 with y·G_y > d. If some AP index is < T(y−1) and some AP index is ≥ T(y), then some AP
index lies in R_y.

*Proof.* Let a_l be the last AP index < T(y−1); a_{l+1} exists. If a_{l+1} ≥ T(y), the window
(a_l, a_{l+1}] contains all gaps of row y, so d ≥ y·G_y > d (Lemma 0(d)), impossible. Hence
T(y−1) ≤ a_{l+1} < T(y). ∎

### Lemma 5 (transitions). PROVED.
(a) If τ_y is defined, τ_y·G_y ≥ d. (b) If y < y' and τ_y, τ_{y'} are defined, then τ_y < τ_{y'}.
(c) If 2 ≤ z ≤ k−1, R_z contains an AP index and τ_{z−1} is defined, then ν_{z−1} ∈ R_z and
τ_{z−1}·G_z < d; in particular, if z is heavy, τ_{z−1} ≤ v_z − 1.

*Proof.* (a) The window (λ_y, ν_y] starts with gap g(λ_y + 1) = G_y (λ_y ∈ R_y) and all its gaps are
≤ G_y (Lemma 0(a)); it has τ_y gaps and sum d. (b) ν_y is the least AP index ≥ T(y) and λ_{y'} ≥ T(y'−1)
≥ T(y) is an AP index, so ν_y ≤ λ_{y'}. Also g(λ_y + 1) = G_y > G_{y'} = g(λ_{y'} + 1). Apply Lemma 1 with
(a, b, c, e) = (λ_y, ν_y, λ_{y'}, ν_{y'}). (c) ν_{z−1} is the least AP index ≥ T(z−1); it is ≤ any AP index
in R_z, hence < T(z), so ν_{z−1} ∈ R_z. All gaps of the window have index ≤ ν_{z−1} ≤ T(z), so they are
≥ G_z, and the first one is G_{z−1} = G_z + 1. Hence d ≥ τ_{z−1}·G_z + 1. If z is heavy, d = v_z G_z, so
τ_{z−1} < v_z. ∎

### Lemma 6 (entry). PROVED.
Let z ≤ k−1 be heavy and entered (a_0 < T(z−1)). Then z ≥ G_z + 1.

*Proof.* Write G := G_z, v := v_z. Let a_q be the first AP index ≥ T(z−1) (it lies in R_z) and
c := T(z−1) − a_{q−1} ≥ 1, f := a_q − T(z−1) ≥ 0, so the window of step q has c gaps before position
T(z−1) and f gaps of row z.
*Case c ≥ z.* Then z ≥ 3 (otherwise a_{q−1} = T(z−1) − c < 0) and the window contains the z−1 gaps of row
z−1 (each G+1) and the gap T(z−2) of row z−2 (equal to G+2), so d ≥ (z−1)(G+1) + G + 2 > (z−1)G ≥ d
(Lemma 2) — impossible.
*Case c ≤ z−1.* Then the c gaps are the last c gaps of row z−1, all equal to G+1, so
vG = d = c(G+1) + fG, i.e. c = (v − f − c)·G. As c ≥ 1, v − f − c ≥ 1 and c ≥ G. Thus z − 1 ≥ c ≥ G. ∎

### Lemma 7 (entered heavy rows force a late start). PROVED.
Let z ≤ k−1 be heavy and entered. Then a_0 ≥ T(G_z); equivalently r_0 ≥ G_z + 1, i.e. G_z ≤ R.

*Proof.* Write G := G_z, v := v_z; so K = z + G, d = vG and v ≤ z − 1 (Lemma 2: d ≤ (z−1)G). By Lemma 6,
G ≤ z − 1. Suppose a_0 < T(G), i.e. r_0 ≤ G.
*Every row y with G ≤ y ≤ z−1 contains an AP index.* For such y,
y·G_y − z·G = y(K−y) − z(K−z) = (z−y)(y−G) ≥ 0, so y·G_y ≥ zG > (z−1)G ≥ d. If y = r_0, a_0 ∈ R_y.
Otherwise r_0 < y, so a_0 < T(r_0) ≤ T(y−1), and the AP has an index in R_z, which is ≥ T(z−1) ≥ T(y);
Lemma 4 applies.
So τ_G, τ_{G+1}, …, τ_{z−1} are all defined (each row has a later AP index, in R_z). By Lemma 5(b) they
are z − G strictly increasing integers, so τ_{z−1} ≥ τ_G + (z − G − 1). By Lemma 5(a) with
G_G = K − G = z: τ_G·z ≥ d = vG. By Lemma 5(c): τ_{z−1} ≤ v − 1. Hence
z·(v − 1) ≥ z·τ_{z−1} ≥ vG + z(z − G − 1), i.e. v(z − G) ≥ z(z − G). Since z − G ≥ 1, v ≥ z,
contradicting v ≤ z − 1. ∎

### Lemma 8 (entered heavy rows have small gap). PROVED.
Let z ≤ k−1 be heavy and entered. Then G_z < G_0 and G_z ≤ μ.

*Proof.* Write G := G_z, v := v_z. a_0 < T(z−1) gives r_0 ≤ z − 1, so G < G_0 and z − r_0 = G_0 − G.
By Lemma 7, r_0 ≥ G + 1. *Every row y with r_0 ≤ y ≤ z−1 contains an AP index:* y = r_0 contains a_0;
for r_0 < y ≤ z−1 we have G < y ≤ z, so y·G_y ≥ zG > d exactly as in Lemma 7, a_0 < T(y−1), and an AP
index ≥ T(y) exists in R_z; apply Lemma 4. Hence τ_{r_0}, …, τ_{z−1} are defined, strictly increasing
(Lemma 5(b)), so τ_{z−1} ≥ τ_{r_0} + (z − r_0 − 1). Lemma 5(a): τ_{r_0}·G_0 ≥ d, so τ_{r_0} ≥ μ.
Lemma 5(c): τ_{z−1} ≤ v − 1. Therefore v ≥ μ + (z − r_0) = μ + G_0 − G, and
μ·G_0 ≥ d = vG ≥ (μ + G_0 − G)·G, i.e. (G_0 − G)·μ ≥ (G_0 − G)·G. As G_0 − G ≥ 1, G ≤ μ. ∎

### Lemma 9 (stay budget). PROVED.
If d ≥ 2 then Σ_y s_y ≤ R = r_0 − 1.

*Proof.* Let H be the set of heavy rows; by Lemma 3(b), H ⊆ [r_0, k−1] and G_z ≥ 2 for z ∈ H.
(i) By Lemma 2, d·Σ_{z∈H} s_z ≤ Σ_{z∈H} (z − 1)·G_z.
(ii) Every z ∈ H with z > r_0 is entered. For it, z − 1 = (K − 1 − G_0) + (G_0 − G_z) = R + G_0 − G_z, and
by Lemma 7 (G_z ≤ R) and Lemma 8 (G_z < G_0):
(z−1)G_z = R·G_z + (G_0 − G_z)G_z ≤ R·G_z + (G_0 − G_z)·R = R·G_0.
(iii) The rows z ∈ H, z > r_0, have pairwise different gaps G_z = K − z, all in [2, μ] (Lemmas 3(b), 8);
so there are at most μ − 1 of them.
(iv) If r_0 ∈ H, its term is (r_0 − 1)G_0 = R·G_0, and G_0 | d (Lemma 2), so μ·G_0 = d; total
Σ_{z∈H}(z−1)G_z ≤ R G_0 + (μ−1) R G_0 = R·d. If r_0 ∉ H, the total is ≤ (μ − 1)·R·G_0 ≤ R·d because
(μ − 1)G_0 < d.
Combining, d·Σ s_z ≤ R·d, and d ≥ 1 gives Σ s_z ≤ R. ∎

(Numerically the budget is sharp: equality Σ s = R occurs, e.g. one row with v = 1; see §5.)

### Lemma 10 (Theorem A / refined invariant). PROVED.
L + 1 ≤ r⁺(a_L); consequently a_L ≥ T(r⁺(a_L) − 1) ≥ T(L).

*Proof.* If L = 0 the claim is r⁺(a_0) ≥ 1, true. If d = 1 then L ≤ 1 (Lemma 3(a)); for L = 1,
a_1 ≥ 1 = T(1), so r⁺(a_1) ≥ 2 = L + 1. Let d ≥ 2 and x := r⁺(a_L). Since r⁺ is nondecreasing, every AP index has
r_0 ≤ r⁺(a_i) ≤ x, so L + 1 = Σ_{y=r_0}^{x} P_y. Each P_y ≤ 1 + s_y, hence by Lemma 9
L + 1 ≤ (x − r_0 + 1) + Σ_y s_y ≤ (x − r_0 + 1) + (r_0 − 1) = x.
Finally a_L ≥ T(x − 1) (definition of r⁺) and x − 1 ≥ L, so a_L ≥ T(L). ∎

---

## 3. Assembly: H3 exactly as stated in Lean

```lean
def H3 : Prop :=
  ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
    t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
    ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
      (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
        t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
      t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)
```

**Theorem (H3). PROVED.** Fix k, j, t, m with 2 ≤ j ≤ k, m ≥ 1, t ≤ B(k,j) := S(j) + (j−1)(K−j), and
assume the ∀-clause; we derive False.

1. *Points and natural subtraction.* For i ≤ j the clause gives i·m ≤ t, so t − i·m is genuine
   subtraction. The three disjuncts say exactly t − i·m ∈ Pt: the first is the point 0 (index 0), the
   second the point of row j' with s = r+1 ∈ [1, j'] (index T(j'−1) + r + 1, Lemma 0(c)), the third the
   point S(k)+1 (index N, Lemma 0(c)). Note k + 1 − j' and k + 1 − s inside the sums never truncate
   (j' < k, s < k ≤ k+1); the Lean `k + 1 - s` is our K − s.
2. *The AP.* For i = 0..j put q_i := t − (j − i)·m (note (j−i)·m ≤ j·m ≤ t). Then q_j = t,
   q_i − q_{i−1} = m, and q_i ∈ Pt (apply the clause to i' := j − i ≤ j). By Lemma 0(e),(b) there are
   unique indices a_i ≤ N with p(a_i) = q_i, and a_0 < a_1 < … < a_j because p is strictly increasing
   and q is. So (a_i) is an AP with L = j ≥ 2 steps and d = m ≥ 1.
3. *Upper bound on the last index.* p(a_j) = t ≤ B(k,j).
   * If j ≤ k − 1: B(k,j) = p(T(j) − 1) (Lemma 0(f)), so a_j ≤ T(j) − 1.
   * If j = k: a_j ≤ N = T(k−1) + 1 ≤ T(k) − 1 because T(k) − T(k−1) = k ≥ 2.
     (The hypothesis t ≤ B(k,k) = S(k) + k − 1 is not even needed here.)
4. *Contradiction.* Theorem A (Lemma 10) gives a_j ≥ T(j). Contradiction with step 3. ∎

Edge cases, explicitly: j = k (step 3, second bullet); the point S(k,k) + 1 is index N in row k
(Lemma 0(c), Lemma 3 handles row k); t − i·m = 0 is index 0, which has r⁺ = 1; natural subtraction is
harmless by step 1; d = m = 1 is covered by Lemma 3(a) (then L ≤ 1 < j); for j ≥ 2 all objects are
well defined.

---

## 4. Lean plan

Put everything in `namespace OMA.H3Aux` (private), in the submission file. No `native_decide`; all
arithmetic goals are linear or products handled by `nlinarith`/`positivity`/`Nat.le_of_mul_le_mul_left`.

**Definitions.**
```lean
def T (n : ℕ) : ℕ := n * (n + 1) / 2          -- or ∑ i ∈ range (n+1), i; prove T (n+1) = T n + (n+1)
def S (k r : ℕ) : ℕ := ∑ s ∈ Finset.range r, s * (k + 1 - s)
def N (k : ℕ) : ℕ := T (k - 1) + 1
-- row of the point with index m: least r with m < T r  (exists since m < T (m+1))
def rp (m : ℕ) : ℕ := Nat.find (⟨m + 1, _⟩ : ∃ r, m < T r)
def gap (k m : ℕ) : ℕ := k + 1 - rp (m - 1)      -- gap m (m ≥ 1) is the gap after point m-1
def pos (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => pos k m + gap k (m + 1)
def IsPt (k q : ℕ) : Prop := q = 0 ∨ (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
    q = S k j' + (r + 1) * (k + 1 - j')) ∨ q = S k k + 1
structure AP (k : ℕ) where
  L : ℕ
  a : ℕ → ℕ
  d : ℕ
  hd : 1 ≤ d
  mono : ∀ i < L, a i < a (i + 1)
  le : ∀ i ≤ L, a i ≤ N k
  step : ∀ i < L, pos k (a (i + 1)) = pos k (a i) + d
```
(`rp (m-1)` for gap m: the gap m belongs to row ρ(m) = r⁺(m−1); for m = N this gives k.)

**Lemma statements (in order).**
* `T_succ`, `T_mono`, `rp_spec : T (rp m - 1) ≤ m ∧ m < T (rp m)`, `rp_eq_iff : rp m = r ↔
  1 ≤ r ∧ T (r-1) ≤ m ∧ m < T r`, `rp_mono : Monotone rp`, `rp_N : 2 ≤ k → rp (N k) = k`.
* Lemma 0: `gap_antitone : 1 ≤ m → m < m' → m' ≤ N k → gap k m' ≤ gap k m`, `gap_pos`,
  `gap_row : r ≤ k-1 → T (r-1) < m → m ≤ T r → gap k m = k + 1 - r`, `gap_N : gap k (N k) = 1`,
  `pos_strictMono`, `pos_sub : a ≤ b → pos k b - pos k a = ∑ i ∈ Ioc a b, gap k i`,
  `pos_row : 1 ≤ r → r ≤ k-1 → s ≤ r → pos k (T (r-1) + s) = S k r + s * (k+1-r)`,
  `pos_N : pos k (N k) = S k k + 1`, `isPt_iff : IsPt k q ↔ ∃ m ≤ N k, pos k m = q`,
  `bound_eq : 2 ≤ j → j ≤ k-1 → S k j + (j-1)*(k+1-j) = pos k (T j - 1)`.
  (Induction on r for `pos_row`; `isPt_iff` by splitting m into 0, rows, N.)
* Lemma 1: `window_strict (ha : a < b) (hbc : b ≤ c) (hce : c < e) (he : e ≤ N k)
  (h1 : pos k b = pos k a + d) (h2 : pos k e = pos k c + d) (hg : gap k (c+1) < gap k (a+1)) :
  b - a < e - c` (proof: compare `∑ i ∈ range n, gap k (a+1+i)` termwise, `Finset.sum_lt_sum`).
* Lemma 2: `heavy_step : z ≤ k-1 → rp (A.a i) = z → rp (A.a (i+1)) = z →
  A.d = (A.a (i+1) - A.a i) * (k+1-z)`; then with `P z := ((range (A.L+1)).filter (rp ∘ A.a · = z)).card`:
  `heavy_bound : 2 ≤ P z → (P z - 1) * A.d ≤ (z-1) * (k+1-z)` and `(k+1-z) ∣ A.d`.
  (The fiber is an interval of i's: `Finset.filter` of a monotone predicate; take min/max.)
* Lemma 3: `d_one : A.d = 1 → A.L ≤ 1`, `rowk_light : 2 ≤ A.d → P k ≤ 1`.
* Lemma 4: `no_skip : y ≤ k-1 → A.d < y * (k+1-y) → A.a i < T (y-1) → T y ≤ A.a i' → ∃ l, rp (A.a l) = y`.
* Lemma 5: define `lam y`, `nu y` via `Finset.max'`/`Finset.min'` of the relevant fibers;
  `tau_ge`, `tau_lt_tau`, `tau_entry`.
* Lemma 6 `entry`, Lemma 7 `late_start`, Lemma 8 `small_gap` — statements exactly as in §2,
  hypotheses `z ≤ k-1`, `2 ≤ P z`, `A.a 0 < T (z-1)`.
  Lemma 7/8 need "z − G strictly increasing naturals ⇒ last ≥ first + (count − 1)": prove
  `strictMono_add : (∀ y ∈ Ico u w, f y < f (y+1)) → f u + (w - u) ≤ f w` by induction.
* Lemma 9 `stay_budget : 2 ≤ A.d → ∑ y ∈ Icc (rp (A.a 0)) k, (P y - 1) ≤ rp (A.a 0) - 1`
  (with truncated subtraction, P y − 1 = s_y when P y ≥ 1 and 0 otherwise — fine since rows with
  P y = 0 contribute 0). Proof: split the sum at the start row; for the entered heavy rows use
  `Finset.card_le_card_of_injOn (fun z => k+1-z)` into `Icc 2 μ`; finish with `Nat.le_of_mul_le_mul_left`.
* Lemma 10 `theoremA : T A.L ≤ A.a A.L` via `Finset.card_eq_sum_card_fiberwise` (fibers of `rp ∘ A.a`
  over `Icc (rp (A.a 0)) (rp (A.a A.L))`).
* `OMA.solution : H3`: intro, build the AP from `q i := t - (j-i)*m` using `isPt_iff` and
  `Classical.choose`, apply `theoremA`, `bound_eq`, `pos_strictMono`.

Expected difficulty: Lemma 0 (bookkeeping of T, rp, pos) and the fiber/interval facts are the bulk;
Lemmas 6–9 are short once transitions (Lemma 5) are available as functions with their three properties.

---

## 5. Numerical verification log

* `python check_lemmas.py 40` → `check_lemmas_k40.txt`: "APs checked 2968170, failures: {}".
  Checked for every k ≤ 40 and every AP (every first point, every difference, every length ≥ 1):
  L0 (gap monotonicity, last gap, position formula 0(c)), L1 on consecutive and transition windows,
  L2 (G_z | d, s_z·d ≤ (z−1)G_z), L3 (a),(b), L4, L5 (a),(b),(c) (c in its general form: any row z ≤ k−1
  with an AP index and τ_{z−1} defined), L6, L7 (a_0 ≥ T(G_z) and G_z ≤ R),
  L8 (G_z ≤ μ), G_z ≥ 2 for heavy rows, the termwise bound (z−1)G_z ≤ R·G_0 of Lemma 9(ii), the sum
  bound Σ_H (z−1)G_z ≤ R·d, the budget Σ s ≤ R, L + 1 ≤ r⁺(a_L), and a_L ≥ T(L). Also d ≥ G_0.
* `python h3_direct.py 16` → "bad 0": Lean point set = {p(m)}, bound identity 0(f), and direct brute
  force of H3 as stated (all k ≤ 16, 2 ≤ j ≤ k, all t ≤ B, all m).
* `python check_stays.py 40`: stay budget on all maximal APs (2 374 024 APs), no violation.
* `python tightness.py 25`: the hypotheses are non-vacuous and several inequalities are sharp:
  3405 entered heavy rows; L7 tight (G_z = R) 11 times; L8 tight (G_z = μ) 1411 times; Σ_H (z−1)G_z = R·d
  17250 times; Σ s = R 552 times.
* Also consistent with `tools\h3_invariant_check.py 60` (violations 0) from the coordinator.

# O2 — Verifier report 1 (independent, sceptical)

**Verdict: correct** (fully proved; all computational checks reproduce and my
independent counter-checks find no counterexample). A few wording gaps are
listed below. None of them is fatal or serious, and each is repaired in one sentence.

## Claim under review

Take a periodic Aut-sequence of finite nilpotent groups. Suppose every Sylow
subgroup P, at every level, has class at most 2 or |Z(P)| = p. Then the
sequence is constant, and equal to 1 or D8. Equivalently, every nonconstant
Sylow orbit of a nilpotent cycle passes through a p-group of class at least 3
with |Z| ≥ p².

## Method

1. I read every step of §1–§3 of `O2_gen.md` by hand, including all the
   sub-cases of the Lemma.
2. I checked both citations against their sources:
   - Helleloid's survey, Thm 5.1: "If G is a finite p-group and Aut(G) is
     nilpotent, then either G is cyclic or Aut(G) is a p-group." This matches.
   - Müller's theorem, as restated by Singh–Garg (Arch. Math. 2022): for G
     neither elementary abelian nor extraspecial, the Φ-central automorphisms
     modulo Inn form a nontrivial normal p-subgroup. This matches.
3. I re-ran the generator's GAP scripts and wrote independent brute-force
   checks of my own. All runs were time-limited to 900 s.

## Step-by-step check

### §1 Separation of primes

- For nilpotent G = ∏P we have Aut G = ∏ Aut P. The next member is nilpotent,
  so each Aut P is nilpotent.
- Helleloid's theorem then says that either P is cyclic or Aut P is a p-group.
- Cyclic-type primes are eliminated by taking the largest such prime. Aut of a
  cyclic Sylow at that prime has strictly smaller p-part, and nothing else can
  feed that prime, so periodicity is contradicted.
- The argument is valid.

### §2 Lemma: class ≤ 2 gives |Aut P| ≥ |P|, with equality only for D8 and M_a (a ≥ 2)

- The bound (1) for an abelian direct factor is valid, and its
  parametrisation is injective.
- The Fitting argument identifying T with Hom(W, Z) is valid.
- exp P′ = exp P/Z holds; the commutator pairing is bilinear.
- The counting inequalities (2) are valid, with Ω_e(Z) of order p^{e+s}.

**Noncyclic-centre case.**
- The shear with b < e is valid. For p = 2 it needs b ≥ 1, which holds
  because Z is noncyclic.
- In the equality case Z/D is cyclic. The map λ = 1 + p^{e−b} is well defined
  on an intersection of order at most p^{e−b}, and det λ ≠ 1, so it is a
  genuinely new automorphism.
- When b ≥ e, the root construction and the map y ↦ yx are valid.

**Cyclic-centre case.**
- The symplectic-plane decomposition is valid.
- When p = 2 and a = e, a primitive vector with y^n = ε always exists.
- The λ trick on smaller planes is valid.
- Together these reduce to p = 2, e = 1, V = C2². This gives D8 and Q8
  (Q8 strictly), or, for a > 1, M_a.

**The M_a generators.**
- s² = 1.
- s fixes d, which needs a ≥ 2.
- [s, b_u] = c^{(u−1)/2}.
- c and b_{−1}t are distinct central involutions.

All of these hold. So Aut(M_a) has class 2 and noncyclic centre.

### §3 Prime centre and class ≥ 3

- Müller's theorem gives |A| ≥ |P|.
- In the equality case all of A acts trivially on P/Φ, and trivially on
  Z(P) = C_p because A is a p-group.
- Z(P) ≤ P′ ≤ Φ. Hence Hom(P/Φ, Z(P)) ≥ C_p² embeds in Z(A), so the centre
  of A is noncyclic.

**Orbit closure.** The orders are nondecreasing, so by periodicity they are
all equal.
- No member is abelian.
- Every member has cyclic centre.
- The successors of M_a, and of the class-≥3 equality groups, would have
  noncyclic centre, so these cases cannot occur.
- Only D8 remains.

The argument is valid.

## Findings

1. **(cosmetic)** §1: say explicitly that once the cyclic-type primes are
   removed, the p-Sylow subgroup at the next level *is* Aut(P_i). The orbit
   argument in §3 silently uses this.
2. **(cosmetic)** §2, noncyclic-centre shear for b < e: the phrase "even for
   p = 2" needs b ≥ 1. This holds because Z is noncyclic, but the text does
   not say so.
3. **(fixable, wording)** §2, the subcase p = 2, a > 1 where both squares lie in Z².
   - After both lifts are adjusted to involutions, the map x ↦ xy is *not* an
     automorphism, because (xy)² = d ≠ 1.
   - The shear fixing yZ must therefore be x ↦ xyu with u ∈ Z and u² = d.
     Such a u exists because a ≥ 2.
   - The conclusion (an extra action, so strict inequality) is unaffected, but
     the text "the shear fixing yZ" should specify the map.
4. **(cosmetic)** "Determinant" in the λ argument makes sense only because
   V ≅ C_n² in the equality case. State this.
5. **(cosmetic)** The generator's `O2_check.g` checks the equality *structure*
   (index 4, exponent n/2) but never identifies M_a. My check A below
   identifies every equality group as D8 or M_a by IdGroup.
6. **(cosmetic)** In §3 the trivial action on Z(P) uses that A is a p-group,
   which comes from §1. This is stated, but it should be cross-referenced to
   §1.
7. **(novelty note, not a defect)** Some ingredients are classical:
   - |G| divides |Aut G| for class 2 (Faudree 1968, beyond the known
     exceptions).
   - The Müller/Gaschütz bound for |Z| = p.

   What is new relative to the project background (LEARNINGS.md) is the
   strict class-2 classification of the equality cases (only D8 and M_a) and
   its consequence for nilpotent cycles. Neither appears in the background
   list. I could not find the equality classification in the literature, so
   I do not classify the claim as trivial_or_known.
8. **(scope)** The statement is honest about its scope. It constrains only
   nilpotent cycles and says nothing about non-nilpotent ones, which are the
   live case for MO 27861.

## Computational checks (all in this directory)

| File | Content | Result |
|---|---|---|
| `O2_check_rerun.out`, `O2_check_extra_rerun.out` | Generator's scripts re-run | Identical transcripts, PASS |
| `O2_ver1_a.g/.out` | Every class-≤2 group of order 2^3–2^7, 3^3–3^6, 5^3–5^5, 7^2–7^5, 11^2–11^5, and order 15625 | No \|Aut\| < \|P\|. Every equality case is identified by IdGroup as D8 or M_a. DONE |
| `O2_ver1_b.g/.out` | Brute force over all hypothesis groups (noncyclic, and class ≤ 2 or \|Z\| = p) of order 4–128, 9–729, 25–3125, 49–2401. Builds the "same-order Aut" graph | No \|Aut\| < \|P\|, no violation of Helleloid's theorem, no prime-centre equality case with cyclic Z(Aut). Equality edges are 8#2→8#3, 8#3→8#3, 16#{5,6,8}→16#11, 32#{16,17}→32#48, 64#{50,51}→64#248, 128#{159,160}→128#2138, all into noncyclic-centre groups. **Only cycle: [8,3] = D8** |
| `O2_ver1_c.g/.out` | Explicit generators s, t, b_u of Aut(M_a) for a = 2..10 | They generate a group of order \|M_a\|. Aut has class 2 with Z(Aut) ≅ C2 × C_{2^{a−1}}. (The run timed out at a = 11, order 8192.) |
| `O2_ver1_c2.g/.out` | Check that the kernel of A → Aut(P/Z) has order \|Hom(P/P′, Z)\| and that exp P′ = exp P/Z, for class-2 groups with no abelian direct factor, of order 32–128, 81–729, 625–3125 | No failures (bad = []). DONE |
| `O2_ver1_e.g/.out` | All 605 groups of order 256 with class ≥ 3 and \|Z\| = 2 | No \|Aut\| < \|P\|, no equality. DONE |
| `O2_ver1_d256.out` | Sample of 6000 class-2 groups of order 256 | No equality, no \|Aut\| < \|P\| |
| `O2_ver1_d2187.out` | Sample of 800 class-2 groups of order 2187 | No equality, no \|Aut\| < \|P\| |

## Conclusion

The proof is complete and correct. Finding 3 is a local wording gap whose
repair is immediate: use the map x ↦ xyu with u² = d. No counterexample
exists in the exhaustive ranges above. Verdict: **correct**.

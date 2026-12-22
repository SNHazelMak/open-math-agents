# Barrier and equivalence polarity for R1.H1 and R1.H2

All uses of `a`, `p`, and `q` below mean

    a = sieveGap(m),  p = primeAt(m),  q = primeAt(m+1).

## PROVED: the announced bound makes both residual statements vacuous

Assume

    (B)  6*a + 8 < p^2 + q

for every `m >= 3`.

In H1 one has `x = 6*a + 6`.  Its lower-threshold premise is
`p*q + q <= x`.  Since `p < q`,

    p^2 + q < p*q + q <= x = 6*a + 6 < 6*a + 8.

This contradicts (B).  Thus, under (B), the conjunction of the premises
of H1 is inconsistent.  In particular H1 follows without using any
primality assumption in its conclusion.

In H2, `x = 6*a + 8`, and the first displayed premise is itself

    p^2 + q <= x.

This directly contradicts (B).  Consequently H2 is also vacuous under
(B).  The disjunction in the second H2 premise does not help: the first
H2 premise is unconditional and is already false.

Therefore

    (B for all m >= 3)  ==>  H1 and H2.

No converse is obtained by reversing either displayed argument.

There is also the useful equivalent contrapositive.  If the premises of
H1 are consistent at a given `m`, then

    6*a + 8 >= p^2 + q.

For H2 the same displayed inequality is already an explicit premise.
Thus any genuine Goldbach counterexample in the boundary configuration
must violate (B) in the same index.  This is a necessary condition on a
counterexample; it is not a proof that such an index exists.

## PROVED: relation with Ziller--Morack Conjecture 6

Use the convention in the question,

    A288815(m) = h_2(m),       a = (A288815(m) - 6)/6.

Then

    6*a + 8 = A288815(m) + 2 = h_2(m) + 2.

Ziller--Morack Conjecture 6 is

    h_2(m) < p^2 - p.

For `p >= 5` this implies

    h_2(m) + 2 < p^2 - p + 2 < p^2 + q,

because `p < q`.  Hence

    Conjecture 6  ==>  (B for every m >= 3)  ==>  H1 and H2.

So Conjecture 6 is sufficient to remove the two R1 residuals and hence,
using the Lean-checked `R1.main`, sufficient for the original conditional
OEIS statement.  The displayed chain is only sufficient.  (B) is much
weaker than Conjecture 6: it allows a right side `p^2 + q` instead of
`p^2 - p`, and H1/H2 themselves do not state (B).

Indexing caution: this conclusion uses the stated identification of
`A288815(n)` with the `h_2` appearing in Conjecture 6.  The Lean statement
of Conjecture 6 in `statements/oeis-a288815.lean` uses the equivalent
uniform paired-progression formulation with the product of the first
`n` primes; it has the same `p = p_n` convention.

## Converse polarity

Let `G_m` be the conclusion of H1, namely the assertion that
`6*sieveGap(m)+6` is a sum of two primes, and let `G'_m` be the
analogous conclusion for `6*sieveGap(m)+8`.  H1 and H2 say only

    future/endpoint/private-point hypotheses ==> G_m

and

    future/endpoint/private-point hypotheses ==> G'_m.

They do not quantify over arbitrary even integers.  In particular:

* H1 and H2 do not, by logical instantiation alone, give any cutoff
  `K` satisfying the hypothesis of the OEIS target.
* Therefore they do not give strong Goldbach, weak Goldbach, or an
  unqualified positive Goldbach statement.
* They can only be fed into R1 as additional conditional lemmas.
  `R1.main` still reads `H1 -> H2 -> original_target`.
* If (B) is true, H1 and H2 are true vacuously.  This is a one-way
  sufficient implication and supplies no premise from which to recover
  (B).

Accordingly no converse implication from H1 and H2 to a named,
unconditional open statement is justified.  One should not report
H1/H2 as equivalent to Conjecture 6 or to Goldbach: the implication
proved above has the opposite polarity.  What would be an equivalence
is only the limited, tautological statement

    an H1/H2 boundary counterexample
      <==>
    all of its boundary, maximality, and primality hypotheses hold
    together with failure of the corresponding Goldbach conclusion.

That statement is just the negation of the residual implication and
adds no arithmetic theorem.

## An abstract covering barrier model

The following model is deliberately a slot model, not a model of the
integer prime sequence.  It is enough to show exactly what the
covering-only arguments know; it must not be presented as an arithmetic
counterexample.

Take six fake old moduli, hence twelve slots

    S_1, S_2, ..., S_12.

Regard one slot as a movable singleton: choosing a slot at point `i`
covers only `i` in the current finite window.  Group the slots in pairs,
two for each fake old modulus.  Choose `S_i` at point `i` for
`1 <= i <= 12`.  Then:

* every point of the interval `[1,12]` is covered;
* every one of the twelve slots has the private point named by its
  index;
* twelve is maximal, since thirteen consecutive points cannot be
  covered by twelve singleton slots;
* moving any one slot away from the privately owned point leaves a
  hole, so the R1 `slot_essential` conclusion holds point-for-point.

Add two slots for the next fake modulus.  Fourteen slots cover exactly
a block of length fourteen, giving

    a(m) = 12,              a(m+1) = 14.

Put the abstract numerical parameters at

    p = 5,                  q = 13.

The H1 numerical residual is then

    x = 6*a(m) + 6 = 78 = p*q + q.

All covering inequalities used at this boundary hold:

    p^2 + q = 38 <= 78,
    p*q + q = 78 <= 78,
    x + 13 + 12*floor((p-1)/6) = 91 <= q^2 = 169,
    a(m+1) >= a(m) + 2 + 2*floor((p-1)/6) = 14,
    6*a(m+1) + 7 = 91 <= q^2.

The bound to be proved fails here, since `80 = 6*a+8` is not less than
`38 = p^2+q`.  Thus the model contains the residual configuration while
realizing maximality, private ownership, the lower threshold, endpoint
room, and the next-block lower and upper bounds recorded in the context
file.

It is even possible to interpret the two symmetric endpoints as formal
atoms: declare `6*a+5 = 77` and `6*a+7 = 79` to be fake primes and do
not declare any pair summing to 78 to be fake-prime.  The covering cover
then has precisely the H1 exceptional polarity and has no Goldbach
resolution.  This is an abstract truth assignment, not a claim about
ordinary integers (indeed 78 has ordinary Goldbach representations).

For completeness, declare each old abstract divisibility test on 78 to
be negative.  On the paired symbolic positions
`A_i = 6*i-1` and `B_i = 6*(13-i)+1`, assign slot `S_i` to whichever
one of `A_i, B_i` is designated as hit; the other one is the unhit
formal endpoint.  This realizes, within the slot language, all of the
symmetric-cover, no-early-divisor, endpoint, and private-slot facts
listed after the counterexample heading in the context file.

This model omits the real arithmetic restrictions on congruence
classes: actual slots are periodic modulo the actual, ordered primes,
and their choices are constrained by CRT.  That omission is the
point.  The maximality/private-point/next-block arguments never use
more structure than represented above, so they cannot by themselves
rule out the residual.  Any successful proof must supply genuinely
additional arithmetic input, for example a bound such as (B), a
Goldbach-type fact for the two endpoint numbers, or a strengthened
property of real sieve residue classes.  Conversely, the model must
not be cited as a disproof of H1 or H2: deriving an ordinary-prime
implementation from it is exactly the missing content.

## Verdict

**New barrier, not a closure.**  The named open conjecture has the
decisive sufficient polarity:

    Ziller--Morack Conjecture 6 ==> (B) ==> H1 and H2.

There is no justified converse from H1/H2.  The covering facts already
proved in R1 are compatible with an abstract maximal/private residual
configuration, so a proof cannot follow from those facts alone.

## Referee report (claude-opus-5.5)

**Verdict: major revision. Score 1 (correct but not new). Novel: no.**

**Steps checked**

1. *(B) implies H1 and H2.* Correct. For H1: p^2+q < pq+q <= x = 6a+6 < 6a+8, which contradicts (B). For H2 the premise p^2+q <= 6a+8 is literally the negation of (B). No Goldbach is used, so the argument is not circular. However, LEARNINGS.md already states that "the residual needs 6a + 8 >= p_m^2 + p_{m+1}" and that excluding it needs a bound of this kind. This section restates known material.
2. *Conjecture 6 implies (B).* Correct. I re-checked the identification against the OEIS mirror. A288815 has offset 1, data 2,6,18,30,66,150,192,..., and the formula A288815(n) = 6*A072753(n)+6 for n >= 3. The formula matches all 15 overlapping terms. The conjecture is stated for n >= 3, so it covers every m >= 3. Then h2+2 < p^2-p+2 < p^2+q, which is trivial. Two caveats. First, the formula is cited from OEIS (Ziller) and is not Lean-checked against the uniform formulation in statements/oeis-a288815.lean. The draft flags this correctly. Second, context.md ("Ziller-Morack Conjecture 6 ... would close it") and LEARNINGS.md ("implied by Ziller and Morack Conjecture 6") already record this implication. It is not new.
3. *Numerics.* I re-ran m = 3..21 with sympy primes. (B) and h2 < p^2-p both hold at every index, which agrees with LEARNINGS.md. The draft itself depends on no computation.
4. *Converse polarity.* The section is logically correct but tautological, and the draft says so. It contains no theorem.
5. *Abstract slot model: not a valid barrier.*
   - **Inconsistent parameters.** Six "old moduli" (12 slots) means m = 8, so p = 19 and q = 23. The model instead sets p = 5 and q = 13. Then 5 and 13 are not consecutive primes, and p = 5 means m = 3 with only 2 slots. The real a(3) is 2, not 12.
   - **The key structure is removed.** The singleton-slot model drops periodicity: a class mod p_j hits every p_j-th term of the run. That periodicity is exactly what turns maximality of sieveGap and slot_essential into the numerical bound x >= pq + q in R1. In the model this inequality is imposed by choosing p and q, not derived. The model therefore does not "realize all covering facts". It only satisfies their numerical conclusions by fiat.
   - **Hypotheses not checked.** H1's hypothesis "for all r > m, 6 sieveGap r + 7 <= primeAt r^2" is checked only at r = m+1. The primality premises (6a+5 = 77 = 7*11) are satisfied only by declaring "fake primes".
   - **No formal claim.** "Covering-only arguments" is never defined as a formal proof system, so the barrier claim cannot be tested. Read literally, any model in which the arithmetic is assigned by hand "permits" every configuration. It gives no information about H1/H2.
   - **Recommendation.** Remove the model, or replace it with a genuine relaxation that keeps two residue classes per actual prime 5..p_m, periodic over a run of consecutive integers.
6. *Off-by-one and indexing.* The model's positions A_i = 6i-1, i = 1..12, give the 12 terms 5..71 for x = 78 (N/3 - 1 = 12). These are consistent with the N = 0 mod 3 row of the table. I found no confusion between i and the progression index in the rigorous parts, and no strengthened H1/H2 hypotheses.

**Summary.** Every rigorous statement is correct, but each one is already in context.md or LEARNINGS.md. The only new content is the slot model, which is non-rigorous, internally inconsistent (6 moduli with p = 5), and drops the periodic structure that the R1 arguments depend on. It does not establish a barrier.

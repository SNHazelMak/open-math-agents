# Ltc2 verification

**Verdict: correct.**

## Findings

1. **Fatal — none.**  The order formula and the preliminary reduction are
   correct.  If \(A=\prod_j C_{2^{b_j}}\), then
   \(|\operatorname{Hom}(A,Z(P))|
   =\prod_j |Z(P)[2^{b_j}]|\), while \(C_2\) gives the minimum
   \(2^{d(Z(P))}\).  Thus, with \(\operatorname{Aut}P\) a 2-group, every
   target is a 2-group and its gain is a power of two.  The cyclic and
   noncyclic abelian cases and the cited O2 class-two classification give
   exactly the stated finite source table before the extension sieve.

2. **Serious — none.**  The incoming-edge sieve has no hidden source-order
   cutoff.  Put \(I=P/Z\), \(W=I/I'\), and \(C=Z(I)\).  The shift subgroup
   gives \( | \operatorname{Aut}P | \ge [I:C]\,|\operatorname{Hom}(W,Z)|\),
   so \(d(Z)\le2\), and Gaschütz then reduces the possible quotients to
   \(m\le8\) in rank one and \(m\le7\) in rank two.  The finite loops are
   exhaustive:
   - cyclic centre: the bounds include every \(j\ge10-m\), with the upper
     endpoint coming from
     \(2^{j-1}|\operatorname{Aut}I|<
      512\,|\operatorname{Hom}(M(I),Z)|\);
   - rank-two centre \(C_{2^j}\times C_{2^b}\): the lower bound is
     \(j+b\ge10-m\), and the displayed upper inequality
     \(j+3b\le\cdots\) uses the correct lower bound on
     \(|\operatorname{Aut}Z|\);
   - at \(m=8\), the cited G1(D) implication and multiplier exponent
     pruning are applied with the required outer-order-two hypothesis.

3. **Serious — none.**  The central-extension classification is sound.
   Marked extensions are parametrized by \(hR\) maps, where \(h\) counts the
   lattice-coordinate lifts and \(R\) is the number of multiplier maps with
   full centre.  The zero map is rejected, each involution of \(Z(I)\) is
   tested against lifted-generator commutators, and an orbit of length
   \(\ell\) has automorphism order \(h|\operatorname{Aut}I|\,
   |\operatorname{Aut}Z|/\ell\).  The strict raw bound is only a necessary
   prefilter.  All 1,671 raw keys are subsequently matched to a
   `REJECT`, `CLASS2`, or complete orbit calculation exactly once by
   `Ltc2_check_audit.g`; no survivor is hidden by rounding or by use of
   a quotient automorphism group.  The sole class-at-least-three hit is
   the pc-code group matched to \(512:2014\), and the class-two survivor
   is \(512:2041\).

4. **Serious — none.**  The second-edge argument correctly covers arbitrary
   admissible twists.  For a low-gain nonabelian source the one-edge
   classification reduces to the displayed 13 \(C_2\)-cases plus the two
   cyclic-centre cases.  In the nonsplit case the block automorphism
   count is
   \[
   2^{1+d(B)}|W_0|^2|\operatorname{Aut}B|,
   \]
   and direct-factor splitting supplies a 3-automorphism.  The explicit
   checks put only \(D_8\) (with a cyclic twist) in the binary-binary
   exception.  \(D_{16}\) under \(C_2\) attains gain four, so the stated
   bound is sharp.  The D8 order trace \(8,16,256,65536,2^{42}\) follows
   from the displayed centre ranks and automorphism orders and is
   correctly labelled as a finite tail, not an orbit obstruction.

5. **Fixable — none.**

6. **Cosmetic.**  The GAP screen is intentionally narrower than the full
   incoming proof: it directly enumerates only selected twist invariants
   through 128 and selected 256/512 cases.  The mutant still discriminates
   the weakened hypothesis, but the completeness argument rests on the
   author's quotient/orbit scripts, not on the screen.  The sentence
   “all 45 source/twist pairs” should be read as the 45 entries of the
   three explicit twists in the displayed table, not as all possible
   abelian 2-group twists.

7. **Cosmetic.**  The claim is correctly computer-assisted relative to the
   SmallGroups classification and GAP's Schur-cover/orbit algorithms; it
   is not a kernel-verified Lean theorem.  That limitation is already
   disclosed in the claim.

## Reproduction and independent checks

The supplied screen was rerun and printed `SCREEN PASS`; the supplied
mutant independently prints `SCREEN FAIL no equality at
[8,3,[2,2],32]`.  `Ltc2_check_audit.g` was rerun: it again reported the
same 1,671-key census, including the unique `512:2014` hit, and
`AUDIT COMPLETE 1671`.

In addition, I ran an independent expanded small-case check (removed
afterward) over every nonabelian group of order \(8,16,32,64\) and all 29
abelian twist types through order 64.  It found zero unlisted gain-\(\le2\)
pairs and zero two-step-binary violations outside \(D_8\) with cyclic
twist; 17 admissible pairs were encountered.  This agrees with, and
extends, the screen's nine-twist sample.

No counterexample, proof gap, or census mismatch was found.

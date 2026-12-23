# P8 — verifier report 1

Claim (P8_gen.md): in every nonconstant periodic Aut-sequence of finite
2-groups every member has order at least 4096; equivalently no member has
order 2048 (order <= 1024 already excluded by P1/P3/P7).

Verdict: **correct** (no fatal or serious gaps found). Remaining notes are
cosmetic/fixable presentation points.

## What was checked

* §1 set-up and the orbit formula |Aut P| = |Hom(Q,D)| |Aut Q| |Aut D| / orbit
  length; reuse of the P7 §1–§3 machinery (P7 verified correct in g17).
* §2 elementary-centre endpoint (relies on verified P1/P3 shift with Frattini
  correction); arithmetic re-done.
* §3 small-quotient filters and the tie argument: the 8 ties are exactly
  m=7, I=SmallGroup(128,i), i in {170..175,177,178}, W=(4,2,2), C=(2,2,2,2),
  Z=(8,2); the code rule "m=7, 170<=i<=178, Z=[8,2]" selects exactly these
  KEEP rows. Z<=Phi(P) and rank-3 central shifts give |Z(A)|>=32>16: checked.
  Independent GAP (P8_ver1_jfacts.out) confirms W and C(I) for 128#170–178.
* §4 no-abelian-direct-factor bound |A|>=2^{m+a+3} (lower-unitriangular
  shears), Adney–Yen |T|=|Hom(P/P',Z)|, Müller bound on the Frattini-space
  image, the case n=o forcing Z=C4, d=2; transvection / symmetric-span bounds
  and s>=s0-delta. Each inequality re-derived.
* §5 (1)–(4) filters vs. the code (P8Filter, P8JTest, P8JKs, P8Profiles):
  every coded test is implied by the stated necessary condition.
* §6 shift constructions via crossed homomorphisms, basis independence of
  lambda (lambda vanishes on involutions of V as exp V>=4), inequality
  v>=1+f(f-1)/2+f, and the DEEP w=8 / w=16 contradictions (9+3-3<=4+3+1 fails).
* §7 analytic rows 355, 359 (J=32#46, 32#47) and 936–938 (J=64#193..195):
  GAP re-check (P8_ver1_jfacts.out): 32#46/47 have V=2^4, Z(J)=2^3, |J'|=2;
  64#193/194 have V=(4,2,2,2), Z(J)=2^4; 64#195 has V=(4,2,2,2),
  Z(J)=(4,2,2), Phi(J)<=Omega_1(Z(J)). All as used in the text.
* Staged orbit algorithm (Schreier generators, tail translation only for
  Aut(J)-generators) is sound; ordinary and staged computations agree on all
  14 final rows; audit ends "AUDIT COMPLETE".

## Independent re-runs

* `P8_check.g` (small scan, m<=7) -> `P8_ver1_small.out`: identical to
  `P8_check_small.out` up to timing fields.
* Lift batch l (`P8_check_stage.g`, LO=1, HI=525, DJ=3, MIN=8193,
  RAW=20000000) -> `P8_ver1_lift_l.out`: identical to `P8_check_lift_l.out`
  (0 differences after stripping timings).
* Lift batch c (LO=990, HI=1847, DJ=2, MIN=1, RAW=8192) ->
  `P8_ver1_lift_c.out`: identical to `P8_check_lift_c.out` (0 differences after stripping timings; 261 rows, 2 kept).

## Findings

1. (cosmetic) The coded DEEP filter in `P8_check_pattern.g` is weaker
   (keeps more cases) than the §6 DEEP argument, and in the d=j=3 case it
   requires `sym`, which is not directly justified for w=8, b not in D.
   Harmless: correctness rests on the textual argument, which kills these
   cases, and a weaker filter can only add survivors that are then
   eliminated by the exact computation.
2. (cosmetic) The profile tie test "(n=o and t=u+o)" is applied for all Z,
   whereas the text only treats cyclic Z; for m=9,10 the condition n=o
   already forces Z=C4, so no case is mis-handled. One sentence should say so.
3. (fixable/presentation) The result depends on the GAP SmallGroups
   catalogue and AutomorphismGroup for orders up to 2^10 quotients, and on
   the verified P1/P2/P3/P5/P7 claims; this dependence should be stated
   explicitly in the final write-up (it is implicit).
4. (cosmetic) The independent mechanical screen (P8_s1_screen.g) only tests
   orders <=16 and abelian groups of order 2048 and is not discriminating for
   the actual claim; it was not relied on here.

Fatal: none. Serious: none.


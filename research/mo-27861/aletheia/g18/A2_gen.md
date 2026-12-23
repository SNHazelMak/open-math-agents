# A2 — global integration after the 2-group and 3-group frontier eliminations

## Claim

Call a finite sequence \((G_i)_{i\in\mathbb Z/r\mathbb Z}\) a
**nonconstant periodic Aut-orbit** if
\[
G_{i+1}\cong\operatorname{Aut}(G_i),\qquad r\ge2,\qquad
G_{i+1}\not\cong G_i .
\]
Then every member of every such orbit has order at least
\[
  2^{11}=2048.
\]
More precisely, the following one-member lower bounds hold:

| type of a member \(G_i\) | lower bound on \(|G_i|\) |
|---|---:|
| \(2\)-group | \(2^{11}=2048\) |
| \(3\)-group | \(3^9=19683\) |
| \(p\)-group, \(p\ge5\) | \(p^8\) |
| \(p\)-group with an elementary-abelian centre somewhere on its \(p\)-group orbit | \(p^{11}\) |
| nilpotent, not a \(p\)-group | \(8\cdot3^9=157464\) |
| non-nilpotent, all components direct | \(\min(6\cdot3^9,128\cdot2^{11},6\cdot2^{22})=118098\) |
| at least one component nondirect | \(18432\) |

In the all-direct case the three displayed alternatives are, respectively,
an ordinary varying \(3\)-component, an ordinary varying \(2\)-component,
and a nonconstant twisted \(2\)-component.  The precise twisted-member
bound is \(\lvert K\rvert\,\lvert N_i\rvert\ge6\cdot2^{22}=25165824\).

Consequently, in every nonconstant periodic Aut-orbit, a member of order
\(<18432\) is necessarily a \(2\)-group, and the whole orbit then consists
only of \(2\)-groups.  Thus 2048 is the global lower bound, and below the
next threshold 18432 the only possible member type is an ordinary
nonconstant orbit of finite \(2\)-groups.

No assertion of existence is made, and the bounds constrain one member
without assuming a bound on any other member or on the period.

## Proof

We use the following verified premises, with their computer-assisted
statements understood exactly as proved:

* S1 (`g15/S1_gen.md`, `g15/S1_ver1.md`) gives the centreless-base
  decomposition \(G_i\cong K\times_QP_i\), prime separation, direct/nondirect
  dichotomy, the case arithmetic, and the improved nondirect bound 18432.
* D1 (`g14/D1_rev.md`, `g14/D1_ver2.md`) proves that a non-nilpotent
  all-direct orbit is either \(K\times N_i\) with a varying ordinary
  \(p\)-group \(N_i\), or \(K\times N_i\) with a varying twisted \(2\)-orbit;
  in the latter \(N_{i+1}\cong\operatorname{Hom}(A,Z(N_i))\rtimes
  \operatorname{Aut}(N_i)\), where \(A\ne1\) is an abelian \(2\)-group.
  The base \(K\) is complete.  An \(S_3\)-base control has order 6 and
  abelianization \(C_2\).
* P3 (`g14/P3_gen.md`, `g14/P3_ver1.md`) gives \(|P|\ge p^8\) for an
  ordinary periodic \(p\)-group orbit, and \(|P|\ge p^{11}\) if any centre
  on that orbit is elementary abelian.
* P7 (`g17/P7_gen.md`, `g17/P7_ver1.md`) strengthens the \(p=2\) case
  to \(|P|\ge2^{11}\).
* O8 (`g17/O8_rev.md`, `g17/O8_ver2.md`) strengthens the \(p=3\) case
  to \(|P|\ge3^9\).
* A1 (`g17/A1_rev.md`, `g17/A1_ver2.md`) is the prior end-to-end audit
  of the 1024 front: its selected-edge argument and its remaining
  case table are superseded only numerically here by P7 and O8.
* T1 (`g15/T1_gen.md`, `g15/T1_ver1.md`) supplies the incoming
  split-module facts used by T2 (`g16/T2_gen.md`, `g16/T2_ver1.md`);
  T2 gives
  \(|N_i|\ge2^{22}\) for every member of every nonconstant periodic
  twisted \(2\)-orbit.
* N1f's verified equality obstruction, as audited in
  `g13/N1f_ver2.md` and incorporated into S1 §5, improves the exceptional
  nondirect minimum from 9216 to 18432.

### 1. \(p\)-group members

If one member is a \(p\)-group, its invariant centreless quotient
\(K=G/Z_\infty(G)\) is trivial.  S1's prime-separation theorem therefore
puts every member in the same ordinary \(p\)-group orbit.  P7 gives
2048 for \(p=2\), O8 gives \(3^9=19683\) for \(p=3\), and P3 gives
\(p^8\) for \(p\ge5\).  The elementary-centre alternative is P3's
uniform \(p^{11}\) bound.  This proves the first four rows.

### 2. Nilpotent mixed members

Suppose a member is nilpotent but not a \(p\)-group.  S1 shows that some
Sylow sequence varies.  If its varying prime is odd, its smallest possible
value is \(3\), and O8 gives a factor of at least \(3^9\).  A complementary
binary component on a periodic mixed orbit is noncyclic and must have
binary automorphism group; the least such fixed component is \(D_8\), of
order 8.  (The smaller noncyclic binary group \(C_2^2\) has Aut group
\(S_3\), introducing an extra prime, while any cyclic binary component
contracts.)  Hence the order is at least \(8\cdot3^9=157464\).

If instead the varying component is binary, P7 gives a factor at least
\(2^{11}\).  S1's odd-companion argument, from O7 §1 and P3, gives an odd
factor larger than 511; the product is already larger than 157464.
Varying odd primes \(p\ge5\) are still larger because \(p^8>8\cdot3^9\).
Thus the mixed nilpotent row is valid.

### 3. Non-nilpotent all-direct members

By D1 and S1, every non-nilpotent all-direct orbit is \(K\times N_i\)
with \(K\ne1\) complete.  If \(N_i\) is a varying ordinary odd
\(p\)-group, the smallest choice is \(p=3\).  Since a nontrivial
centreless group has order at least 6, P7/O8 imply
\[
 |G_i|=|K||N_i|\ge6\cdot3^9=118098.
\]
For a varying ordinary \(2\)-group with trivial twist,
S1's base census (O5, `O5_check_bounds`) gives \(|K|\ge128\), so
\[
 |G_i|\ge128\cdot2^{11}=262144.
\]

Otherwise \(N_i\) is a nonconstant twisted \(2\)-orbit.  T2 gives
\(|N_i|\ge2^{22}\); again \(|K|\ge6\), and hence
\[
 |G_i|\ge6\cdot2^{22}=25165824.
\]
This does not merely use a maximum-member bound: T2 bounds every member.
Taking the minimum of the three alternatives gives
\[
 |G_i|\ge118098.
\]

### 4. Nondirect members and the final threshold

For a nondirect component S1 and N1f give the two-step shear inequality.
The only level below \(2\cdot72\cdot2^7=18432\) compatible with that
inequality would be the equality case over one of the order-72 bases
\((72,40)\) or \((72,41)\), with a cover of order \(1024\) and kernel of
order \(128\).  The presentation argument in N1f verifier finding 9
constructs, in either \(D_8\) or \(Q_8\) case, an order-three
automorphism or a lift outside \(\operatorname{Inn}Q\); both contradict
the verified cycle restrictions.  Thus no such member exists and the
nondirect lower bound is 18432.

The first six row minima are now
\[
 2048,\quad19683,\quad p^8\ (p\ge5),\quad p^{11},\quad157464,\quad
 118098,
\]
all strictly at least 2048.  The nondirect row is 18432.  Since
\(2^{11}=2048<18432<3^9=19683\), only the \(2\)-group row can occur below
18432.  The common-base argument in Step 1 then forces the entire orbit
to consist of \(2\)-groups.  This proves the claim.

## Computational checks

The new bounds depend on the audited GAP/SmallGroups censuses in P7, O8
and the earlier premises; this integration round does not rerun those
large censuses.  Two cheap, time-limited GAP checks were run in this
directory with GAP 4.16.1, `-q -b -o 8g` and `timeout -s KILL 900`.

* `A2_check1.g` → `A2_check1.out`: trusted `AutSucc` controls passed; all
  displayed powers and products were recomputed, and the complete
  threshold ordering
  \(2048<18432<19683<118098<157464<262144<25165824\) passed.
* `A2_check2.g` → `A2_check2.out`: trusted controls passed, \(S_3\) was
  checked to be a complete order-six base with abelianization \(C_2\),
  \(D_8\) checked the order-eight binary factor, and all three
  all-direct arithmetic alternatives were recomputed.

## Relevance

This is a necessary condition for MO 27861.  It moves the unconditional
one-member floor from 1024 to 2048 and removes the former 3-group
possibility below 18432.  Any future search or proof for a small member
can now be restricted, below 18432, to pure 2-group Aut-orbits; no
mixed-nilpotent, all-direct non-nilpotent, or nondirect candidate lies in
that interval.

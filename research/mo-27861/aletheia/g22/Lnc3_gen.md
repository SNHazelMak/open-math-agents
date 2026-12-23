# Lnc3 — a class-three local non-increase screen

## Claim

For a finite cover $\pi:P\twoheadrightarrow Q$, write
\[
R(P,\pi)=\{\alpha\in\operatorname {Aut}P:\pi\alpha=\pi\},
\qquad N=\ker\pi.
\]
The following exact, finite class-three observations hold.

1. There is no locally non-increasing edge in the following complete
   SmallGroups census:
   \[
   \begin{array}{c|r|r}
     |P|&\text{allowed quotients}&\#(P,N)\\ \hline
     32& Q \text{ a class-}3\text{ group of order }16&17\\
     64& Q \text{ a class-}3\text{ group of order }16\text{ or }32&423\\
     243& Q \text{ a class-}3\text{ group of order }81&61\\
     729& Q \text{ a class-}3\text{ group of order }81\text{ or }243&2136
   \end{array}
   \]
   More precisely, for every normal subgroup $N$ represented by one of
   these rows and for the natural cover $P\to P/N$, one has
   \[
                    |R(P,\pi)|>|N|.
   \tag{1}
   \]

2. The class-three obstruction to the class-two construction in
   [Lnp2](../g21/Lnp2_gen.md) occurs already at order \(128\).  Let
   $N=D_8=\operatorname{SmallGroup}(8,3)$ and let
   \[
   Q_7=\operatorname{SmallGroup}(16,7),\quad
   Q_8=\operatorname{SmallGroup}(16,8),\quad
   Q_9=\operatorname{SmallGroup}(16,9)
   \]
   be \(D_{16},SD_{16},Q_{16}\), respectively.  For each $j=7,8,9$,
   choose a surjection $h_j:Q_j\twoheadrightarrow D_8$ and use an
   isomorphism $D_8\cong\operatorname{Aut}(D_8)$ to obtain an action
   $Q_j\to\operatorname{Aut}N$.  The corresponding semidirect products are
   \[
   P_7\cong\operatorname{SmallGroup}(128,351),\quad
   P_8\cong\operatorname{SmallGroup}(128,361),\quad
   P_9\cong\operatorname{SmallGroup}(128,364).
   \tag{2}
   \]
   In each one, the distinguished section image is $Q_j$, the kernel
   is $N$, the action of the derived subgroup $Q_j'$ on $N$ is nontrivial,
   and
   \[
                         |R(P_j,\pi)|=32=4|N|.                  \tag{3}
   \]
   Consequently the map
   \[
      \psi_q(ns(x))=n\,s(qxq^{-1})
   \tag{4}
   \]
   used by the class-two proof is **not** an endomorphism for at least
   one $q$ in each of these three covers.

3. In the screen which failed only on the condition in the last sentence,
   there were 320 exact binary semidirect actions.  More explicitly, for
   every SmallGroups group $N$ of order 16, the script takes subgroup
   representatives from a Sylow $2$-subgroup of $\operatorname{Aut}N$ and
   every quotient returned by `GQuotients(Q,H)`, retaining actions for
   which \(Q'\) acts nontrivially on \(N\).  For
   \(Q=Q_7,Q_8,Q_9\), the resulting counts and exact p-power gains
   $g=\log_2(|R|/|N|)$ are
   \[
   \begin{array}{c|rrrr|r}
   Q&g=2&g=3&g=4&g=5&\text{total}\\\hline
   D_{16}&26&34&33&15&108\\
   SD_{16}&29&32&32&15&108\\
   Q_{16}&24&35&30&15&104
   \end{array}
   \tag{5}
   \]
   All 320 relative groups are 2-groups, so again
   $|R|/|N|\in\{4,8,16,32\}$ and no non-increasing edge occurs.

   The analogous order-\(81\) search gives 16 nontrivial actions, with
   kernel one of the five groups of order 27 and base one of the four
   class-three groups of order 81.  Their exact ratios are
   \[
   \begin{array}{c|rrr}
   Q&|R|/|N|=9&=18&=54\\\hline
   (81,7)&1&3&0\\
   (81,8)&1&3&0\\
   (81,9)&1&2&1\\
   (81,10)&1&3&0
   \end{array}
   \tag{6}
   \]
   Thus the minimum is 9, and there is no locally non-increasing edge.

This is a bounded obstruction, not a counterexample to MO 27861.

## Proof

The proof of (1) is a finite GAP certificate.  The precise exhaustiveness
statement follows from two elementary facts.  A cover $P\to Q$ occurring
in the first table has a uniquely determined normal kernel $N$.  Conversely,
when $N\trianglelefteq P$ and \(P/N\) has the required SmallGroups identity,
the natural quotient is a cover in the table.  GAP's
`NormalSubgroups(P)` enumerates precisely these kernels.  The script
therefore enumerates each pair $(P,N)$ once, independently of any choice
of relabelling of the quotient.

For each pair the script computes $A=\operatorname{Aut}P$, stabilizes $N$
in $A$, and takes the kernel of its induced permutation action on
$P/N$.  This kernel consists exactly of the automorphisms whose induced
action on $P/N$ is the identity; by definition it is $R(P,\pi)$.
Direct comparison of the exact integers gives (1).  The resulting counts
are \(17,423,61,2136\), and no comparison reports \( |R|\leq |N|\).

For a general cover put
\[
 T_Q(P)=\{(q,\alpha)\in Q\times\operatorname{Aut}P:
             \pi\alpha=c_q\pi\}.
\]
Projection onto $Q$ is onto and its kernel is \(1\times R(P,\pi)\).
Hence
\[
             |T_Q(P)|=|Q|\,|R(P,\pi)|,\qquad
             |P|=|Q|\,|N|.
\tag{7}
\]
In particular \( |T_Q(P)|\leq |P|\) is equivalent to
\( |R(P,\pi)|\leq |N|\).
Multiplying (7)'s ratios around a periodic orbit gives product one, so
every nonconstant periodic orbit has at least one locally non-increasing
edge.  Thus none of the covers in (1), (5), or (6) can be used as that
edge.

For (2), suppose $P=N\rtimes_\alpha Q$ and $s$ is the indicated section.
If (4) defines an endomorphism, then, for $x,q\in Q$ and $n\in N$,
its value on the two sides of \(s(x)n=\alpha_x(n)s(x)\) gives
\[
 \alpha_{qxq^{-1}}=\alpha_x
 \quad\Longleftrightarrow\quad
 \alpha([q,x])=1.
\tag{8}
\]
Hence the class-two hypothesis that $\alpha$ kills $Q'$ is necessary for
(4).  It is satisfied in the proof of Lnp2, but the three GAP
constructions in (2) each exhibit two elements of $s(Q')$ whose conjugation
on $N$ is nontrivial.  Therefore (8) fails and (4) is not an endomorphism.
The exact relative-automorphism computation gives (3).

For (3), conjugacy in $\operatorname{Aut}N$ identifies semidirect actions
by an over-$Q$ isomorphism.  Passing to a Sylow subgroup, conjugating
by an automorphism, and listing representatives of its subgroup
conjugacy classes is an exact, finite enumeration of the image
subgroups retained by the script.  For every such representative $H$,
`GQuotients(Q,H)` supplies the admitted surjections and the script
rejects exactly those killing $Q'$.  The remaining 320 binary actions
and 16 ternary actions are constructed as semidirect products, after
which the relative group is computed by the same definition as in (1).
The exact order comparisons give tables (5) and (6).  No floating-point
logarithm is used.

## Computational checks

GAP 4.16.1 was run with
```
timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g file.g < /dev/null
```
inside the installed Cygwin shell.  Every script reads the trusted
`../screenlib.g` and starts with `ScreenSelfTest()`.

* `Lnc3_check1.g` / `Lnc3_check1.out`: all 440 binary
  \((|P|=32,64)\) and 61 ternary \((|P|=243)\) covers in (1).
  It finishes with `LNC3 CHECK1 COMPLETE`, all four `noninc := [ ]`.
* `Lnc3_check3.g` / `Lnc3_check3.out`: all 2136 order-\(729\) covers
  in (1).  It reports `minimum` exponent 1 and
  `LNC3 CHECK3 COMPLETE`, with `noninc := [ ]`.
* `Lnc3_check5.g` / `Lnc3_check5.out`: the three explicit
  order-128 constructions in (2).  It reports the three SmallGroups
  identities in (2), two movers in $Q'$ per case, $|R|=32$, and
  `LNC3 CHECK5 PASS cases=3`.
* `Lnc3_check6.g` / `Lnc3_check6.out`: the 320 binary actions in (5).
  It reports the exact per-base profile, minimum gain 2, no
  non-increasing case, and `LNC3 CHECK6 COMPLETE`.
* `Lnc3_check7.g` / `Lnc3_check7.out`: the 16 ternary actions in (6).
  It reports minimum ratio 9, no non-increasing case, and
  `LNC3 CHECK7 COMPLETE`.

`AutomorphismGroup` is used as required by the task; no call is made to
`AutomorphismGroupPGroup(G).group`.

## Relevance

The exact failure (8) explains why the verified Lnp2 strict-descent proof
does not immediately extend from class two to class three.  The screens
show, however, that the natural first replacement ranges do not supply the
necessary shrinking edge: the class-three order-16 bases have minimum
binary gain 2 in the tested split-action regime, and the four order-81
bases have minimum relative-order ratio 9.  A genuine NDL over a
class-three base must therefore leave these censuses.  The result narrows
the next constructive search to kernels and extensions beyond them, while
not claiming periodicity or solving MO 27861.

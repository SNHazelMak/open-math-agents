# L2c — Split rank-three backward candidates grow immediately

## Claim

Let

\[
\mathcal A=\{(128,4,2),(256,4,2),(64,8,2),(128,8,2),(128,4,4)\}.
\]

For a tuple $\lambda\in\mathcal A$, write
$A_\lambda=C_{a}\times C_b\times C_c$, where $\lambda=(a,b,c)$, and put

\[
G=A_\lambda\rtimes_\rho C_2
\]

for a homomorphism $\rho:C_2\to\operatorname{Aut}(A_\lambda)$.  (Thus
$\rho$ sends the nonidentity element of $C_2$ to an involution.)  Up to conjugacy of the action, the five rows give respectively
$60,60,100,100,72$ possibilities for $\rho$.  This is a complete list of
action representatives; different rows of that list may in principle
give isomorphic semidirect products.

Among these 392 action cases, exactly 368 have a 2-group
automorphism group, and every one of those satisfies
$|\operatorname{Aut}G|>|G|$.  More precisely, the minimum
$|\operatorname{Aut}G|$ in the five rows is respectively

\[
16384,\ 32768,\ 32768,\ 65536,\ 65536,
\]

where the corresponding group orders are

\[
2048,\ 4096,\ 2048,\ 4096,\ 4096.
\]

The other 24 action cases have non-2-group automorphism groups.  In fact the
displayed lower bounds apply to all 392 groups, so every listed group
satisfies $|\operatorname{Aut}G|>|G|$.  Consequently no periodic
automorphism orbit (constant or nonconstant) can consist entirely of
groups represented by these 392 cases.  For a more general 2-group cycle,
the 24 non-binary cases cannot occur at all, and none of the 368 binary
cases can be the source of an edge entering a minimum-order member.
In particular, this completely eliminates the five displayed
split-$C_2$, rank-three-abelian backward families as a stand-alone route
to `L_two`.

This is a finite classification assertion, not a claim that the
general `L_two` leaf is solved.

## Proof

Write $U=\operatorname{Aut}(A_\lambda)$ and let $t$ be the nonidentity
element of $C_2$.  A homomorphism $C_2\to U$ is uniquely determined by
$h=\rho(t)$ and exists exactly when $h^2=1$.  If $h_1$ and $h_2$ are
conjugate in $U$, say $h_2=k h_1 k^{-1}$, then applying $k$ to
$A_\lambda$ and fixing $t$ gives an isomorphism

\[
 A_\lambda\rtimes_{h_1}C_2\longrightarrow
 A_\lambda\rtimes_{h_2}C_2.
\]

Conversely, a homomorphism is unchanged by the nonidentity automorphism
of $C_2$ (which fixes $t$), so one representative from every conjugacy
class of elements of $U$ of order at most two is exactly the complete
action list needed here.  This proves exhaustiveness of the lists
constructed in the checks.

GAP computes the conjugacy classes of $U$ and the genuine image
`Image(IsomorphismPcGroup(AutomorphismGroup(G)))` for every listed
action.  The output, independently reproduced by
`L2c_check2.g`, is the following:

| $(a,b,c)$ | $|G|$ | action classes | 2-group successors | least $|\operatorname{Aut}G|$ |
|:--|--:|--:|--:|--:|
| $(128,4,2)$ | 2048 | 60 | 57 | 16384 |
| $(256,4,2)$ | 4096 | 60 | 57 | 32768 |
| $(64,8,2)$ | 2048 | 100 | 97 | 32768 |
| $(128,8,2)$ | 4096 | 100 | 97 | 65536 |
| $(128,4,4)$ | 4096 | 72 | 60 | 65536 |

Thus there are
$60+60+100+100+72=392$ actions and
$57+57+97+97+60=368$ binary successors.  In each of the latter cases
the least successor order is larger than the source order, and hence
every such successor order is strictly larger than its source.

Suppose, first, that an orbit
$G_0,G_1,\ldots$ with $G_{i+1}\cong\operatorname{Aut}(G_i)$ lay entirely
inside the displayed list of 392 action cases.  After one period the orders
must return, but every edge has $|G_{i+1}|>|G_i|$, an impossibility.
More generally, in any periodic orbit choose an edge $P\to Q$ ending
at a minimum-order member.  Then $|\operatorname{Aut}P|=|Q|\le|P|$.  Thus
none of the 392 groups can be this distinguished source $P$.
If the entire orbit is required to consist of 2-groups, the 24 cases
whose successor is not a 2-group are already impossible; the other 368
are precisely the cases covered by the nonincreasing-edge test.  This
proves the claim.

## Computational checks

All computations used the installed GAP 4.16.1 and were run only in
this directory.  The commands were of the requested time-limited
form:

```text
timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g SCRIPT.g < /dev/null
```

* `L2c_probe.g`, `L2c_probe.out`: establishes the five exact action
  counts, namely $60,60,100,100,72$.
* `L2c_check1.g`, `L2c_check1.out`: enumerates every action in the five
  rows and prints the number of 2-group successors, the minimum
  automorphism order, and every shrinking/equal-order edge.  It reports
  `hits=0`, `shrink=0` in all rows and finishes with `DONE`.
* `L2c_check2.g`, `L2c_check2.out`: independent implementation of the
  same enumeration using the trusted `AutSucc` helper (hence a genuine
  automorphism-group image, never the `.group` field of
  `AutomorphismGroupPGroup`).  It reproduces all table entries, reports
  `nonincreasing binary=0` in every row, and finishes with
  `L2c CHECK2 PASS`.

The first and second checks both construct every semidirect product
from one representative of each involutory action class.  The second
check also aborts on a bad action homomorphism, on a zero automorphism
order, or on any binary successor of order at most its source.

## Relevance

The backward-search selection principle requires a nonincreasing edge
entering a minimum-order member of any proposed 2-group cycle.  The present
classification removes 392 concrete split rank-three candidates of
orders 2048 and 4096: either their first successor leaves the class of
2-groups, or it grows by a factor at least eight (the first two rows),
and at least sixteen in the last three rows.  It therefore sharpens the
constructive search by ruling out these natural semidirect products;
future work need not repeat them, and can concentrate on nonsplit
extensions or on split extensions with higher-rank kernels or
nonabelian normals.  No periodicity of the displayed family is left
open, but no witness for the full `L_two` problem is obtained.

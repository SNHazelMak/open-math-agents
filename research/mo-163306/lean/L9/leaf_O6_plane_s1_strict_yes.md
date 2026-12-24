# L9 witness search — O6 strict plane

## Shape

Use the notation of `L7/leaf_O6_plane_s1_strict_draft.md` §1, as corrected in
its review. In Case 2, $D=M\cap N$, $P=MN$ and $P/D=C_2^2\times C_4$.
Take $t\in N$ generating $N/D$, and choose $c_1,c_2$ in the abelian normal
CD bottom $C=K_M$ mapping to a basis of $M/D$. Then $P=\langle D,c_1,c_2,t\rangle$,
$[c_1,c_2]=1$, $C\cap D\le H_D$, and $G_i=N\langle c_i\rangle$ with
$c_3=c_1c_2$. The other bottom $B=K_N$ maps onto $2C_4$;
$H=H_N=C_P(B)$ maps onto $2C_4$ or $C_4$. The CD maxima of both kernels,
the three lines and $P$ are four times that of $D$.

Here $R=Z(P)$ has index two in both $U=Z(M)$ and $W=Z(N)$, and
$Z(D)=UW\le D$. For $w\in W-R$ the three differences $[w,c_i]$ are
the nonzero elements $z_i$ of a central plane. Exterior top elements
$h_i\in H_{G_i}-H$ act on $B$ by $b\mapsto b z_i^{\lambda_i(b)}$ with
independent characters $\lambda_i(w)=1$. The action of $P/N$ on $N/N'$
must be faithful. In particular a quadratic model must allow involutions
on **every** line, as well as isomorphic kernels and lines.

The L3 seed itself is **line-shaped**, not strict-plane (L4b YES log).
The L5 strict-plane draft and review give $|P|\ge32768$ for this leaf,
already beyond the evaluator's documented order limit. A marked seed
neighbourhood test is therefore a test for obstructions to lifting, not
a census of the residual cases.

## Neighbourhood of O6Mark11 (this search)

Seed `lean/L3/yes_leaf_O6/cand_10.g`: `|P|=8192`, `d=5`, class 3,
`M^ab=N^ab=[2,2,2,4,4]`, exterior lines `[0,0,192]`. Score formula
`10+45*MNmatch+45*Gmatch` gives `91.428571` (13/14 kernel invariants,
37/42 line invariants). The missing kernel invariant is the class
profile; the missing line invariants are the one-sided exterior
involutions.

Diagnostics (not official scores): 1024 power/conjugate patches of the
stuck `g8`-bit, 43 confluent central cocycles out of 117, and all 7
central quotients of the order-16384 extensions E4 and E7. In every
confluent specialisation exactly one of the following holds.

1. Kernel abelianisations stay equal and at least one exterior line
   carries involutions the other two do not (seed, `g3^2` in
   `{g12,g13,g12*g13}`, and the two cocycles `g6^g3=g6*g12` and
   `g6*g13`, which equalise raw counts 192/192 but not class sizes).
2. All three exterior lines are involution-free, but only because a new
   central square lies in `Phi(M)` and not in `Phi(N)`, so
   `M^ab=[2,2,4,4,4]` splits from `N^ab=[2,2,2,2,4,4]`.

Non-central values of `g3^2` outside the square image are inconsistent:
`g2^2` must conjugate to the square of `g2^g1`.

### Official evaluations

| file | what | score |
| --- | --- | --- |
| cand_7.g | seed plus `g6^g3=g6*g12` | 91.428571 |
| cand_8.g | `g3^2=g12` | 91.428571 |
| cand_11.g | `g3^2=g13` | 91.428571 |
| cand_9.g | kill old `g12`, keep `g3^2=z` | 66.785714 |
| cand_10.g | same, all three lift squares times `z` | 66.785714 |
| cand_6.g | z-direction swap, recreated after a name clash; `IsConfluent` is false, not re-scored | — |

The `87.142857` line logged against `cand_6.g` at 00:02 is unattributed:
the original was overwritten in a concurrent search. It should not be
assigned to the reconstructed file or to the independently scored
`cand_16.g` below. No candidate scored 100. Nothing in this neighbourhood
beat the seed.

### Lemma (family only, not a leaf close)

In the O6Mark11 collector, every confluent central specialisation of the
three lift squares either keeps a 2+1 exterior-involution split with
matched kernel abelianisation, or kills every exterior involution only
by retaining a central square in `Phi(M)\Phi(N)`. Proof sketch: the
consistency identity forces `g3^2` into the central square image
`{1,g12,g13,g12*g13}`; each of those four keeps lines `[0,0,64]` or
`[0,0,192]`. Adjoining a new central involution `z` and setting a lift
square equal to `z` clears the lines, and the seven quotients of
`Z=<g12,g13,z>` then split into the two regimes above. Twisting a
square already in `Phi(N)` (`g6^2=g12*z`) restores line-3 involutions.

This blocks the cand_10 family as a YES route. It does not close
`leaf_O6_plane_s1_strict`: the seed is line-shaped, and the family does
not exhaust the strict-plane branch. It likewise does not close the
line leaf.

## Joint quadratic deformations (c10a)

**No witness.** Unlike the single central-tail changes, all six of these
constructions equalize the kernel involution counts and give an equal,
positive exterior count on all three lines. Candidate 2 even equalizes
the entire order distributions within each comparison. Candidate 4
also matches the orders of both involution-generated subgroups in each
comparison. These are weaker than isomorphism. Candidates 5 and 16
have an actual abelian normal subgroup projecting onto the plane,
but its CD weight is too small.

All files below are in `yes_leaf_O6_plane_s1_strict`. Each was scored
with `pwsh -File evolve\evaluate.ps1 <file> 900`. The score maximizes
over markings; `inspect.g` checks the **specified** marking, not necessarily
the maximizing one. Counts include the identity in the kernels, not in
the exterior. All have order 8192, generator rank five, both kernels
normal of rank five with derived order 32, the required quotients,
$C_P(N)=Z(N)$, and faithful $P/N$ action (each index $|G_i':N'|$
is 2 in row 1 and 4 otherwise).

| GAP file | score | roots per kernel | exterior per line | first remaining obstacles for the specified marking |
|---|---:|---:|---:|---|
| `cand_1.g` | 78.571429 | 192 | 64 | Original action and middle squares, new quadratic tails. Exponents 4/8, derived groups elementary/non-elementary; all lines have different order/class histograms. |
| `cand_2.g` | 87.142857 | 256 | 128 | Swap the active $r,s$ square directions. Order profiles agree, but $|Z_2|$ and $|\Omega_1|$ differ (the latter 1024/512). All lines differ on the joint class histogram. |
| `cand_3.g` | 90.357143 | 192 | 64 | Square $r,s,q$ to $z_2$. Kernel $\Omega_1$ sizes 1024/512, second centres unequal. Order-eight counts in the lines: 1536,1536,1024. |
| `cand_4.g` | **90.357143** | 192 | 64 | Add $z_1,z_1,z_2$ to the preceding top squares. Kernel $\Omega_1$ now 512/512; second centres still 128/256 and class profiles differ. Line $\Omega_1$ sizes all 1024; order-eight split unchanged. |
| `cand_5.g` | 72.142857 | 192 | 64 | Add the $[q,e]=z_2$ shear and $t^4=z_1z_2$. A normal abelian plane exists but $M$ has exponent four, $N$ eight. Line $\Omega_1$ sizes 512,1024,512. |
| `cand_16.g` | 83.928571 | 128 | 64 | Second shear, $t^4=z_2$. Normal abelian plane and equal second-centre sizes, but $M'$ has exponent four and $N'$ two. Kernel $\Omega_1$ sizes 512/256. |

The last file was numbered 6 at evaluation time, then renamed 16 to
avoid a concurrent search's numbering. Only its local function name
changed. The 3/4 tie is broken in favour of 4 on the specified marking.

### Construction and reproduction

Use pc order $a,b,c,t,e;\ T,f,r,s,p,q;\ z_1,z_2$, with $T=t^2$
and the last plane central. This swaps the seed's positions 5 and 6.
With $V_0=\langle e,f,r,s,p,q,z_1,z_2\rangle$ the marking is
$M=\langle V_0,a,bT,c\rangle$, $N=\langle V_0,abc,t\rangle$.
`materialize.py` emits the selected rows from the standalone
`cand_1.g` template. The entries of `v` encode the five squares then
the ten commutators in lexicographic pair order; the low six bits
encode the middle layer, the top two bits central corrections.

`layers.py` solves the power and triple overlap equations over the
binary field. Write $A_i$ for commutation of middle elements with
generator $i$, $L$ for their squares, $Q_i$ and $B_{ij}$ for the
top squares and commutators modulo the centre. The linear tests are
$A_i Q_i=0$, $A_j Q_i=(L+A_i) B_{ij}$, and
$A_i B_{jk}+A_j B_{ki}+A_k B_{ij}=0$. They follow by commuting
a generator with its square, commuting another with that square,
and Hall–Witt; middle elements commute. Fix $Q_t=T$ and require
all other entries to have zero $T$ coordinate. Check confluence again
in GAP on each materialized group.

`py -B sweep.py` and `py -B sweep.py --shear` (NumPy) scan binary
layers, **not** one evaluator call per layer. Vary the three actions
on $T$ by $a,b,c$, keep $[T,e]$ nonzero, and choose
$L=(0,0,r_0,s_0,r_0+s_0,q_0)$ for arbitrary central values.
In the second sweep fix $[T,e]=z_1$, add $[q,e]=z_2$, and allow
$L(T)$ to vary. These are restricted families, not all pc groups.
The degree-two square $Q(x)$ of a top word must vanish for an
involution. On that fibre the last correction from the middle word
$w$ is $(L+A_x)w$; in $M$ the $T$ bit of $w$ must equal the $b$
bit of $x$. The possible central changes are precisely the two
independent evaluations of the square and pair monomials on the
rank-deficient root fibres. The solver checks nonzero equal line
counts and kernel equality simultaneously.

| sweep | affine quadratic rows | all three projected roots | after rank, derived and action filters (`sameG`) | some balanced central correction | also passing plane test |
|---|---:|---:|---:|---:|---:|
| seed $A,L$ only (subset) | 65,536 | 12,328 | 6 | 4 | 0 |
| varying $T$ action | 52,756,480 | 8,652,656 | 3,888 | 224 | 0 |
| shear | 122,945,536 | 29,394,240 | 11,130 | 3,530 | 24 |

The plane test requires two top words $x,y$ lifting a basis to have
$B(x,y)=0$ and $A_u B(v,g)=0$ for $u,v\in\{x,y\}$ and every generator
$g$: the normal closure must commute with both words. This is only
a necessary test. In GAP, with $w=rsp$, the normal closures of
$(ae,beTw)$ in row 5 and $(bTw,c)$ in row 16 are abelian of order
128 and generate $M$ with $D$. Their centralizers in $M$ have order
128. Their weight $16384$ is below $|P||Z(P)|=32768$, so they cannot
be the required ambient optimal partners.

## NO-side deductions (c10a)

**Marked quotient obstruction, independent of the order of the lift.**
Use seed notation as above and kill $Z=\langle z_1,z_2\rangle$.
An involution must be even in $t$ by the cyclic quotient. For top
bits $a^i b^j c^k e^\ell$ its square modulo $Z$ has $(r,s,p,q)$
coordinates

$$ (j+ij+ik,\ ij,\ i,\ ij+ik). $$

The middle generators do not affect this square. Consequently $i=j=0$:
at most the $cN$ line survives. Equivalently, on the even subgroup
there is a homomorphism to $C_4$ with $a,b\mapsto1$, $r,p,q\mapsto2$
and all remaining generators mapping to zero. Its parity factors
through a nonzero character of $P/N$. A minimum witness cannot have
this marked quotient: the isomorphic overgroups require identical
exterior counts, and if zero, all involutions belong to $N$, then to
$D$ by kernel counting. The subgroup generated by them would be
common and intrinsic to all five groups, yielding descent.
This excludes **every marked cover** of the seed modulo $Z$, including
all central tail twists preserving that quotient. It is not a claim
about other markings or a whole O6 leaf.

In fact with the seed $A,L$ fixed and **arbitrary central corrections
to the top squares and commutators**, the mismatch is forced even
without minimality. The top word $ce$ always squares into $Z$ and
varying by $T,s$ changes this square by the independent values
$z_1,z_1z_2$. Thus there are 64 involutions at that top word alone,
while the other two lines have none. This explains why changing
the noncentral quadratic data was essential.

**A general strict-plane test.** Put $K=M\Phi(P)$ and
$J=\Phi(D)[D,K]$. In $K/J$, $D/J$ is elementary central. Write
$x_v\in C$ above $v\in M/D$, $b=t^2$, and define
$q(v)=x_v^2J$, $\beta(v)=[x_v,b]J$, $a=b^2J$.
These are independent of the lifts modulo $J$; $q,\beta$ are
linear since $C$ is abelian. Every nonzero $v$ must have $q(v)=0$
or $q(v)+\beta(v)+a=0$ by the exterior-involution argument. If
$a\ne0$ then $bD$ contains no involution. Hence $N-D$ and, by
counting, $M-D$ contain none. All three mixed equations hold;
summing gives $a=0$, a contradiction. Thus

$$t^4\in J,\qquad q=0\quad\text{or}\quad q=\beta.$$

Indeed two proper kernels cannot cover a vector space. This tests
every residual strict-plane cell, without asserting that any is empty.
`screen.g` checks the seed character and square correction, and 1,024
central pc models (106 with projected roots, 31 satisfying the
additional mixed implication, 16 pure and 16 mixed with one overlap).

**Size of a plane lift in these two families.** An abelian subgroup
projecting onto $M/D$ has top image of dimension $d=2,3,4$ in
$\langle a,b,c,e\rangle$. Its intersection with the middle layer of
$M$ (order 128 including the centre) must centralize this image.
The actions on $r,s,p$ alone give at least $\max(2,d-1)$ independent
conditions: the active coordinate restrictions on the top image
span a space of at least that dimension and are multiplied by
nonzero central vectors. If $e$ belongs to the top image, the shear
adds one independent condition from $q$. Thus an abelian plane lift
has order at most 256 in the first family and 128 in the second.
Neither reaches the reviewed strict-plane bound $|C|\ge512$
(L5 §2.1 with L6b's elimination of $[\Lambda:U]=2$).

### Additional line-colour observation (not a strict-plane assumption)

For `O6_line_evenEven_s1_big`, use L7 §1 line notation and the
CD labels of L3 `leaf_O8_draft.md` §1. Suppose
$J_M=J_D\langle z_0\rangle,\ J_N=J_D\langle a\rangle,\
J_{G_l}=J_N\langle z_l\rangle$ for the groups generated by labels,
and $J_N\cap Z=1$. In fact the latter follows: a nonidentity
intersection forces all $z_l\in J_N$ by equality of line orders,
then $J_M\le J_N$ gives equality and descent. Hence $a\notin J_D$
by kernel orders. **All the internal colours are central in $P$
and linearly independent, for arbitrary $|Y|$.**

To see this, larger-index labels and colours of multiplicity other
than two would be common intrinsic descents (only the new colours,
each twice, were added). The new colours are central, so each
$\Phi(J_X)=\Phi(J_D)$, hence $J_D$ is elementary by descent.
Colours expressible as sums of other colours are unchanged by adding
the independent new colours; their span would also descend.

Set $K_0=J_D\cap E$ with $E=Z(A)$, $A=H_D$. This is normal in $P$.
For $x\in K_0$, $[x,e]\in J_D\cap\langle a\rangle=1$ and
$[x,h_0]\in J_D\cap\langle z_0\rangle=1$, so $K_0\le B\cap C=I$.
Then $[K_0,h_l]\le J_D\cap\langle z_l\rangle=1$ for all $l$.
Thus $J_X\cap K_X$ consists respectively of $K_0$ enlarged by
$z_0$, $a$, or $a,z_l$ in the kernels and lines. Bracketing this
intrinsic subgroup with $X$ gives $[K_0,D]$ in $M$ and $[K_0,N]$
in $N$ and all three lines. Inclusion and isomorphism imply equality,
so descent forces both trivial. Hence $K_0\le Z(P)$. Every internal
colour outside $E$ is in $A$ but not $Z(A)$, thus noncentral in
all five groups. The span of noncentral colours is therefore a
common descent unless there are none. This proves the assertion.
In particular the kernel isomorphism on actual colours consists
of cycles and a single path $z_0\to d_1\to\cdots\to a$ through
central colours of $D$ (possibly no internal vertices).
`screen.g` includes 24 local fixed-space controls; this does not
settle the remaining transport for large $Y$.

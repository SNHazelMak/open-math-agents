# R1.H3 — the first repeated gap count

**PROVED — R1.H3.** The argument uses the first pair of equal consecutive step counts, not the last such pair. This bounds the number of AP steps preceding the pair. The other ingredient is a bound on the *distance* left in the prefix, not a count of its points. All inequalities are uniform in $k$; there are no exceptional triples to enumerate.

## 1. Coordinates and statement

**PROVED — Lemma 1 (row coordinates).** Work in natural numbers, with $k\ge 2$. Write

$$
G_r=k+1-r,\qquad T(r)=\sum_{v<r}v,\qquad S_r=\sum_{v<r}vG_v.
$$

Thus $T(r+1)=T(r)+r$, $2T(r)=r(r-1)$, and $S_{r+1}=S_r+rG_r$, by adding the last summand and, for the middle identity, induction (including $r=0$). Temporarily extend the last row to all $k$ gaps of size $1$. For $1\le b\le T(k+1)$ let $\rho(b)$ be the unique $r\in[1,k]$ with $T(r)<b\le T(r+1)$. These intervals partition the positive gap indices because $T(1)=0$ and successive lengths are $1,\ldots,k$. Define

$$
p(m)=\sum_{b=1}^{m}G_{\rho(b)}
    =(k+1)m-\sum_{b=1}^{m}\rho(b)
\qquad(0\le m\le T(k+1)).
$$

The second identity follows by adding $G_{\rho(b)}+\rho(b)=k+1$ termwise; subtraction is exact. The gaps are positive and nonincreasing since the row numbers are nondecreasing. Thus $p$ is strictly increasing and

$$
p(T(r)+u)=S_r+uG_r\qquad(1\le r\le k,\ 0\le u\le r).
$$

Indeed the formula at the start of the first row is $p(0)=S_1=0$; adding the $u$ equal gaps proves the row formula, whose last value is the start of the next row. In particular every point of the extended set in the closed interval $[S_r,S_{r+1}]$ has this form, by strict increase. Closed rows share their endpoints, but no gap.

**PROVED — Lemma 2 (precise prefix and reversal).** Let

$$
N=T(k)+1,\quad M_j=T(j)+j-1=T(j+1)-1,\quad
B_j=S_j+(j-1)G_j,\quad U_j=\min(B_j,S_k+1).
$$

The disjunction in H3, applied to a value $y$, says exactly that $y\in Q_k=\{p(m):0\le m\le N\}$. Indeed $p(0)=0$; for $1\le r<k$ the Lean witnesses `j' = r` and `r = u - 1` give precisely $1\le u\le r$ in Lemma 1; and $p(N)=S_k+1$ since $G_k=1$. These are all indices through $N$. The extended row past $N$ is **not** part of $Q_k$. Since $p(M_j)=B_j$, the points meeting the bound are the indices through $\min(N,M_j)$, with final position $U_j$. If $j<k$, then $M_j<T(j+1)\le T(k)$, so the special point cannot occur. If $j=k$, then $N\le M_k$ since $k-1\ge1$, and the whole of $Q_k$ is allowed.

For $2\le j\le k$ the corresponding instance of H3 (universally quantified over `t m`) is equivalent to nonexistence of $d\ge1$ and indices

$$
0\le b_0<b_1<\cdots<b_j\le\min(N,M_j),\qquad
p(b_i)=p(b_0)+id\quad(0\le i\le j).
$$

In fact, call the Lean common difference `m` by the name $d$ to distinguish it from a point index. An alleged H3 counterexample has $jd\le t$ by the first conjunct at $i=j$. Put $x_0=t-jd$ and $x_i=x_0+id$. Then $x_0+jd=t$ and $x_i+(j-i)d=t$, so $x_i=t-(j-i)d$ with no truncation. The disjunction at $j-i$ provides the unique index $b_i$ of $x_i$; strict increase and $x_i\le t\le B_j$ give the index bounds. Conversely, set $t=p(b_j)$. For $i\le j$, $p(b_{j-i})+id=t$, which gives both $id\le t$ and the disjunction for $t-id$. Zero is an actual point and is permitted as $x_0$ throughout.

## 2. Local arithmetic

**PROVED — Lemma 3 (a trapped row).** Suppose $1\le r<k$, $G=G_r$, $n\ge1$, $2n\le r$, $d=nG$, and $G\ge n+2$. If $x\in Q_k\cap[S_r,S_{r+1}]$, then any $y\in Q_k$ at distance $d$ from $x$ is also in $[S_r,S_{r+1}]$.

**Proof.** Write $x=S_r+uG$ with $0\le u\le r$. Both neighboring rows are full: $r\ge2$ and $G\ge3$ implies $r+1<k$. The preceding row has length $(r-1)(G+1)>nG$ in position units since $r-1\ge n$. The following row has length $(r+1)(G-1)>nG$ since $r+1>2n$ and $2(G-1)\ge G$. Hence a point escaping on either side would lie strictly inside the immediately neighboring row.

* If $y+d=x$ and $y<S_r$, then $u<n$ and $S_r-y=bG$ with $b=n-u\in[1,n]$. By Lemma 1 this distance must be a multiple of $G+1$. But $bG=(b-1)(G+1)+(G+1-b)$, with remainder strictly between $0$ and $G+1$.
* If $x+d=y$ and $y>S_{r+1}$, then $r<u+n$ and $y-S_{r+1}=bG$ with $b=u+n-r\in[1,n]$. It must be a multiple of $G-1$, whereas $bG=b(G-1)+b$ with $0<b<G-1$.

Either is impossible. By iteration in both directions, an AP of difference $d$ meeting this closed row stays in the row. No truncated predecessor is ever used: the backward case assumes $y+d=x$.

**PROVED — Lemma 4 (suffix budget).** If

$$
1\le n,\quad 2n\le r<k,\quad r\le j\le k,\quad
G=G_r\le n+1,\quad d=nG,
$$

then

$$
U_j < S_r+(j+1-n)d.
$$

**Proof.** Put $h=j-r$, so $j=r+h$, $G_j=G-h\ge1$ and $0\le h<G$. Write $A=(j+1-n)nG$. All differences used below are exact.

* $h=0$: $U_j\le B_j=S_r+(r-1)G<S_r+rG$, and $A=(r+(n-1)(r-n))G\ge rG$.
* $h=1$, $n=1$: $2\le G\le2$, hence $j=k$ and $U_j=S_k+1=S_r+2r+1$. But $A=2(r+1)$. Here the actual last row of one gap, rather than the nominal prefix bound, matters.
* $h=1$, $n\ge2$: $B_j=S_r+rG+r(G-1)<S_r+2rG$, and $A=(2r+(n-2)(r-n))G\ge2rG$.
* $h\ge2$: then $2\le h<G\le n+1$, so $n\ge2$. Put

$$
W=\sum_{q=0}^h(r+q)(G-q),\qquad D=\sum_{q=0}^h(G-q).
$$

By summing the row recurrences, $B_j+G_j=S_{j+1}=S_r+W$. The $q=0$ term of $W$ is $rG$, short of $jG$ by $hG$; the others are at most $j(G-q)$. Consequently $W+hG\le jD$. Also $D\le\sum_{q=0}^{G-1}(G-q)$ by $h<G$, and twice this last sum equals $G(G+1)$ (add the reversed list termwise). Thus

$$
2(W+hG)\le 2jD\le jG(G+1)\le jG(n+2)\le 2(A+hG).
$$

The last inequality follows from the identity

$$
2(A+hG)=\big[j(n+2)+(r-2n)(n-2)+n(h-2)\big]G,
$$

by expansion using $j=r+h$; the last two products are nonnegative. Cancelling gives $W\le A$, and $G_j>0$ gives the required strict inequality.

## 3. The first repeated count

**PROVED — Lemma 5 (two steps).** For $0\le b<c<e\le N$ with $p(c)=p(b)+d$ and $p(e)=p(c)+d$, put $n=c-b$, $m=e-c$. Then $n\le m$. If $n=m$, some $1\le r<k$ satisfies

$$
T(r)\le b,\quad e\le T(r+1),\quad 2n\le r,\quad d=nG_r.
$$

**Proof.** Write $g(z)=G_{\rho(z)}$ for the gap entering point $z$. Every gap from $b+1$ to $c$ is at least $g(c)$, and every gap from $c+1$ to $e$ is at most $g(c+1)$. Adding gives

$$
n g(c)\le d\le m g(c+1)\le m g(c).
$$

Positivity of $g(c)$ gives $n\le m$. For equal counts all inequalities are equalities. The first window must have every gap equal to its minimum, as a single larger summand would give a strict inequality. Likewise the second window has every gap equal to its maximum. Since $m>0$ these extrema agree. Distinct rows have distinct gap sizes, so all $2n$ gaps belong to one row $r$. Only one gap of row $k$ is present through $N$, ruling out $r=k$. The displayed conclusions follow from Lemma 1 and $e=b+2n$.

**PROVED — Lemma 6 (first repetition).** In an indexed progression as in Lemma 2 define

$$
c_i=b_{i+1}-b_i\qquad(0\le i<j).
$$

There exist $a,n,r$ with

$$
a+2\le j,\quad a+1\le n,\quad 2n\le r<k,\quad r\le j,\quad
T(r)\le b_a<b_{a+2}\le T(r+1),\quad d=nG_r.
$$

**Proof.** Lemma 5 gives nondecreasing positive counts. If all adjacent inequalities are strict, induction from $c_0\ge1$ gives $c_i\ge i+1$ for all $i<j$, hence

$$
b_j=b_0+\sum_{i<j}c_i\ge T(j+1)>M_j,
$$

contrary to the prefix. Here $\sum_{i<j}(i+1)=T(j+1)$ by the recurrence for $T$. So take the least $a$ with $a+2\le j$ and $c_a=c_{a+1}$, and set $n=c_a$. The same induction, now only through $a$, gives $n\ge a+1$. Apply Lemma 5 at $b_a,b_{a+1},b_{a+2}$ to get the asserted row and difference. Finally $T(r)\le b_a\le M_j<T(j+1)$ gives $r\le j$ by monotonicity of $T$.

## 4. Assembly

**PROVED — Theorem 7 (exact H3).** The proposition proved here is the following definition in `OMA.R_oeis_a366724_R1`:

```lean
def H3 : Prop :=
  ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
    t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
    ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
      (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
        t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
      t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)
```

**Proof.** Introduce the given naturals, bounds, and the purported universal statement after the negation. Apply Lemma 2 with $d=m$ to obtain the increasing progression $x_i=p(b_i)$ ending at $x_j=t\le U_j$. In particular this uses $i=j$ to justify $t-jm$ and $i=0$ for membership of $t$; it allows $t-jm=0$. Choose $a,n,r$ by Lemma 6, and abbreviate $G=G_r$. The point $x_a$ is in the closed row $[S_r,S_{r+1}]$.

* If $n+2\le G$, Lemma 3 applied to every adjacent pair outwards from $x_a$ keeps the whole progression in this row. Thus $b_0\ge T(r)$ and $b_j\le T(r+1)=T(r)+r$. Since $b_j\ge b_0+j$ by strict increase, $j\le r$. But $r\le j$, so $r=j$ and $b_j\ge T(j)+j=T(j+1)>M_j$, impossible.
* Otherwise $G\le n+1$. Since $a+1\le n$ and $n\le r\le j$, we have $j-a\ge j+1-n$. Therefore

$$
t=x_a+(j-a)d\ \ge\ S_r+(j+1-n)d\ >\ U_j
$$

by Lemma 4, again impossible. This case includes $j=k$: the special point is covered by $t\le U_j$ and the $h=1,n=1$ subcase uses precisely that endpoint.

The two alternatives exhaust the natural numbers. No assumption that a subtraction is signed or wraps around is used.

**PROVED — Corollary 8 (refined invariant).** If an increasing AP in $Q_k$ ends at $p(T(R)+s)$ with $1\le s\le R$ (and $s=1$ for $R=k$), its number $L$ of steps satisfies $L\le\max(R-1,s)$. Indeed if $s<R$ then $R\ge2$ and the endpoint is at most $B_R$, so its last $R$ steps, if present, contradict Theorem 7 for $j=R$. If $s=R$, then $R<k$ since $k\ge2$, and the endpoint is $S_{R+1}\le B_{R+1}$. The last $R+1$ steps, if present, contradict Theorem 7 for $j=R+1$. An AP ending at $0$ has zero steps by positivity.

## 5. Lean statement plan for the PROVED lemmas

The following are suggested signatures and proof organization, **not** a claim of a compiled proof. Use private helpers with natural-number arguments; no executable search or finite high-parameter case split is needed.

1. **Lemma 1.** Define `T r := ∑ v ∈ Finset.range r, v`, `G k r := k + 1 - r`, `S k r := ∑ v ∈ Finset.range r, v * G k v`. Use `Finset.sum_range_succ` for recurrences. It is convenient to use *zero-based* gap indices in Lean: `row b` is the least `r` with `b < T (r+1)` (`Nat.find`, witness `b+1` by `T (b+2) ≥ b+1`). Prove `row b = r ↔ T r ≤ b ∧ b < T (r+1)` by minimality and monotonicity, and `Monotone row`. Define `g k b := G k (row b)` and `p k m := ∑ b ∈ Finset.range m, g k b`. Prove `0 < g k b` for `b < T (k+1)`, `Antitone (g k)`, `StrictMonoOn (p k) (Set.Iic (T (k+1)))` and `p k (T r + u) = S k r + u * G k r` for `1 ≤ r`, `r ≤ k`, `u ≤ r`. In Lean `g k b` is the paper's gap entering $b+1$.
2. **Lemma 2.** Define `Q k y` as the exact disjunction; prove `Q k y ↔ ∃ b ≤ T k + 1, p k b = y` using `row (b-1)` for positive indices, with `b=0` and `b=T k+1` separated. Use the row formula for `p k (T j + (j-1))`; derive `b ≤ M j` by strict increase. For the closed-row converse invert the inequalities to `T r ≤ b ≤ T (r+1)` and set `u := b - T r`. Use `Nat.sub_add_cancel`, `Nat.add_mul` and `omega` on additive equalities for the reversal. Choose indices `b : ℕ → ℕ` by classical choice on `∀ i, ∃ z, i ≤ j → ...` (arbitrary `z=0` out of range). Package the conclusion as `Indexed k j d b` with the bounds, strict increase on `Set.Iic j`, and `p k (b i) = p k (b 0) + i*d` there.
3. **Lemma 3.** `trap ... (hx : Q k x) (hy : Q k y) (hin : x ∈ Set.Icc (S k r) (S k (r+1))) (hd : x + n*G k r = y ∨ y + n*G k r = x) : y ∈ Set.Icc (S k r) (S k (r+1))`, with the displayed numerical assumptions. Use the closed-row converse for `x` and any escaping `y`; a distance between row points is a multiple of its gap by distributivity. Each impossible remainder can instead be expressed as two strict bounds between *consecutive* multiples; compare the quotient against the lower multiplier. For the AP iteration use induction on distance from `a` in either direction, or prove closure of the predicate on indices under successor and predecessor within bounds.
4. **Lemma 4.** `suffix ... : min (B k j) (S k k + 1) < S k r + (j+1-n) * (n*G k r)`. Split on `h=0`, `h=1`, `2≤h`; write `j=r+h` and `G k (r+q) = G k r - q` by `omega`. Use `Finset.sum_range_add` for `W`, `Finset.sum_range_succ'` to isolate the $q=0$ term, `Finset.sum_le_sum` and `Finset.mul_sum` for the comparison. For the bound on `D`, summing `(G-q)+q=G` over `q<G` gives the complete triangular sum via `2*T G=G*(G-1)`. For polynomial identities one may use `zify` with inequalities discharging the subtractions, then `ring` or `nlinarith`; alternatively substitute slack variables for each lower bound before using `ring` in naturals.
5. **Lemma 5.** State `two_steps ... : c-b ≤ e-c ∧ (c-b = e-c → ∃ r, 1 ≤ r ∧ r < k ∧ T r ≤ b ∧ e ≤ T (r+1) ∧ 2*(c-b) ≤ r ∧ d=(c-b)*G k r)` with the displayed hypotheses. Apply `Finset.sum_range_add` to express each step as a sum of shifted gaps; use `Finset.sum_le_sum` and `Finset.sum_lt_sum` for equality rigidity with Lean extrema `g k (c-1)` and `g k c`. It suffices to obtain equality of `g k b` and `g k (e-1)`; the row characterization then gives both index bounds.
6. **Lemma 6.** `first_repeat (hp : Indexed k j d b) ... : ∃ a n r, ...` with the displayed conclusions. Use `c i := b (i+1) - b i`. Before the first equality induct on `i` to show simultaneously `i+1 ≤ c i` and `T (i+1) ≤ b i`. If no equality, the last count gives `T (j+1) ≤ b j` by the same recurrence. Then use `Nat.find` and minimality for the first equality. `omega` suffices for additive count and index relations after exposing the recurrences.
7. **Theorem 7.** `theorem OMA.solution : OMA.R_oeis_a366724_R1.H3 := by ...`. Unfold `H3`, introduce assumptions, apply Lemmas 2 and 6, then split by `by_cases h : n+2 ≤ G k r`. For the trapped case `b 0 + j ≤ b j` follows by induction on the index. For the other use `Nat.mul_le_mul_right d` on `j+1-n ≤ j-a`, `Nat.add_mul`, and `suffix`. No further theorem about the sequence is needed.
8. **Corollary 8 (optional).** Given `∀ i ≤ L, Q k (x + i*d)`, `1 ≤ d` and `x + L*d = S k R + s*G k R` with the row hypotheses, conclude `L ≤ max (R-1) s`. Apply H3 to `t := x + L*d`, `m := d` at the indicated `j`, using the witness point `x + (L-i)*d` for its disjunction.

## 6. Numerical checks of the PROVED claims

Run `python research\oeis-a366724\notes\aletheia\r1\gen_astra.py 40` from the worktree root. The script checks the coordinates and every prefix, all eligible row/step parameters of the trapping and budget lemmas, and all increasing APs obtained from every first pair and every possible extension length. It tests the two-step and first-repeat conclusions independently of the impossible H3 counterexample hypothesis. It checks reversal, H3 and the refined invariant directly. The run passed for all $k\le40$ ($k=0,1$ have no admissible $j$): 820 rows, 780 prefixes, 58,422 trapping points, 8,995 suffix parameter tuples, 2,573,364 first pairs and 394,807 APs of at least two steps. These checks are diagnostic only.

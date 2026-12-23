# leaf_O3 YES construction log

## Forced shape

1. Use Case 2: \(MN=P\), \(P/D=C_4\times C_2^2\), \(N/D=C_4\), and
   \(M/D=C_2^2\).
2. Branch O3 has \(H_P=P\), hence \(H_M=M\), \(H_N=N\), \(H_D=D\), and
   \(H_{G_v}=G_v\). Thus every one of these six groups is its own greatest
   Chermak-Delgado member, with least member its centre.
3. Here \(r=2,d=1\): \(R=B(P)\), \(U=B(M)\), \(W=B(N)\), with
   \([U:R]=[W:R]=4\), and each \(W^v=W\cap Z(G_v)\) has index 2 in \(W\).
4. Equality of the six CD measures gives
   \(|Z(M)|=|Z(N)|=4|Z(P)|\) and \(|Z(G_v)|=2|Z(P)|\).
5. A symmetric \(C_3\)-automorphism is useful to make the three \(G_v\)
   isomorphic, but it does not imply the harder exotic \(M\simeq N\).

## Candidates

The first six are the r10 symmetric-family representatives; `cand_3` is the
best O3-oriented construction and the probe found \(R=4,U=W=16\), \(r=2\),
and all three fixed spaces of order 4.  Its three overgroups have centre
order 4, however, so it does **not** satisfy the O3 self-CD index relation
requiring centre order 8.

| candidate | construction | evaluator result |
|---|---|---|
| `cand_1.g` | r10 s6, order 4096 | 20; below the minimum-order bound |
| `cand_2.g` | r10 s7, order 4096 | 20; below the minimum-order bound |
| `cand_3.g` | r10 s8 symmetric p-quotient, order 8192 | **77.5**; MN match 0.5, G match 1 |
| `cand_4.g` | r10 s9, order 4096 | 20; below the minimum-order bound |
| `cand_5.g` | r10 s10, order 4096 | 20; class 2 obstruction |
| `cand_6.g` | r10 s11, order 8192 | 19; \(|N'|=2\) |
| `cand_7.g` | new fixed symmetric quotient, order 8192 | 77.5; MN match 0.5, G match 1 |
| `cand_8.g` | new fixed symmetric quotient, order 8192 | 74.2857; MN match 3/7, G match 1 |
| `cand_9.g` | `cand_3 × C2` | 77.5; the direct factor preserves the mismatch |
| `cand_10.g` | central product `cand_3` with \(C_4\) at one central involution | 74.2857; the chosen kernel direction worsens the MN data |
| `cand_11.g` | same central product at the other central direction | 77.5; mismatch preserved and G-centre index still wrong |
| `cand_12.g` | r8 leader of order 4096 lifted by \(C_4\) | 10; resulting \(d(P)=6\) exceeds the evaluator's supported range |

## Near-miss diagnosis

For `cand_3`, the two kernel abelianizations are
\(M^{ab}=C_4^2C_2^2\) and \(N^{ab}=C_4C_2^4\).  The break is not only
cosmetic: their lower central series differ at the last nontrivial level,
their \(p\)-ranks are 4 and 5, \(|\Omega_1|\) is 512 versus 1024,
\(|\mathrm{Agemo}_1|\) is 128 versus 64, and their class-size distributions
differ.  Thus changing one or two abelian relations is insufficient; the
full elementary-centre/CD geometry would have to be repaired simultaneously.
The other symmetric quotients and central-product variants all retained the
same persistent split.

## NO-side lemmas

* **Self-CD centre-index lemma (branch proof sketch).** If \(H_X=X\) for
  \(X=P,M,N,G_v\), then \(m(X)=|X||Z(X)|\).  Since H5.6 gives
  \(m(P)=m(M)=m(N)=m(G_v)\), index comparison yields
  \(|Z(M)|=|Z(N)|=4|Z(P)|\) and \(|Z(G_v)|=2|Z(P)|\).  This is a direct
  necessary test for O3 and rejects `cand_3` because all three \(G_v\)
  centres have the same order as \(Z(P)\).
* **Elementary-centre plane lemma.** In this branch \(\dim_{\mathbf F_2}W/R=2\)
  and \(\dim_{\mathbf F_2}W/W^v=1\) for every \(v\).  Hence a candidate whose
  \(B(G_v)\) fixed spaces are not three index-two subspaces is outside O3,
  irrespective of whether its gross quotient and overgroup invariants match.

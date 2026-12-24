# L7 adversarial review: `leaf_O4_equalMixed_b_draft.md`

**Verdict: no_proof.** The draft correctly says that the leaf is still open and no
new whole residual cell is closed. The six L6b rows remain, now split into ten
necessary-condition rows. Thus there is no proof to accept. The accepted
closures carried from L5/L6b remain valid.

## Mechanical screen

The supplied script
`L7/leaf_O4_equalMixed_b_double.g` was rerun with GAP 4.16.1. The run did not
finish within the verification window. Its saved run has the reported
`[159,159]` N-side and `[1,1,1]` M-side counters, and the script's assertions
are consistent with that output. The script emitted only harmless warnings for
the globally scoped `x`.

This is a weak local screen, as the draft acknowledges. It does not realize a
full leaf marking and does not test (iv) or (vi) of Lemma 6.1. It checks the
trace/projectivity statements, the N-side centralizer coset, and a commutator
containment for the one M-side marking found. In particular the successful
M-side count is not evidence for existence of the simultaneous
two-kernel/three-line configuration.

## Citation and step audit

The carried L5/L6b closures, Lemma X, and the use of F13 are citable and no
do-not-cite result is used. Sections 2--4 correctly preserve the accepted
L6b work, except for an avoidable unsupported sentence.

The following repairs are needed:

1. **§2, Step 1:** the sentence that a kernel isomorphism maps \(D\) to \(D\)
   is false as a general assertion and contradicts the reviewed L5 input (“no
   assumption that a kernel isomorphism fixes \(D\) or \(X\)”). It is not
   needed. The index repair is the one from the L6b review: conjugation by
   \(f\) gives \(|\Gamma_N|=|\Gamma_M|\), while \(\Gamma_D\) is literally the
   same action subgroup on \(Q\); hence the two relative indices are four.
   Likewise \(U\le Q\) is not needed for this index argument and has not been
   proved in the displayed hypotheses.

2. **§6, Lemma 6.1(iv):** an isomorphism \(f:M\to N\) need not carry
   \((M,D,Q_M)\) to \((N,D,Q_N)\). It does carry \(Q_M\) to \(Q_N\), since the
   intersection of all maximum elementary subgroups is characteristic.
   Consequently it does carry \(C_M(Q_M)\) to \(C_N(Q_N)\). Combining the
   equal indices of those centralizers with
   \(C_M(Q_M)D=M\) and \(C_N(Q_N)D=D\langle t^2\rangle\) does give
   \([D:C_D(Q_M)]=2[D:C_D(Q_N)]\). The assertion is recoverable, but the
   displayed “it carries \(D\)” proof is not.

After these repairs, Lemma 6.1(i)--(vi) is a coherent set of necessary
conditions. In particular (i), (ii), and the M-side trace argument in (iii)
check out; (v) follows from \(Q_D\le(A\cap D)W\); and (vi) follows because
\(u,w\) separate the two quotient coordinates modulo \(D\langle t^2\rangle\).
Lemma 6.1 explicitly does **not** close the Double row.

The Lemma X applications in §5 are correctly indexed: the
\(L/X\) and \(F/X\) actions have fixed-module indices \(2a\), giving
\(\exp^2\le4a\); the \(H/X\) action gives \(\exp^2\le8a\). For \(D/F\),
\(C_B(D)=U\): first \(C_B(D)\le C_B(L)=IU\), and \(D/FL\) acts faithfully on
\(I\) with \(C_I(P)=R\) (trivially \(I=R\) in the full case). This gives the
stated \(\exp(D/F)^2\le2[B:U]=4a[I:R]\). These are only filters, and the
draft correctly does not claim a closure from them.

## Exhaustiveness and disposition

The ten-row refinement R1--R10 is exhaustive given the previously reviewed
Equal-line/Equal-plane/Double trichotomy and the \(\epsilon=0\) versus
\(\epsilon>0\) split. It is a list of necessary conditions, not a proof that
these configurations occur.

**Previously accepted closed parts:** EM-ext-res; miss-rows for exterior
maximum elementary subgroups in both kernel cells; \(K_0=UW\); and the
boundary \(V_N=UW\), together with the earlier L5 cyclic, \(c=0\), small
\(\mu\), and exterior-only closures.

**Open:** EM-ker-conf and EM-ker-mov, each in Equal-line, Equal-plane, and
Double. The draft therefore closes no new L6b sub-branch and certainly does
not close `leaf_O4_equalMixed`.

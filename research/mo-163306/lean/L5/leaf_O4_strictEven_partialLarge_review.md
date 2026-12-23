# Review: L5 `leaf_O4_strictEven_partialLarge`

**Verdict: MINOR.**  The draft does not close the skeleton leaf.  It does
fully prove the new closed sub-cell **(iii-cyc-β)**, but the description of
the remaining cyclic sub-cell contains two unsupported/incorrect
strengthenings.  They do not affect the closed-cell proof.

## Mechanical screen

I ran the supplied
`L5/leaf_O4_strictEven_partialLarge_ct.g`.  It eventually completed (the
order-128 sample did not in fact time out in this run):

```text
16  [ 0, 0, 0, 0 ]
32  [ 3, 3, 3, 0 ]
64  [ 30, 30, 30, 0 ]
128 [ 66, 66, 66, 0 ]
```

There were no `FAIL` lines.  Thus the screen supports Claims 2.1, 3.1, 4.3
and the claims in 4.4 that it tests.  As the draft says, it does not test the
E-lemma, so it is not a check of the global impossibility in Theorem 3.2.

I also mechanically probed the extra assertions in 4.5 over the same local
hypotheses at orders 16, 32 and 64.  The parity assertion in 4.5(a) passed;
the exact congruence failed in examples at SmallGroups `(64,52)`, `(64,53)`
and `(64,54)`.  There are also order-32 examples with `M0=H`, so 4.5(c) is
not justified without an additional argument excluding that case.  These
examples are only controls of the algebraic steps, not candidate witnesses
and not counterexamples to the closed sub-cell.

## Citation and standing-fact audit

The standing facts are correctly imported from the reviewed L3 §§1–3 setup:

* `B` is abelian and normal, `U=C_B(M)=Z(M)=Omega_1 Z(M)` is elementary,
  and `S=UB^2[B,M]<=T`;
* the fixed-index bound for `Y>H`;
* the proper-plane E-lemma `ET != B`;
* `[B:T]=4`.

All are present in the reviewed L3 material recorded in `CASETREE.md`; no
do-not-cite item is used.  In particular, the argument does not use the
unverified L3 §9, the false raw-square lift-independence assertion, or
`C_P(M)=Z(M)`.

## Valid closed branch

Theorem 3.2 is proved.

1. Since `S/U` is cyclic of order `2^m`, if an appropriate representative
   has `2^m r=0`, then `2^(m-1)r` is a nonzero involution fixed by every
   element of `M` (the omitted error term is killed because `m>=2`).
   This contradicts `C_B(M)=U`.  Hence `r` has order `2^(m+1)` and
   `Omega_1(S)=U`.
2. If `2b in U`, then every commutator `beta_g b` is an involution in `S`,
   hence lies in `U`; therefore `b in E`.
3. Thus for `b in B0`, subtraction of `s in S` gives `b-s in E`; so
   `B0 <= E+S`.
4. Under the β-condition `2B <= 2S+U`, one has `B0=B`; since `S<=T`, this
   gives `B<=E+T`, contradicting the E-lemma.

This is sufficient independently of the rest of §4.  Therefore
**(iii-cyc-β) is a fully proved closure**, including arbitrary `m>=2`.

The derivations `T<=B0`, `B0/T` is the E-direction, `[B:B0]=2`, and the
centralization statements in 4.3–4.4 are also sound (apart from statements
added in 4.5 below).

## Required repairs in the open residual

### 4.5(a)

For arbitrary `b in b_*+B0`, the change `2b=2b_*+2s+u` can contain a
nonzero contribution from `2S`.  Applying `g-1` to that contribution can
change the coefficient by terms that only vanish modulo `4S`, not modulo
`2^m S`.  Consequently the proof does not establish

```text
2 mu_g(b) == u_g-1 (mod 2^m).
```

Nor does it establish that `mu_g(b)` is determined modulo `2^(m-1)`.
Only the weaker statement modulo 2 survives directly: `mu_g(b)` is odd
when `u_g == 3 (mod 4)` and even when `u_g == 1 (mod 4)`.  The exact
congruence must be deleted or proved for a specifically corrected
representative, and the latter is not done.

This flaw does not occur in the proof of Theorem 3.2.

### 4.5(c)

Section 4.4 proves `M0 != M`, but not `M0>H`.  The fixed-index inequality
requires a strict enlargement of `H`; applying it to `M0=H` would assert
`1>1`.  The inequality

```text
[B:C_B(M0)] > [M0:H]
```

is therefore not established.  It should be conditional on proving
`M0>H`, or removed.  The local GAP models show that the equality `M0=H`
does occur under the other local hypotheses, although E-lemma-compatible
global models were not constructed.

## Exhaustiveness and residuals

The basic split in §1 is exhaustive:

* cyclic β;
* cyclic α;
* non-cyclic.

The first is closed.  The other two remain open; in particular the draft
must not advertise the unproved 4.5(a),(c) statements as necessary
constraints on (iii-cyc-α).  The L4b residuals (i) and (ii) are unchanged.
No new branch is needed, and no claim of a complete proof of the leaf is
valid.

The transfer statement for the local CT lemmas is plausible for siblings
that satisfy the same standing hypotheses, but it is not used in the one
accepted closure and should be checked leaf-by-leaf before import.

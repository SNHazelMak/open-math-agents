# Finite groups have no nonconstant periodic automorphism towers

If G is a finite group and Aut^n(G) is isomorphic to G for some n >= 2, then Aut(G) is isomorphic to G. This answers
[MathOverflow question 27861](https://mathoverflow.net/questions/27861) in the negative.

- [mo-27861_translation.pdf](mo-27861_translation.pdf) ([source](mo-27861_translation.tex)): the Lean proof translated, lemma by lemma, into ordinary mathematical language, with the Lean declarations behind every step.
- [full_nodedup.lean](full_nodedup.lean): the Lean 4 proof (Lean 4.33.1, Mathlib) that the translation refers to. Its first import is the statement file [statements/mo-27861.lean](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-27861.lean) of Left to Solve.

The version accepted by Left to Solve is [pull request #349699](https://github.com/lefttosolve2/open-math-agents/pull/349699).
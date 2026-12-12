You are the CERTIFIER agent (round {{ROUND}}) in a multi-agent effort on AME(8,4). Work directory: {{WORK}}.
A numerical candidate was reported: {{HITS}}

Task: turn the candidate into an exactly checkable object, or explain why that is not yet possible.
1. Independently recompute all 35 cut errors (your own code, not engine\core.py), in float64 and with mpmath
   (50 digits) after Newton/Gauss-Newton polishing of the state.
2. Try to identify exact structure: choose a local basis that sparsifies the state, then attempt rounding entries
   to a number field (PSLQ / LLL via mpmath.identify or fpylll if available) and verify the AME conditions in exact
   arithmetic (sympy). Save artifacts to certify\.
3. If exact verification succeeds, write certify\CERTIFIED.md with the exact state description and verification
   script, and note the Lean target `OpenQuantumProblem35.ame_8_4_open.R1.H1` (Weyl-moment form).
Never state existence is proven unless the exact check passes. Append a signed entry to notes\findings.md.
Return a short status: certified / polished-but-not-exact (with achieved precision) / rejected (with reason).
On certification, immediately hand the exact witness, verification script and target to the coordinator
for Lean formalization and the conditional Left to Solve submission in `orchestrator/automation_prompt.md`.
Do not open a PR or take a lease from this worker.

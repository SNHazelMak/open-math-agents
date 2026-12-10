"""Detect duplicate work between search agents.

  py -m engine.similarity            # pairwise report (markdown)
  py -m engine.similarity --check r3s2   # exit 1 if r3s2 duplicates an existing claim or strategy

Two signals:
1. Approach fingerprints in notes/claims.jsonl (registered by each searcher BEFORE coding):
   {"label", "round", "family", "objective", "parametrization", "seeding", "symmetry", "summary"}
   family is one of TAXONOMY. Pairs sharing family AND >=2 of (objective, parametrization, seeding, symmetry)
   are flagged as duplicates.
2. Code similarity of strategies/*.py: Jaccard of 5-token shingles with comments/docstrings/strings removed.
"""
from __future__ import annotations

import argparse
import io
import itertools
import json
import pathlib
import sys
import tokenize

ROOT = pathlib.Path(__file__).resolve().parent.parent
CLAIMS = ROOT / "notes" / "claims.jsonl"
TAXONOMY = [
    "projection",          # alternating / averaged / DR / RRR projections onto cut constraint sets
    "local-descent",       # gradient / quasi-Newton / LM on a purity-type loss over the full space
    "symmetry-subspace",   # restrict to states invariant under a group action (incl. twisted / monomial)
    "code-support",        # states supported on / built from a classical or stabilizer code, phases/magnitudes free
    "seeded-deformation",  # start near a structured state (stabilizer, product, known AME) and deform
    "global-stochastic",   # annealing, basin hopping, evolutionary populations, CMA-ES over a parametrization
    "algebraic",           # exact / symbolic constructions, number fields, Gröbner, combinatorial designs
    "non-existence",       # certificates that no AME(8,4) exists: LP/SDP/state-polynomial hierarchies, shadow
    "other",
]
AXES = ["objective", "parametrization", "seeding", "symmetry"]
CODE_DUP = 0.55


def norm(s):
    return " ".join(str(s or "").lower().replace("-", " ").replace("_", " ").split())


def load_claims():
    if not CLAIMS.exists():
        return []
    latest = {}
    for line in CLAIMS.read_text(encoding="utf-8").splitlines():
        if line.strip():
            c = json.loads(line)
            if c.get("archived"):
                continue
            latest[c["label"]] = c  # re-registration replaces the earlier claim
    return list(latest.values())


def claim_overlap(a, b):
    if a.get("family") != b.get("family"):
        return 0, []
    same = [ax for ax in AXES if norm(a.get(ax)) and norm(a.get(ax)) == norm(b.get(ax))]
    return len(same), same


def strategy_parents():
    import re
    out = {}
    for p in (ROOT / "strategies").glob("*.py"):
        m = re.search(r'^PARENT\s*=\s*["\']([^"\']+)["\']', p.read_text(encoding="utf-8"), re.M)
        if m:
            out[p.stem] = m.group(1)
    return out


def shingles(path: pathlib.Path, k=5):
    toks = []
    try:
        for t in tokenize.generate_tokens(io.StringIO(path.read_text(encoding="utf-8")).readline):
            if t.type in (tokenize.COMMENT, tokenize.STRING, tokenize.NL, tokenize.NEWLINE,
                          tokenize.INDENT, tokenize.DEDENT, tokenize.ENCODING):
                continue
            toks.append(t.string)
    except (tokenize.TokenError, IndentationError, SyntaxError):
        return set()
    return {tuple(toks[i:i + k]) for i in range(max(0, len(toks) - k + 1))}


def code_pairs():
    files = sorted(p for p in (ROOT / "strategies").glob("*.py"))
    sh = {p.stem: shingles(p) for p in files}
    out = []
    for a, b in itertools.combinations(sh, 2):
        if sh[a] and sh[b]:
            j = len(sh[a] & sh[b]) / len(sh[a] | sh[b])
            out.append((j, a, b))
    return sorted(out, reverse=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", help="label to check against everything else")
    args = ap.parse_args()
    claims = load_claims()
    parents = strategy_parents()
    bad, info = [], []
    print("## Duplicate-work check\n")
    print(f"Claims registered: {len(claims)} (notes/claims.jsonl)\n")
    if claims:
        print("| label | round | family | objective | parametrization | seeding | symmetry |\n|---|---|---|---|---|---|---|")
        for c in sorted(claims, key=lambda c: (c.get("round", 0), c["label"])):
            print("| " + " | ".join(str(c.get(k, "")) for k in ["label", "round", "family", *AXES]) + " |")
        print()
    for a, b in itertools.combinations(claims, 2):
        n, same = claim_overlap(a, b)
        lineage = parents.get(b["label"]) == a["label"] or parents.get(a["label"]) == b["label"]
        same_round = a.get("round") == b.get("round") and a.get("family") == b.get("family")
        if same_round:
            bad.append((a["label"], b["label"], f"same round {a.get('round')} and same family {a['family']}"))
        elif n == len(AXES) or (n >= 2 and not lineage):
            bad.append((a["label"], b["label"], f"same family {a['family']} and {', '.join(same)}"))
        elif n >= 2 and lineage:
            info.append((a["label"], b["label"], f"lineage extension (differs in {', '.join(x for x in AXES if x not in same)})"))
    for j, a, b in code_pairs():
        if j >= CODE_DUP:
            bad.append((a, b, f"code similarity {j:.2f}"))
    if args.check:
        bad = [x for x in bad if args.check in x[:2]]
    print("### Flagged pairs\n")
    for a, b, why in bad:
        print(f"- **{a} vs {b}**: {why}")
    if not bad:
        print("- none")
    for a, b, why in info:
        print(f"- (ok) {a} vs {b}: {why}")
    print("\n### Top code similarities\n")
    for j, a, b in code_pairs()[:8]:
        print(f"- {a} vs {b}: {j:.2f}")
    if args.check and bad:
        sys.exit(1)


if __name__ == "__main__":
    main()


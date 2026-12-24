"""Assemble the submission proofs/mo-27861.lean from lean/pg/PGroupSketch.lean + lean/Skeleton.lean.

Usage: py -X utf8 tools\\assemble.py
Writes lean/assembly/mo-27861.lean (submission form: imports OMAStatements.S_mo_27861) and
lean/assembly/inline_test.lean (the statement inlined instead of the import, for a local cold compile).
"""
import os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.path.dirname(os.path.dirname(ROOT))
OUT = os.path.join(ROOT, "lean", "assembly")


def rd(p):
    return open(p, encoding="utf-8").read().replace("\r\n", "\n")


pg = rd(os.path.join(ROOT, "lean", "pg", "PGroupSketch.lean"))
sk = rd(os.path.join(ROOT, "lean", "Skeleton.lean"))
stmt = rd(os.path.join(REPO, "statements", "mo-27861.lean"))

# Drop the statement's own namespace block (tower comes from the imported statement module).
tower_block = re.compile(r"namespace OMA\.S_mo_27861\n.*?\nend OMA\.S_mo_27861\n", re.S)
pg_body = pg[pg.index("-- BEGIN DEFS"):]
pg_body, n = tower_block.subn("", pg_body, count=1)
assert n == 1, "tower block not found in PGroupSketch"
tail = "\nend MO27861Skel\n"
assert pg_body.rstrip().endswith("end MO27861Skel")
pg_body = pg_body.rstrip()[: -len("end MO27861Skel")].rstrip() + "\n"

sk_body = sk[sk.index("-- END DEFS") + len("-- END DEFS"):]
two = """theorem L_two (G : Type) [Group G] (hG : OnCycle G) : ¬ IsPGroup 2 G := by
  sorry"""
odd = """theorem L_odd (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hp2 : p ≠ 2) (hG : OnCycle G) :
    ¬ IsPGroup p G := by
  sorry"""
assert two in sk_body and odd in sk_body
sk_body = sk_body.replace(two, """theorem L_two (G : Type) [Group G] (hG : OnCycle G) : ¬ IsPGroup 2 G :=
  fun h => pgroup_cycle_false 2 G Nat.prime_two hG h""")
sk_body = sk_body.replace(odd, """theorem L_odd (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (_hp2 : p ≠ 2) (hG : OnCycle G) :
    ¬ IsPGroup p G :=
  fun h => pgroup_cycle_false p G hp hG h""")
assert "sorry" not in sk_body.replace("sorry-free", ""), "Skeleton still has sorry"

header = """/-!
# mo-27861: no finite group has a nonconstant periodic automorphism tower

`OMA.disproof`: there is no finite `G` with `Aut G ≇ G` and `Aut⁽ⁿ⁾ G ≅ G` for some `n ≥ 2`.

Proof outline (all steps proved below):
* reduction of a cycle member to the nilpotent, all-direct (complete × nilpotent), twisted and
  non-direct cases, each reduced to a finite `p`-group on a cycle;
* `pgroup_cycle_false`: no finite `p`-group lies on an automorphism-tower cycle, via monotone
  invariants (elementary-abelian rank, centre exponent, normal-maximum counts) along `P → Aut P → …`
  that must be constant on a cycle, and a case analysis on equality edges.
-/
"""
def strip_comments(s):
    """Remove Lean line comments and (nested) block comments, including docstrings. The file has no strings."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if s.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and s.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            i += 1; continue
        if s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(s[i]); i += 1
    return "".join(out)


code = pg_body + "\n" + sk_body.strip() + "\n\ntheorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27861.main) :=\n  MO27861Skel.disproof\n"
code = strip_comments(code)
code = "\n".join(l.rstrip() for l in code.split("\n"))
code = re.sub(r"\n{2,}", "\n", code)
body = header + "\n" + code
body = body.replace('"', "'")

os.makedirs(OUT, exist_ok=True)
sub = "import OMAStatements.S_mo_27861\nimport Mathlib\n\n" + body
open(os.path.join(OUT, "mo-27861.lean"), "w", encoding="utf-8", newline="\n").write(sub)
stmt_inline = stmt.replace("import Mathlib\n", "")
open(os.path.join(OUT, "inline_test.lean"), "w", encoding="utf-8", newline="\n").write(
    "import Mathlib\n" + stmt_inline + "\n" + body)
print("wrote", len(sub.splitlines()), "lines; sorry tokens:", len(re.findall(r"\bsorry\b", body.replace("sorry-free", ""))))

"""Splice a gated leaf proof into lean/pg/PGroupSketch.lean.

Usage: py tools\\splice_pg.py <proof.lean> <leafName> [tag]
Takes the text between `-- END PGDEFS` and the final `end PG` of the proof file (helpers + theorem),
wraps it in `section Proved_<leaf>`, inserts it before `section Leaves`, and deletes the sorried leaf
(docstring + statement through its `sorry`) from the Leaves section.
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SK = os.path.join(ROOT, "lean", "pg", "PGroupSketch.lean")


def main():
    proof, leaf = sys.argv[1], sys.argv[2]
    tag = sys.argv[3] if len(sys.argv) > 3 else "nexus"
    p = open(proof, encoding="utf-8").read().replace("\r\n", "\n")
    a = p.index("-- END PGDEFS") + len("-- END PGDEFS")
    b = [m.start() for m in re.finditer(r"(?m)^end PG\s*$", p)][-1]
    block = p[a:b].strip("\n")
    s = open(SK, encoding="utf-8").read().replace("\r\n", "\n")
    lv = s.index("section Leaves")
    m = re.search(r"(?ms)^/--(?:(?!-/).)*-/\n(theorem " + re.escape(leaf) + r"\b.*?\bsorry\n)", s[lv:])
    if not m:
        m = re.search(r"(?ms)^(theorem " + re.escape(leaf) + r"\b.*?\bsorry\n)", s[lv:])
    if not m:
        sys.exit(f"leaf {leaf} not found as sorried theorem in Leaves section")
    s = s[:lv + m.start()] + f"-- {leaf}: proved ({tag}), spliced in section Proved_{leaf}\n" + s[lv + m.end():]
    ins = f"section Proved_{leaf}\n-- source: {os.path.relpath(proof, ROOT)} ({tag})\n{block}\nend Proved_{leaf}\n\n"
    s = s[:lv] + ins + s[lv:]
    open(SK, "w", encoding="utf-8", newline="\n").write(s)
    print("spliced", leaf)


if __name__ == "__main__":
    main()

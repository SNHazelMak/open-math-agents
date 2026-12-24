"""Dead-code elimination for the assembled submission (local tooling only; the probe never enters the submission).

Appends a meta probe to lean/assembly/inline_test.lean, compiles it (warm daemon / lake fallback), collects every
declaration of the current file with its source range and whether it is reachable from OMA.disproof, then deletes
the unreachable top-level declaration ranges from the shared body of inline_test.lean and mo-27861.lean.
Usage: py -X utf8 tools\\dce.py [--dry]
"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lcheck

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "lean", "assembly")
DUMP = os.path.join(OUT, "_dce_dump.txt").replace("\\", "/")

PROBE = r'''
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut stack : List Name := [`OMA.disproof]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet.toList do
        if !seen.contains c then stack := c :: stack
      if let .inductInfo ii := ci then
        for c in ii.ctors do stack := c :: stack
  let mut out : Array String := #[]
  for (n, _) in env.constants.map₂.toList do
    if let some r ← findDeclarationRanges? n then
      let u := if seen.contains n then "U" else "N"
      out := out.push s!"{u}\t{n}\t{r.range.pos.line}\t{r.range.endPos.line}\t{r.range.endPos.column}"
  -- names reachable but without own range (aux defs) mark their parent prefix as used
  for n in seen.toList do
    if (env.getModuleIdxFor? n).isNone then
      out := out.push s!"R\t{n}"
  IO.FS.writeFile DUMPPATH (String.intercalate "\n" out.toList)
'''


def main():
    dry = "--dry" in sys.argv
    it_path = os.path.join(OUT, "inline_test.lean")
    sub_path = os.path.join(OUT, "mo-27861.lean")
    it = open(it_path, encoding="utf-8").read()
    sub = open(sub_path, encoding="utf-8").read()
    # body = common suffix after the headers
    sub_hdr = "import OMAStatements.S_mo_27861\nimport Mathlib\n\n"
    assert sub.startswith(sub_hdr)
    body = sub[len(sub_hdr):]
    assert it.endswith(body)
    pre = it[:len(it) - len(body)]
    pre_lines = pre.count("\n")  # body line 1 == inline line pre_lines+1
    n_imports = sum(1 for l in pre.split("\n") if l.startswith("import "))
    assert not any(l.startswith("import ") for l in body.split("\n"))
    if os.path.exists(DUMP):
        os.remove(DUMP)
    res = lcheck.run(it + "\n" + PROBE.replace("DUMPPATH", '"' + DUMP + '"'))
    errs = [l for l in res.get("out", "").split("\n") if "error" in l]
    if not os.path.exists(DUMP):
        print("probe failed rc", res.get("rc")); print(res.get("out", "")[-4000:]); sys.exit(1)
    if errs:
        print("WARNING errors in compile:", errs[:5])
    ranges, reach = [], set()
    for l in open(DUMP, encoding="utf-8").read().split("\n"):
        f = l.split("\t")
        if f[0] == "R":
            reach.add(f[1])
        elif f[0] in "UN" and len(f) == 5:
            ranges.append((f[0] == "U", f[1], int(f[2]), int(f[3]), int(f[4])))
    # map daemon lines (imports stripped) -> body lines
    off = pre_lines - n_imports
    blines = body.split("\n")
    keep_iv, drop_iv = [], []
    for used, name, a, b, bc in ranges:
        a2, b2 = a - off, b - off
        if a2 < 1:
            continue  # statement region
        if bc == 0:
            b2 -= 1
        used = used or any(r.startswith(name + ".") for r in reach)
        (keep_iv if used else drop_iv).append((a2, b2, name))
    kill = set()
    for a, b, name in drop_iv:
        if any(ka <= a and b <= kb for ka, kb, _ in keep_iv):
            continue  # nested inside a kept declaration
        kill.update(range(a, b + 1))
    for ka, kb, _ in keep_iv:
        kill.difference_update(range(ka, kb + 1))
    print(f"decls kept {len(keep_iv)}, dropped {len(drop_iv)}, lines killed {len(kill)} / {len(blines)}")
    if dry:
        return
    nb = "\n".join(l for i, l in enumerate(blines, 1) if i not in kill)
    nb = re.sub(r"\n{2,}", "\n", nb)
    open(sub_path, "w", encoding="utf-8", newline="\n").write(sub_hdr + nb)
    open(it_path, "w", encoding="utf-8", newline="\n").write(pre + nb)
    print("new size KiB", len((sub_hdr + nb).encode()) / 1024)


if __name__ == "__main__":
    main()

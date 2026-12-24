"""Per-declaration `open A B in` pass (local tooling only).

Strips `A.` prefixes of Mathlib namespaces in a declaration and prefixes it with `open A ... in`, when the short
name is unambiguous: not protected, absent at the root, in the ambient opened namespaces and in the other namespaces
opened for the same declaration (checked with a Lean meta script). Compile-gated with per-chunk revert, like minify.
Usage: py -X utf8 tools\\openpass.py IN.lean OUT.lean
"""
import os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dedup2
import minify

FC, HDR = dedup2.FC, dedup2.HDR
TMP = os.path.join(os.environ["TEMP"], "mo27861_shrink")
NS = ["QuotientGroup", "Nat", "MulAut", "Subtype", "MonoidHom", "Subgroup", "MulEquiv", "Function", "LinearMap",
      "Finset", "Group", "DFunLike", "SemidirectProduct", "Additive", "Module", "Prod", "Pi", "Finite", "IsCyclic",
      "Multiplicative", "Fintype", "ZMod", "IsPGroup", "Commute", "Submodule", "Set", "ConjAct", "Equiv",
      "MulHom", "Sylow", "Int", "AddMonoidHom", "MulOpposite", "Units", "Quotient"]
AMBIENT = ["Subgroup", "SemidirectProduct", "LinearMap", "Module", "OMA.S_mo_27861"]
ID = r"[A-Za-z_][A-Za-z0-9_'!?₀-₉]*"
OCC = re.compile(r"(?<![\w.'@₀-₉!?])(@?)(" + "|".join(sorted(NS, key=len, reverse=True)) + r")\.(" + ID + ")")


def lean_check(comps):
    lst = lambda xs: "[" + ",".join('"' + x + '"' for x in xs) + "]"
    src = f"""import Mathlib
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in ({lst(sorted(comps))} : List String) do
    let mut hits : Array String := #[]
    if env.contains (Name.mkSimple c) then hits := hits.push "_root_"
    for n in ({lst(NS + [a for a in AMBIENT if a not in NS])} : List String) do
      let full := ((n.splitOn ".").foldl (fun a s => Name.str a s) Name.anonymous).str c
      if env.contains full then
        hits := hits.push (if isProtected env full then n ++ "!" else n)
    IO.println s!"C {{c}} {{String.intercalate "," hits.toList}}"
"""
    path = os.path.join(TMP, "_open_check.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(src)
    p = subprocess.run(["lake", "env", "lean", path], cwd=FC, capture_output=True, text=True, encoding="utf-8")
    res = {}
    for l in p.stdout.splitlines():
        if l.startswith("C "):
            parts = l.split(" ", 2)
            res[parts[1]] = set(x for x in (parts[2] if len(parts) > 2 else "").split(",") if x)
    if len(res) != len(comps):
        print(p.stdout[-2000:], p.stderr[-2000:])
        raise SystemExit("lean check failed")
    return res


def rewrite_chunk(lines, hits):
    text = "\n".join(lines)
    if "type_of%" in text or not re.match(r"(@\[|theorem|lemma|def|private|noncomputable|instance|abbrev|protected)", text):
        return lines
    occ = [(m, m.group(2), m.group(3)) for m in OCC.finditer(text)]
    ok = lambda x, c, chosen: (x in hits[c] and "_root_" not in hits[c] and not any(
        h == x + "!" or (h != x and (h in AMBIENT or h in chosen)) for h in hits[c]))
    gain = {}
    for m, x, c in occ:
        gain[x] = gain.get(x, 0) + len(x) + 1
    chosen = []
    for x in sorted(gain, key=lambda k: -gain[k]):
        trial = chosen + [x]
        g = sum(len(x2) + 1 for m, x2, c in occ if x2 in trial and ok(x2, c, trial))
        cost = 8 + sum(len(y) + 1 for y in trial)
        g0 = sum(len(x2) + 1 for m, x2, c in occ if x2 in chosen and ok(x2, c, chosen))
        cost0 = 8 + sum(len(y) + 1 for y in chosen) if chosen else 0
        if g - cost > g0 - cost0:
            chosen = trial
    if not chosen:
        return lines
    out, last = [], 0
    for m, x, c in occ:
        if x in chosen and ok(x, c, chosen):
            out.append(text[last:m.start()] + m.group(1))
            last = m.start(3)
    out.append(text[last:])
    return ["open " + " ".join(chosen) + " in"] + "".join(out).split("\n")


def main():
    src, dst = sys.argv[1], sys.argv[2]
    sub = open(src, encoding="utf-8").read()
    it0 = open(os.path.join(dedup2.OUT, "inline_test.lean"), encoding="utf-8").read()
    base_body = open(os.path.join(dedup2.OUT, "mo-27861.lean"), encoding="utf-8").read()[len(HDR):]
    pre = it0[:len(it0) - len(base_body)]
    body = sub[len(HDR):].rstrip("\n")
    orig = minify.chunks(body.split("\n"))
    comps = {m.group(3) for m in OCC.finditer(body)}
    hits = lean_check(comps)
    new = [rewrite_chunk(c, hits) for c in orig]
    print(f"open pass: {sum(n is not o for n, o in zip(new, orig))} chunks rewritten", flush=True)
    use = [True] * len(orig)
    pre_lines = pre.count("\n")
    for it in range(8):
        cur = [m if u else o for m, o, u in zip(new, orig, use)]
        errs = minify.compile_errors(pre + "\n".join(l for c in cur for l in c), f"op{it}")
        if not errs:
            break
        starts, ln = [], pre_lines + 1
        for c in cur:
            starts.append(ln)
            ln += len(c)
        bad = {max(i for i, s in enumerate(starts) if s <= e) for e in errs if e >= starts[0]}
        newly = [j for j in bad if use[j] and new[j] is not orig[j]]
        print(f"  iter {it}: reverting {len(newly)} chunks", flush=True)
        if not newly:
            raise SystemExit("errors in unrewritten chunks; giving up")
        for j in newly:
            use[j] = False
    else:
        raise SystemExit("did not converge")
    cur = [m if u else o for m, o, u in zip(new, orig, use)]
    out = HDR + "\n".join(l for c in cur for l in c) + "\n"
    open(dst, "w", encoding="utf-8", newline="\n").write(out)
    print(f"kept {sum(u and n is not o for n, o, u in zip(new, orig, use))} rewritten; "
          f"{len(sub.encode())} -> {len(out.encode())} bytes")


if __name__ == "__main__":
    main()

"""Semantic deduplication of top-level declarations in the assembled submission (local tooling only).

Phase 1 (one cold compile, `lake env lean -i`): the current body plus a local-only probe. The probe computes, as a
fixed point over the file's constants in declaration order, a map deleted -> kept such that the kept constant was
declared earlier and both have the same type (theorems; proof irrelevance) or the same type and value (definitions)
after applying the map. The .ilean file gives every usage site of every constant.
Phase 2: for each mapped constant that is a whole top-level theorem/lemma/def/abbrev block (not private, and not
@[simp] unless the kept copy is textually identical), each usage outside deleted blocks is rewritten to the shortest
suffix of the kept name that resolves uniquely by Lean's namespace walk from the usage's namespace, then the block is
deleted. Re-verify with a full compile afterwards.
Usage: py -X utf8 tools\\dedup2.py [--reuse]
"""
import json, os, re, subprocess, sys, collections, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "lean", "assembly")
FC = r"C:\Users\hazelmak\.oma-shared\formal-conjectures"
HDR = "import OMAStatements.S_mo_27861\nimport Mathlib\n\n"
DECL = re.compile(r"^((?:private |protected |noncomputable |@\[simp\] )*)(theorem|lemma|def|abbrev|structure)\s+([^\s:({\[]+)")

PREFIX = re.compile(r"^(omit|include|set_option)\b.*\bin\s*$")


def parse(lines):
    stack, decls, nsline, cur = [], [], [], None
    for i, l in enumerate(lines):
        if re.match(r"\S", l):
            cur = None
            m = re.match(r"(namespace|section)\b\s*(\S*)", l)
            if m:
                stack.append((m.group(1), m.group(2)))
            elif re.match(r"end\b", l):
                stack.pop()
            else:
                d = DECL.match(l)
                if d and "private" not in d.group(1):
                    # absorb command prefixes (`omit .. in`, `include .. in`, `set_option .. in`) and a docstring
                    s = i
                    while True:
                        if s > 0 and PREFIX.match(lines[s - 1]):
                            s -= 1
                        elif s > 0 and lines[s - 1].rstrip().endswith("-/"):
                            t = s - 1
                            while t >= 0 and not lines[t].startswith("/-"):
                                t -= 1
                            if t < 0 or not lines[t].startswith("/--"):
                                break
                            s = t
                        else:
                            break
                    cur = [s, ns_of(stack), d.group(3), lines[s:i + 1], "@[simp]" in d.group(1) or d.group(2) == "structure"]
                    decls.append(cur)
        elif cur is not None:
            cur[3].append(l)
        nsline.append(ns_of(stack))
    return decls, nsline


def ns_of(stack):
    return ".".join(x for k, x in stack if k == "namespace" and x)


def full(ns, n):
    return (ns + "." + n) if ns else n


PROBE = r'''
partial def dedupSameBI : Lean.Expr → Lean.Expr → Bool
  | .forallE _ t b i, .forallE _ t' b' i' => i == i' && dedupSameBI t t' && dedupSameBI b b'
  | .lam _ t b i, .lam _ t' b' i' => i == i' && dedupSameBI t t' && dedupSameBI b b'
  | .app f a, .app f' a' => dedupSameBI f f' && dedupSameBI a a'
  | .letE _ t v b _, .letE _ t' v' b' _ => dedupSameBI t t' && dedupSameBI v v' && dedupSameBI b b'
  | .mdata _ e, .mdata _ e' => dedupSameBI e e'
  | .proj _ _ e, .proj _ _ e' => dedupSameBI e e'
  | _, _ => true

partial def dedupMap (mp : Lean.NameMap Lean.Name) (e : Lean.Expr) : Lean.Expr :=
  e.replace fun x => match x with
    | .const c us => (mp.find? c).map fun k => .const k us
    | .proj s i b => (mp.find? s).map fun k => .proj k i (dedupMap mp b)
    | _ => none

open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let mut arr : Array (Nat × Nat × Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₂.toList do
    let mut m := n
    let mut line := 1000000000
    let mut depth := 0
    for _ in [0:20] do
      if let some r ← findDeclarationRanges? m then
        line := r.range.pos.line
        break
      match m with
      | .str p _ => m := p; depth := depth + 1
      | .num p _ => m := p; depth := depth + 1
      | .anonymous => break
    arr := arr.push (line, 100 - depth, n, ci)
  let sorted := arr.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  let mut mp : NameMap Name := {}
  let mut deps : Array (Name × Name) := #[]
  let mut changed := true
  let mut iters := 0
  while changed && iters < 30 do
    changed := false
    iters := iters + 1
    let mut seen : Std.HashMap Expr (Array (Name × Expr × Array Name)) := {}
    for (_, _, n, ci) in sorted do
      if mp.contains n then continue
      let lv := ci.levelParams.map Level.param
      let mut fields : Array Name := #[]
      let key? : Option Expr ← match ci with
        | .thmInfo t => pure (some (mkApp2 (.const `T lv) (dedupMap mp t.type) (.bvar 0)))
        | .defnInfo d => pure (some (mkApp2 (.const `D lv) (dedupMap mp d.type) (dedupMap mp d.value)))
        | .inductInfo i =>
          if isStructure env n && i.ctors.length == 1 && !i.isRec then
            let ctor := i.ctors.head!
            let some cc := env.find? ctor | pure none
            let mp' := (mp.insert n `SELF).insert ctor `SELFC
            fields := getStructureFields env n
            pure (some (mkApp3 (.const `I lv) (mkRawNatLit i.numParams) (dedupMap mp' i.type) (dedupMap mp' cc.type)))
          else pure none
        | _ => pure none
      if let some key := key? then
        let cands := seen.getD key #[]
        -- `==` ignores binder annotations; usages depend on them (explicit vs implicit args)
        match cands.find? (fun c => dedupSameBI key c.2.1 && fields == c.2.2) with
        | some (k0, _) =>
          mp := mp.insert n k0
          changed := true
          let used := match ci with
            | .thmInfo t => t.type.getUsedConstants
            | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
            | .inductInfo i => i.type.getUsedConstants
            | _ => #[]
          for c in used do
            if mp.contains c && c != n then deps := deps.push (n, c)
          if let .inductInfo i := ci then
            if let some (.inductInfo i0) := env.find? k0 then
              for (c, c0) in i.ctors.zip i0.ctors do
                mp := mp.insert c c0
              mp := (mp.insert (n ++ `rec) (k0 ++ `rec))
              for c in i.ctors do
                if let some cc := env.find? c then
                  for u in cc.type.getUsedConstants do
                    if mp.contains u && u != n then deps := deps.push (n, u)
        | none => seen := seen.insert key (cands.push (n, key, fields))
  let mut out : Array String := #[]
  for (d, _) in mp.toList do
    let mut r := d
    for _ in [0:50] do
      match mp.find? r with
      | some k => r := k
      | none => break
    out := out.push s!"P\t{d}\t{r}"
  for (n, c) in deps do
    out := out.push s!"D\t{n}\t{c}"
  for (n, _) in env.constants.map₂.toList do
    out := out.push s!"C\t{n}"
  IO.FS.writeFile DUMPPATH (String.intercalate "\n" out.toList)
'''


def main():
    sub_path, it_path = os.path.join(OUT, "mo-27861.lean"), os.path.join(OUT, "inline_test.lean")
    sub, it = open(sub_path, encoding="utf-8").read(), open(it_path, encoding="utf-8").read()
    body = sub[len(HDR):]
    assert it.endswith(body)
    pre = it[:len(it) - len(body)]
    lines = it.split("\n")
    decls, nsline = parse(lines)
    body_start = pre.count("\n")
    blocks = {full(d[1], d[2]): d for d in decls if d[0] >= body_start}
    dump = os.path.join(OUT, "_dedup_dump.txt").replace("\\", "/")
    test = os.path.join(OUT, "_dedup_probe.lean")
    ilean = os.path.join(OUT, "_dedup_probe.ilean")
    if "--reuse" not in sys.argv:
        open(test, "w", encoding="utf-8", newline="\n").write(it + "\n" + PROBE.replace("DUMPPATH", '"' + dump + '"'))
        for f in (dump, ilean):
            if os.path.exists(f):
                os.remove(f)
        t0 = time.time()
        p = subprocess.run(["lake", "env", "lean", "-i", ilean, test], cwd=FC, capture_output=True, text=True,
                           encoding="utf-8")
        print(f"compile rc {p.returncode} in {time.time() - t0:.0f}s")
        errs = [l for l in (p.stdout + p.stderr).split("\n") if ": error" in l]
        if errs:
            print("COMPILE ERRORS", errs[:5])
        if not os.path.exists(dump) or not os.path.exists(ilean):
            print((p.stdout + p.stderr)[-3000:])
            sys.exit(1)
    mapping, consts, deps = {}, set(), collections.defaultdict(set)
    for l in open(dump, encoding="utf-8").read().split("\n"):
        f = l.split("\t")
        if f[0] == "P":
            mapping[f[1]] = f[2]
        elif f[0] == "C":
            consts.add(f[1])
        elif f[0] == "D":
            deps[f[1]].add(f[2])
    refs = {}
    for k, v in json.load(open(ilean, encoding="utf-8"))["references"].items():
        try:
            kk = json.loads(k)
        except Exception:
            continue
        if isinstance(kk, dict) and "c" in kk:
            refs[kk["c"]["n"]] = v.get("usages", [])
    children = collections.defaultdict(list)
    for cn in refs:
        if "." in cn:
            children[cn.rsplit(".", 1)[0]].append(cn)

    def descendants(n):
        out, st = [], [n]
        while st:
            for c in children.get(st.pop(), []):
                out.append(c)
                st.append(c)
        return out

    def parent(n):
        return n.rsplit(".", 1)[0] if "." in n else ""

    # candidate deletions
    dels = {}
    for dn, kn in mapping.items():
        d, k = blocks.get(dn), blocks.get(kn)
        if d is None or k is None or kn not in consts:
            continue
        if d[4] and "\n".join(d[3]) != "\n".join(k[3]):
            continue
        if k[0] >= d[0]:
            continue
        dels[dn] = kn
    print(f"mapped {len(mapping)}, deletable blocks {len(dels)}")

    def outside(u):
        return u[0] < len(lines) and u[0] not in deleted_lines

    while True:
        deleted_lines = set()
        for dn in dels:
            d = blocks[dn]
            deleted_lines.update(range(d[0], d[0] + len(d[3])))
        bad, alias, owner = set(), {}, {}
        for dn, kn in dels.items():
            for cn in descendants(dn):
                if any(outside(u) for u in refs.get(cn, [])):
                    exp = kn + cn[len(dn):]
                    if mapping.get(cn) == exp and exp in consts:
                        alias[cn], owner[cn] = exp, dn
                    else:
                        bad.add(dn)
        eff = set(dels) | set(alias)

        def effective(c):
            return c in eff or any(c.startswith(x + ".") for x in dels)

        for dn in dels:
            if not all(effective(c) for c in deps.get(dn, ())):
                if "-v" in sys.argv:
                    print("  dep-blocked", dn, [c for c in deps[dn] if not effective(c)][:4])
                bad.add(dn)  # its equivalence relies on a mapping that is not carried out
        for nm in eff:
            kn = dels.get(nm) or alias[nm]
            for u in refs.get(nm, []):
                if outside(u) and u[1] > 0 and lines[u[0]][u[1] - 1] == ".":
                    # generalized field notation resolves via the receiver's type: safe only if that type merges
                    if not (nm.split(".")[-1] == kn.split(".")[-1] and parent(nm) in eff
                            and (dels.get(parent(nm)) or alias.get(parent(nm))) == parent(kn)):
                        bad.add(owner.get(nm, nm))
        if not bad:
            break
        print("dropping unsafe:", sorted(bad)[:10], len(bad))
        for b in bad:
            dels.pop(b, None)
    remaining = consts - eff

    def resolve(s, U):
        comps = U.split(".") if U else []
        out = set()
        for j in range(len(comps), 0, -1):
            c = ".".join(comps[:j]) + "." + s
            if c in remaining:
                out.add(c)
        if not out and s in remaining:
            out.add(s)
        return out

    edits = collections.defaultdict(list)
    for dn, kn in list(dels.items()) + list(alias.items()):
        kc, dc = kn.split("."), dn.split(".")
        for u in refs.get(dn, []):
            l0, c0, l1, c1 = u[:4]
            if not outside(u):
                continue
            if c0 > 0 and lines[l0][c0 - 1] == ".":
                continue  # safe field notation (checked above)
            if dn in alias and (l0 != l1 or "." not in lines[l0][c0:c1]):
                continue  # anonymous constructor / structure-instance field / pattern: type-directed
            assert l0 == l1, (dn, u)
            w = lines[l0][c0:c1]
            wc = w.split(".")
            k = next((k for k in range(len(dc), 0, -1) if wc[:k] == dc[-k:]), 0)
            if k == 0:
                raise SystemExit(f"cannot match usage {w!r} of {dn} at {l0}:{c0}")
            U = nsline[l0]
            new = next((".".join(kc[j:]) for j in range(len(kc) - 1, -1, -1) if resolve(".".join(kc[j:]), U) == {kn}),
                       "_root_." + kn)
            edits[l0].append((c0, c1, ".".join([new] + wc[k:])))
    print(f"aliases {len(alias)}")
    for l0, es in edits.items():
        s = lines[l0]
        for c0, c1, new in sorted(set(es), reverse=True):
            s = s[:c0] + new + s[c1:]
        lines[l0] = s
    nit = "\n".join(l for i, l in enumerate(lines) if i not in deleted_lines)
    assert nit.startswith(pre)
    nb = nit[len(pre):]
    open(it_path, "w", encoding="utf-8", newline="\n").write(nit)
    open(sub_path, "w", encoding="utf-8", newline="\n").write(HDR + nb)
    print(f"deleted {len(dels)} decls, {len(edits)} lines edited; size {len((HDR + nb).encode()) // 1024} KiB")


if __name__ == "__main__":
    main()

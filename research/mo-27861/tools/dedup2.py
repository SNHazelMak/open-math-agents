"""Semantic deduplication of identical top-level declarations in the assembled submission.

Phase 1 (one cold compile, `lake env lean -i`): the shared body plus a local-only probe. The probe validates candidate
pairs (deleted copy -> kept copy): their types (and values for non-theorems) must be Expr-equal after mapping every
deleted constant to its kept copy (fixed point), and dumps all constants of the file. The .ilean gives every usage site.
Phase 2: each usage of a deleted constant (outside deleted blocks) is rewritten to the shortest suffix of the kept
copy's full name that resolves uniquely by Lean's namespace walk from the usage's namespace; the duplicates are deleted.
Usage: py -X utf8 tools\\dedup2.py
"""
import json, os, re, subprocess, sys, collections, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "lean", "assembly")
FC = r"C:\Users\hazelmak\.oma-shared\formal-conjectures"
HDR = "import OMAStatements.S_mo_27861\nimport Mathlib\n\n"
DECL = re.compile(r"^(?:private |protected |noncomputable |@\[simp\] )*(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)")
PRIV = re.compile(r"^(?:protected |noncomputable |@\[simp\] )*private ")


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
                if d and not PRIV.match(l) and not l.startswith("private"):
                    cur = [i, ns_of(stack), d.group(2), [l]]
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
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let raw : List (String × String) := PAIRS
  let mut cur : List (Name × Name) := raw.map fun (a, b) => (a.toName, b.toName)
  repeat
    let m : NameMap Name := cur.foldl (fun m (d, k) => m.insert d k) {}
    let f : Expr → Expr := fun e => e.replace fun x => match x with
      | .const n us => (m.find? n).map fun k => .const k us
      | _ => none
    let ok := cur.filter fun (d, k) => match env.find? d, env.find? k with
      | some cd, some ck =>
        cd.levelParams == ck.levelParams && f cd.type == f ck.type &&
          (cd.isTheorem || (match cd.value?, ck.value? with
            | some a, some b => f a == f b
            | _, _ => false))
      | _, _ => false
    if ok.length == cur.length then break
    cur := ok
  let mut out : Array String := cur.toArray.map fun (d, k) => s!"P\t{d}\t{k}"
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
    decls = [d for d in decls if d[0] >= body_start]
    groups = collections.defaultdict(list)
    for d in decls:
        groups["\n".join(d[3])].append(d)
    cands = []  # (deleted decl, kept decl)
    for g in groups.values():
        if len(g) < 2:
            continue
        for d in g[1:]:
            if full(d[1], d[2]) != full(g[0][1], g[0][2]):
                cands.append((d, g[0]))
    pairs = "[" + ", ".join('("%s", "%s")' % (full(d[1], d[2]), full(k[1], k[2])) for d, k in cands) + "]"
    dump = os.path.join(OUT, "_dedup_dump.txt").replace("\\", "/")
    test = os.path.join(OUT, "_dedup_probe.lean")
    ilean = os.path.join(OUT, "_dedup_probe.ilean")
    open(test, "w", encoding="utf-8", newline="\n").write(
        it + "\n" + PROBE.replace("PAIRS", pairs).replace("DUMPPATH", '"' + dump + '"'))
    for f in (dump, ilean):
        if os.path.exists(f) and "--reuse" not in sys.argv:
            os.remove(f)
    t0 = time.time()
    if "--reuse" in sys.argv:
        p = subprocess.CompletedProcess([], 0, "", "")
    else:
        p = subprocess.run(["lake", "env", "lean", "-i", ilean, test], cwd=FC, capture_output=True, text=True,
                           encoding="utf-8")
    print(f"compile rc {p.returncode} in {time.time() - t0:.0f}s")
    errs = [l for l in (p.stdout + p.stderr).split("\n") if ": error" in l]
    if errs:
        print("COMPILE ERRORS", errs[:5])
    if not os.path.exists(dump) or not os.path.exists(ilean):
        print((p.stdout + p.stderr)[-3000:])
        sys.exit(1)
    valid, consts = {}, set()
    for l in open(dump, encoding="utf-8").read().split("\n"):
        f = l.split("\t")
        if f[0] == "P":
            valid[f[1]] = f[2]
        elif f[0] == "C":
            consts.add(f[1])
    print(f"candidates {len(cands)}, semantically valid {len(valid)}")
    il = json.load(open(ilean, encoding="utf-8"))
    refs = il["references"]
    dels = [(d, k) for d, k in cands if full(d[1], d[2]) in valid]
    deleted_lines = set()
    for d, _ in dels:
        deleted_lines.update(range(d[0], d[0] + len(d[3])))
    remaining = consts - set(valid)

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

    edits = collections.defaultdict(list)  # line -> (c0, c1, newtext)
    bad = set()
    for dn, kn in valid.items():
        key = "c:" + dn
        r = refs.get(key)
        if r is None:
            continue
        usages = r.get("usages", []) if isinstance(r, dict) else []
        kc = kn.split(".")
        dc = dn.split(".")
        for u in usages:
            l0, c0, l1, c1 = u[:4]
            if l0 in deleted_lines:
                continue
            if l0 != l1:
                bad.add(dn); continue
            w = lines[l0][c0:c1]
            wc = w.split(".")
            k = next((k for k in range(len(dc), 0, -1) if wc[:k] == dc[-k:]), 0)
            if k == 0:
                bad.add(dn); continue
            U = nsline[l0]
            new = None
            for j in range(len(kc) - 1, -1, -1):
                s = ".".join(kc[j:])
                if resolve(s, U) == {kn}:
                    new = s
                    break
            if new is None:
                new = "_root_." + kn
            edits[l0].append((c0, c1, ".".join([new] + wc[k:])))
        # aux references (n.eq_1, n.proof_1 ...) used outside the block: unsafe
        for key2, r2 in refs.items():
            if key2.startswith("c:" + dn + ".") and isinstance(r2, dict):
                if any(u[0] not in deleted_lines for u in r2.get("usages", [])):
                    bad.add(dn)
    if bad:
        print("unsafe (kept):", sorted(bad)[:20], len(bad))
        sys.exit(2)
    for l0, es in edits.items():
        s = lines[l0]
        for c0, c1, new in sorted(es, reverse=True):
            s = s[:c0] + new + s[c1:]
        lines[l0] = s
    nl = [l for i, l in enumerate(lines) if i not in deleted_lines]
    nit = "\n".join(nl)
    nb = nit[len(pre):]
    assert nit.startswith(pre)
    open(it_path, "w", encoding="utf-8", newline="\n").write(nit)
    open(sub_path, "w", encoding="utf-8", newline="\n").write(HDR + nb)
    print(f"deleted {len(dels)} decls, {len(edits)} lines edited; size {len((HDR + nb).encode()) // 1024} KiB")


if __name__ == "__main__":
    main()

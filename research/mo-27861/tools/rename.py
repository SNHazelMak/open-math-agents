"""Rename long external constant names (local tooling only).

Namespaced constants get pure name-resolution aliases `open X renaming a->T` (no new constants, so rw/simp keys are
unchanged; works for protected names and defs). Root-level theorems get `alias T:=name`. One `-i` compile of the
inline form gives exact reference ranges and the used theorems; tokens T are checked to be fresh against the file and
against every last name component in the environment. Compile-gated with per-chunk revert (header kept).
Usage: py -X utf8 tools\\rename.py IN.lean OUT.lean [--reuse]
"""
import itertools, json, os, re, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dedup2
import minify

FC, HDR = dedup2.FC, dedup2.HDR
W = os.path.join(os.environ["TEMP"], "mo27861_shrink")
META = """
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut s : NameSet := {}
  for (_, ci) in env.constants.map₂.toList do
    for c in ci.getUsedConstantsAsSet do
      s := s.insert c
  for c in s.toList do
    if let some ci := env.find? c then
      if ci.isTheorem && !(env.constants.map₂.contains c) && !c.isInternal then
        IO.println s!"THM {c}"
  let mut short : Std.HashSet String := {}
  for (n, _) in env.constants.map₁.toList do
    if let .str _ q := n then
      if q.length ≤ 3 then short := short.insert q
  for q in short.toList do
    IO.println s!"SHORT {q}"
"""
OURS = ("MO27861Skel", "OMA")


def u16map(s):
    """utf16 column -> python index for line s."""
    m, k = {}, 0
    for i, ch in enumerate(s):
        m[k] = i
        k += 2 if ord(ch) > 0xFFFF else 1
    m[k] = len(s)
    return m


def main():
    src, dst = sys.argv[1], sys.argv[2]
    sub = open(src, encoding="utf-8").read()
    body = sub[len(HDR):].rstrip("\n") + "\n"
    pre = minify_pre()
    it = pre + body
    test, ilean, out_txt = (os.path.join(W, f"_rn{x}") for x in (".lean", ".ilean", "_meta.txt"))
    if "--reuse" not in sys.argv:
        open(test, "w", encoding="utf-8", newline="\n").write(it + META)
        if os.path.exists(ilean):
            os.remove(ilean)
        t0 = time.time()
        p = subprocess.run(["lake", "env", "lean", "-i", ilean, test], cwd=FC, capture_output=True, text=True,
                           encoding="utf-8")
        print(f"ilean compile rc {p.returncode} in {time.time() - t0:.0f}s", flush=True)
        open(out_txt, "w", encoding="utf-8").write(p.stdout)
        if p.returncode or not os.path.exists(ilean):
            print(p.stdout[-3000:], p.stderr[-2000:])
            raise SystemExit("ilean compile failed")
    meta = open(out_txt, encoding="utf-8").read().splitlines()
    thms = {l[4:].strip() for l in meta if l.startswith("THM ")}
    short_env = {l[6:] for l in meta if l.startswith("SHORT ")}
    refs = {}
    for k, v in json.load(open(ilean, encoding="utf-8"))["references"].items():
        try:
            kk = json.loads(k)
        except Exception:
            continue
        if isinstance(kk, dict) and "c" in kk:
            refs[kk["c"]["n"]] = v
    lines = it.split("\n")
    pre_n = pre.count("\n")
    cands = []
    for nm, v in refs.items():
        if nm.startswith(OURS) or "MO27861Skel" in nm or nm.startswith("_") or "«" in nm or nm.split(".")[-1].isdigit():
            continue
        comps = nm.split(".")
        if len(comps) == 1 and nm not in thms:
            continue
        sites = set()
        for u in v.get("usages", []):
            l0, c0, l1, c1 = u[:4]
            if l0 != l1 or l0 < pre_n or l0 >= len(lines):
                continue
            s = lines[l0]
            mp = u16map(s)
            if c0 not in mp or c1 not in mp:
                continue
            a, b = mp[c0], mp[c1]
            if s[a:a + 1] == "@":
                a += 1
            if a > 0 and (s[a - 1] == "." or minify.isw(s[a - 1])):
                continue
            w = s[a:b]
            best = None
            for k in range(len(comps)):
                suf = ".".join(comps[k:])
                if w == suf or w.startswith(suf + "."):
                    best = suf
                    break
            if best is None:
                continue
            e = a + len(best)
            if e < len(s) and (minify.isw(s[e]) or s[e] in "₀₁₂₃₄₅₆₇₈₉"):
                continue
            # structure-instance field `name ... :=` is not a reference we may rename
            if "." not in best and re.match(r"(\s+[\w']+)*\s*:=", s[e:]):
                if re.match(r"^\s*$", s[:a]) or s[:a].rstrip().endswith(("{", ",", "with")):
                    continue
            sites.add((l0, a, e))
        if sites:
            cands.append((nm, sorted(sites)))
    tokens = set(re.findall(r"[^\W\d][\w'!?₀-₉]*", it)) | short_env | {"GL", "SL", "PGL", "PSL", "SO", "Sp", "GO", "ZFSet", "Prop", "Type", "Sort"}
    alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    firsts = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"

    def gen():
        for n in itertools.count(0):
            for f in firsts:
                for t in itertools.product(alphabet, repeat=n):
                    yield f + "".join(t)

    g = gen()
    cands.sort(key=lambda c: -sum(e - a for _, a, e in c[1]))
    edits, ren, als, saved, pending = {}, {}, [], 0, []
    for nm, sites in cands:
        new = pending.pop() if pending else next(g)
        while new in tokens:
            new = next(g)
        comps = nm.split(".")
        cost = len(comps[-1]) + len(new) + 3 if len(comps) > 1 else len(f"alias {new}:={nm}\n")
        gain = sum(e - a - len(new) for _, a, e in sites) - cost
        if gain <= 0:
            pending.append(new)
            continue
        tokens.add(new)
        saved += gain
        if len(comps) > 1:
            ren.setdefault(".".join(comps[:-1]), []).append(f"{comps[-1]}->{new}")
        else:
            als.append(f"alias {new}:={nm}")
        for l0, a, e in sites:
            edits.setdefault(l0, []).append((a, e, new))
    new_lines = list(lines)
    for l0, es in edits.items():
        s = new_lines[l0]
        es = sorted(set(es), reverse=True)
        for (a, e, new), nxt in zip(es, es[1:] + [None]):
            if nxt is not None and nxt[1] > a:
                raise SystemExit(f"overlap at line {l0}: {es}")
            s = s[:a] + new + s[e:]
        new_lines[l0] = s
    head = [f"open {ns} renaming " + ",".join(items) for ns, items in sorted(ren.items())] + als
    print(f"renames {sum(map(len, ren.values()))} in {len(ren)} opens, aliases {len(als)}, est. saved {saved}",
          flush=True)
    orig_b = "\n".join(lines[pre_n:])
    new_b = "\n".join(new_lines[pre_n:])
    orig_c = minify.chunks(orig_b.split("\n"))
    new_c = minify.chunks(new_b.split("\n"))
    assert len(orig_c) == len(new_c) and all(len(a) == len(b) for a, b in zip(orig_c, new_c))
    use = [True] * len(orig_c)
    hp = pre + "\n".join(head) + "\n"
    hp_lines = hp.count("\n")
    for k in range(8):
        cur = [n if u else o for n, o, u in zip(new_c, orig_c, use)]
        errs = minify.compile_errors(hp + "\n".join(l for c in cur for l in c), f"rn{k}")
        if not errs:
            break
        starts, ln = [], hp_lines + 1
        for c in cur:
            starts.append(ln)
            ln += len(c)
        if min(errs) < starts[0]:
            raise SystemExit(f"error in header lines {[e for e in errs if e < starts[0]]}")
        bad = {max(i for i, s in enumerate(starts) if s <= e) for e in errs}
        newly = [j for j in bad if use[j] and new_c[j] != orig_c[j]]
        print(f"  iter {k}: reverting {len(newly)} chunks", flush=True)
        if not newly:
            raise SystemExit("errors in unrenamed chunks")
        for j in newly:
            use[j] = False
    else:
        raise SystemExit("did not converge")
    cur = [n if u else o for n, o, u in zip(new_c, orig_c, use)]
    out = HDR + "\n".join(head) + "\n" + "\n".join(l for c in cur for l in c).rstrip("\n") + "\n"
    open(dst, "w", encoding="utf-8", newline="\n").write(out)
    print(f"kept {sum(u and n != o for n, o, u in zip(new_c, orig_c, use))} renamed chunks; "
          f"{len(sub.encode())} -> {len(out.encode())} bytes")


def minify_pre():
    it0 = open(os.path.join(dedup2.OUT, "inline_test.lean"), encoding="utf-8").read()
    base_body = open(os.path.join(dedup2.OUT, "mo-27861.lean"), encoding="utf-8").read()[len(HDR):]
    assert it0.endswith(base_body)
    return it0[:len(it0) - len(base_body)]


if __name__ == "__main__":
    main()

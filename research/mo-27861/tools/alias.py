"""Alias long external theorem names (local tooling only).

One compile of the inline form with `-i` gives exact reference ranges; a helper `#eval` appended to that compile
(not to the submission) lists the external theorems the file's declarations use. Each long, frequently used theorem
gets `alias Yxx := Full.Name` at the top of the body and its usages (exact ranges, not after a `.`) are rewritten.
Re-verify with a full compile; aliases whose usages break can be dropped with --skip NAME,NAME.
Usage: py -X utf8 tools\\alias.py IN.lean OUT.lean [--reuse] [--skip a,b] [--min N]
"""
import itertools, json, os, re, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dedup2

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
"""


def inline_pre():
    it0 = open(os.path.join(dedup2.OUT, "inline_test.lean"), encoding="utf-8").read()
    base_body = open(os.path.join(dedup2.OUT, "mo-27861.lean"), encoding="utf-8").read()[len(HDR):]
    assert it0.endswith(base_body)
    return it0[:len(it0) - len(base_body)]


def main():
    src, dst = sys.argv[1], sys.argv[2]
    skip = set()
    if "--skip" in sys.argv:
        skip = set(sys.argv[sys.argv.index("--skip") + 1].split(","))
    minsave = int(sys.argv[sys.argv.index("--min") + 1]) if "--min" in sys.argv else 1
    sub = open(src, encoding="utf-8").read()
    body = sub[len(HDR):]
    pre = inline_pre()
    it = pre + body
    test, ilean, thm = os.path.join(W, "_al.lean"), os.path.join(W, "_al.ilean"), os.path.join(W, "_al_thm.txt")
    if "--reuse" not in sys.argv:
        open(test, "w", encoding="utf-8", newline="\n").write(it + META)
        if os.path.exists(ilean):
            os.remove(ilean)
        t0 = time.time()
        p = subprocess.run(["lake", "env", "lean", "-i", ilean, test], cwd=FC, capture_output=True, text=True,
                           encoding="utf-8")
        print(f"compile rc {p.returncode} in {time.time() - t0:.0f}s")
        open(thm, "w", encoding="utf-8").write(p.stdout)
        if " error" in p.stdout and not os.path.exists(ilean):
            print(p.stdout[-3000:])
            sys.exit(1)
    thms = {l[4:].strip() for l in open(thm, encoding="utf-8") if l.startswith("THM ")}
    print("external theorems used:", len(thms))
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
    for nm in thms:
        if nm in skip or nm not in refs:
            continue
        comps = nm.split(".")
        sites = []
        for u in refs[nm].get("usages", []):
            l0, c0, l1, c1 = u[:4]
            if l0 != l1 or l0 < pre_n or l0 >= len(lines):
                continue
            s = lines[l0]
            if c0 > 0 and (s[c0 - 1] == "." or s[c0 - 1].isalnum() or s[c0 - 1] in "_'"):
                continue
            w = s[c0:c1]
            best = None
            for k in range(len(comps)):
                suf = ".".join(comps[k:])
                if w == suf or w.startswith(suf + "."):
                    best = suf
                    break
            if best is None:
                continue
            e = c0 + len(best)
            if e < len(s) and (s[e].isalnum() or s[e] in "_'!?"):
                continue
            sites.append((l0, c0, e))
        if sites:
            cands.append((nm, sites))
    tokens = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", it))
    alphabet = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
    gen = (("Y" + "".join(t)) for n in itertools.count(1) for t in itertools.product(alphabet, repeat=n))
    # rank by gross saving with a 3-char alias estimate
    cands.sort(key=lambda c: -sum(e - a - 3 for _, a, e in c[1]))
    edits, decls, saved = {}, [], 0
    for nm, sites in cands:
        new = next(gen)
        while new in tokens:
            new = next(gen)
        gain = sum(e - a - len(new) for _, a, e in sites) - len(f"alias {new}:={nm}\n")
        if gain < minsave:
            continue
        tokens.add(new)
        decls.append(f"alias {new}:={nm}")
        saved += gain
        for l0, a, e in sites:
            edits.setdefault(l0, []).append((a, e, new))
    for l0, es in edits.items():
        s = lines[l0]
        es = sorted(set(es), reverse=True)
        for (a, e, new), nxt in zip(es, es[1:] + [None]):
            if nxt is not None and nxt[1] > a:
                raise SystemExit(f"overlap at line {l0}: {es}")
            s = s[:a] + new + s[e:]
        lines[l0] = s
    nit = "\n".join(lines)
    nb = nit[len(pre):]
    out = HDR + "\n".join(decls) + "\n" + nb
    open(dst, "w", encoding="utf-8", newline="\n").write(out)
    open(dst + ".aliases.txt", "w", encoding="utf-8").write("\n".join(decls) + "\n")
    print(f"aliases {len(decls)}, est. saved {saved}; {len(sub.encode())} -> {len(out.encode())} bytes")


if __name__ == "__main__":
    main()

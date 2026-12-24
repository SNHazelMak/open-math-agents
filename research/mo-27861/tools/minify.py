"""Whitespace/indentation minifier for the assembled submission (local tooling only).

Splits the body into column-0 chunks, minifies each chunk, compiles the inline test form, and reverts every chunk
that has an error to its previous form; repeats until clean. Lean is the arbiter: a chunk is kept minified only if
the whole file compiles without errors.
Usage: py -X utf8 tools\\minify.py IN.lean OUT.lean [--no-paren] [--no-indent]
IN/OUT are submission-form files (HDR + body); the statement is inlined for compiling as dedup2/shorten do.
"""
import os, re, subprocess, sys, time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dedup2

FC, HDR = dedup2.FC, dedup2.HDR
BR = set("()[]{}⟨⟩")
NONW = set("λΠΣ")


def isw(ch):
    return (ch.isalnum() or ch in "_'!?") and ch not in NONW


END = set(")]}⟩⦄")
START = set("([{⟨⦃@↑¬!←")
# keywords after which `kw[`, `kw(`, `kw⟨` is not an application (probe: `simp[h]` ok, `f(x)`/`)a` are errors)
KW = set("""simp only rw rwa simp_all simp_rw field_simp norm_num simpa exact refine apply use exists at using with
obtain rcases rintro intro fun nlinarith linarith positivity nth_rw rewrite constructor show calc have by
exact_mod_cast push_cast gcongr congr ring_nf omega aesop decide ext refine' convert filter_upwards""".split())


def keep_space(a, b, paren, prev_word=""):
    if isw(a) and isw(b):
        return True
    if a in ".@%#$`\\" or b in ".@%#$`\\":
        return True
    # application juxtaposition needs whitespace in Lean 4
    if (isw(a) or a in END) and (b in START or isw(b)):
        return not (prev_word in KW and b in "[(⟨")
    sa, sb = not isw(a) and a not in BR, not isw(b) and b not in BR
    if sa and sb:
        return True
    # bracket next to '-' or '/' could start a comment or join tokens
    if (a in BR and b in "-/*") or (b in BR and a in "-/*"):
        return True
    return False


def squeeze(text, paren):
    out = []
    n = len(text)
    for i, ch in enumerate(text):
        if ch == " " and 0 < i < n - 1 and text[i - 1] != " " and text[i + 1] != " ":
            j = i
            while j > 0 and isw(text[j - 1]):
                j -= 1
            pw = text[j:i] if (j == 0 or text[j - 1] != ".") else ""
            if not keep_space(text[i - 1], text[i + 1], paren, pw):
                continue
        out.append(ch)
    return "".join(out)


def minify_chunk(lines, paren=True, indent=True):
    res = []
    for l in lines:
        if not l.strip():
            continue
        if l.startswith(("theorem OMA.", "def OMA.")) or "type_of%" in l:
            res.append(l)
            continue
        k = len(l) - len(l.lstrip(" "))
        body = l[k:]
        if body.startswith("· "):
            body = "·" + body[2:]
        body = squeeze(body, paren)
        nk = (k // 2) if indent else k
        if indent and k % 2:
            nk = k // 2 + 1
        res.append(" " * nk + body)
    return res


def chunks(body_lines):
    cs, cur = [], []
    for l in body_lines:
        if l and not l[0].isspace() and cur:
            cs.append(cur)
            cur = []
        cur.append(l)
    if cur:
        cs.append(cur)
    return cs


def compile_errors(text, tag):
    path = os.path.join(os.environ["TEMP"], "mo27861_shrink", f"_min_{tag}.lean")
    open(path, "w", encoding="utf-8", newline="\n").write(text)
    t0 = time.time()
    p = subprocess.run(["lake", "env", "lean", path], cwd=FC, capture_output=True, text=True, encoding="utf-8")
    out = p.stdout + p.stderr
    errs = sorted({int(m.group(1)) for m in re.finditer(r"^[^\n]*?:(\d+):\d+: error", out, re.M)})
    print(f"  compile {tag}: rc {p.returncode}, {len(errs)} error lines, {time.time() - t0:.0f}s", flush=True)
    if p.returncode and not errs:
        print(out[-3000:])
        raise SystemExit("compile failed without located errors")
    return errs


def main():
    src, dst = sys.argv[1], sys.argv[2]
    paren, indent = "--no-paren" not in sys.argv, "--no-indent" not in sys.argv
    sub = open(src, encoding="utf-8").read()
    assert sub.startswith(HDR)
    it0 = open(os.path.join(dedup2.OUT, "inline_test.lean"), encoding="utf-8").read()
    base_body = open(os.path.join(dedup2.OUT, "mo-27861.lean"), encoding="utf-8").read()[len(HDR):]
    pre = it0[:len(it0) - len(base_body)]
    assert it0.endswith(base_body)
    body = sub[len(HDR):]
    # drop the leading module docstring
    body = re.sub(r"\A\s*/-![\s\S]*?-/\s*\n", "", body)
    orig = chunks(body.split("\n"))
    mini = [minify_chunk(c, paren, indent) for c in orig]
    use = [True] * len(orig)
    pre_lines = pre.count("\n")
    for it in range(8):
        cur = [m if u else o for m, o, u in zip(mini, orig, use)]
        text = pre + "\n".join(l for c in cur for l in c)
        errs = compile_errors(text, f"{it}")
        if not errs:
            break
        starts, ln = [], pre_lines + 1
        for c in cur:
            starts.append(ln)
            ln += len(c)
        bad = set()
        for e in errs:
            j = max(i for i, s in enumerate(starts) if s <= e) if e >= starts[0] else None
            if j is not None:
                bad.add(j)
        newly = [j for j in bad if use[j]]
        print(f"  iter {it}: reverting {len(newly)} chunks (bad {sorted(bad)[:20]})", flush=True)
        if not newly:
            raise SystemExit("errors in unminified chunks; giving up")
        for j in newly:
            use[j] = False
    else:
        raise SystemExit("did not converge")
    cur = [m if u else o for m, o, u in zip(mini, orig, use)]
    out = HDR + "\n".join(l for c in cur for l in c) + "\n"
    open(dst, "w", encoding="utf-8", newline="\n").write(out)
    print(f"kept {sum(use)}/{len(use)} chunks minified; {len(sub.encode())} -> {len(out.encode())} bytes")


if __name__ == "__main__":
    main()

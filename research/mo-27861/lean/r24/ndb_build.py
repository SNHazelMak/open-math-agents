import sys
SK = r"C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861\lean\Skeleton.lean"
def defs():
    s = open(SK, encoding="utf-8").read().replace("\r\n", "\n")
    return s[s.index("-- BEGIN DEFS"):s.index("-- END DEFS") + len("-- END DEFS")]
if __name__ == "__main__":
    out = sys.argv[1]
    parts = [open(p, encoding="utf-8").read().replace("\r\n", "\n") for p in sys.argv[2:]]
    src = "import Mathlib\n\n" + defs() + "\n\n" + "\n".join(parts) + "\nend MO27861Skel\n"
    open(out, "w", encoding="utf-8", newline="\n").write(src)

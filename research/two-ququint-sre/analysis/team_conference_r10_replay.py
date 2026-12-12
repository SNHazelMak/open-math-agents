"""Bounded round-10 replays; regenerate analytic inputs without touching submissions."""
from argparse import ArgumentParser
from pathlib import Path
import os
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
ANALYSIS = ROOT / "analysis"
PREFIX = "team_conference_r10_replay"
THREADS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
           "BLIS_NUM_THREADS", "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS")
CAP = 1150
WIDE = ("--prime", "2305843009213693951",
        "--prime", "170141183460469231731687303715884105727")
DEFECT4 = ("--offdiag", "3", "--offdiag", "4", "--cap", "30000")


def check(out):
    def log(suite, runs):
        text = (ANALYSIS / f"{PREFIX}_{suite}.out").read_text(encoding="utf-8")
        assert text.splitlines()[-1] == "PASS", suite
        assert text.count("\nexit=0\n") == runs, suite
        return text

    base = log("sdp-base", 1)
    assert "exact original cosine row replay: failures=0/1953433" in base
    assert "certified PD cones=15/15; certified non-PSD cones=0/15" in base
    sdp = log("sdp", 8)
    assert [section.count("certified PD") for section in sdp.split("\n> ")] == [
        15, 0, 5, 20, 1, 1, 0, 0]
    pins = log("pins", 5)
    assert [section.count("certified PD") for section in pins.split("\n> ")] == [4] * 5
    kernels = re.findall(r"independent kernel=(\d+)", pins)
    assert list(map(int, kernels)) == [24, 0, 0, 12, 4, 0, 0, 0, 23, 0, 0, 12,
                                       9, 0, 0, 9, 9, 0, 0, 6]
    print("Exact SDP: all affine rows, 15 balanced blocks and 45 full unbalanced blocks/complements", file=out)

    analytic = log("analytic", 13)
    assert "rows (6,6) orbits = 10265, A columns = 2290, B columns = 67" in analytic
    for claim in ("exact rank pi(I_44) = 15", "exact rank pi(I_55) = 115",
                  "rank [pi(I55) | N R44] = 167", "exact kernel relations verified: 378",
                  "rank_Q A = 1912", "rank_Q [A|B] >= rank_p [A|B] = 1964"):
        assert claim in analytic, claim
    print("Exact analytic: invariant ranks and all 378 exact relations reproduced", file=out)

    algebraic = log("algebraic", 8)
    for claim in ("including transpose: columns 33496 rows 94518",
                  "verified 80 exact forward-vs-inverse orbit coefficients",
                  "selected slice: 22654 rows, 44658 columns, 1031564 nonzero entries",
                  "rows after exact singleton peeling: 2131",
                  "14 verified independent augmented row dependencies; rank(A) >= 2117, rank([A|target]) <= 2117",
                  "exact singleton and two-term substitutions: 4681 free column variables: 28815",
                  "301 x 778; pivot count 301"):
        assert claim in algebraic, claim
    assert algebraic.count("finished layer 3: 4697 rows") == 2
    print("Exact algebraic: orbit dimensions, 14 core dependencies and 4,681 substitutions reproduced", file=out)
    return True


def run(suite, out):
    env = dict(os.environ, **dict.fromkeys(THREADS, "1"))
    env.pop("PYTHONOPTIMIZE", None)

    def replay(*args, code=False):
        cmd = [sys.executable, "-u", "-c", args[0]] if code else [
            sys.executable, "-u", "-m", f"analysis.team_{args[0]}", *args[1:]]
        print(">", subprocess.list2cmdline(cmd), file=out, flush=True)
        try:
            result = subprocess.run(cmd, cwd=ROOT, env=env, stdout=out,
                                    stderr=subprocess.STDOUT, timeout=CAP)
        except subprocess.TimeoutExpired:
            print(f"TIMEOUT after {CAP} seconds", file=out, flush=True)
            return False
        print(f"exit={result.returncode}", file=out, flush=True)
        return result.returncode == 0

    if suite == "sdp":
        return all([
            replay("sdp_r10_amplitude"),
            replay("sdp_r10_spatial", "--counts"),
            replay("sdp_r10_interval", "--r", "6", "--all"),
            replay("sdp_r10_interval", "--r", "5", "--all", "--parity"),
            replay("sdp_r10_interval", "--r", "4", "--cap", "160"),
            replay("sdp_r10_interval", "--r", "5", "--cap", "160"),
            replay("sdp_r10_spatial", "--r", "4", "--cap", "160", "--audit"),
            replay("sdp_r10_spatial", "--r", "4"),
        ])
    if suite == "pins":
        return all([replay("sdp_r10_pins", "--quad", *q)
                    for q in ("000", "100", "200", "101", "102")])
    if suite == "sdp-base":
        return replay("sdp_r9_psd")
    if suite == "check":
        return check(out)
    if suite == "algebraic":
        return all([
            replay("algebraic_r10_count"),
            replay("algebraic_r10_audit"),
            replay("algebraic_r10_screen"),
            replay("algebraic_r10_screen", "--offdiag", "3", "--cap", "20000"),
            replay("algebraic_r10_screen", *DEFECT4),
            replay("algebraic_r10_screen", *DEFECT4, *WIDE),
            replay("algebraic_r10_peel", "7", "6", "5", "4", "3"),
            replay("algebraic_r10_peel", "7", "6", "5", "4", "3", "--two-term"),
        ])
    if suite == "analytic":
        # The analytic modules locate their dependencies alongside their source.
        # Copy just the round-10 scripts into a fresh project-local directory.
        import shutil

        scratch = ANALYSIS / "_conference_r10_analytic"
        scratch.mkdir(exist_ok=False)
        try:
            files = [*ANALYSIS.glob("team_analytic_r10_*.py"),
                     ANALYSIS / "team_analytic_r9_common.py"]
            for path in files:
                shutil.copyfile(path, scratch / path.name)
            # Preserve the target script's __file__, including for imports.
            def copied(name, *args):
                path = scratch / f"team_analytic_r10_{name}.py"
                code = ("import runpy,sys; "
                        f"sys.argv={[str(path), *args]!r}; "
                        f"sys.path[:0]={[str(scratch), str(ANALYSIS)]!r}; "
                        "runpy.run_path(sys.argv[0],run_name='__main__')")
                return replay(code, code=True)

            orbit_code = (
                f"import sys; sys.path[:0]={[str(scratch)]!r}; "
                "from team_analytic_r10_orbits import Parts, zero_sector_size; "
                "print([(n,len(p.zero_sector_orbits()),zero_sector_size(p)) "
                "for n in (4,5,6) for p in [Parts(n)]])"
            )
            return all([
                replay(orbit_code, code=True),
                *[copied("columns", "6", str(j)) for j in range(9)],
                copied("repro"), copied("colon66_modp"), copied("colon66_exact"),
            ])
        finally:
            shutil.rmtree(scratch)
    raise ValueError(suite)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=("sdp", "pins", "sdp-base", "analytic", "algebraic", "check"))
    suite = parser.parse_args().suite
    with (ANALYSIS / f"{PREFIX}_{suite}.out").open("w", encoding="utf-8") as out:
        ok = run(suite, out)
        print("PASS" if ok else "FAIL", file=out)
    raise SystemExit(not ok)

"""Run the ANUPQ standalone binary on the parent presentations from GAP."""

from pathlib import Path
import os
import subprocess


root = Path(os.environ["LOCALAPPDATA"]) / "GAP-4.16.1" / "runtime" / "bin"
work = Path("L2c2_pq")
work.mkdir(exist_ok=True)
for k in range(2, 6):
    for d in range(max(k + 1, 9 - k), 13 - k):
        stem = f"L2c2_{d}_{k}"
        setup = Path(stem + ".in").read_text().splitlines()
        start = next(i for i, s in enumerate(setup) if "#number of automorphisms" in s)
        end = next(i for i, s in enumerate(setup) if "#construct descendants" in s)
        # SetupFile guesses the internal pcgs of PQ. Instead of copying its
        # coordinate-dependent automorphisms, use just one shear of order 2.
        x = [1] + [0] * (d + k - 1)
        y = [0, 1] + [0] * (d + k - 3) + [1]
        setup[start:end] = ["1", " ".join(map(str, x)), " ".join(map(str, y)), "1", "2"]
        # For one class step PQ asks for the step size directly.
        lines = [s for s in setup if "set constant step size" not in s]
        (work / "GAP_library").unlink(missing_ok=True)
        result = subprocess.run(
            [str(root / "bash.exe"), "-c",
             'export TMPDIR="$PWD" PATH="/usr/bin:$PATH"; /usr/bin/timeout -s KILL 90 '
             '/opt/gap-4.16.1/pkg/anupq/bin/*/pq.exe -i -k -g'],
            input=("\n".join(lines) + "\n").encode("ascii"),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=work, timeout=120,
        )
        log = result.stdout.decode("ascii", errors="replace")
        if result.returncode or "Error" in log or "groups saved on file" not in log:
            raise RuntimeError(stem, result.returncode, log)
        print(stem, *(s for s in log.splitlines() if s.startswith(("# of ", "Nuclear rank:"))))
        (work / "GAP_library").replace(stem + ".lib")
print("BATCH PASS")

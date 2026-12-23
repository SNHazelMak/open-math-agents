"""Check the archived rank-zero RUP certificate on the weaker, character-free hole CNF."""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

from scan_gpt63astra_r2 import ROOT, encode


class Holes(encode.Writer):
    def emit(self, family, *lits):
        if family != "distinct":
            super().emit(family, *lits)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    base = Path(__file__).resolve().with_suffix("")
    cnf = base.with_suffix(".cnf")
    proof = base.with_suffix(".rup")
    exe = base.with_suffix(".exe")
    assert not cnf.exists() and not proof.exists()
    try:
        encode.Writer = Holes
        with cnf.open("xb") as out:
            info = encode.encode(out, [], False)
        original = json.loads((ROOT / "0-00001.json").read_text())
        expected = original["families"]
        assert expected.pop("distinct") == 14875
        assert expected == info["families"] and info["variables"] == original["variables"]
        assert info["clauses"] == original["clauses"] - 14875
        print(json.dumps(info, sort_keys=True), flush=True)
        with gzip.open(ROOT / "0-00001.rup.gz", "rb") as src, proof.open("xb") as out:
            shutil.copyfileobj(src, out)
        for path in (ROOT / "encode.py", cnf, proof, exe):
            print(path.name, digest(path), flush=True)
        assert digest(proof) == "51b21208874d22816d98ab81d243ac89d8e171a2c530239fc08ac934919f7109"
        result = subprocess.run([exe, cnf, proof, "-I", "-U"], stdout=subprocess.PIPE)
        lines = result.stdout.decode("ascii").splitlines()
        print("\n".join(lines[-12:]), flush=True)
        assert result.returncode == 0
        assert [s.strip() for s in lines if s.startswith("s ")] == ["s VERIFIED"]
    finally:
        cnf.unlink(missing_ok=True)
        proof.unlink(missing_ok=True)


if __name__ == "__main__":
    main()

"""Optional provenance check; the databases are compared, not used as mathematical premises."""
from collections import Counter
import hashlib
import json
import sqlite3

from check_census import CENSUS, EXACT, HERE, rows


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    keys = {r["key"] for r in rows()}
    exp = {int(k): m for k, m in json.loads((HERE / "rare_methods.json").read_text()).items()}
    for r in map(json.loads, (CENSUS / "spectral_witnesses.jsonl").read_text().splitlines()):
        if r["cert"]:
            exp[r["key"]] = "Fourier"
    assert set(exp) == keys
    for name in ("classes.sqlite", "s3.sqlite"):
        db = sqlite3.connect((EXACT / name).resolve().as_uri()+"?mode=ro", uri=True)
        got = {}
        for k, status, raw in db.execute("select key,status,evidence from result"):
            assert status == "certified none"
            e = json.loads(raw)
            if "spectral_witness" in e or e.get("method") == "Fourier":
                m = "Fourier"
            elif "lattice" in e or e.get("method") == "signed lattice":
                m = "global_lattice"
            elif "distinct_blocks" in e:
                m = "circle_template"
            elif "shadows" in e:
                m = "separate_shadow_check"
            else:
                m = e["reason"]
            got[k] = m
        assert got == exp
        print(name, "same 1579 keys and recorded methods:", dict(Counter(got.values())))
        if name == "classes.sqlite":
            reasons = Counter(tuple(sorted(json.loads(e))) for e, in db.execute("select evidence from branch2"))
            assert reasons == {("forced_blocks", "opposed_form"): 15048}
            print("Original final-branch reasons:", reasons)
        db.close()
    for f in [CENSUS / "classes.jsonl", CENSUS / "spectral_witnesses.jsonl",
              *[EXACT / s for s in ("solve.py", "components.py", "characters.py", "torus.cpp")]]:
        print(hashlib.sha256(f.read_bytes()).hexdigest(), f.name)


if __name__ == "__main__":
    main()

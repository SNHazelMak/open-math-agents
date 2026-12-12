"""Write exact sparse swap rows for the modular elimination."""
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
             "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[name] = "1"

from time import process_time
from analysis.team_sdp_r7_orbits import Orbits
from analysis.team_sdp_r8_galois import rational_rows, similitude
from analysis.team_sdp_r7_gram import np


def run():
    start = process_time()
    orbit = Orbits()
    rows = sorted(rational_rows(similitude(orbit, 2), orbit), key=lambda r: (len(r), r))
    columns = sorted({i for row in rows for i, _ in row})
    assert len(rows) == 177549 and len(columns) == 9638
    index = {key: i for i, key in enumerate(columns)}
    ptr = np.cumsum([0] + list(map(len, rows)), dtype="<i4")
    largest = max(abs(c) for row in rows for _, c in row)
    assert largest < 2**31
    fields = np.dtype([("column", "<i4"), ("value", "<i4")])
    flat = np.fromiter(((index[i], c) for r in rows for i, c in r),
                       dtype=fields, count=int(ptr[-1]))
    with open(r"analysis\team_sdp_r9_rows.bin", "wb") as f:
        np.array([len(rows), len(columns), len(flat)], dtype="<i4").tofile(f)
        np.array(columns, dtype="<i4").tofile(f)
        ptr.tofile(f)
        flat.tofile(f)
    print(f"rational rows={len(rows)} columns={len(columns)} nonzeros={len(flat)} "
          f"max coefficient={largest}; CPU={process_time()-start:.3f}s")


if __name__ == "__main__":
    run()

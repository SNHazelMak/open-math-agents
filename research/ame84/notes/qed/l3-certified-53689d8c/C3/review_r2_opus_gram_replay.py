"""Run the original numerical Gram main without replacing its archived arrays."""

import runpy
import sys
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

import c3_common_claudeopus55_r1  # Construct the archived SVD basis before any thread limit.

save = np.save


def save_review_copy(file, array, *args, **kwargs):
    path = Path(file)
    assert path.name.startswith("rigidity_eigs_")
    return save(path.with_name("review_r2_opus_" + path.name), array, *args, **kwargs)


if __name__ == "__main__":
    np.save = save_review_copy
    try:
        sys.argv[0] = str(Path(__file__).with_name("rigidity_claudeopus55_r2.py"))
        with threadpool_limits(limits=6, user_api="blas"):
            runpy.run_path(sys.argv[0], run_name="__main__")
    finally:
        np.save = save

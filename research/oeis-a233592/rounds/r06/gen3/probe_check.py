"""Verify q_of against the good case and the (1,1,4) family, and hunt odd integer q."""
import importlib.util
spec = importlib.util.spec_from_file_location(
    "parity",
    r"research\oeis-a233592\rounds\r06\gen3\probe_parity.py",
)
# don't execute scan on import — the module runs scan at import. Copy q_of by exec of defs only.
print("skip")

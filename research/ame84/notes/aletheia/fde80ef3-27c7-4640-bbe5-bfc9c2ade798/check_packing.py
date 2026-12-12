"""Reproduce the false opposed-form inference on actual last-class data at z=0."""
import numpy as np

from check_census import rows
from native_runtime import load


def main():
    sol = load()
    import components as c
    r = next(r for r in rows() if r["key"] == 85848042902006)
    geo = sol.r.Geo(2, 6, 2)
    pl = sol.geometry(geo, r)
    m = c.Model(pl, sol.backbone.solve_row(geo, r, True))
    _, _, chart, *_ = c.chart(m)
    faces = np.array(m.faces)
    select = [0, 1, 2, 3, 6]
    original = faces[:, select, :, 0]
    physical = faces[:, select][:, :, :, 0]
    assert original.shape == (5, 2240, 4) and physical.shape == (2240, 5, 4)
    h = 559630319808
    bad = (np.bitwise_count(np.array(chart, np.uint64) & h) & 1).astype(bool)
    report = c.rapid_screen(m, bad, 0, c.pack_faces(m))
    assert report["opposed_form"] == 0
    mandatory = [set(), set()]
    active = 0
    for block in m.faces:
        cells = [bad[g[0][0]] for g in block]
        assert all(all(bad[i] == cells[j] for i, _ in g) for j, g in enumerate(block))
        if not any(cells):
            continue
        active += 1
        ur, = [u for u in range(3) if not any(cells[3*u:3*u+3])]
        vc, = [v for v in range(3) if not any(cells[v::3])]
        for j, group in enumerate(block):
            if j//3 == ur or j%3 == vc:
                mandatory[int(j != 3*ur+vc)].update(i for i, _ in group)
    assert active == report["forced_blocks"]
    assert not mandatory[0] & mandatory[1]
    print("Original vs correct indexing:", original.shape, physical.shape)
    print("Original h =", h, "z = 0:", report, "; physical opposed forms:", len(mandatory[0] & mandatory[1]))
    print("This falsifies the archived reason, not the class verdict.")


if __name__ == "__main__":
    main()

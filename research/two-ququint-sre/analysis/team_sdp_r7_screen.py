"""Numerical necessary PSD screen after exact support reductions."""
from fractions import Fraction
from time import perf_counter

from analysis.team_sdp_r7_bases import POS_DIGITS, prep
from analysis.team_sdp_r7_gram import P, Q, local_rows, np, triple_orbits, triples
from scipy.linalg import eigh


def vectors(labels, ordered, ids, lookup, counts):
    data = P[labels]
    out = ((ordered[None, :, :, :] + data[:, None, :, :2]) % 5) @ POS_DIGITS
    target = lookup[np.sort(out, axis=-1) @ np.array([625, 25, 1])]
    ex = np.einsum("bpat,bat->bp", ordered[None] + 3*data[:, None, :, :2], data[:, :, 2:]) % 5
    result = np.zeros((len(labels), 117**2), dtype=np.complex128)
    np.add.at(result, (np.arange(len(labels))[:, None], 117*target + ids), np.exp(2j*np.pi*ex/5))
    return result.reshape(-1, 117, 117) / (25 * np.sqrt(counts[:, None]*counts[None, :]))


def run():
    ordered, ids, lookup, _ = prep()
    counts = np.bincount(ids)
    t = Fraction(1, 26)
    for q in Q:
        start = perf_counter()
        labels = triples(q)
        _, reps, _ = triple_orbits(q, labels)
        diag = np.array([float(t)**np.count_nonzero(row) for row in labels[reps]])
        # The ordered trace counts 625^2 triples with fixed sum.
        trace = 25**3 / Fraction(625) + (1-t)**3 * (int(q == 0) - Fraction(1, 625))
        relations, _, _ = local_rows(q, q)
        probes = labels[reps]
        v = vectors(np.vstack((relations, probes)), ordered, ids, lookup, counts).reshape(-1, 117**2)
        n = len(relations)
        pin = v[1:n] - float(t)*v[0]
        target = v[n:]
        values, u = eigh(pin @ pin.conj().T)
        nz = values > 1e-11
        remove = ((target @ pin.conj().T) @ u[:, nz]) / np.sqrt(values[nz])[None, :]
        accessible = np.sum(abs(target)**2, axis=1) - np.sum(abs(remove)**2, axis=1)
        ratios = float(trace)*accessible / diag
        i = ratios.argmin()
        print(f"charge={P[q].tolist()} ordered trace={trace}; numerical pin kernel codim={nz.sum()}; "
              f"min(trace*projector_diagonal/required_diagonal)={ratios[i]:.12g} "
              f"at {probes[i].tolist()}; wall={perf_counter()-start:.3f}s")
    print("Screen only: ratios below one could motivate exact infeasibility checks; "
          "passing is not joint SDP feasibility.")


if __name__ == "__main__":
    run()

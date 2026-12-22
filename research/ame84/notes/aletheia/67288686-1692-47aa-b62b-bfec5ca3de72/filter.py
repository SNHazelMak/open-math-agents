"""Read canonical frame streams, remove triples and produce the unresolved list."""
from pathlib import Path
from collections import Counter
import sys

ROOT = Path(__file__).resolve().parent
SPACES = [(i, j) for i in range(1, 32) for j in range(i+1, 32) if i ^ j > j]
SPACES.extend((i, 0) for i in range(1, 32))
SPACES.append((0, 0))


def basis(w, d):
    return [sum(((v >> r) & 1) << (2*i+j) for i, t in enumerate(w)
                for j, v in enumerate(SPACES[t])) for r in range(d)]


def filter_frames(path, d, new):
    data = (ROOT / path).read_bytes()
    assert len(data) % 8 == 0
    flags = [sum(1 << (4*(u-1)) for u in range(1, 1 << d)
                 if (u & i).bit_count() % 2 or (u & j).bit_count() % 2) for i, j in SPACES]
    base = sum(1 << (4*(u-1)) for u in range(1, 1 << d))
    hist = Counter()
    with (ROOT / new).open('wb') as stream:
        for i in range(0, len(data), 8):
            w = data[i:i+8]
            counts = sum(flags[t] for t in w)
            assert (counts + base*5) & (base*8) == base*8
            triples = ((counts + base*4) & (base*8)).bit_count()
            triples = (1 << d)-1-triples
            hist[triples] += 1
            if not triples:
                stream.write(w)
    print(path, sorted(hist.items()))


if __name__ == '__main__':
    if len(sys.argv) == 1:
        for d in range(6):
            filter_frames(f'rank{d}.bin', d, f'long{d}.bin')
        filter_frames('exceptions.bin', 5, 'hard.bin')
    else:
        d = int(sys.argv[1])
        data = (ROOT / sys.argv[2]).read_bytes()
        for i in range(0, len(data), 8):
            print(basis(data[i:i+8], d))

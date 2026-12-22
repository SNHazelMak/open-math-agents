from collections import defaultdict
from pathlib import Path
import re

out = Path(__file__).resolve().parent
for n, source in [(8, "triple256"), (9, "triple512_sample")]:
    sample = list(map(int, (out.parent / (source + ".txt")).read_text().strip().split(",")))
    if n == 9:
        sample = [g for k, g in enumerate(sample, 1) if (k - 1) // 3 < (299, 113, 282)[k % 3]]
    data = defaultdict(list)
    for file in Path("search/out").glob(f"triple_{n}_w*.txt"):
        for line in file.read_text().splitlines():
            if line.startswith("TRIPLE "):
                _, group, size, kernel, *_ = map(int, re.findall(r"\d+", line))
                assert size == 2 ** (n - 2)
                data[group].append(kernel)
    assert set(sample) <= set(data)
    items = [[g, sorted(set(data[g]))] for g in sample]
    print(n, len(sample), sum(len(data[g]) for g in sample))
    (out / f"test{n}.g").write_text(
        f'ordRef:={2**n};; sampleRef:={items};;\nRead("cosci/c2/test1/referee/triples.g");\n'
    )

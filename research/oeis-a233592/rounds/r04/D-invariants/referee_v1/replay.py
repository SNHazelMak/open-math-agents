"""Run from the repository root. No original outputs are overwritten."""
import argparse
import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from collections import Counter

base = Path(r'research\oeis-a233592\rounds\r04\D-invariants')
source = base.resolve()
ref = source / 'referee_v1'
os.chdir(ref)
base.mkdir(parents=True, exist_ok=True)


def run(name, *args):
    subprocess.run([sys.executable, '-X', 'utf8', '-B', str(source / name), *args],
                   check=True, timeout=1100)


def read(path):
    return json.loads(path.read_text(encoding='utf8'))


def replay(j):
    lo = max(2, j * 10000 + 1)
    hi = (j + 1) * 10000
    name = f'shard-{j * 10000 + 1:05}-{hi}.json'
    run('invariant_scan_fast.py', '--kmin', str(lo), '--kmax', str(hi),
        '--steps', '40', '--qmax', '1', '--depth', '1', '--output', str(base / name))
    a, b = read(source / name), read(base / name)
    assert a['actual'] == b['actual'] and a['backward'] == b['backward']
    print(name, 'matches', flush=True)


def summaries():
    for s in source.glob('shard-*.json'):
        shutil.copyfile(s, base / s.name)
    run('compare_x1.py')
    assert read(source / 'backward-analysis.json') == read(base / 'backward-analysis.json')
    run('aggregate.py')
    assert read(source / 'aggregate.json')['actual'] == read(base / 'aggregate.json')['actual']
    run('verify_results.py')
    run('make_tables.py')
    def rows(path):
        with path.open(encoding='utf8', newline='') as f:
            return Counter(tuple(r) for r in csv.reader(f))
    assert rows(source / 'tables.csv') == rows(base / 'tables.csv')
    print('Summaries and backward records match')


parser = argparse.ArgumentParser()
parser.add_argument('job', help='summaries, or zero-based shard number 0-19')
job = parser.parse_args().job
if job == 'summaries':
    summaries()
else:
    replay(int(job))

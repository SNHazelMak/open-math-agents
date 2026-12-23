"""Portable rank-zero replay, or extract an addition-only RUP certificate from local DRAT."""
import gzip
import json
import shutil
import subprocess
import sys

from replay import HERE, LATE, digest, encode


def check(cnf, proof, *flags):
    proc = subprocess.run([HERE/'drat-trim.exe', cnf, proof, *flags],
                          stdout=subprocess.PIPE, check=True)
    lines = [s.decode('ascii').strip() for s in proc.stdout.splitlines()]
    assert [s for s in lines if s.startswith('s ')] == ['s VERIFIED']
    summary = [s for s in lines if 'in core' in s or s.startswith('s ')]
    print(summary, flush=True)
    return summary


def run(extract):
    record = json.loads((HERE/'0-00001.json').read_text())
    archive = HERE/'0-00001.rup.gz'
    cnf, drat, core, rup = [HERE/('compact'+s) for s in ('.cnf', '.drat', '.core', '.rup')]
    scratch = [cnf, drat, core, rup]
    assert not any(p.exists() for p in scratch)
    try:
        with cnf.open('xb') as f:
            info = encode(f, [], False)
        assert all(info[k] == record[k] for k in info)
        assert digest(cnf) == record['cnf_hash']
        if extract:
            source = LATE/record['proof']
            assert source.parent == LATE and digest(source) == record['proof_hash']
            with gzip.open(source, 'rb') as f, drat.open('xb') as g:
                shutil.copyfileobj(f, g)
            check(cnf, drat, '-i', '-U', '-l', core)
            with core.open('rb') as f, rup.open('xb') as g:
                for line in f:
                    if not line.startswith(b'd '):
                        g.write(line.rstrip()+b'\n')
        else:
            with gzip.open(archive, 'rb') as f, rup.open('xb') as g:
                shutil.copyfileobj(f, g)
        n = 0
        with rup.open('rb') as f:
            for line in f:
                ls = list(map(int, line.split()))
                assert ls[-1] == 0 and all(1 <= abs(x) <= info['variables'] for x in ls[:-1])
                n += 1
            assert ls == [0]
        result = check(cnf, rup, '-I', '-U')
        if extract:
            with rup.open('rb') as f, gzip.GzipFile(archive, 'wb', mtime=0) as g:
                shutil.copyfileobj(f, g)
        summary = dict(cnf=record['cnf_hash'], additions=n, rup=digest(rup),
                       gzip=digest(archive), bytes=archive.stat().st_size, result=result)
        assert summary['bytes'] < 50_000_000
        print(json.dumps(summary))
        if extract:
            (HERE/'compact.json').write_text(json.dumps(summary, indent=2)+'\n', encoding='ascii', newline='\n')
        else:
            assert summary == json.loads((HERE/'compact.json').read_text())
    finally:
        for path in scratch:
            path.unlink(missing_ok=True)


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['--extract']):
        raise SystemExit('Run without -O: compact.py [--extract]')
    run(bool(sys.argv[1:]))

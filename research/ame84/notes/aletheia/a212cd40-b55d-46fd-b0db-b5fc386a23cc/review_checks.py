"""Sequential referee replays, preserving the draft's certificate records."""
import gzip
import json
import shutil
import subprocess
import sys

from replay import CASES, HERE, LATE, digest, encode


def check(cnf, trace, *opts):
    result = subprocess.run(
        [HERE / 'drat-trim.exe', cnf, trace, *opts], capture_output=True, check=True
    )
    lines = [line.strip() for line in result.stdout.decode('ascii').splitlines()]
    assert [line for line in lines if line.startswith('s ')] == ['s VERIFIED']
    return [line for line in lines if 'in core' in line or line.startswith('s ')]


def replay_all(keys):
    status = json.loads((LATE / 'status.json').read_text())
    compact = json.loads((HERE / 'compact.json').read_text())
    record_path = HERE / 'review_replays.json'
    checker_hash = digest(HERE / 'drat-trim.exe')
    records = json.loads(record_path.read_text()) if record_path.exists() else {}

    def save(key, record, expected):
        record.update(checker=checker_hash, stats_match=record['result'] == expected)
        records[key] = record
        record_path.write_text(json.dumps(records, indent=2) + '\n', encoding='ascii')
        print(key, json.dumps(record), flush=True)

    for key in keys:
        basis, graph, folder = CASES[key]
        original = json.loads((HERE / (key + '.json')).read_text())
        archive = folder / status[key]['proof']
        cnf, trace, rup = [HERE / ('review-scratch' + ext) for ext in ('.cnf', '.drat', '.rup')]
        assert not any(p.exists() for p in (cnf, trace, rup))
        try:
            with cnf.open('xb') as f:
                info = encode(f, basis, graph)
            cnf_hash, archive_hash = digest(cnf), digest(archive)
            assert all(value == original[name] for name, value in info.items())
            assert cnf_hash == original['cnf_hash'] == status[key]['cnf_hash']
            assert archive_hash == original['proof_hash'] == status[key]['proof_hash']
            if key == '0-00001':
                portable = HERE / '0-00001.rup.gz'
                assert digest(portable) == compact['gzip']
                with gzip.open(portable, 'rb') as src, rup.open('xb') as dst:
                    shutil.copyfileobj(src, dst)
                assert digest(rup) == compact['rup'] and cnf_hash == compact['cnf']
                result = check(cnf, rup, '-I', '-U')
                save('portable', dict(gzip=digest(portable), raw=digest(rup), result=result), compact['result'])
            with gzip.open(archive, 'rb') as src, trace.open('xb') as dst:
                shutil.copyfileobj(src, dst)
            trace_hash = digest(trace)
            assert trace_hash == original['raw_hash']
            result = check(cnf, trace, '-i')
            save(key, dict(cnf=cnf_hash, archive=archive_hash, raw=trace_hash, result=result), original['result'])
        finally:
            for p in (cnf, trace, rup):
                p.unlink(missing_ok=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    replay_all(sys.argv[1:] or CASES)

"""Rebuild and replay the five checked instances sequentially; never run a solver."""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

from encode import encode

HERE = Path(__file__).resolve().parent
TEAMS = HERE.parents[2] / 'teams'
EARLY = TEAMS / 'eac9d50a-ca2e-46cc-8cc7-a0aea05ea898' / 'k2-eight'
LATE = TEAMS / 'fb91b42f-77e7-405e-bf31-51cc6e45a963' / 'k2-eight'
CASES = {
    '0-00001': ([], False, LATE),
    '1-00001': ([21845], False, EARLY),
    '2-00001': ([21845, 43690], True, LATE),
    '2-00003': ([5461, 10922], False, EARLY),
    '2-00011': ([17749, 21162], True, LATE),
}


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def replay(key):
    basis, stronger, folder = CASES[key]
    ledger = json.loads((LATE / 'status.json').read_text())[key]
    assert ledger['basis'] == basis and ledger['frame'] == key
    source = folder / ledger['proof']
    assert source.parent == folder and source.name.startswith('proof-' + key + '-')
    cnf, proof = HERE / (key+'.cnf'), HERE / (key+'.drat')
    assert not cnf.exists() and not proof.exists()
    try:
        with cnf.open('xb') as f:
            info = encode(f, basis, stronger)
        info.update(frame=key, basis=basis, strengthened=stronger, proof=source.name,
                    proof_hash=digest(source), cnf_hash=digest(cnf))
        print(json.dumps(info), flush=True)
        assert info['cnf_hash'] == ledger['cnf_hash']
        assert info['proof_hash'] == ledger['proof_hash']
        with gzip.open(source, 'rb') as f, proof.open('xb') as g:
            shutil.copyfileobj(f, g)
        info['raw_hash'] = digest(proof)
        checker = HERE / 'drat-trim.exe'
        info['checker_hash'] = digest(checker)
        out = subprocess.run([checker, cnf, proof, '-i'], stdout=subprocess.PIPE, check=True)
        lines = [s.decode('ascii').strip() for s in out.stdout.splitlines()]
        info['returncode'] = out.returncode
        info['result'] = [s for s in lines if 'in core' in s or s.startswith('s ')]
        print(key, info['result'], flush=True)
        assert [s for s in lines if s.startswith('s ')] == ['s VERIFIED']
        (HERE / (key+'.json')).write_text(json.dumps(info, indent=2)+'\n', encoding='ascii', newline='\n')
    finally:
        cnf.unlink(missing_ok=True)
        proof.unlink(missing_ok=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for key in sys.argv[1:] or CASES:
        replay(key)

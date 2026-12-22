"""Reconcile two ledgers, replay closed cases, and record both dated residuals."""
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / '67288686-1692-47aa-b62b-bfec5ca3de72'
TEAMS = HERE.parents[2] / 'teams'
EARLY = TEAMS / '0a3cb651-7feb-41a5-8180-845361667a35' / 'k2-close'
LATE = TEAMS / '60b1db30-7300-47e5-9b2c-e8fcac54d355' / 'k2-close'


def ledger(folder, n):
    data = (folder/'ledger.jsonl').read_bytes().splitlines(keepends=True)[:n]
    assert len(data) == n and data[-1].endswith(b'\n')
    return list(map(json.loads, data)), sha256(b''.join(data)).hexdigest()


def frames():
    excluded = {(d,tuple(g)) for d,g,_ in map(json.loads,(BASE/'review_exclusions.jsonl').read_text().splitlines())}
    remaining, review = {}, {}
    for d in range(5):
        for i,g in enumerate(map(json.loads,(BASE/f'unresolved{d}.jsonl').read_text().splitlines()),1):
            assert d == len(g)
            k = f'{d}-{i:05d}'
            if (d,tuple(g)) in excluded:
                review[k] = g
            else:
                remaining[k] = g
    assert len(review) == len(excluded) == 24 and len(remaining) == 24700
    return remaining, review


def request(k,g):
    return ' '.join(map(str,[k,len(g),*g]))+'\n'


def replay(inputs):
    data = ''.join(request(k,g) for k,g in inputs.items())
    result = subprocess.run([HERE/'audit.exe'],text=True,input=data,stdout=subprocess.PIPE,check=True)
    rows = [line.split() for line in result.stdout.splitlines()]
    assert [k for k,reason,n in rows] == list(inputs)
    return {k:(reason,int(n)) for k,reason,n in rows}


def save(name, records):
    with (HERE/name).open('w',encoding='ascii',newline='\n') as out:
        for record in records:
            print(json.dumps(record,separators=(',',':')),file=out)


def main():
    gs, review = frames()
    early,h1 = ledger(EARLY,24703)
    late,h2 = ledger(LATE,24715)
    print('Early and late ledger SHA-256:',h1,h2)
    for rows in [early,late]:
        assert all(gs[r['frame']]==r['basis'] for r in rows)
        assert set(gs)=={r['frame'] for r in rows[:24700]}
    for folder,rows in [(EARLY,early),(LATE,late)]:
        latest = {r['frame']:r for r in rows}
        counts = json.loads((folder/'counts.json').read_text())
        for d in range(6):
            cases = [r for r in latest.values() if len(r['basis'])==d]
            c = Counter(r['result'] for r in cases)
            stats = counts[str(d)]
            for label in ('filter','checked_UNSAT'):
                assert stats[label]==c[label]
            assert stats['open']==len(cases)-c['filter']-c['checked_UNSAT']
            if 'by_rule' in stats:
                assert stats['by_rule']==Counter(r['stage']+':'+r['method'].rsplit('_',1)[0]
                                                 for r in cases if r['result']=='filter')
    old = {r['frame']:r['method'] for r in early if r['result']=='filter'}
    closed = {r['frame']:r for r in late if r['result']=='filter'}
    assert old=={k:r['method'] for k,r in closed.items() if r['stage']!='paired'}
    assert all(latest[k]==r for k,r in closed.items())
    print('Earlier filters (identical method + mask):',len(old))
    rng = random.Random(589640)
    by_rule = defaultdict(list)
    for k,r in closed.items():
        by_rule[r['stage']+':'+r['method'].rsplit('_',1)[0]].append(k)
    sample = set()
    for label,keys in sorted(by_rule.items()):
        sample.update(rng.sample(sorted(keys),min(300,len(keys))))
        print(label,len(keys),'random',min(300,len(keys)))
    sample.update(k for k in closed if len(gs[k])<4)
    print('Distinct sample incl. d<4:',len(sample))
    # Exhaust the remaining filter closures too; the sample flag is for reproducibility.
    inputs = {k:gs[k] for k in sorted(closed)}
    actual = replay(review | inputs)
    assert all(actual[k]==('review',0) for k in review)
    for k,r in closed.items():
        assert actual[k]==(r['stage']+':'+r['method'],r['iteration']), (k,actual[k],r)
    print('Verified review:',len(review),'filters:',len(closed),'rule/mask/iteration mismatches: 0')
    save('confirmed.jsonl',([k,*actual[k],k in sample] for k in sorted(actual)))
    for n,name in [(24712,'open9.jsonl'),(24715,'open11.jsonl')]:
        final = {r['frame']:r for r in late[:n]}
        opened = [k for k in gs if final[k]['result'] not in ('filter','checked_UNSAT')]
        print(name,'ledger prefix',n,ledger(LATE,n)[1],len(opened),sorted(Counter(k[0] for k in opened).items()))
        save(name,([k,gs[k]] for k in opened))


if __name__=='__main__':
    main()

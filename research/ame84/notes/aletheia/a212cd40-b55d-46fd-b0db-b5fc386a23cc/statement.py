"""Compare the public API step to the body of the public Lean definition."""
from hashlib import sha256
import json
from urllib.request import urlopen

name = 'OpenQuantumProblem35.ame_8_4_open'
api = 'https://lefttosolve.com/api/problems/' + name
raw = 'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/' + name + '.R2.lean'
with urlopen(api, timeout=30) as f:
    steps = json.load(f)['steps']
with urlopen(raw, timeout=30) as f:
    source = f.read()
statement, = [s['statement'] for s in steps if s['id'] == name + '.R2.H1']
assert source.decode().split('def H1 : Prop :=', 1)[1].split('/--', 1)[0].strip() == statement
digest = sha256(statement.encode()).hexdigest()
assert digest == 'f3d9d75c5aba012c2be94497d5ed65bf96099d433abb47aebce9fec30d6ce62c'
print('R2.lean', sha256(source).hexdigest(), '\nH1', digest, '\n' + statement)

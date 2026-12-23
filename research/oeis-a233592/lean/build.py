# Assemble one Lean file: statement + R2 + R2.H2.R1 + proof body, then compile with lake env lean.
# Usage: py -X utf8 build.py <proof.lean> [out.lean]
import sys, re, subprocess, time, os
here=os.path.dirname(os.path.abspath(__file__))
up=os.path.join(here,'..','upstream')
FC=r'C:\Users\hazelmak\.oma-shared\formal-conjectures'
def body(path):
    t=open(path,encoding='utf-8-sig').read().replace('\r\n','\n')
    return '\n'.join(l for l in t.split('\n') if not l.startswith('import '))
parts=[os.path.join(up,'oeis-a233592.lean'),os.path.join(up,'oeis-a233592.R2.lean'),os.path.join(up,'oeis-a233592.R2.H2.R1.lean')]
proof=sys.argv[1] if len(sys.argv)>1 else None
out=sys.argv[2] if len(sys.argv)>2 else os.path.join(here,'Full.lean')
src='import Mathlib\n'+'\n'.join(body(p) for p in parts)
if proof: src+='\n'+body(proof)+'\n'
src+='\n#print axioms OMA.solution\n' if proof else ''
open(out,'w',encoding='utf-8',newline='\n').write(src)
t=time.time()
p=subprocess.run(['lake','env','lean',os.path.abspath(out)],cwd=FC,capture_output=True,text=True,encoding='utf-8',errors='replace')
print(p.stdout[-8000:]); print(p.stderr[-3000:]); print('exit',p.returncode,'secs',round(time.time()-t,1))

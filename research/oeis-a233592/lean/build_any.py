import sys, os, subprocess, time
here=os.path.dirname(os.path.abspath(__file__)); up=os.path.join(here,'..','upstream')
FC=r'C:\Users\hazelmak\.oma-shared\formal-conjectures'
def body(p):
    t=open(p,encoding='utf-8-sig').read().replace('\r\n','\n'); return '\n'.join(l for l in t.split('\n') if not l.startswith('import '))
files=sys.argv[3].split(',')
src='import Mathlib\n'+''.join(body(os.path.join(up,f))+'\n' for f in files)+body(sys.argv[1])+'\n#print axioms '+sys.argv[2]+'\n'
out=os.path.join(here,'Full_'+os.path.basename(sys.argv[1])); open(out,'w',encoding='utf-8',newline='\n').write(src)
t=time.time(); p=subprocess.run(['lake','env','lean',out],cwd=FC,capture_output=True,text=True,encoding='utf-8',errors='replace')
print(p.stdout[-4000:]); print(p.stderr[-2000:]); print('exit',p.returncode,'secs',round(time.time()-t,1))

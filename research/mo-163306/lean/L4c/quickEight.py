from pathlib import Path
import re,sys,subprocess
p=Path('L4c')/'leaf_O4_strictEven_fullEight.lean'
s=p.read_text(encoding='utf8')
cut=s.index('namespace O4.Eight')
def strip(m):
    return m[1]+' sorry\n'+'\n'*(m[0].count('\n')-1)
r=re.sub(r'^((?:private )?theorem [^\n]*(?:\n[ \t][^\n]*)*? := by)\n(?:[ \t][^\n]*\n|\n)+',strip,s[:cut],flags=re.M)
s=r+s[cut:s.index('/-- [OPEN] L3/leaf_O4_strictEven_draft.md §11: n = 1')]+ '\nend OMA.Sk163306\n'
dev=Path('L4c')/'eightDevCheck2.lean'
dev.write_text(s,encoding='utf8',newline='\n')
try:
    res=subprocess.run([sys.executable,'-X','utf8','check.py',str(dev),'--port','8741'],capture_output=True,encoding='utf8')
    print(res.stderr)
    for line in re.split(r'(?m)(?=^(?:\d+:\d+: |RESULT|warning:))',res.stdout):
        if ': error:' in line or line.startswith('RESULT'): print(line[:1200])
finally:
    dev.unlink(missing_ok=True)

from pathlib import Path
import re, subprocess, sys
d = Path('L4c')
s = (d / 'leaf_O8.lean').read_text(encoding='utf8')
p = Path('L4b/leaf_O8_probe.lean').read_text(encoding='utf8').split("namespace O8\n")[0]
r = p + s[s.index('namespace O8\n'):s.index('namespace O9\n')]
f = d / 'o8probe.lean'
f.write_bytes(r.encode())
t = subprocess.run([sys.executable,'check.py',str(f)],stdout=subprocess.PIPE,encoding='utf-8')
(d/'o8probe.log').write_bytes(t.stdout.encode())
for b in re.split(r'(?m)(?=^\d+:\d+: |^RESULT |^warning: declaration)', t.stdout):
    if 'error:' in b or 'RESULT' in b or 'TIMEOUT' in b: print(b[:1200])

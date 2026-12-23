from pathlib import Path
base=Path('L4b')
prev=Path('L4')/'leaf_O8_probe.lean'
src=(base/'leaf_O8.lean').read_text(encoding='utf8')
out=prev.read_text(encoding='utf8').split('namespace O8\n')[0]+src[src.index('namespace O8\n'):src.index('end O8\n')+7]
(base/'leaf_O8_probe.lean').write_text(out,encoding='utf8')

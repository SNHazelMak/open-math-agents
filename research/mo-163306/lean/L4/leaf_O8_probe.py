from pathlib import Path
base = Path('L4')
src = (base/'leaf_O8.lean').read_text(encoding='utf8').splitlines(True)
sel = [(1,515),(1353,1378),(1384,1393),'end Escape',(2377,2378),(2419,2424),(2479,2479),'namespace L6',(2551,2558),'end L6',(2692,2843),(3649,3757),(3873,3880),(3941,4004),(4036,4047),'end L10',(4348,4351),(4371,4376),'end L12','namespace O4','open Subgroup',(5482,5485),(6258,6264),'end O4',(6607,6613),(6636,6641),(6649,6656),(6808,6813),'end O4.Small',(12238,12460),(12486,12818),(12894,12919),'end L16',(13057,src.index('end O8\n')+1)]
out = ''.join(''.join(src[a[0]-1:a[1]]) if isinstance(a,tuple) else '\n'+a+'\n\n' for a in sel)
(base/'leaf_O8_probe.lean').write_text(out,encoding='utf8')

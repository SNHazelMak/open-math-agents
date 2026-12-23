from pathlib import Path
p=Path(r'L4d\leaf_O5d_1.lean').read_text(encoding='utf8')
l=p.splitlines()
def sl(i,j):
    return '\n'.join(l[i-1:j])+'\n\n'
prefix=''.join(sl(i,j) for i,j in [(1,83),(196,235),(258,258),(298,344),(370,412),(447,457),(501,501),(505,523),(607,616),(731,739),(1039,1042),(2366,2366),(2377,2378),(2419,2423),(2479,2479),(2692,2792),(2843,2843),(3649,3659),(3726,3737),(4255,4255),(12534,12831),(12986,13098),(13125,13125),(13138,13186)])
new=p[p.index('namespace O5Uniform\n'):p.index('theorem leaf_O5 (')].replace('(Stationary.val_pair _)','(biggest w.D).swap.top')
Path(r'L4d\check_o5d1.lean').write_bytes((prefix+new+'#print axioms O5Uniform.close\nend\nend OMA.Sk163306\n').encode('utf8'))

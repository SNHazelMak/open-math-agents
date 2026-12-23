import json,glob,math
base='research/oeis-a233592/rounds/r04/D-invariants'
files=sorted(glob.glob(base+'/shard-*.json'))
assert len(files)==20
ends=[]
for f in files:
 d=json.load(open(f));p=d['parameters'];ends.append((p['kmin'],p['kmax']));a=d['actual']
 assert a['states']==40*a['radicands']
 assert not a['late']
ends.sort()
assert ends[0]==(2,10000)
assert all(ends[i+1][0]==ends[i][1]+1 and ends[i+1][1]-ends[i+1][0]==9999 for i in range(19))
assert ends[-1][1]==200000
agg=json.load(open(base+'/aggregate.json'))['actual']
assert agg['radicands']==200000-1-446
assert agg['states']==40*agg['radicands'] and agg['first_fixed']=={'2':6529}
back=json.load(open(base+'/backward-analysis.json'))
assert back['backward']['nodes']==639208 and back['deep_rho2']==218
assert back['backward']['rho2_counts'].get('2') is None
assert back['deep_exact_state_actual_overlap']==back['deep_order_actual_overlap']==back['deep_embeddable_any_radicand']==0
print('verified 20 contiguous shards, 7,982,120 states, and backward counts')

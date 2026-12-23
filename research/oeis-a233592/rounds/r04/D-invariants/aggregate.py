import glob,json,collections,os
files=sorted(glob.glob('research/oeis-a233592/rounds/r04/D-invariants/shard-*.json'))
if len(files)!=20: raise SystemExit((len(files),files))
ints={'radicands','states','rho2','content_eq_b','content_lt_b','content_gt_b','reduced_states','u_nonprimitive','x1_distinct_states','x1_distinct_signatures','max_bit_length'}
counters={'first_fixed','rho','f_direction','same_D_direct_form','u_content_nonzero_counts'}
out={k:0 for k in ints}; out.update({k:collections.Counter() for k in counters});out['late']=[];out['down_examples']=[];out['tail_examples']=[]
pf=collections.defaultdict(collections.Counter);pn=collections.defaultdict(collections.Counter); elapsed=0
for fn in files:
 d=json.load(open(fn,encoding='utf8'));a=d['actual'];elapsed+=d['elapsed_seconds']
 for k in ints:
  out[k]=max(out[k],a[k]) if k=='max_bit_length' else out[k]+a[k]
 for k in counters:out[k].update(a.get(k,{}))
 out['late'].extend(a.get('late',[]));out['down_examples'].extend(a.get('down_examples',[]));out['tail_examples'].extend(a.get('tail_examples',[]))
 for p,c in a.get('padic_conductor_changes',{}).items():pf[p].update(c)
 for p,c in a.get('padic_norm_steps',{}).items():pn[p].update(c)
# Distinct-signature sums are upper bounds across disjoint k ranges, not global uniques.
out['padic_conductor_changes']={p:dict(c) for p,c in pf.items()};out['padic_norm_steps']={p:dict(c) for p,c in pn.items()}
out={k:(dict(v) if isinstance(v,collections.Counter) else v) for k,v in out.items()}
ans={'files':files,'elapsed_seconds':round(elapsed,3),'actual':out}
json.dump(ans,open('research/oeis-a233592/rounds/r04/D-invariants/aggregate.json','w',encoding='utf8'),indent=2)
print('files',len(files),'k',out['radicands'],'states',out['states'],'fixed',out['first_fixed'],'late',len(out['late']),'cpu-seconds',round(elapsed,2))
print('content',out['content_eq_b'],out['content_lt_b'],out['content_gt_b'])
print('fdir',out['f_direction'],'same-D class proxy',out['same_D_direct_form'])
print('u-nonprimitive',out['u_nonprimitive'],'rho',out['rho'])

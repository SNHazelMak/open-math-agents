import csv,json
base='research/oeis-a233592/rounds/r04/D-invariants'
a=json.load(open(base+'/aggregate.json',encoding='utf8'))['actual']
b=json.load(open(base+'/backward-analysis.json',encoding='utf8'))
with open(base+'/tables.csv','w',newline='',encoding='utf8') as f:
 w=csv.writer(f);w.writerow(['table','key','value'])
 for k in ['radicands','states','rho2','content_eq_b','content_lt_b','content_gt_b','reduced_states','u_nonprimitive','max_bit_length']:
  w.writerow(['forward',k,a[k]])
 for k,v in a['first_fixed'].items():w.writerow(['first_fixed_index',k,v])
 for k,v in a['f_direction'].items():w.writerow(['conductor_direction',k,v])
 for k,v in a['same_D_direct_form'].items():w.writerow(['same_order_same_raw_form',k,v])
 for k,v in b['backward']['depth_counts'].items():w.writerow(['backward_nodes_depth',k,v])
 for k,v in b['backward']['rho2_counts'].items():w.writerow(['backward_rho2_depth',k,v])
 for k in ['deep_rho2','deep_states','deep_exact_state_actual_overlap','deep_order_actual_overlap','deep_embeddable_any_radicand']:
  w.writerow(['backward_comparison',k,b[k]])
 for p,c in a['padic_conductor_changes'].items():
  w.writerow(['padic_conductor_total',p,sum(c.values())])
  w.writerow(['padic_conductor_up_steps',p,sum(v for e,v in c.items() if int(e)>0)])
  w.writerow(['padic_conductor_down_steps',p,sum(v for e,v in c.items() if int(e)<0)])
print('wrote tables.csv')

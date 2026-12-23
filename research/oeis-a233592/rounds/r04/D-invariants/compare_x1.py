"""Compare backward rho=2 nodes with all actual x1 states and integrality (ii)."""
import sys,json,math
from sympy import factorint
from fractions import Fraction
sys.path.insert(0,r'research\oeis-a233592\rounds\r04\D-invariants')
from invariant_scan_fast import backward_scan,step,floor_state

def primitive_x1(k):
 a=math.isqrt(k);g=k-a*a
 return step((1,0,k),a)[0]

def d_f(s):
 # recover multiplier order from D=f^2*d by exact squarefree decomposition (trial factors through 200 due downstream D bound factorint)
 A,B,C=s;D=B*B+4*A*C; sf=1; square=1
 for p,e in factorint(D).items():
  square*=p**(e//2); sf*=p**(e%2)
 d=sf if sf%4==1 else 4*sf; f=square//(2 if sf%4!=1 else 1)
 assert f*f*d==D
 return d,f,D

def embeddable(s):
 A,B,C=s;assert B==2*C and math.gcd(A,C)==1
 amin=1
 for p,e in factorint(C).items():amin*=p**((e+1)//2)
 # sqrt(k)=a sqrt((A+C)/C) and floor=a require
 # C(a+1)^2 > a^2(A+C), i.e. C(2a+1)>a^2 A.
 ans=[];t=1
 while True:
  a=amin*t
  if C*(2*a+1)<=a*a*A:break
  k=a*a*(A+C)//C
  if math.isqrt(k)==a:ans.append((a,k))
  t+=1
  if t>100000:raise RuntimeError((s,amin,t))
 return ans

back,nodes=backward_scan(200,5);deep=[r for r in nodes if r['depth']>=2]
# The x1 triples from all nonsquares <=200000 are tiny to regenerate exactly.
actual={}
orders={}
good_tail={'fixed':0,'same_conductor':0,'changed_conductor':0,'same_reduced_state':0}
for k in range(2,200001):
 if math.isqrt(k)**2==k:continue
 s=primitive_x1(k);actual.setdefault(s,k);orders.setdefault(d_f(s)[:2],k)
 b=floor_state(s);s2,e=step(s,b)
 if s2[0]==1 and s2[1]==s2[2]:
  good_tail['fixed']+=1
  good_tail['same_reduced_state' if s2==s else 'changed_reduced_state']=good_tail.get('same_reduced_state' if s2==s else 'changed_reduced_state',0)+1
  key='same_conductor' if d_f(s)[:2]==d_f(s2)[:2] else 'changed_conductor'
  good_tail[key]+=1
state_overlap=[(r,actual[r['state']]) for r in deep if r['state'] in actual]
D={r['state']:d_f(r['state']) for r in deep}
disc_overlap=[(r,orders.get(val[:2])) for r,val in D.items()]
disc_overlap=[x for x in disc_overlap if x[1] is not None]
embedded=[(r,embeddable(r['state'])) for r in deep]; embedded=[x for x in embedded if x[1]]
out={'backward':{k:v for k,v in back.items() if k not in ('rho2_examples',)},
 'deep_rho2':len(deep),'deep_states':len({r['state'] for r in deep}),
 'deep_exact_state_actual_overlap':len(state_overlap),'deep_order_actual_overlap':len(disc_overlap),
 'good_index2_tails':good_tail,
 'state_overlap_examples':state_overlap[:20], 'order_overlap_examples':disc_overlap[:20],
 'deep_embeddable_any_radicand':len(embedded),'embedding_examples':embedded[:20],
 'deep_records':deep}
json.dump(out,open(r'research\oeis-a233592\rounds\r04\D-invariants\backward-analysis.json','w'),indent=2)
print(json.dumps({k:v for k,v in out.items() if k not in ('deep_records','state_overlap_examples','order_overlap_examples','embedding_examples')}))
print('D/order overlap examples',disc_overlap[:5]);print('embeddable',embedded[:5])

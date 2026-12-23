import argparse, json, math, time
from collections import Counter, defaultdict
from fractions import Fraction

PRIMES = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]


def primitive(A,B,C):
    g=math.gcd(math.gcd(A,abs(B)),abs(C))
    return (A//g,B//g,C//g),g


def floor_state(st):
    A,B,C=st; D=B*B+4*A*C
    return (B+math.isqrt(D))//(2*A)


def blazys_step(st,b):
    A,B,C=st
    raw=(C+B*b-A*b*b, b*(2*A*b-B), A*b*b)
    return primitive(*raw)


def cf_step(st):
    m=floor_state(st)
    A,B,C=st
    # x -> 1/(x-m), in the A*x^2-B*x-C=0 convention.
    raw=(C+B*m-A*m*m, 2*A*m-B, A)
    return primitive(*raw)[0]


def rotations(seq, step):
    n=len(seq)
    return min(tuple(seq[(i+j)%n] for j in range(n)) for i in range(0,n,step))


class FormClassifier:
    def __init__(self): self.cache={}
    def classify(self,start):
        if start in self.cache: return self.cache[start]
        path=[]; where={}; s=start
        while s not in where:
            where[s]=len(path); path.append(s); s=cf_step(s)
            if len(path)>100000:
                raise RuntimeError(('regular CF reduction did not cycle',start,len(path)))
        cycle=path[where[s]:]
        gl=rotations(cycle,1)
        # A +1-determinant motion advances by two ordinary continued-fraction steps.
        sl=min(rotations(cycle[(offset,):] if False else cycle,2),
               rotations(tuple(cycle[(i+1)%len(cycle)] for i in range(len(cycle))),2)) if len(cycle)>1 else gl
        if len(cycle)%2:
            # With odd period, two-step motion reaches every phase.
            sl=gl
        for st in cycle:
            self.cache[st]=(gl,sl,len(path)-len(cycle),len(cycle))
        for st in path[:where[s]]:
            self.cache[st]=(gl,sl,where[s],len(cycle))
        return self.cache[start]


def fund_conductor0(k):
    # Discriminant of Z+Z sqrt(k): 4k = f0^2 d, d fundamental.
    t=1; n=k; p=2
    while p*p<=n:
        e=0
        while n%p==0: n//=p; e+=1
        if e>=2: t*=p**(e//2)
        if e%2 and n==1: pass
        p=3 if p==2 else p+2
    # Easier exact recovery from the squarefree part of k.
    sf=1; n=k; p=2
    while p*p<=n:
        e=0
        while n%p==0: n//=p; e+=1
        if e&1: sf*=p
        p=3 if p==2 else p+2
    if n>1: sf*=n
    if sf%4==1: d=sf; f=math.isqrt(4*k//d)
    else: d=4*sf; f=math.isqrt(4*k//d)
    if f*f*d!=4*k: raise AssertionError((k,f,d))
    return f,d


def vp(n,p):
    if n==0: return 999999
    n=abs(n); e=0
    while n%p==0: n//=p; e+=1
    return e


def inv_pair(X,Z,k):
    den=X*X-Z*Z*k
    return X/den, -Z/den


def pair_step(X,Z,k,b):
    Y,W=inv_pair(X-b,Z,k)
    return b*Y,b*W


def scan_actual(kmax,steps):
    fc=FormClassifier()
    out={
      'n_k':0,'states':0,'fixed_by_index':Counter(),'first_fixed':Counter(),
      'disc_monotone':0,'disc_strict_up':0,'disc_strict_down':0,'disc_same':0,
      'conductor_dir':Counter(),'same_order':0,
      'content_eq_b':0,'content_lt_b':0,'content_gt_b':0,
      'same_order_gl_same':0,'same_order_gl_diff':0,'same_order_sl_same':0,'same_order_sl_diff':0,
      'any_content_gt1':0,'u_content_dist':Counter(),'u_content_nonone_states':0,
      'rho_exact':Counter(),'rho_two_x1':0,
      'p_conductor_changes':{str(p):Counter() for p in PRIMES},
      'p_norm_delta':{str(p):Counter() for p in PRIMES},
      'first_fixed_class_vs_0':Counter(),
      'tail_examples':[], 'nonmonotone_examples':[], 'late_orbits':[],
      'max_reduction_path':0,'max_reduction_cycle':0,'max_digits_bits':0,
      'class_count_gl':set(),'class_count_sl':set(),
      'actual_x1_states':set(),'actual_x1_signatures':Counter(),
    }
    # Keep sets only for deduplicated signatures, then serialize sizes/counts.
    for k in range(2,kmax+1):
        a=math.isqrt(k)
        if a*a==k: continue
        out['n_k']+=1
        f0,d= fund_conductor0(k)
        st=(1,0,k); X=Fraction(0); Z=Fraction(1)
        # U_0=1; N is tracked independently for exact identities.
        UA,UC=1,0; N=1
        fprev=Fraction(f0)
        prevclass=None; firstfixed=None
        orbit=[]
        for i in range(steps):
            b=floor_state(st)
            A,B,C=st; rawA,rawB,rawC = C+B*b-A*b*b,b*(2*A*b-B),A*b*b
            nxt,g=blazys_step(st,b)
            D=B*B+4*A*C
            # conductor_i from current primitive discriminator; recurrence checks it exactly.
            fcur=fprev
            if i==0: fcur=Fraction(f0)
            if fcur.denominator!=1 or fcur*fcur*d!=D:
                raise AssertionError(('conductor',k,i,fcur,D,d,st))
            gl,sl,pre,cyc=fc.classify(st)
            out['max_reduction_path']=max(out['max_reduction_path'],pre)
            out['max_reduction_cycle']=max(out['max_reduction_cycle'],cyc)
            out['class_count_gl'].add(gl); out['class_count_sl'].add(sl)
            out['max_digits_bits']=max(out['max_digits_bits'],abs(b).bit_length())
            # U_{i+1}=U_i(b_i+y_i), y_i=-x_i'.
            mX,mZ = b-X,Z
            UA1=UA*mX + UC*mZ*k
            UC1=UA*mZ + UC*mX
            if UA1.denominator!=1 or UC1.denominator!=1:
                raise AssertionError(('nonintegral U',k,i,UA1,UC1))
            UA,UC=UA1.numerator,UC1.numerator
            edelta=Fraction(-rawA,A)
            N=Fraction(N)*edelta
            if N.denominator!=1 or N.numerator!=UA*UA-UC*UC*k:
                raise AssertionError(('U norm',k,i,N,UA,UC))
            ug=math.gcd(abs(UA),abs(UC))
            out['u_content_dist'][ug]+=1
            if ug>1: out['u_content_nonone_states']+=1
            if i==1:
                out['actual_x1_states'].add(st)
                out['rho_two_x1'] += (B==2*C)
                sig=(D,int(fcur),gl,sl,math.gcd(abs(UA),abs(UC)))
                out['actual_x1_signatures'][sig]+=1
            ratio=Fraction(B,C)
            if ratio==2: out['rho_exact'][2]+=1
            elif ratio<2: out['rho_exact']['lt2']+=1
            else: out['rho_exact']['gt2']+=1
            if B==C and A==1: # fixed alpha_q
                if firstfixed is None: firstfixed=i
                out['fixed_by_index'][i]+=1
            if i+1<steps:
                r=Fraction(b,g)
                fnew=fcur*r
                # raw discriminant relation and primitive conductor are exact.
                if g==b: out['content_eq_b']+=1
                elif g<b: out['content_lt_b']+=1
                else: out['content_gt_b']+=1
                if fnew==fcur: out['conductor_dir']['same']+=1
                elif fnew>fcur: out['conductor_dir']['up']+=1
                else: out['conductor_dir']['down']+=1
                gl2,sl2,pre2,cyc2=fc.classify(nxt)
                # discriminant comparison equals conductor-direction because d is fixed.
                if fnew==fcur:
                    out['disc_same']+=1
                    out['same_order']+=1
                    out['same_order_gl_same'] += gl==gl2
                    out['same_order_gl_diff'] += gl!=gl2
                    out['same_order_sl_same'] += sl==sl2
                    out['same_order_sl_diff'] += sl!=sl2
                else:
                    if fnew>fcur: out['disc_strict_up']+=1
                    else:
                        out['disc_strict_down']+=1
                        if len(out['nonmonotone_examples'])<10:
                            out['nonmonotone_examples'].append({'k':k,'i':i,'state':st,'b':b,'content':g,'next':nxt,'f':str(fcur),'fnext':str(fnew)})
                for p in PRIMES:
                    dg=vp(fnew.numerator,p)-vp(fnew.denominator,p)-vp(fcur.numerator,p)+vp(fcur.denominator,p)
                    if dg:
                        out['p_conductor_changes'][str(p)][str(dg)]+=1
                        out['p_norm_delta'][str(p)][str(vp(edelta.numerator,p)-vp(edelta.denominator,p))]+=1
                X,Z=pair_step(X,Z,k,b)
                st=nxt; fprev=fnew
            out['states']+=1
            orbit.append(b)
        if firstfixed is not None:
            out['first_fixed'][firstfixed]+=1
            if len(out['tail_examples'])<8: out['tail_examples'].append({'k':k,'first':firstfixed,'digits':orbit[:12]})
            if firstfixed>2: out['late_orbits'].append((k,firstfixed,orbit))
            if f0:
                # whether x0 and x1 are represented by the same proper/improper class as alpha
                pass
    return out


def preimage_limit(st):
    A,B,C=st; D=B*B+4*A*C
    lo,hi=1,A+B+C+5; best=0
    while lo<=hi:
        U=(lo+hi)//2; left=U*(2*A+B)+B
        legal=left>0 and left*left<D*(U+1)*(U+1)
        if legal: best=U; lo=U+1
        else: hi=U-1
    return best


def preimage(st,U):
    A,B,C=st
    raw=(C,U*(2*C-B),U*U*(A+B-C))
    if min(raw)<=0: return None
    s,g=primitive(*raw)
    return s if floor_state(s)==U else None


def scan_backward(qmax,depth):
    nodes=[]; byq=Counter(); deep_rho2=[]
    for q in range(1,qmax+1):
        levels=[[(1,q,q),()]]
        for dep in range(1,depth+1):
            nxt=[]
            for st,word in levels[-1]:
                for U in range(1,preimage_limit(st)+1):
                    ps=preimage(st,U)
                    if ps is not None:
                        if word and U>word[0]: continue
                        nw=(U,)+word
                        nxt.append((ps,nw))
            levels.append(nxt)
            byq[dep]+=len(nxt)
            for st,word in nxt:
                A,B,C=st
                rho2=(B==2*C)
                rec={'q':q,'depth':dep,'word':word,'state':st,'rho2':rho2}
                nodes.append(rec)
                if dep>=2 and rho2: deep_rho2.append(rec)
    return nodes,byq,deep_rho2


def serialise_actual(x,back):
    x=dict(x)
    sets=('class_count_gl','class_count_sl','actual_x1_states')
    for key in sets: x[key]=len(x[key])
    x['actual_x1_signatures']=len(x[key]) if False else len(x['actual_x1_signatures'])
    for key in ('fixed_by_index','first_fixed','rho_exact','conductor_dir','u_content_dist'):
        x[key]=dict(sorted((str(a),b) for a,b in x[key].items()))
    for key in ('p_conductor_changes','p_norm_delta'):
        x[key]={p:dict(v) for p,v in x[key].items()}
    nodes,bc,hits=back
    b={ 'nodes':len(nodes),'depth_counts':dict(bc),'deep_rho2_count':len(hits),
        'deep_rho2_examples':hits[:30], 'rho2_by_depth':dict(Counter(r['depth'] for r in hits)),
        'rho2_distinct_states':len({r['state'] for r in nodes if r['depth']>=1 and r['rho2']})}
    return x,b


def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--kmax',type=int,default=200000); ap.add_argument('--steps',type=int,default=40)
    ap.add_argument('--qmax',type=int,default=200); ap.add_argument('--depth',type=int,default=5); ap.add_argument('--output',required=True)
    args=ap.parse_args(); t=time.time()
    a=scan_actual(args.kmax,args.steps)
    actual_states=a.pop('actual_x1_states')
    actual_sigs=a.pop('actual_x1_signatures')
    back=scan_backward(args.qmax,args.depth)
    aa,bb=serialise_actual(a,back)
    nodes,_,hits=back
    # Compare listed simple form/order/ideal signatures over the actual and backward universes.
    overlaps=[]
    fc=FormClassifier()
    # Actual x1 classification is regenerated cheaply/cached locally.
    aset=set(actual_states); rho_all=[r for r in nodes if r['rho2'] and r['depth']>=2]
    fields=Counter(); hits_overlap=[]
    for r in rho_all:
        A,B,C=r['state']; D=B*B+4*A*C
        gl,sl,_,_=fc.classify(r['state'])
        if r['state'] in aset:
            hits_overlap.append(r)
        # Signature used for simple separation: primitive form reduction/order and ideal class.
        f=None
        # recover conductor numerically from D and the state's field's fundamental discriminator
        fields[(D,gl,sl)]+=1
    bb['rho2_depth_ge2_distinct_states']=len({r['state'] for r in rho_all})
    bb['rho2_exact_state_overlap_actual_x1']=len(hits_overlap)
    bb['overlap_examples']=hits_overlap[:20]
    ans={'parameters':vars(args),'elapsed_seconds':round(time.time()-t,3),'actual':aa,'backward':bb}
    with open(args.output,'w',encoding='utf8') as f: json.dump(ans,f,indent=2,default=list)
    print(json.dumps({'elapsed':ans['elapsed_seconds'],'n_k':aa['n_k'],'states':aa['states'],'deep_rho2':bb['deep_rho2_count'],'overlap':len(hits_overlap)},sort_keys=True))

if __name__=='__main__': main()

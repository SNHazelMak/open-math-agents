"""Exact Blazys invariant audit; all numeric work uses Python integers/Fractions."""
import argparse, json, math, time
from collections import Counter
from fractions import Fraction

PRIMES=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

def primitive(A,B,C):
    z=math.gcd(math.gcd(A,abs(B)),abs(C)); return (A//z,B//z,C//z),z

def floor_state(s):
    A,B,C=s; return (B+math.isqrt(B*B+4*A*C))//(2*A)

def step(s,b):
    A,B,C=s; raw=(C+B*b-A*b*b,b*(2*A*b-B),A*b*b)
    return primitive(*raw)

def fund_conductor0(k):
    n=k; sf=1; p=2
    while p*p<=n:
        e=0
        while n%p==0:n//=p;e+=1
        if e&1:sf*=p
        p=3 if p==2 else p+2
    if n>1:sf*=n
    d=sf if sf%4==1 else 4*sf
    f=math.isqrt(4*k//d)
    assert f*f*d==4*k
    return Fraction(f),d

def vp(n,p):
    if not n:return 10**9
    n=abs(n);e=0
    while n%p==0:n//=p;e+=1
    return e

def pair_inv_sub(X,Z,b,k):
    Xb=X-b; den=Xb*Xb-Z*Z*k
    return Xb/den,-Z/den


def actual_scan(kmin,kmax,steps):
    out=Counter(); extras={
      'first_fixed':Counter(),'rho':Counter(),'f_direction':Counter(),
      'same_D_direct_form':Counter(),'u_content':Counter(),
      'padic_f':{p:Counter() for p in PRIMES},
      'padic_norm':{p:Counter() for p in PRIMES},
      'late':[],'examples_down':[],'tail_examples':[],
      'x1_states':set(),'x1_signatures':Counter(),
    }
    max_bits=0
    for k in range(max(2,kmin),kmax+1):
        a=math.isqrt(k)
        if a*a==k:continue
        out['radicands']+=1
        f,d=fund_conductor0(k); st=(1,0,k)
        X,Z=Fraction(0),Fraction(1); U,V=1,0; N=Fraction(1)
        firstfixed=None; kdigits=[]
        for i in range(steps):
            A,B,C=st; b=floor_state(st); kdigits.append(b)
            D=B*B+4*A*C
            assert f.denominator==1 and f*f*d==D
            # All i>=1 are reduced roots: x>1 and -1<x'<0.  Record the
            # exact reduced-form representative F=[C,B,-A].
            if i:
                assert B*B < D and floor_state(st)>=1, (k,i,st)
                F=(C,B,-A)
                out['reduced_states']+=1
                if F[0]==0: raise AssertionError(F)
            else:F=None
            if B==A*b and C==A*b: # tau=nu=b means the terminal form (1,q,q) after primitivization
                if firstfixed is None:firstfixed=i
            # exact U multiplication
            P,Q=pair_inv_sub(X,Z,b,k)
            yX,yZ=P*(b-X) if False else (b-X),Z
            # b+y=b-x', with y=-x' = -X+Z sqrt(k): b+y=b-X+Z sqrt(k).
            U2=U*(b-X)+V*Z*k; V2=U*Z+V*(b-X)
            assert U2.denominator==1 and V2.denominator==1
            U,V=U2.numerator,V2.numerator
            rawA=C+B*b-A*b*b
            E=Fraction(-rawA,A)
            N*=E
            assert N.denominator==1 and N.numerator==U*U-V*V*k and N<0 or (N.denominator==1 and N.numerator==U*U-V*V*k)
            ug=math.gcd(abs(U),abs(V)); extras['u_content'][ug]+=1
            if ug>1:out['u_nonprimitive']+=1
            out['states']+=1; out['rho2']+=(B==2*C); extras['rho']['lt' if B<2*C else ('eq' if B==2*C else 'gt')]+=1
            if i==1:
                assert B==2*C
                extras['x1_states'].add(st)
                extras['x1_signatures'][(D,int(f),st,ug)]+=1
            nxt,g=step(st,b)
            r=Fraction(b,g); fn=f*r; assert fn.denominator==1
            if g==b:out['content_eq_b']+=1
            elif g<b:out['content_lt_b']+=1
            else:out['content_gt_b']+=1
            if fn==f:extras['f_direction']['same']+=1;extras['same_D_direct_form']['same' if st==nxt else 'different']+=1
            elif fn>f:extras['f_direction']['up']+=1
            else:
                extras['f_direction']['down']+=1
                if len(extras['examples_down'])<12:extras['examples_down'].append((k,i,b,g,st,nxt,str(f),str(fn)))
            for p in PRIMES:
                df=vp(fn.numerator,p)-vp(fn.denominator,p)-vp(f.numerator,p)+vp(f.denominator,p)
                if df:extras['padic_f'][p][df]+=1
                dN=vp(E.numerator,p)-vp(E.denominator,p)
                if dN:extras['padic_norm'][p][dN]+=1
            max_bits=max(max_bits,b.bit_length(),abs(U).bit_length(),abs(V).bit_length())
            # exact x recursion for the next U update
            Xb=X-b; den=Xb*Xb-Z*Z*k
            X= b*Xb/den; Z= -b*Z/den
            st,f=nxt,fn
            if i==steps-1 and firstfixed is not None:break
        if firstfixed is not None:
            extras['first_fixed'][firstfixed]+=1
            if len(extras['tail_examples'])<10:extras['tail_examples'].append({'k':k,'index':firstfixed,'digits':kdigits[:12]})
            if firstfixed>2:extras['late'].append({'k':k,'index':firstfixed,'digits':kdigits})
    out=dict(out)
    out['max_bit_length']=max_bits
    out['first_fixed']=dict(extras['first_fixed']);out['rho']=dict(extras['rho']);out['f_direction']=dict(extras['f_direction'])
    out['same_D_direct_form']=dict(extras['same_D_direct_form']);out['u_content_nonzero_counts']=dict(extras['u_content'])
    out['padic_conductor_changes']={p:dict(c) for p,c in extras['padic_f'].items() if c}
    out['padic_norm_steps']={p:dict(c) for p,c in extras['padic_norm'].items() if c}
    out['late']=extras['late'];out['down_examples']=extras['examples_down'];out['tail_examples']=extras['tail_examples']
    out['x1_distinct_states']=len(extras['x1_states']);out['x1_distinct_signatures']=len(extras['x1_signatures'])
    return out,extras['x1_states']

def max_pre(s):
    A,B,C=s;D=B*B+4*A*C;lo,hi=1,A+B+C+5;best=0
    while lo<=hi:
        U=(lo+hi)//2;L=U*(2*A+B)+B
        if L>0 and L*L<D*(U+1)*(U+1):best=U;lo=U+1
        else:hi=U-1
    return best

def pre(s,U):
    A,B,C=s;raw=(C,U*(2*C-B),U*U*(A+B-C))
    if min(raw)<=0:return None
    t,_=primitive(*raw)
    return t if floor_state(t)==U else None

def backward_scan(qmax,depth):
    counts=Counter();rho=Counter();allrho=[];allrho_states=set();embeddable=[];nodes=0
    for q in range(1,qmax+1):
        level=[((1,q,q),())]
        for dep in range(1,depth+1):
            nxt=[]
            for s,word in level:
                for U in range(1,max_pre(s)+1):
                    if not word and U==q:
                        continue  # Exclude the alpha_q -> alpha_q self-backedge.
                    if word and U>word[0]:continue
                    p=pre(s,U)
                    if p is None:continue
                    nw=(U,)+word
                    nxt.append((p,nw));nodes+=1;counts[dep]+=1
                    A,B,C=p
                    if B==2*C:
                        rho[dep]+=1; allrho_states.add(p)
                        rec={'q':q,'depth':dep,'word':list(nw),'state':p,'U':1,'form':(C,B,-A)}
                        allrho.append(rec)
            level=nxt
            if not level:break
    return {'nodes':nodes,'depth_counts':dict(counts),'rho2_counts':dict(rho),'rho2_nodes':len(allrho),'rho2_distinct_states':len(allrho_states),'rho2_examples':allrho[:40]},allrho

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--kmin',type=int,default=2);ap.add_argument('--kmax',type=int,default=200000);ap.add_argument('--steps',type=int,default=40)
    ap.add_argument('--qmax',type=int,default=200);ap.add_argument('--depth',type=int,default=5);ap.add_argument('--output',required=True)
    a=ap.parse_args();t=time.time();actual,x1=actual_scan(a.kmin,a.kmax,a.steps);back,rho=backward_scan(a.qmax,a.depth)
    overlap=[r for r in rho if r['depth']>=2 and r['state'] in x1]
    back['rho2_actual_x1_exact_state_overlap']=len(overlap);back['rho2_actual_x1_overlap_examples']=overlap[:20]
    data={'parameters':vars(a),'elapsed_seconds':round(time.time()-t,3),'actual':actual,'backward':back}
    with open(a.output,'w',encoding='utf8') as f:json.dump(data,f,indent=2)
    print(json.dumps({'elapsed_seconds':data['elapsed_seconds'],'radicands':actual['radicands'],'states':actual['states'],'deep_rho2':sum(v for d,v in back['rho2_counts'].items() if int(d)>=2),'overlap':len(overlap)}))
if __name__=='__main__':main()

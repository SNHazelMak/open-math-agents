# Lp5d library: residual conditions (a)-(c) of the Lp5d claim.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([240,10000]);

# All maximum elementary abelian subgroups (possibly with conjugate repeats removed).
Lp5dMaxEA:=function(G,p)
 local best,found,recur,res,M,i;
 best:=0; found:=[];
 recur:=function(H,E)
  local Z,cls,x,C;
  Z:=Omega(Centre(H),p,1);          # contains E
  cls:=Filtered(List(ConjugacyClasses(H),Representative),
                x->Order(x)=p and not x in Z);
  if Length(cls)=0 then
   if LogInt(Size(Z),p)>best then best:=LogInt(Size(Z),p); found:=[Z];
   elif LogInt(Size(Z),p)=best then Add(found,Z); fi;
   return;
  fi;
  for x in cls do
   C:=Centralizer(H,x);
   # upper bound on any EA subgroup of C containing Z and x
   if LogInt(Size(C),p) >= best then recur(C,ClosureGroup(Z,x)); fi;
  od;
 end;
 recur(G,Omega(Centre(G),p,1));
 res:=[];
 for M in found do
  if ForAll(res,N->not IsConjugate(G,M,N)) then Add(res,M); fi;
 od;
 return [best,res];
end;

# generators of P modulo F, starting with the given elements
Lp5dFrattBasis:=function(P,F,start)
 local B,g,H;
 B:=ShallowCopy(start); H:=ClosureGroup(F,B);
 for g in Pcgs(P) do
  if not g in H then Add(B,g); H:=ClosureGroup(H,g); fi;
 od;
 return B;
end;

# matrix of conjugation by x on elementary abelian L (rows = images of basis)
Lp5dMat:=function(L,x,p)
 local b;
 b:=Pcgs(L);
 return List(b,y->ExponentsOfPcElement(b,y^x)*One(GF(p)));
end;

# dim H^1(W,L) for W elementary abelian with basis acting by matrices mats
Lp5dH1:=function(mats,p)
 local k,m,q,J,X,N,Lq,i,j,R,z,fix;
 m:=Length(mats); k:=Length(mats[1]); q:=GF(p); J:=IdentityMat(k,q);
 if k=0 then return 0; fi;
 X:=List(mats,a->a-J); N:=List(X,a->a^(p-1));
 Lq:=[];
 for i in [1..m] do
  R:=NullMat(k,k*m,q); R{[1..k]}{[(i-1)*k+1..i*k]}:=TransposedMat(N[i]); Append(Lq,R);
  for j in [i+1..m] do
   R:=NullMat(k,k*m,q);
   R{[1..k]}{[(i-1)*k+1..i*k]}:=TransposedMat(X[j]);
   R{[1..k]}{[(j-1)*k+1..j*k]}:=-TransposedMat(X[i]);
   Append(Lq,R);
  od;
 od;
 z:=m*k-RankMat(Lq);
 fix:=k-RankMat(Concatenation(List(X,TransposedMat))) ;
 # dim fixed space = k - rank of stacked (X_i) acting on rows: v X_i = 0 for all i
 fix:=Length(NullspaceMat(TransposedMat(Concatenation(List(X,TransposedMat)))));
 return z-(k-fix);
end;

# dimension of the span of the zero set {w : (w-1)^(p-1) L = 0} in W
Lp5dZeroSpan:=function(gens,L,p)
 local m,vs,v,x,A,Z,q,i,k;
 m:=Length(gens); q:=GF(p); Z:=[];
 k:=Length(Pcgs(L));
 if k=0 then return m; fi;
 for v in Tuples([0..p-1],m) do
  if IsZero(v) or First(v,e->e<>0)<>1 then continue; fi;
  x:=Product([1..m],i->gens[i]^v[i]);
  A:=Lp5dMat(L,x,p)-IdentityMat(k,q);
  if IsZero(A^(p-1)) then Add(Z,v*One(q)); fi;
 od;
 if Length(Z)=0 then return 0; fi;
 return RankMat(Z);
end;

# Analyse one maximum EA subgroup M. Returns [t, h, zs, verdict]
# verdict "viol" = violates (a)-(c) (=> theorem certifies a(Aut P)>a(P)), "ok" = satisfies.
Lp5dAnalyseM:=function(P,p,M,F,K,d)
 local t,y,B,L,mats,h,zs;
 t:=LogInt(Size(M)/Size(Intersection(M,F)),p);
 if t>=2 then return [t,-1,-1,"viol"]; fi;
 if t=0 then
  B:=Lp5dFrattBasis(P,F,[]);
  mats:=List(B,x->Lp5dMat(K,x,p));
  h:=Lp5dH1(mats,p); zs:=Lp5dZeroSpan(B,K,p);
  if h>LogInt(Size(Omega(Centre(P),p,1)),p) or zs>=2 then return [0,h,zs,"viol"]; fi;
  return [0,h,zs,"ok"];
 fi;
 y:=First(GeneratorsOfGroup(M),g->not g in F);
 B:=Lp5dFrattBasis(P,F,[y]);
 L:=Intersection(K,Centralizer(P,M));
 mats:=List(B{[2..d]},x->Lp5dMat(L,x,p));
 h:=Lp5dH1(mats,p); zs:=Lp5dZeroSpan(B{[2..d]},L,p);
 if h>1 or (d>=3 and zs>=2) or (d=2 and h>0) then return [1,h,zs,"viol"]; fi;
 return [1,h,zs,"ok"];
end;

# Refined analysis (final form of the claim): conditions (a), (b) for ALL N in [M Phi, P],
# and (c) with the exact epsilon. Returns [t, list of violated conditions].
Lp5dAnalyseM2:=function(P,p,M,F,K,d,r)
 local t,ys,B,comp,MF,sp,N,LN,WB,g,hN,zN,viol,L,mats,h,zs,Bset,eps,y,v,H;
 viol:=[];
 t:=LogInt(Size(M)/Size(Intersection(M,F)),p);
 if t>=2 then return [t,["a"]]; fi;
 ys:=Filtered(GeneratorsOfGroup(M),g->not g in F){[1..t]};
 B:=Lp5dFrattBasis(P,F,ys); comp:=B{[t+1..d]};
 MF:=ClosureGroup(F,M);
 for sp in Subspaces(GF(p)^(d-t)) do
  if Dimension(sp)=d-t then continue; fi;     # N = P: trivial
  N:=ClosureGroup(MF,List(Basis(sp),v->Product([1..d-t],i->comp[i]^IntFFE(v[i]))));
  LN:=Omega(Centre(N),p,1);
  WB:=[]; H:=N;
  for g in comp do if not g in H then Add(WB,g); H:=ClosureGroup(H,g); fi; od;
  hN:=Lp5dH1(List(WB,x->Lp5dMat(LN,x,p)),p);
  if hN>r then Add(viol,["b-h",Dimension(sp),hN]); fi;
  if Length(WB)>=2 then
   zN:=Lp5dZeroSpan(WB,LN,p);
   if zN>=2 then Add(viol,["b-z",Dimension(sp),zN]); fi;
  fi;
  if Length(viol)>0 then return [t,viol]; fi;
 od;
 if t=1 then
  y:=ys[1];
  L:=Intersection(K,Centralizer(P,M));
  mats:=List(comp,x->Lp5dMat(L,x,p));
  h:=Lp5dH1(mats,p); zs:=Lp5dZeroSpan(comp,L,p);
  Bset:=Filtered(Elements(Intersection(M,Centralizer(P,F))),
                 m->ForAll(GeneratorsOfGroup(P),x->Comm(x,m) in L));
  eps:=LogInt(Length(Bset)/Size(L),p);
  if eps>1 then Error("eps>1 contradicts B cap F = L"); fi;
  if h>eps then Add(viol,["c-h",h,eps]); fi;
  if d>=3 and zs>=2 then Add(viol,["c-z",zs]); fi;
 fi;
 return [t,viol];
end;

Lp5dRecheck:=function(p,n,ids,direct)
 local i,P,A,F,S,K,d,r,ME,a,M,res,ana,cert,ok,resid;
 resid:=[];
 for i in ids do
  P:=SmallGroup(p^n,i);
  F:=FrattiniSubgroup(P); S:=Omega(Centre(P),p,1);
  K:=Omega(Centre(F),p,1); d:=RankPGroup(P); r:=LogInt(Size(S),p);
  ME:=Lp5dMaxEA(P,p); a:=ME[1]; res:=[]; cert:=false;
  for M in ME[2] do
   ana:=Lp5dAnalyseM2(P,p,M,F,K,d,r); Add(res,ana);
   if Length(ana[2])>0 then cert:=true; break; fi;
  od;
  if not cert then Add(resid,[p^n,i]); fi;
  Print("RECHECK ",[p^n,i]," class=",NilpotencyClassOfGroup(P)," d=",d," r=",r," a=",a," nMax=",Length(ME[2])," ",res," certified=",cert);
  if direct then
   A:=AutomorphismGroup(P);
   if not IsPGroup(A) then Error("input without p-group Aut"); fi;
   ok:=Lp5dHasEA(Image(IsomorphismPcGroup(A)),p,a+1);
   Print(" direct_a(Aut)>a=",ok);
   if cert and not ok then ScreenFail(Concatenation("theorem contradicted at ",String([p^n,i]))); fi;
  fi;
  Print("\n");
 od;
 Print("RECHECK TOTAL ",[p,n]," inputs=",Length(ids)," residual=",resid,"\n");
end;

# dim H^1(P/N, L) for any normal N of P centralizing the elementary abelian normal L,
# computed from an fp presentation of P/N (Fox calculus with right actions).
Lp5dH1Gen:=function(P,N,L,p)
 local hom,W,iso,fp,gens,lifts,mats,inv,k,m,q,J,Big,rel,lets,C,suf,i,l,z,fix,X;
 q:=GF(p); k:=Length(Pcgs(L)); J:=IdentityMat(k,q);
 if k=0 then return 0; fi;
 hom:=NaturalHomomorphismByNormalSubgroup(P,N); W:=Image(hom);
 if Size(W)=1 then return 0; fi;
 iso:=IsomorphismFpGroup(W); fp:=Range(iso); gens:=GeneratorsOfGroup(fp); m:=Length(gens);
 lifts:=List(gens,g->PreImagesRepresentative(hom,PreImagesRepresentative(iso,g)));
 mats:=List(lifts,x->Lp5dMat(L,x,p)); inv:=List(mats,a->a^-1);
 Big:=[];
 for rel in RelatorsOfFpGroup(fp) do
  lets:=LetterRepAssocWord(rel);
  C:=List([1..m],j->NullMat(k,k,q)); suf:=J;
  for i in Reversed([1..Length(lets)]) do
   l:=lets[i];
   if l>0 then C[l]:=C[l]+suf; suf:=mats[l]*suf;
   else C[-l]:=C[-l]-inv[-l]*suf; suf:=inv[-l]*suf; fi;
  od;
  Add(Big,Concatenation(C));   # (m k) x k block for this relator
 od;
 Big:=List([1..m*k],row->Concatenation(List(Big,B->B[row])));
 z:=Length(NullspaceMat(Big));
 X:=TransposedMat(Concatenation(List(mats,a->TransposedMat(a-J))));
 fix:=Length(NullspaceMat(X));
 return z-(k-fix);
end;

# condition (b'): h_N <= r for every normal N of P containing M; returns violations
Lp5dGeneralB:=function(P,p,M,r)
 local N,h,v;
 v:=[];
 for N in NormalSubgroups(P) do
  if not IsSubgroup(N,M) then continue; fi;
  h:=Lp5dH1Gen(P,N,Omega(Centre(N),p,1),p);
  if h>r then Add(v,[Size(N),h]); fi;
 od;
 return v;
end;

# early-exit search: does H contain an elementary abelian subgroup of rank >= target?
Lp5dHasEA:=function(H,p,target)
 local Z,cls,x,C;
 Z:=Omega(Centre(H),p,1);
 if LogInt(Size(Z),p)>=target then return true; fi;
 if LogInt(Size(H),p)<target then return false; fi;
 cls:=Filtered(List(ConjugacyClasses(H),Representative),x->Order(x)=p and not x in Z);
 for x in cls do
  C:=Centralizer(H,x);
  if LogInt(Size(C),p)>=target and Lp5dHasEA(C,p,target) then return true; fi;
 od;
 return false;
end;

Lp5dScan:=function(p,n,lo,hi,direct)
 local i,P,A,F,S,K,d,r,ME,a,res,M,ana,viol,cnt,resid,c,ok,stats;
 cnt:=0; resid:=[]; stats:=[0,0,0,0];
 for i in [lo..hi] do
  P:=SmallGroup(p^n,i);
  if IsAbelian(P) then continue; fi;
  F:=FrattiniSubgroup(P); S:=Omega(Centre(P),p,1);
  if not IsSubgroup(F,S) then continue; fi;
  A:=AutomorphismGroup(P);
  if not IsPGroup(A) or Size(A) mod p<>0 then continue; fi;
  cnt:=cnt+1;
  K:=Omega(Centre(F),p,1); d:=RankPGroup(P); r:=LogInt(Size(S),p);
  ME:=Lp5dMaxEA(P,p); a:=ME[1];
  viol:=false; res:=[];
  for M in ME[2] do
   ana:=Lp5dAnalyseM(P,p,M,F,K,d); Add(res,ana);
   if ana[4]="viol" then viol:=true; break; fi;
  od;
  c:=NilpotencyClassOfGroup(P);
  if viol then
   stats[1]:=stats[1]+1;
   if ana[1]>=2 then stats[2]:=stats[2]+1; elif ana[1]=0 then stats[3]:=stats[3]+1; else stats[4]:=stats[4]+1; fi;
  else Add(resid,[p^n,i]); fi;
  Print("CASE ",[p^n,i]," class=",c," d=",d," r=",r," a=",a," nMax=",Length(ME[2])," analyses=",res," certified=",viol);
  if direct then
   ok:=Lp5dHasEA(Image(IsomorphismPcGroup(A)),p,a+1);
   Print(" direct_a(Aut)>a=",ok);
   if viol and not ok then ScreenFail(Concatenation("theorem contradicted at ",String([p^n,i]))); fi;
  fi;
  Print("\n");
 od;
 Print("TOTAL ",[p,n,lo,hi]," pAut=",cnt," certified=",stats[1]," (t>=2:",stats[2],", t=0:",stats[3],", t=1:",stats[4],") residual=",resid," runtime=",Runtime(),"\n");
end;

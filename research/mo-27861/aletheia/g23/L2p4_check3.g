Read("../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;

# Independently compute Z^1(P,L) from the Cayley table. Variables are
# cocycle coordinates on generators, matrices act on the right.
systems4:=function(P,L,p)
  local F,G,T,B,l,q,A,C,f,V,eq,x,y,i,j,k,idx,visit,mat,vals,vec,g,sol;
  F:=GF(p); G:=MinimalGeneratingSet(P); T:=AsSSortedList(P); B:=Pcgs(L);
  l:=Length(B); q:=Length(G)*l;
  A:=List(T,x->List(B,b->ExponentsOfPcElement(B,b^(x^-1))*One(F)));
  C:=List([1..Length(G)],i->IdentityMat(q,F){[(i-1)*l+1..i*l]});
  V:=List(C,TransposedMat);
  vals:=[]; idx:=Position(T,One(P)); vals[idx]:=NullMat(q,l,F);
  visit:=[idx]; eq:=[];
  i:=1;
  while i<=Length(visit) do
    j:=visit[i]; i:=i+1;
    for k in [1..Length(G)] do
      idx:=Position(T,T[j]*G[k]);
      mat:=vals[j]+V[k]*A[j];
      if not IsBound(vals[idx]) then
        vals[idx]:=mat; Add(visit,idx);
      else
        Append(eq,TransposedMat(mat-vals[idx]));
      fi;
    od;
  od;
  sol:=function(H)
    local rel,t;
    rel:=ShallowCopy(eq);
    for t in GeneratorsOfGroup(H) do
      Append(rel,TransposedMat(vals[Position(T,t)]));
    od;
    return NullspaceMat(TransposedMat(rel));
  end;
  f:=function(v)
    local imgs,i,j,u,aut;
    imgs:=[];
    for i in [1..Length(G)] do
      u:=Product([1..l],j->B[j]^Int(v[(i-1)*l+j]));
      Add(imgs,u*G[i]);
    od;
    aut:=GroupHomomorphismByImages(P,P,G,imgs);
    if aut=fail or not IsBijective(aut) then ScreenFail("not automorphism"); fi;
    return aut;
  end;
  return [sol,f];
end;;

stats4:=[0,0,0,0,0,0,0,0,0];;
one4:=function(P,M,S,p,id)
  local N,K,e,L,J,C,choices,H,sys,sol,r,l,a,h,m,d0,d1,loss,gain,allsol,autos,E;
  N:=NormalClosure(P,M);
  K:=Omega(Centre(N),p,1);
  e:=0; L:=K;
  if N=M then e:=1; L:=S; fi;
  J:=ClosureGroup(FrattiniSubgroup(N),CommutatorSubgroup(P,N));
  C:=ClosureGroup(J,L);
  choices:=Filtered(MaximalSubgroups(N),H->IsSubgroup(H,C));
  if Length(choices)=0 then ScreenFail("no character"); fi;
  m:=LogInt(Index(N,C),p);
  a:=LogInt(Size(M),p); r:=LogInt(Size(S),p);
  for H in choices do
    if e=1 then L:=H; fi;
    l:=LogInt(Size(L),p);
    sys:=systems4(P,L,p); sol:=sys[1];
    d0:=Length(sol(N));
    h:=d0-l+r;
    d1:=Length(sol(H));
    loss:=r-(d1-d0);
    if loss<0 or loss>h-e then ScreenFail("obstruction rank"); fi;
    if e=0 then allsol:=sol(C); else allsol:=sol(H); fi;
    gain:=Length(allsol)-l-e;
    if gain<0 or (e=0 and (gain<h-r+m*Maximum(0,r-h) or (m>1 and gain=0))) then
      ScreenFail("gain");
    fi;
    autos:=List(allsol,sys[2]);
    Append(autos,List(GeneratorsOfGroup(M),x->ConjugatorAutomorphism(P,x)));
    E:=Group(autos,IdentityMapping(P));
    if not IsElementaryAbelian(E) or Size(E)<>p^(a+gain) then ScreenFail("witness"); fi;
    stats4[1]:=stats4[1]+1;
    stats4[2+e]:=stats4[2+e]+1;
    if gain=0 then stats4[4]:=stats4[4]+1; fi;
    if loss=h-e then stats4[5]:=stats4[5]+1; fi;
    if loss>0 then stats4[6]:=stats4[6]+1; fi;
    if e=0 and m>1 then stats4[7]:=stats4[7]+1; fi;
    if d0<l+e then
      stats4[8]:=stats4[8]+1;
      if stats4[8]<=5 then Print("lift needed ",id," [e,r,h,m,loss,gain] ",[e,r,h,m,loss,gain],"\n"); fi;
    fi;
  od;
end;;
group4:=function(n,i)
  local P,p,S,sub,top,M;
  P:=SmallGroup(n,i);
  if IsAbelian(P) then return; fi;
  p:=PrimePGroup(P); S:=Omega(Centre(P),p,1);
  sub:=List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(P,IsElementaryAbelian)),Representative);
  top:=Maximum(List(sub,Size));
  if top=Size(S) then return; fi;
  stats4[9]:=stats4[9]+1;
  for M in Filtered(sub,H->Size(H)=top) do one4(P,M,S,p,[n,i]); od;
end;;
Print("counts: tests, nonnormal, normal, equality, sharp, nonzero loss, m>1 nonnormal, inflation insufficient, groups\n");
for n4 in [8,16,32,64,27,81] do
  for i4 in [1..NrSmallGroups(n4)] do group4(n4,i4); od;
  Print("through ",n4,": ",stats4,"\n");
od;
for i4 in [59,74,110,116,146,60,72,117,120,123,141,144,121,124,127,136,139] do
  group4(128,i4);
od;
Print("including 17 Delta sources of order 128: ",stats4,"\n");
ScreenPass();

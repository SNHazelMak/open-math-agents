Read("../screenlib.g");;
ScreenSelfTest();
SetPrintFormattingStatus("*stdout*",false);;

V2Rank:=function(G,p)
  local H,c;
  H:=SylowSubgroup(G,p);
  if Size(H)=1 then return 0; fi;
  c:=ConjugacyClassesSubgroups(LatticeByCyclicExtension(H,IsElementaryAbelian));
  return LogInt(Maximum(List(c,x->Size(Representative(x)))),p);
end;;

V2Counts:=[0,0,0,0,0,0,0];;
V2Check:=function(P,p)
  local Q,A,Y,F,Z,S,B,d,r,s,a,aq,rq,aa,delta,R,T,rho,zdim,C,gen,pa,f,inv,labels;
  A:=AutomorphismGroup(P);
  pa:=p^Number(FactorsInt(Size(A)),x->x=p);
  if Size(A)>5000 or pa>243 then return; fi;
  Y:=AutSucc(P);
  F:=FrattiniSubgroup(P); Z:=Centre(P);
  S:=Subgroup(P,Filtered(Elements(Z),x->x^p=One(P)));
  B:=ClosureGroup(F,S);
  d:=LogInt(Index(P,F),p); r:=LogInt(Size(S),p); s:=LogInt(Index(B,F),p);
  Q:=P/Z;
  a:=V2Rank(P,p); aq:=V2Rank(Q,p); aa:=V2Rank(Y,p);
  rq:=LogInt(Number(Elements(Centre(Q)),x->x^p=One(Q)),p);
  delta:=aq-a+r;
  T:=Subgroup(P,Filtered(Elements(P),x->ForAll(Elements(P),y->Comm(x,y) in S)));
  R:=Centralizer(P,T);
  rho:=LogInt(Index(R,Intersection(F,R)),p);
  zdim:=LogInt(Index(Z,Intersection(Z,F)),p);
  labels:=[IdGroup(P),p,d,r,s,aq,rq,a,aa,rho,delta,Size(Y)];
  if aa+rq<aq+(d-s)*r or Index(T,Z)<>p^rq or delta<0 or
     rq>(d-rho)*r then ScreenFail(Concatenation("A or pairing ",String(labels))); fi;
  V2Counts[1]:=V2Counts[1]+1;
  if aa<=a and s=0 then
    V2Counts[2]:=V2Counts[2]+1;
    if rq<(d-1)*r+delta or rho>1 or
       (rho=1 and (delta<>0 or rq<>(d-1)*r)) or zdim>1 or
       (zdim=1 and not IsSubgroup(ClosureGroup(Z,F),R)) or a<d*r then
      ScreenFail(Concatenation("B ",String(labels)));
    fi;
    if NilpotencyClassOfGroup(P)>=3 then
      Print("Unrestricted equality locus [ID,p,d,r,s,aQ,rQ,a,aAut,rho,delta,|Aut|]: ",labels,"\n");
    fi;
  fi;
  if d=s then return; fi;
  gen:=GeneratorsOfGroup(P);
  C:=Filtered(Elements(A),g->ForAll(gen,x->x^-1*Image(g,x) in S)
                     and ForAll(GeneratorsOfGroup(S),x->Image(g,x)=x));
  if Length(C)<>p^((d-s)*r) then ScreenFail("shifts by displacement"); fi;
  V2Counts[3]:=V2Counts[3]+1;
  if s>0 then V2Counts[4]:=V2Counts[4]+1; fi;
  for f in Elements(A) do
    if not ForAll(C,g->g*f=f*g) then continue; fi;
    inv:=Filtered([1..p-1],i->ForAll(GeneratorsOfGroup(S),x->Image(f,x)=x^i)
            and ForAll(gen,x->x^(-i)*Image(f,x) in B));
    if Length(inv)<>1 or (pa mod Order(f)=0 and inv<>[1]) then
      ScreenFail(Concatenation("E scalar ",String(labels)));
    fi;
    V2Counts[5]:=V2Counts[5]+1;
    if inv<>[1] then V2Counts[6]:=V2Counts[6]+1; fi;
    if s>0 and pa mod Order(f)=0 then V2Counts[7]:=V2Counts[7]+1; fi;
  od;
end;;

# Enumerate every assignment of shifts in L to a minimal generating set,
# independently of any computation of Aut(P) or its stabilizers.
V2Kernels:=function(n,i)
  local P,p,S,gen,all,maxsize,M,L,h,u,l,r,x,y,hom,c0,c1,res;
  P:=SmallGroup(n,i); p:=PrimePGroup(P); S:=Omega(Centre(P),p,1);
  r:=LogInt(Size(S),p); gen:=MinimalGeneratingSet(P);
  all:=List(ConjugacyClassesSubgroups(LatticeByCyclicExtension(P,IsElementaryAbelian)),Representative);
  maxsize:=Maximum(List(all,Size)); res:=[];
  for M in Filtered(all,G->Size(G)=maxsize and IsNormal(P,G)) do
    for L in Filtered(MaximalSubgroups(M),G->IsNormal(P,G) and IsSubgroup(G,S)) do
      c0:=0; c1:=0; l:=LogInt(Size(L),p);
      for x in Tuples(Elements(L),Length(gen)) do
        y:=List([1..Length(gen)],k->x[k]*gen[k]);
        hom:=GroupHomomorphismByImages(P,P,gen,y);
        if hom=fail or not ForAll(GeneratorsOfGroup(L),z->Image(hom,z)=z) then continue; fi;
        if not IsBijective(hom) then ScreenFail("shift not bijective"); fi;
        c1:=c1+1;
        if ForAll(GeneratorsOfGroup(M),z->Image(hom,z)=z) then c0:=c0+1; fi;
      od;
      h:=LogInt(c0,p)-l+r; u:=r-LogInt(c1/c0,p);
      if c0<>p^(h+l-r) or c1<>c0*p^(r-u) or u<0 or u>h-1 then ScreenFail("kernel"); fi;
      Add(res,[h,u,h-1-u]);
    od;
  od;
  Print("Normal kernels ",[n,i]," [h,rank,gain]: ",SortedList(res),"\n");
end;;

for nn in [1,2,4,8,16,32,3,9,27,81,5,25,125] do
  pp:=2;
  if nn>1 then pp:=SmallestRootInt(nn); fi;
  for groupV2 in AllSmallGroups(nn) do V2Check(groupV2,pp); od;
od;
Print("[tested,B applicable,d>s,d>s>0,centralizers,nonidentity scalars,p-elements with d>s>0]=",V2Counts,"\n");
for pairV2 in [[64,32],[128,52],[128,117],[64,46],[729,92],[729,46],[81,7]] do
  V2Kernels(pairV2[1],pairV2[2]);
od;
wrV2:=WreathProduct(CyclicGroup(IsPermGroup,3),CyclicGroup(IsPermGroup,3));;
Print("C3 wr C3: ",IdGroup(wrV2)," class=",NilpotencyClassOfGroup(wrV2),"\n");
ScreenPass();

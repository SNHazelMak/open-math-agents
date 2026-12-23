SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

O3Max := function(G)
  local es, m;
  es:=Filtered(Concatenation(List(ConjugacyClassesSubgroups(G),Elements)),
               IsElementaryAbelian);
  m:=Maximum(List(es,Size));
  return Filtered(es,A->Size(A)=m);
end;;

# Local half-count and maximum-intersection lemma.
O3Local := function()
  local n,i,H,L,s,A,x,z,cs,roots,C,mH,mL,ct,ng,nr,nn;
  for n in [8,16,32] do
    ct:=0; ng:=0; nr:=0; nn:=0;
    for i in [1..NrSmallGroups(n)] do
      H:=SmallGroup(n,i);
      if IsAbelian(H) then continue; fi;
      mH:=O3Max(H);
      for L in MaximalSubgroups(H) do
        cs:=Filtered(Elements(Centre(L)),s->Order(s)=2);
        if Length(cs)=0 then continue; fi;
        mL:=O3Max(L);
        for x in Difference(Elements(H),Elements(L)) do
          if Order(x)<>2 then continue; fi;
          C:=Set(List(Elements(L),s->Comm(s,x)));
          if Length(C)<>2 or not ForAny(cs,s->Comm(s,x)<>One(H)) then
            continue;
          fi;
          z:=First(C,s->s<>One(H));
          roots:=Filtered(Elements(L),s->s^2 in C);
          if 2*Number(Elements(L),s->(x*s)^2=One(H))<>Length(roots)
            or 2*Number(Elements(L),s->(x*s)^2=z)<>Length(roots)
            or Size(mL[1])<>Size(mH[1])
            or Intersection(mH)<>Centralizer(Intersection(mL),x)
            or not ForAny(mH,A->x in A) then Error("local failure"); fi;
          ct:=ct+1;
          if not IsAbelian(L) then nn:=nn+1; fi;
          if ForAny(roots,s->s^2=z) then nr:=nr+1; fi;
          if Size(Intersection(mL))>Size(Centre(L)) then ng:=ng+1; fi;
        od;
      od;
    od;
    Print("order,tests,nonabelian base,z roots,larger intersection: ",
          [n,ct,nn,nr,ng],"\n");
  od;
end;;
O3Local();

O3Rules := function(H,ms)
  local F,n,q,c,r,l;
  c:=TrivialSubgroup(H); l:=[];
  for F in ms do
    c:=ClosureGroup(c,FrattiniSubgroup(Centralizer(H,F)));
    for n in Elements(Normalizer(H,F)) do
      if Order(n)<>2 then continue; fi;
      q:=Set(List(Elements(F),u->Comm(u,n)));
      if Length(q)=2 then
        r:=First(q,u->u<>One(H));
        AddSet(l,r);
      fi;
    od;
  od;
  return [c,l];
end;;

# Fixed-space geometry without an isomorphism assumption:
# check the elementary central base and its allowed rank-one actions.
O3Sections := function()
  local n,i,H,D,S,ms,bs,ct,ns,ne,cl,gr,rule,base,x;
  for n in [8,16,32] do
    ct:=0; ns:=0; ne:=0; cl:=0;
    for i in [1..NrSmallGroups(n)] do
      H:=SmallGroup(n,i);
      if IsAbelian(H) then continue; fi;
      ms:=O3Max(H);
      rule:=O3Rules(H,ms);
      for D in NormalSubgroups(H) do
        if not Index(H,D) in [2,4] or not IsElementaryAbelian(H/D) then
          continue;
        fi;
        S:=Centre(D);
        if not IsElementaryAbelian(S) then continue; fi;
        gr:=Set(Concatenation(List(Elements(H),h->List(Elements(S),s->Comm(s,h)))));
        if Length(gr)<>2 or Index(S,Intersection(S,Centre(H)))<>Index(H,D) then
          continue;
        fi;
        bs:=O3Max(D); base:=O3Rules(D,bs);
        if rule[1]<>base[1] then Error("centralizer rule"); fi;
        ct:=ct+1;
        if Size(base[1])=1 then
          ns:=ns+1;
          if ForAny(ms,F->not IsSubgroup(D,F)) then
            ne:=ne+1;
            AddSet(base[2],First(gr,x->x<>One(H)));
          fi;
          if rule[2]<>base[2] then Error("label set"); fi;
        else
          cl:=cl+1;
        fi;
      od;
    od;
    Print("order,sections,self-centralizing,exterior,nontrivial descent rule: ",
        [n,ct,ns,ne,cl],"\n");
  od;
end;;
O3Sections();

O3ClassTwoMax := function(H)
  local p,Q,es,m;
  p:=NaturalHomomorphismByNormalSubgroup(H,Centre(H));
  Q:=Image(p);
  es:=Filtered(List(ConjugacyClassesSubgroups(Q),A->PreImage(p,Representative(A))),
               IsElementaryAbelian);
  m:=Maximum(List(es,Size));
  return Filtered(es,A->Size(A)=m);
end;;

# A class-two central extension on bits x,y,a,w,l,d,z,k.
# [a,x]=[w,y]=[l,d]=z, [x,y]=k (or 1), d^2=k (or 1).
O3Mixed := function(c,s)
  local mul,els,basis,g,G,x,y,a,w,l,d,z,k,D,L,X,Y,F,p,q,B,ms,defect;
  els:=Tuples([0,1],8);
  mul:=function(u,v)
    local r;
    r:=(u+v) mod 2;
    r[7]:=(r[7]+u[3]*v[1]+u[4]*v[2]+u[5]*v[6]) mod 2;
    r[8]:=(r[8]+c*u[2]*v[1]+s*u[6]*v[6]) mod 2;
    return r;
  end;
  basis:=IdentityMat(8);
  g:=List(basis,v->PermList(List(els,u->PositionSorted(els,mul(u,v)))));
  G:=Group(g);
  p:=IsomorphismPcGroup(G);
  g:=List(g,v->Image(p,v)); G:=Image(p);
  x:=g[1]; y:=g[2]; a:=g[3]; w:=g[4]; l:=g[5]; d:=g[6]; z:=g[7]; k:=g[8];
  D:=Group(g{[3..8]});
  if Size(G)<>256 or Comm(x,y)<>k^c or d^2<>k^s or
    Comm(x,a)<>z or Comm(y,w)<>z then Error("bad control"); fi;
  L:=Intersection(O3ClassTwoMax(D));
  X:=ClosureGroup(D,x); Y:=ClosureGroup(D,y);
  if Intersection(O3ClassTwoMax(X))<>Centralizer(L,x) or
     Intersection(O3ClassTwoMax(Y))<>Centralizer(L,y) then Error("local"); fi;
  ms:=O3ClassTwoMax(G); F:=Intersection(ms);
  if O3Rules(G,ms)[1]<>O3Rules(D,O3ClassTwoMax(D))[1] then
    Error("mixed centralizer rule");
  fi;
  B:=Centralizer(L,Group(x,y));
  defect:=Index(B,F);
  q:=Number(Elements(D),u->(x*y*u)^2=One(G));
  if defect>1 and (c=0 or s=0 or q=0) then Error("mixed failure"); fi;
  if defect>1 and not ForAny(ms,A->ForAny(Elements(A),u->u*x*y in D and
       not IsSubgroup(Centralizer(B,u),B))) then Error("missing maximizer"); fi;
  Print("parameters, mixed roots, |L|, |B|, |F|, defect: ",
        [c,s,q,Size(L),Size(B),Size(F),defect],"\n");
end;;
O3Mixed(0,0);
O3Mixed(1,0);
O3Mixed(1,1);

# Full local centre actions, with equal and distinct scalar lines.
# For the elementary base S, every maximum above J meets S in S^J.
O3Action := function(separate)
  local n,els,add,gen,G,p,S,t,v,w,z,r,T,N,M,js,J,H,i,mx,ms,
    lifts,reps,options,F,X,what,expected,rankone,qs,nr;
  n:=5+separate; els:=Tuples([0,1],n);
  add:=function(i,j)
    local m;
    m:=IdentityMat(n); m[i][j]:=1;
    if i=1 then m[2][3]:=1; fi;
    return PermList(List(els,u->PositionSorted(els,(u*m) mod 2)));
  end;
  gen:=List(IdentityMat(n),e->PermList(List(els,u->PositionSorted(els,(u+e) mod 2))));
  i:=3+3*separate;
  Append(gen,[add(1,2),add(4,i),add(5,i)]);
  p:=IsomorphismPcGroup(Group(gen)); G:=Image(p);
  gen:=List(gen,u->Image(p,u)); S:=Group(gen{[1..n]});
  t:=gen[n+1]; v:=gen[n+2]; w:=gen[n+3]; z:=gen[i]; r:=gen[3];
  T:=Group(t^2,v,w); N:=ClosureGroup(S,t); M:=ClosureGroup(S,Group(v,w));
  if Order(t)<>4 or Size(G)<>16*Size(S) or Centralizer(G,S)<>S then
    Error("bad action");
  fi;
  js:=List(ConjugacyClassesSubgroups(T),Representative);
  mx:=[S]; nr:=0;
  for J in js do
    if Size(J)=1 then continue; fi;
    H:=Centralizer(S,J);
    if Index(S,H)<Size(J) then Error("fixed space"); fi;
    if Index(S,H)>Size(J) then continue; fi;
    if Centralizer(T,H)<>J then Error("pointwise stabilizer"); fi;
    if separate=1 and Size(Intersection(J,Group(v,w)))*Size(Intersection(J,Group(t^2)))<>Size(J)
        then Error("not a product"); fi;
    reps:=AsList(RightTransversal(S,H));
    options:=List(MinimalGeneratingSet(J),j->Filtered(List(reps,s->j*s),u->Order(u)=2));
    for lifts in Cartesian(options) do
      F:=Group(Concatenation(GeneratorsOfGroup(H),lifts));
      if IsElementaryAbelian(F) then
        if Size(F)<>Size(S) or Centralizer(G,F)<>F then Error("bad maximum"); fi;
        AddSet(mx,F);
      fi;
    od;
    nr:=nr+1;
  od;
  qs:=[];
  for X in [M,N,ClosureGroup(N,v),ClosureGroup(N,w),ClosureGroup(N,v*w)] do
    ms:=Filtered(mx,A->IsSubgroup(X,A));
    what:=O3Rules(X,ms);
    expected:=Set([z,r]);
    if X=M then expected:=[z]; elif X=N then expected:=[r]; fi;
    if Size(what[1])<>1 or what[2]<>expected then Error("scalar labels"); fi;
    Add(qs,Length(ms));
  od;
  rankone:=X->Group(Filtered(Elements(X),u->Index(S,Centralizer(S,u))<=2));
  if Index(rankone(M),S)<>4 or Index(rankone(N),S)<>2 then Error("rank index"); fi;
  Print("local order, tight nonzero projections, maxima, family counts, rank indices: ",
        [Size(G),nr,Length(mx),qs,[Index(rankone(M),S),Index(rankone(N),S)]],"\n");
end;;
O3Action(0);
O3Action(1);
QUIT;

Read("Lp5c_check.g");;
# Every square-zero or p-power relator contributes its norm equation.
H14:=function(T,gs,p,r)
  local b,d,k,A,v,i,j,eq;
  b:=Pcgs(T); d:=Length(gs); k:=Length(b);
  A:=List(gs,g->List(b,x->ExponentsOfPcElement(b,Comm(x,g))*One(GF(p))));
  eq:=[];
  v:=List([1..d],i->TransposedMat(IdentityMat(d*k,GF(p)){[(i-1)*k+1..i*k]}));
  for i in [1..d] do
    Append(eq,TransposedMat(v[i]*A[i]^(p-1)));
    for j in [1..i-1] do Append(eq,TransposedMat(v[i]*A[j]-v[j]*A[i])); od;
  od;
  return d*k-RankMat(eq)-k+r;
end;;
Test14:=function(P,counts)
  local F,K,p,d,r,S,k,h,gs,q,pc,x,X,u,j,rest,h1,h2,seen,el;
  if IsAbelian(P) then return; fi;
  p:=PrimePGroup(P); F:=FrattiniSubgroup(P);
  S:=Omega(Centre(P),p,1);
  if not IsSubgroup(F,S) then return; fi;
  K:=Omega(Centre(F),p,1); r:=RankPGroup(S); k:=RankPGroup(K);
  q:=NaturalHomomorphismByNormalSubgroup(P,F); pc:=Pcgs(Image(q));
  gs:=List(pc,v->PreImagesRepresentative(q,v)); d:=Length(gs);
  h:=H14(K,gs,p,r);
  counts[1]:=counts[1]+1;
  if h<=r then
    counts[2]:=counts[2]+1;
    if k<p^(d-1) then ScreenFail("matrix nilpotence bound"); fi;
    if k=p^(d-1) then counts[3]:=counts[3]+1; fi;
  fi;
  if r<>1 then return; fi;
  seen:=[];
  el:=Elements(Centralizer(P,F));
  for x in el do
    if x in F or Order(x)<>p then continue; fi;
    u:=Image(q,x); if u in seen then continue; fi;
    Add(seen,u);
    j:=PositionProperty(ExponentsOfPcElement(pc,u),v->v<>0);
    rest:=ShallowCopy(gs); Remove(rest,j);
    X:=ClosureGroup(K,x);
    if not IsElementaryAbelian(X) or not IsNormal(P,X) then ScreenFail("X"); fi;
    h1:=H14(K,rest,p,r); h2:=H14(X,rest,p,r);
    counts[4]:=counts[4]+1;
    if h1<1 then ScreenFail("socle missing"); fi;
    if h1=1 then
      counts[5]:=counts[5]+1;
      if h2<=1 then
        counts[6]:=counts[6]+1;
        if k<p^(d-1)-p then ScreenFail("dual bound"); fi;
        if k=p^(d-1)-p then counts[7]:=counts[7]+1; fi;
      fi;
    fi;
  od;
end;;
for n14 in [8,16,32,64,27,81,243] do
  counts14:=[0,0,0,0,0,0,0];
  for i14 in [1..NrSmallGroups(n14)] do Test14(SmallGroup(n14,i14),counts14); od;
  Print("TEST ",n14," ",counts14,"\n");
od;
ScreenPass();

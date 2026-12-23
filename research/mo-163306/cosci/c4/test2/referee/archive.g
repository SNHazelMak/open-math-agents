SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
DualTables:=[];;
DualTable:=function(d)
  local v,h,t,i,j,k;
  if IsBound(DualTables[d]) then return DualTables[d]; fi;
  v:=Tuples([0,1]*Z(2),d);
  h:=List(v,f->List(v,a->IsZero(f*a)));
  t:=[];
  for i in [2..Length(v)] do for j in [i+1..Length(v)] do
    k:=PositionSorted(v,v[i]+v[j]);
    if k>j then Add(t,[i,j,k]); fi;
  od; od;
  DualTables[d]:=[v,h,t];
  return DualTables[d];
end;;
CountA:=[0,0,0,0,0,0,0];;
# Work in Q=P/B(P). A noncentral involution in the centre of any
# maximal subgroup has that precise maximal subgroup as its centralizer.
ArchiveP:=function(P)
  local R,f,Q,q,V,g,d,D,v,h,t,G,a,x,s,z,b,u,y,c,e,ee,l,m,S,esc,j,k,i,w,ext,sz,A,O,check,proj,non,cls;
  CountA[1]:=CountA[1]+1;
  if IsAbelian(P) then CountA[2]:=CountA[2]+1; fi;
  R:=Subgroup(P,Filtered(AsList(Centre(P)),x->x^2=One(P)));
  f:=NaturalHomomorphismByNormalSubgroup(P,R); Q:=Image(f);
  q:=NaturalHomomorphismByNormalSubgroup(Q,FrattiniSubgroup(Q)); V:=Image(q);
  g:=List(Pcgs(V),x->PreImagesRepresentative(q,x)); d:=Length(g);
  if d<2 then return; fi;
  D:=DualTable(d); v:=D[1]; h:=D[2]; t:=D[3];
  CountA[3]:=CountA[3]+Length(t);
  O:=One(Q); A:=Centre(Q);
  proj:=x->PositionSorted(v,ExponentsOfPcElement(Pcgs(V),Image(q,x))*Z(2));
  z:=List(Filtered(AsList(A),x->x^2=O),proj);
  non:=List(v,f->[]); check:=List(v,f->[]);
  for x in Q do
    if x^2<>O or x in A then continue; fi;
    c:=List(g,y->Comm(x,y)); u:=First(c,w->w<>O);
    if not u in A or u^2<>O or ForAny(c,w->w<>O and w<>u) then continue; fi;
    i:=PositionSorted(v,List(c,w->Position([O,u],w)-1)*Z(2));
    j:=proj(x); Assert(0,h[i][j]);
    Add(non[i],j);
    if j>1 then Add(check[i],[x,j]); fi;
  od;
  S:=List([1..Length(v)],i->Concatenation(Filtered(z,j->h[i][j]),non[i]));
  sz:=List(S,Length);
  if Maximum(z)=1 and ForAll(check,IsEmpty) then
    CountA[4]:=CountA[4]+Number(t,l->Length(Set(sz{l}))=1);
    return;
  fi;
  for l in t do
    ext:=List([1..3],k->ForAny(S[l[k]],j->not h[l[k mod 3+1]][j]));
    if Length(Set(sz{l}))=1 then
      CountA[4]:=CountA[4]+1; Assert(0,Length(Set(ext))=1);
    fi;
    if ForAll(ext,x->x) then
      CountA[5]:=CountA[5]+1;
      for k in [1..3] do
        i:=l[k]; m:=l[k mod 3+1];
        for e in check[i] do
          if h[m][e[2]] then continue; fi;
          x:=PreImagesRepresentative(f,e[1]);
          Assert(0,ForAll(GeneratorsOfGroup(P),y->Comm(x,y) in Centre(P) and Comm(x,y)^2=One(P)));
          CountA[6]:=CountA[6]+1;
        od;
      od;
    fi;
  od;
  CountA[7]:=CountA[7]+1;
end;;
ArchiveRun:=function(n,ids)
  local i,k,st;
  st:=Runtime(); k:=0;
  for i in ids do
    ArchiveP(SmallGroup(n,i)); k:=k+1;
    if k mod 250=0 then Print("at ",k," ",i," ",Runtime()-st," ",CountA,"\n"); fi;
  od;
  Print("DONE ",n," ",CountA," ",Runtime()-st,"\n");
end;;

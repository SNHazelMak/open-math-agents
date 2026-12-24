SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Section 4c: restrict to the comparison column where [c,d] is
# already central.  Test nontrivial secondary columns on small groups.
Cross7:=function(n,cap)
  local X,R,start,id,S,T,b,c,d,g,k,B,st,rs,z,h;
  st:=[0,0,0,0,0];start:=Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    X:=SmallGroup(n,id);
    if NilpotencyClassOfGroup(X)<3 then continue;fi;
    R:=Subgroup(X,Filtered(AsList(Centre(X)),g->g^2=One(X)));
    rs:=AsList(RightTransversal(X,R));
    S:=Filtered(rs,b->not b in R and ForAll(GeneratorsOfGroup(X),g->Comm(b,g) in R));
    for c in Difference(rs,S) do
      if c in R then continue;fi;
      T:=Filtered(rs,d->Comm(c,d) in R);
      for g in rs do
        k:=Comm(c,g);
        if k in R or k^2<>One(X) then continue;fi;
        b:=First(S,b->b*k in R);
        if b=fail then continue;fi;
        st[1]:=st[1]+1;
        Assert(0,Comm(c,g^2)=Comm(b,g));
        if Comm(b,g)<>One(X) then st[2]:=st[2]+1;fi;
        for d in T do
          st[3]:=st[3]+1;
          h:=Comm(d,g);
          Assert(0,Comm(b,h)=One(X) and Comm(c,h)=Comm(b,d));
          if Comm(b,d)<>One(X) then st[4]:=st[4]+1;fi;
          if h<>One(X) then st[5]:=st[5]+1;fi;
        od;
      od;
    od;
  od;
  Print("cross ",n," [shifts, nonzero square, comparisons, nonzero secondary, nontrivial mixed] ",st,"\n");
end;;

# Section 5a: regular modules, all cyclic decompositions listed below.
Top7:=function(orders)
  local Q,q,g,h,G,els,mat,Id,A,Ds,top,i,B,E,R,V,x,M,miss,L,idx,s;
  Q:=AbelianGroup(orders);els:=AsList(Q);q:=Size(Q);
  Id:=IdentityMat(q,GF(2));
  mat:=function(h)
    return List(els,x->Id[Position(els,x*h)])-Id;
  end;
  G:=GeneratorsOfGroup(Q);Ds:=List(G,mat);
  L:=List(G,Order);top:=Product([1..Length(G)],i->Ds[i]^(L[i]-1));
  Assert(0,RankMat(top)=1 and ForAll(Ds,M->IsZero(top*M)));
  for i in [1..Length(G)] do
    miss:=Id;
    for idx in [1..Length(G)] do
      s:=L[idx]-1;
      if i=idx then s:=s-1;fi;
      miss:=miss*Ds[idx]^s;
    od;
    Assert(0,miss*Ds[i]=top);
    Assert(0,ForAll(Difference([1..Length(G)],[i]),idx->IsZero(miss*Ds[idx])));
  od;
  R:=Filtered(els,g->ForAll(Ds,M->IsZero(mat(g)*M)));
  Assert(0,R=[One(Q)]);
  Print("regular ",orders," [size, degree, top rank, radical order] ",[q,Sum(L)-Length(G),RankMat(top),Length(R)],"\n");
end;;
for n7 in [16,32,64,128] do Cross7(n7,12000);od;
for ord7 in [[2,2],[2,2,2],[4,2],[8,2],[4,4,2],[4,2,2,2],[2,2,2,2,2]] do Top7(ord7);od;
QUIT;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Test the square-shift argument on cyclic sections.  No isomorphisms
# or CD hypotheses are needed once the commutation with y is given.
O7Shift := function(n,cap)
  local st,start,id,P,M,t,Z,U,x,h,z,y,Y,k,Xs,a;
  st:=[0,0,0,0,0,0]; start:=Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    P:=SmallGroup(n,id);
    if NilpotencyClassOfGroup(P)<3 then continue;fi;
    Z:=Centre(P);
    for M in Filtered(NormalSubgroups(P),M->Index(P,M) in [2,4] and IsCyclic(P/M)) do
      t:=First(GeneratorsOfGroup(P),g->Size(ClosureGroup(M,g))=n);
      U:=Centre(M);
      Xs:=Filtered(RightTransversal(M,U),a->Index(M,Centralizer(M,a))=2);
      if IsSubset(Z,U) or Length(Xs)=0 then continue;fi;
      Y:=Filtered(AsList(RightCoset(M,t^2)),y->ForAll(GeneratorsOfGroup(P),g->Comm(y,g) in Z));
      for x in Xs do
        st[1]:=st[1]+1;
        a:=First(GeneratorsOfGroup(M),g->Comm(x,g)<>One(P));
        h:=Comm(x,a);
        if not h in Z then continue;fi;
        st[2]:=st[2]+1;
        Assert(0,ForAll(GeneratorsOfGroup(M),g->Comm(Comm(x,t),g) in [One(P),h]));
        if not Comm(x,t) in U or Comm(x,t)^2<>One(P) then continue;fi;
        z:=Comm(Comm(x,t),t);
        Assert(0,Comm(x,t^2)=z);
        if z=One(P) then continue;fi;
        st[3]:=st[3]+1;
        for y in Y do
          if Comm(x,y)=One(P) then
            st[4]:=st[4]+1;
            Assert(0,z=h);
            if Index(P,M)=4 then st[5]:=st[5]+1;fi;
          fi;
          if x in DerivedSubgroup(P) then
            st[6]:=st[6]+1; Assert(0,Comm(x,y)=One(P));
          fi;
        od;
      od;
    od;
  od;
  Print("shift ",n," [breadth1, fixed value, shift, matching y, index4, derived] ",st,"\n");
end;;

# In a group with exactly two breadth-one centralizers, exactly one
# meeting every involution, all automorphisms preserve its value.
O7Detect := function(n,cap)
  local start,id,X,Z,L,k,P,x,A,vals,st,aut,g,S;
  start:=Runtime();st:=[0,0,0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    X:=SmallGroup(n,id);Z:=Centre(X);
    if IsAbelian(X) or Exponent(Z)<>2 then continue;fi;
    L:=Filtered(RightTransversal(X,Z),x->Index(X,Centralizer(X,x))=2);
    P:=Set(L,x->Centralizer(X,x));
    if Length(P)=0 then continue;fi;
    st[1]:=st[1]+1;
    S:=Filtered(AsList(X),x->x^2=One(X));
    for A in Filtered(NormalSubgroups(X),A->Index(X,A)=4 and IsCyclic(X/A)) do
      k:=First(MaximalSubgroups(X),H->IsSubset(H,A));
      st[2]:=st[2]+1;Assert(0,ForAll(S,x->x in k));
      if k in P then st[3]:=st[3]+1;fi;
    od;
    vals:=Set(Filtered(L,x->ForAll(S,s->Comm(x,s)=One(X))),
      x->First(List(GeneratorsOfGroup(X),g->Comm(x,g)),c->c<>One(X)));
    if Length(vals)<>1 then continue;fi;
    st[4]:=st[4]+1;
    if Length(P)=2 then st[5]:=st[5]+1;fi;
    aut:=AutomorphismGroup(X);
    for g in GeneratorsOfGroup(aut) do Assert(0,Image(g,vals[1])=vals[1]);od;
  od;
  Print("detect ",n," [with points, C4, cyclic points, unique value, two points] ",st,"\n");
end;;

for n7 in [16,32,64,128] do O7Shift(n7,18000);O7Detect(n7,18000);od;
QUIT;

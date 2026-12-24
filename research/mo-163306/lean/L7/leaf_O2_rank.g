SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Compare the radical-rank statistic on actual class-two groups.
O2Rank:=function()
 local n,i,G,A,gs,s,v,t,U,F,el,lin,M,R,b,r,d,ct,B,L,J,H,K,X,Y,j,k,p,a,
   h,f,c,q,e,m,z,l,w,ab,bb,st,add,form,eval,idx,ag;
 ct:=[0,0,0,0];
 for n in [16,32,64] do
  for i in [1..NrSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if NilpotencyClassOfGroup(G)<>2 or not IsElementaryAbelian(Centre(G)) then continue;fi;
   gs:=MinimalGeneratingSet(G);
   if Length(gs)<2 then continue;fi;
   for j in [1..Length(gs)-1] do
    for k in [j+1..Length(gs)] do
     s:=gs[j];v:=gs[k];
     ag:=gs{Difference([1..Length(gs)],[j,k])};
     A:=ClosureGroup(Centre(G),Subgroup(G,ag));
     if Index(G,A)<>4 then continue;fi;
     H:=CommutatorSubgroup(A,G);
     if Comm(s,v) in H then continue;fi;
     B:=DerivedSubgroup(G);
     L:=Filtered(AllSubgroups(B),J->Index(B,J)<=2);
     M:=List(ag,x->x);Add(M,s);Add(M,v);
     for K in Set(List(L,J->Intersection(J,H))) do
      add:=[];
      for J in Filtered(L,X->Intersection(X,H)=K) do
       eval:=function(x,y) if Comm(x,y) in J then return 0*Z(2);fi;return Z(2);end;
       X:=List(M,x->List(M,y->eval(x,y)));
       R:=Filtered(Elements(A),x->ForAll(ag,y->Comm(x,y) in J));
       Y:=List(R,x->[eval(x,s),eval(x,v)]);
       d:=RankMat(Y);
       r:=LogInt(Size(A)/Length(R),2);
       Add(add,RankMat(X)-r);
      od;
      Sort(add);
      if d=0 then Assert(0,add=[0,2]);else Assert(0,add=[2*d,2*d]);fi;
      ct[1+d]:=ct[1+d]+1;
     od;
    od;
   od;
  od;
  Print("form pairs, radical row rank 0,1,2 through ",n," ",ct,"\n");
 od;

 # On z=r=0 the first two bits d,d' are independent of p.
 # Test every possible nonzero evaluation at u and each p.
 for l in [2..7] do
  el:=List(Tuples([0,1],l),v->v*Z(2));
  for p in el do
   if not IsZero(p[1]) or not IsZero(p[2]) then continue;fi;
   add:=List(el,function(f)
    if IsZero(f[2]) and IsZero(f*p) then return 2;fi;return 4;
   end);
   ab:=Sum(Filtered([1..Length(el)],i->not IsZero(el[i][1])),i->add[i]);
   for h in el do
    if IsZero(h) then continue;fi;
    bb:=Sum(Filtered([1..Length(el)],i->not IsZero(el[i]*h)),i->add[i]);
    Assert(0,bb>=ab);ct[4]:=ct[4]+1;
   od;
  od;
 od;
 Print("weighted functional comparisons ",ct[4],"\n");
end;;
O2Rank();
O2Comm:=function()
 local n,i,G,E,A,b,g,s,a,c,w,h,u,v,j,k,ct,F;
 ct:=[0,0,0];
 for n in [16,32,64] do
  for i in [1..NrSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if NilpotencyClassOfGroup(G)<3 then continue;fi;
   E:=Filtered(Elements(G),e->Order(e)=2);
   if IsEmpty(E) then continue;fi;
   for j in [1..300] do
    s:=Random(E);g:=Random(E)*s;b:=Random(E);
    if IsOne(g^2) then continue;fi;
    a:=Comm(b,g);c:=Comm(b,s);w:=Comm(g,s);
    Assert(0,w=(g^2)^s);
    if not (IsOne(Comm(a,c)) and IsOne(Comm(a,w)) and IsOne(Comm(c,w))) then continue;fi;
    u:=Comm(a,s);v:=Comm(c,g);
    if not (IsOne(Comm(u,w)) and IsOne(Comm(v,w))) then continue;fi;
    A:=Group(u,v);
    if not IsSubgroup(Centralizer(G,s),A) or not IsSubgroup(Centralizer(G,a),A)
      or not IsSubgroup(Centralizer(G,c),A) then continue;fi;
    Assert(0,Comm(b,w) in A and Comm(b,g^2) in A);
    ct[1]:=ct[1]+1;
    if not IsOne(Comm(b,g^2)) then ct[2]:=ct[2]+1;fi;
    if IsTrivial(A) then ct[3]:=ct[3]+1;fi;
   od;
  od;
 od;
 Print("odd-lift commutator controls total, nonzero, zero target ",ct,"\n");
end;;
O2Comm();
QUIT;

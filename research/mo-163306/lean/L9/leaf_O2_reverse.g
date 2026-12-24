SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Test the interchange in (21), retaining both orders of conjugation,
# and the diagonal with a normal elementary intermediate group.
O2Interchange:=function()
 local n,id,G,A,T,u,g,t,e,h,c,b,ct;
 ct:=[0,0,0,0,0];
 for n in [8,16,32] do
  for id in [1..NrSmallGroups(n)] do
   G:=SmallGroup(n,id);
   if IsAbelian(G) then continue;fi;
   for A in NormalSubgroups(G) do
    if not IsSubgroup(A,DerivedSubgroup(G)) then continue;fi;
    T:=Centre(A);
    if not IsElementaryAbelian(T) then continue;fi;
    for u in Filtered(Elements(G),a->Order(a)=2) do
     for g in Elements(G) do
      e:=Comm(u,g); if not e in T then continue;fi;
      Assert(0,Comm(u,g^2)=Comm(e,g)); ct[1]:=ct[1]+1;
      if Comm(e,g)<>One(G) then ct[2]:=ct[2]+1;fi;
      for t in Elements(G) do
       h:=Comm(u,t); if not h in T then continue;fi;
       b:=Comm(g,t); c:=Comm(u,b);
       Assert(0,Comm(h,g)=Comm(e,t)*c); ct[3]:=ct[3]+1;
       if c<>One(G) then ct[4]:=ct[4]+1;fi;
       if Comm(h,g)<>One(G) then ct[5]:=ct[5]+1;fi;
      od;
     od;
    od;
   od;
  od;
 od;
 Print("diagonals, nontrivial, interchanges, corrections, nontrivial ",ct,"\n");
end;;
O2Interchange();

# For all bit vectors mu and test output patterns, project (21) to
# the coordinates outside D and z_a. Higher-row choices are not frozen.
O2Rows:=function()
 local k,l,i,a,r,j,mu,E,idx,t,b,s,R,ok,ct,pat,h,d,w,first,last,kept;
 ct:=[0,0,0,0];
 for k in [2..7] do
  for l in [2*k+1..2*k+4] do
   i:=l-k;
   for w in [1..k-1] do
    d:=QuoInt(i-1,w)*w;
    first:=[d+1..d+w]; last:=[d+w+1..l];
    kept:=Filtered(first,h->ForAny(last,r->not IsEmpty(Intersection([h,h+k],[r,r+k]))));
    Assert(0,kept=[d+1..i]);ct[1]:=ct[1]+1;
   od;
   for a in [1..i-1] do
    for pat in [0..4] do
     R:=[ [k] ];
     for j in [1..k] do
      if pat=0 then E:=[];
      elif pat=1 then E:=[k];
      elif pat=2 then E:=[l];
      elif pat=3 then E:=[k,l,l+k];
      else E:=Filtered(Concatenation([k],[l..l+2*k-1]),b->Random([true,false]));fi;
      Add(R,E);
     od;
     for mu in Tuples([0,1],k) do
      ok:=true;ct[2]:=ct[2]+1;
      for j in [1..k] do
       s:=[];
       for r in [1..j] do
        if mu[r]=1 then
         for b in R[j-r+1] do
          idx:=b-r;
          if idx in s then RemoveSet(s,idx);else AddSet(s,idx);fi;
         od;
        fi;
       od;
       s:=Filtered(s,b->b<l and b<>k and b<>a);
       if not IsSubset([a+k],s) then ok:=false;break;fi;
       Assert(0,IsEmpty(s));ct[3]:=ct[3]+1;
       Assert(0,mu[j]=0 or a=k-j);
      od;
      if ok and Sum(mu)>0 then ct[4]:=ct[4]+1;fi;
     od;
    od;
   od;
  od;
 od;
 Print("incidence steps, reverse vectors, surviving prefixes, nontrivial vectors ",ct,"\n");
end;;
O2Rows();

# The set of recorded planes, including jumps, when one string is periodic.
O2Periodic:=function()
 local n,r,p,F,R,A,B,i,j,k,x,old,m,q,recorded,rows,d,h,ct,z,mixed,images;
 F:=GF(2);ct:=[0,0,0,0];
 for n in [3..7] do
  for r in [1..n-1] do
   for p in [1,2] do
    z:=IdentityMat(n+r,F); R:=[]; A:=[]; B:=[];
    for i in [1..n] do
     Add(A,z[1+((i-1) mod r)]);Add(B,z[r+i]);
    od;
    if p=2 then x:=A;A:=B;B:=x;fi;
    for k in [0,1,2] do
     R:=[];
     for i in [1..n] do
      m:=NullMat(2*n,n+r,F);m[2*i-1]:=A[i];m[2*i]:=B[i];
      for j in [1..i-1] do
       if k=1 then m[2*j]:=A[j];elif k=2 then m[2*j]:=B[j];fi;
      od;
      Add(R,m);
     od;
     old:=0;recorded:=[];
     while old<n do
      h:=old;q:=[];
      for x in Tuples([0,1],n) do
       if IsZero(x) or Maximum(Positions(x,1))<=old then continue;fi;
       m:=Sum([1..n],j->x[j]*R[j]){[2*old+1..2*n]};
       if RankMat(m)>2 then continue;fi;
       d:=Maximum(Positions(x,1));h:=Maximum(h,d);
       Assert(0,RankMat(Concatenation(m,[A[d],B[d]]))=2);
       AddSet(recorded,d);Add(q,x*Z(2));ct[1]:=ct[1]+1;
      od;
      Assert(0,h>old and RankMat(q)=h);old:=h;
     od;
     Assert(0,recorded=[1..n]);ct[2]:=ct[2]+1;
     if 2*r<=n then
      rows:=[];
      for i in [1..n] do
       for j in [i+1..n] do
        images:=Intersection(VectorSpace(F,[A[i],B[i]]),VectorSpace(F,[A[j],B[j]]));
        Append(rows,AsList(images));
       od;
      od;
      Assert(0,RankMat(rows)=r and RankMat(Concatenation(rows,z{[1..r]}))=r);ct[3]:=ct[3]+1;
     fi;
    od;
    if p=1 then
     mixed:=List([1..n],i->List([1..n],j->0*z[1]));
     for i in [1..n] do
      for j in [i+1..n] do
       if A[i]=A[j] then mixed[i][j]:=A[i];mixed[j][i]:=A[i];fi;
      od;
     od;
     for i in [1..n] do
      for j in [i+1..n] do
       if IsZero(mixed[i][j]) then continue;fi;
       mixed[i][j]:=mixed[i][j]+A[i];mixed[j][i]:=mixed[j][i]+A[j];ct[4]:=ct[4]+1;
      od;
     od;
     Assert(0,IsZero(mixed));
    fi;
   od;
  od;
 od;
 Print("periodic: images, records, intersection sums, erased pairs ",ct,"\n");
end;;
O2Periodic();

# Small group CD intervals: take every cutoff on scalar multiplicity
# and check join transport, equality of powers and square-root abelian order.
O2CD:=function()
 local n,id,G,sub,mu,top,cd,ab,ct,bot,cover,chain,wt,cols,tag,
     U,V,X,Y,L,J,I,z,H,K,a,b,c,t,h,filt,joint,tests;
 ct:=[0,0,0,0];
 for n in [8,16,32] do
  for id in [1..NrSmallGroups(n)] do
   G:=SmallGroup(n,id);
   if IsAbelian(G) then continue;fi;
   sub:=AllSubgroups(G);mu:=Maximum(List(sub,U->Size(U)*Size(Centralizer(G,U))));
   cd:=Filtered(sub,U->Size(U)*Size(Centralizer(G,U))=mu);
   SortBy(cd,Size);top:=Last(cd);bot:=cd[1];
   chain:=function(L,H)
    local D,y,s,p;
    D:=L;s:=[];
    while D<>H do
     y:=First(cd,x->D<>x and IsSubgroup(H,x) and IsSubgroup(x,D));
     p:=CommutatorSubgroup(y,Centralizer(G,D));
     if Size(y)=2*Size(D) and Size(p)=2 then Add(s,p);else Add(s,fail);fi;
     D:=y;
    od;
    return s;
   end;
   cols:=chain(bot,top);ct[1]:=ct[1]+1;
   if not fail in cols then
    ab:=Maximum(List(Filtered(sub,IsAbelian),Size));
    Assert(0,ab^2=mu);ct[2]:=ct[2]+1;
   fi;
   for t in [2,4,8] do
    filt:=function(L,H)
     return ForAll(chain(L,H),p->p<>fail and Number(cols,x->x=p)<=t);
    end;
    J:=First(cd,L->filt(L,top));
    for X in cd do
     K:=Centralizer(G,X);
     if not IsSubgroup(X,K) or not IsElementaryAbelian(K) or not filt(X,top) then continue;fi;
     I:=First(cd,L->IsSubgroup(L,K) and IsSubgroup(X,L) and filt(L,X));
     joint:=ClosureGroup(J,K);
     Assert(0,joint=I and FrattiniSubgroup(J)=FrattiniSubgroup(I));
     ct[3]:=ct[3]+1;
     if I<>J then ct[4]:=ct[4]+1;fi;
    od;
   od;
  od;
 od;
 Print("CD: groups, all scalar, joins, strict joins ",ct,"\n");
end;;
O2CD();
QUIT;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Paired involutions and scalar actor rigidity in small groups.
O2Small:=function()
 local n,i,G,A,Z0,U,V,u,v,h,d,b,m,s,ct;
 ct:=[0,0,0,0,0];
 for n in [8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
   G:=SmallGroup(n,i);
   if IsAbelian(G) then continue;fi;
   for A in MaximalSubgroups(G) do
    Z0:=Centre(A);
    if IsAbelian(A) or not IsElementaryAbelian(Z0) then continue;fi;
    for u in Filtered(Elements(A),u->Order(u)=2 and not u in Z0) do
     b:=CommutatorSubgroup(Group(u),A);
     if Size(b)<>2 or not IsNormal(G,b) then continue;fi;
     U:=Filtered(Elements(A),v->IsSubgroup(b,CommutatorSubgroup(Group(v),A)));
     if Length(U)>4*Size(Z0) then continue;fi;
     V:=Filtered(U,v->Comm(v,u)<>One(G));
     if Length(U)>2*Size(Z0) and Length(V)=0 then continue;fi;
     for h in Difference(Elements(G),Elements(A)) do
      d:=Comm(u,h);
      Assert(0,(Order(d)<=2)=(d in Z0));
      ct[1]:=ct[1]+1;
      if not d in Z0 then ct[2]:=ct[2]+1;fi;
     od;
    od;
   od;
   for m in Filtered(Elements(G),u->Order(u)=2) do
    for s in Filtered(Elements(G),u->Order(u)=2) do
     d:=Comm(m,s);
     if d=One(G) or Order(d)<>2 then continue;fi;
     Assert(0,Comm(m,d)=One(G) and Comm(s,d)=One(G));
     ct[3]:=ct[3]+1;
    od;
   od;
   for A in MaximalSubgroups(G) do
    if not IsElementaryAbelian(Centre(A)) then continue;fi;
    for h in Difference(Elements(G),Elements(A)) do
     if Order(h)<>2 or not ForAll(Elements(A),v->Comm(v,h) in Centre(A)) then continue;fi;
     if not ForAll(Elements(A),v->Comm(Comm(v,h),h)=One(G)) then continue;fi;
     Assert(0,LowerCentralSeriesOfGroup(G)[Minimum(3,Length(LowerCentralSeriesOfGroup(G)))]=
       LowerCentralSeriesOfGroup(A)[Minimum(3,Length(LowerCentralSeriesOfGroup(A)))]);
     ct[4]:=ct[4]+1;
     if not IsAbelian(A) then ct[5]:=ct[5]+1;fi;
    od;
   od;
  od;
 od;
 Print("small: scalar actor tests, swaps, fixed pairs, third terms, nonabelian bases ",ct,"\n");
end;;
O2Small();

# Binary last-column controls. Rows act on the right. Test the pull-back
# elimination even for l>2k; all earlier d_s are unknowns in this test.
O2Tail:=function()
 local l,k,i,j,s,t,h,mat,allowed,vals,tests,mode,F;
 tests:=[0,0,0,0]; F:=GF(2);
 for k in [1..5] do
  for l in [k+1..13] do
   for i in [1..l-k] do
    j:=i+k;
    # Project the mixed row equations to an arbitrary extra shift orbit.
    # All d_s coefficients of this orbit must vanish.
    for mode in [1..5] do
     mat:=IdentityMat(l-i,F);
     for s in [1..l-i] do
      if s>1 then
       for h in [1..s-1] do mat[s][s-h]:=Random(F);od;
      fi;
      if s>k then
       for h in [1..k] do mat[s][h]:=mat[s][h]+Random(F);od;
      fi;
     od;
     Assert(0,RankMat(mat)=l-i);
     tests[1]:=tests[1]+1;
     # Now retain the exact shift indices, using an extra independent
     # coordinate for the possible pull-back before z_0.
     vals:=[];
     for s in [1..l-i] do
      allowed:=[k,2*k,s,s+k];
      if j=l and s=k then Add(allowed,k-i);fi;
      for h in [1..s-1] do
       Append(allowed,List(vals[s-h],t->t+h));
      od;
      if s>k then
       for h in [1..k] do Append(allowed,List(vals[h],t->t+k-h));od;
      fi;
      Add(vals,Set(allowed));
      Assert(0,Maximum(allowed)<=2*k+s-1);
      if j<l or s<k then Assert(0,Minimum(allowed)>=1);fi;
     od;
     if i<=k then
      Assert(0,Minimum(vals[i])>=0);tests[2]:=tests[2]+1;
     elif j<l then
      Assert(0,Minimum(Concatenation(vals))+i>k);tests[3]:=tests[3]+1;
     else
      Assert(0,Minimum(vals[k])=k-i);tests[4]:=tests[4]+1;
     fi;
    od;
   od;
  od;
 od;
 Print("array: marker, early row, interior column, last column ",tests,"\n");
end;;
O2Tail();

# Build actual paired scalar towers with different nonzero cross terms.
# The two extreme elements of the u,v lists are u0 and vk in T.
O2Tower:=function()
 local k,n,F,pc,i,j,G,a,u,v,z,A,T,B,L,D,X,b,h,g,m,t,
       ct,mode,idx,p,q,J,U,alt;
 ct:=[0,0,0,0];
 for k in [2..5] do
  for mode in [0..3] do
   n:=3*(k+1)+2;
   F:=GeneratorsOfGroup(FreeGroup(n));pc:=SingleCollector(F,2);
   for i in [0..k] do
    for j in [i..k] do
     if i=j then idx:=i;
     elif mode=0 then continue;
     else idx:=(i+mode*(j-i)) mod (k+1);fi;
     SetConjugate(pc,k+2+i,1+j,F[k+2+i]*F[2*k+3+idx]);
    od;
   od;
   G:=GroupByRws(pc);a:=AsList(Pcgs(G));
   Assert(0,Size(G)=2^n);
   u:=a{[1..k+1]};v:=a{[k+2..2*k+2]};z:=a{[2*k+3..3*k+3]};
   m:=v[1]; t:=u[k+1];
   A:=Group(Concatenation(u{[1..k]},v{[2..k+1]},a{[2*k+3..n]}));
   T:=Centre(A); Assert(0,Size(T)=2^(k+5));
   X:=Centralizer(A,Group(Concatenation(u{[2..k]},v{[2..k]})));
   Assert(0,X=T);
   for i in [1..k-1] do
    U:=Centralizer(A,Subgroup(A,u{[2..i]}));
    J:=Centralizer(A,Subgroup(A,v{[i+2..k]}));
    Assert(0,CommutatorSubgroup(Group(u[i+1]),U)=Group(z[i+1]));
    Assert(0,CommutatorSubgroup(Group(v[i+1]),J)=Group(z[i+1]));
    ct[1]:=ct[1]+1;
    # All v actors with this scalar on J and the correct mutual
    # pairing are tested, and dually the u actors on U.
    for alt in [true,false] do
     if alt then
      B:=J;p:=u[i+1];q:=v[i+1];
      L:=Concatenation(u{[2..i+1]},v{[2..k]});
      D:=ClosureGroup(T,Subgroup(A,v{[i+2..k]}));
     else
      B:=U;p:=v[i+1];q:=u[i+1];
      L:=Concatenation(u{[2..k]},v{[2..i+1]});
      D:=ClosureGroup(T,Subgroup(A,u{[2..i]}));
     fi;
     for b in Tuples([0,1],Length(L)) do
      g:=Product([1..Length(L)],h->L[h]^b[h]);
      if Order(g)<>2 or Comm(g,p)<>z[i+1] then continue;fi;
      if not ForAll(GeneratorsOfGroup(B),h->Comm(g,h) in Group(z[i+1])) then continue;fi;
      Assert(0,g*q in D); ct[2]:=ct[2]+1;
     od;
    od;
   od;
   for g in GeneratorsOfGroup(A) do
    Assert(0,Comm(g,m) in T and Comm(g,t) in T);
    ct[3]:=ct[3]+1;
   od;
   for i in [1..k-1] do
    for j in [1..i] do
     g:=Comm(u[i],v[j]);
     if g<>One(G) then g:=z[1+(Position(z,g) mod (k+1))];fi;
     Assert(0,Comm(u[i+1],v[j+1])=g);
     ct[4]:=ct[4]+1;
    od;
   od;
  od;
 od;
 Print("paired towers: scalar pairs, triangular actors, edges, shifts ",ct,"\n");
end;;
O2Tower();

# All symmetric zero-early-diagonal matrices (5), by a binary nullspace.
# The last diagonal is free. Use random upper tail entries in (4).
O2Short:=function()
 local k,r,l,n,F,P,z,s,h,t,d,a,mat,sol,i,rows,val,ct,mode,v,zero;
 F:=GF(2);ct:=[0,0,0];
 for k in [3..6] do
  for r in [2..k-1] do
   for l in [k+1..k+r-1] do
    for mode in [1..2] do
     n:=l+1;d:=3*k+l+2;z:=IdentityMat(d,F);zero:=0*z[1];
     P:=[z[k+1]];
     for s in [1..l] do
      if s=k then Add(P,zero);
      elif s<k then
       a:=Random(F)*z[k+1];
       if s=r then a:=a+z[2*k+1];elif s>r then a:=a+Random(F)*z[2*k+1];fi;
       Add(P,a);
      else
       Add(P,Sum([k..3*k-r],i->Random(F)*z[i+1]));
      fi;
     od;
     # For s,t the K coefficients are column t, indexed by h.
     # Eliminate R_{s,t} directly by omitting coordinates e_s,e_t.
     mat:=[];
     for s in [0..l] do
      for t in [s..l] do
       if s=l and t=l then continue;fi;
       rows:=NullMat(d,n*n,F);
       for h in [0..s] do
        for i in [0..d-h-1] do rows[i+h+1][n*t+h+1]:=P[s-h+1][i+1];od;
       od;
       if s<t then
        for h in [0..t] do
         for i in [0..d-h-1] do rows[i+h+1][n*s+h+1]:=P[t-h+1][i+1];od;
        od;
       fi;
       for i in [0..d-1] do
        if i<>s and i<>t and not IsZero(rows[i+1]) then Add(mat,rows[i+1]);fi;
       od;
      od;
     od;
     sol:=NullspaceMat(TransposedMat(mat));ct[1]:=ct[1]+1;
     for v in sol do
      for h in [0..k-1] do
       for t in [0..l] do
        if t<>k+h then Assert(0,IsZero(v[n*t+h+1]));ct[2]:=ct[2]+1;fi;
       od;
      od;
      val:=ShallowCopy(zero);
      for h in [0..l] do
       for i in [0..d-h-1] do val[i+h+1]:=val[i+h+1]+v[n*l+h+1]*P[l-h+1][i+1];od;
      od;
      Assert(0,IsZero(val{[k+l+2..d]}));ct[3]:=ct[3]+1;
     od;
    od;
   od;
  od;
 od;
 Print("short remainders: systems, forbidden coordinates, diagonal checks ",ct,"\n");
end;;
O2Short();
QUIT;

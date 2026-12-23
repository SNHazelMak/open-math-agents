SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
Base4:="cosci/c4/test1/";;

# Every coordinate of a maximal pair in X is X intersected with
# a centralizer in P. Store the two ends of the polarity as bitsets.
Polar4:=function(P)
 local els,centr,cc,c,dual,lat,add,a,b,g,t,i,idx,vals,keys,l,rc;
 els:=AsSSortedList(P);
 centr:=List(els,x->BlistList(els,AsList(Centralizer(P,x))));
 cc:=Set(centr);
 lat:=[BlistList(els,els)];
 dual:=[BlistList(els,AsList(Centre(P)))];
 keys:=NewDictionary(lat[1],true);
 AddDictionary(keys,lat[1],1);
 for c in cc do
  for i in [1..Length(lat)] do
   a:=IntersectionBlist(lat[i],c);
   if LookupDictionary(keys,a)<>fail then continue;fi;
   Add(lat,a); AddDictionary(keys,a,Length(lat));
   b:=ShallowCopy(lat[1]);
   for g in ListBlist([1..Length(els)],a) do IntersectBlist(b,centr[g]);od;
   Add(dual,b);
  od;
 od;
 Assert(0,ForAll(dual,b->LookupDictionary(keys,b)<>fail));
 return rec(P:=P,els:=els,lat:=lat,dual:=dual,cache:=NewDictionary(lat[1],true));
end;;
Mask4:={p,X}->BlistList(p.els,AsList(X));;
Sub4:={p,a}->Subgroup(p.P,ListBlist(p.els,a));;
In4:={a,b}->IsSubsetBlist(b,a);;
CD4:=function(p,X)
 local x,c,pairs,weights,m,mem,H,K,s;
 x:=Mask4(p,X);c:=LookupDictionary(p.cache,x);if c<>fail then return c;fi;
 pairs:=List([1..Length(p.lat)],i->[IntersectionBlist(x,p.lat[i]),IntersectionBlist(x,p.dual[i])]);
 weights:=List(pairs,z->SizeBlist(z[1])*SizeBlist(z[2]));
 m:=Maximum(weights);mem:=Set(Filtered([1..Length(pairs)],i->weights[i]=m),i->pairs[i][1]);
 s:=List(mem,SizeBlist);H:=mem[Position(s,Maximum(s))];K:=mem[Position(s,Minimum(s))];
 Assert(0,ForAll(mem,a->In4(a,H) and In4(K,a)) and SizeBlist(H)*SizeBlist(K)=m);
 c:=rec(X:=X,x:=x,m:=m,H:=H,K:=K,mem:=mem);
 AddDictionary(p.cache,x,c);
 return c;
end;;
Length4:=function(mem,L,H)
 local ms,i,j,f;
 ms:=Filtered(mem,a->In4(L,a) and In4(a,H));SortBy(ms,SizeBlist);
 Assert(0,ms[1]=L and Last(ms)=H);
 f:=[0];
 for i in [2..Length(ms)] do
  f[i]:=1+Maximum(f{Filtered([1..i-1],j->In4(ms[j],ms[i]))});
 od;
 return Last(f);
end;;
Stats4:=function() return rec(groups:=0,planes:=0,localOk:=0,both:=0,one:=0,full:=0,ambient:=0,
 matched:=0,eqD:=0,interval:=0,q4:=0,strict:=0,dual:=0);end;;
Local4:=function(p,n,g,st)
 local x,y,w,i;
 if g.m<>n.m or g.H<>n.H then return false;fi;
 st.localOk:=st.localOk+1;
 Assert(0,g.mem=n.mem);
 for i in [1..Length(p.lat)] do
  x:=IntersectionBlist(p.lat[i],g.x);y:=IntersectionBlist(p.dual[i],g.x);
  if In4(x,n.x) then continue;fi;
  w:=SizeBlist(x)*SizeBlist(y);
  if not In4(y,n.x) then
   Assert(0,4*w<=n.m);st.both:=st.both+1;
  else Assert(0,2*w<=n.m);st.one:=st.one+1;fi;
 od;
 return true;
end;;
Plane4:=function(p,N,G,st)
 local n,gs,ok,c,a;
 st.planes:=st.planes+1;
 n:=CD4(p,N);gs:=List(G,g->CD4(p,g));ok:=List(gs,g->Local4(p,n,g,st));
 if not ForAll(ok,x->x) then return false;fi;
 st.full:=st.full+1;c:=CD4(p,p.P);
 Assert(0,c.m=n.m);
 for a in c.mem do
  if not In4(a,n.x) then
   st.ambient:=st.ambient+1;
   Assert(0,ForAll(gs,g->not In4(a,g.x)));
  fi;
 od;
 return true;
end;;
Mark4:=function(p,M,N,ok,st)
 local m,n,c,d,D,x,y,l,j,A,L,z,hh;
 st.matched:=st.matched+1;
 m:=CD4(p,M);n:=CD4(p,N);D:=Intersection(M,N);d:=CD4(p,D);
 Assert(0,m.m=n.m and SizeBlist(m.H)=SizeBlist(n.H));
 if ok then
  Assert(0,In4(m.H,d.x) or Size(ClosureGroup(Sub4(p,m.H),N))=Size(p.P));
  if In4(m.H,d.x) then Assert(0,m.mem=n.mem);fi;
 fi;
 if m.m<>d.m then return;fi;
 st.eqD:=st.eqD+1;
 x:=Length4(m.mem,d.H,m.H);y:=Length4(n.mem,d.H,n.H);
 Assert(0,x=y);st.interval:=st.interval+1;
 if SizeBlist(m.H)=4*SizeBlist(d.H) then
  st.q4:=st.q4+1;
  if x=1 and IsElementaryAbelian(Sub4(p,d.K)) then
   st.strict:=st.strict+1;
   for hh in [m.H,n.H] do
    A:=Sub4(p,hh);L:=Sub4(p,d.H);
    Assert(0,IsNormal(A,L) and IsElementaryAbelian(A/L));
    for z in RightTransversal(A,L) do
     if not z in L then Assert(0,Index(Sub4(p,d.K),Centralizer(Sub4(p,d.K),z))=4);fi;
    od;
   od;
  fi;
 fi;
 if not ok then return;fi;
 c:=CD4(p,p.P);
 Assert(0,IntersectionBlist(m.H,n.H)=d.H);
 st.dual:=st.dual+1;
end;;
Scan4:=function(n,ids,tmax)
 local t,i,P,p,S,tt,row,N,G,st,ok,M,ms,seen;
 t:=Runtime();st:=Stats4();seen:=0;
 for i in ids do
  if Runtime()-t>tmax then break;fi;
  if IsInt(i) then P:=SmallGroup(n,i);
  else P:=DirectProduct(SmallGroup(i[1],i[2]),CyclicGroup(IsPcGroup,n/i[1]));fi;
  seen:=seen+1;
  if IsAbelian(P) or Length(AbelianInvariants(P))>5 then continue;fi;
  st.groups:=st.groups+1;p:=Polar4(P);tt:=EvTriples(P);ms:=EvKernelsToC4(P);
  if n<=64 then
   S:=AllSubgroups(P);
   Assert(0,Maximum(List(S,A->Size(A)*Size(Centralizer(P,A))))=CD4(p,P).m);
  fi;
  for row in tt[2] do
   N:=row[1];G:=tt[1]{row[2]};
   ok:=Plane4(p,N,G,st);
   for M in ms do
    if Size(ClosureGroup(M,N))=n and IdGroup(M)=IdGroup(N) then Mark4(p,M,N,ok,st);fi;
   od;
  od;
 od;
 Print("order ",n," seen ",seen,"/",Length(ids)," ",st," cpu ",Runtime()-t,"\n");
end;;

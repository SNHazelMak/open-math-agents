SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
H4Base:=function(n,ids,cap)
 local cnt,pcs,i,P,ab,tt,Ms,t,M,N,H,F,r,G,p,j,k,lab,rows,done,act,out,m;
 cnt:=[0,0,0,0,0,0,0]; rows:=[]; out:=[]; done:=Runtime();
 for i in ids do
  P:=SmallGroup(n,i); ab:=AbelianInvariants(P);
  if Length(ab)<3 or Maximum(ab)<4 or IsAbelian(P) then continue;fi;
  cnt[1]:=cnt[1]+1;
  tt:=EvTriples(P); Ms:=fail;
  for t in tt[2] do
   G:=tt[1]{t[2]};
   if Length(Set(G,AbelianInvariants))<>1 then continue;fi;
   cnt[2]:=cnt[2]+1;
   N:=t[1]; F:=DerivedSubgroup(N); r:=Size(F);
   if n/r>cap or Size(DerivedSubgroup(P))=r then continue;fi;
   cnt[3]:=cnt[3]+1;
   if Ms=fail then Ms:=EvKernelsToC4(P);fi;
   for m in [1..Length(Ms)] do
    M:=Ms[m];
    if AbelianInvariants(M)<>AbelianInvariants(N) then continue;fi;
    cnt[4]:=cnt[4]+1;
    if Size(ClosureGroup(M,N))<>n then continue;fi;
    cnt[5]:=cnt[5]+1;
    H:=DerivedSubgroup(M);
    if Size(Intersection(H,F))<>1 then continue;fi;
    cnt[6]:=cnt[6]+1;
    Assert(0,r=1 or n>=32*r*r);
    act:=Size(DerivedSubgroup(G[1]))/r;
    lab:=[n,i,r,act,Size(DerivedSubgroup(P)),IdGroup(M)[2],IdGroup(N)[2],List(G,g->IdGroup(g)[2])];
    Add(rows,lab); Add(out,[n,i,m,t[2]]);
   od;
  od;
 od;
 Print("n=",n," cnt=",cnt," ms=",Runtime()-done," ids=",Length(Set(rows,x->x[2])),"\n");
 Print("stats ",Collected(List(rows,x->x{[3,4,5]})),"\n");
 if Length(rows)<3000 then Print("examples ",Collected(rows){[1..Minimum(20,Length(Set(rows)))]},"\n");fi;
 return out;
end;;
H4Recover:=function(data)
 local P,tt,N;
 P:=SmallGroup(data[1],data[2]);tt:=EvTriples(P);N:=First(tt[2],t->t[2]=data[4])[1];
 return [P,EvKernelsToC4(P)[data[3]],N,tt[1]{data[4]}];
end;;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
UpB:=function(G,r)
  local z;
  z:=Reversed(UpperCentralSeriesOfGroup(G));
  return z[Minimum(1+r,Length(z))];
end;;
LoB:=function(G,r)
  local l;
  l:=LowerCentralSeriesOfGroup(G);
  return l[Minimum(r,Length(l))];
end;;
TestB:=function(P,cnt)
  local ns,N,B,D,M,Y,q,k,mz,nz,dz;
  ns:=NormalSubgroups(P);
  for N in Filtered(ns,n->Index(P,n) in [2,4]) do
    for B in Filtered(ns,b->IsAbelian(b) and Size(b)/Size(Intersection(b,N))=Index(P,N)) do
      for D in Filtered(ns,d->IsSubgroup(N,d) and IsSubgroup(d,Intersection(N,B)) and Index(N,d)=Index(P,N)) do
        M:=ClosureGroup(D,B);
        Y:=B; q:=0;
        while Size(Y)>1 do Y:=CommutatorSubgroup(Y,D); q:=q+1; od;
        mz:=UpB(M,q); nz:=UpB(N,q); dz:=UpB(D,q);
        cnt[1]:=cnt[1]+1;
        Assert(0,ClosureGroup(D,mz)=M and Intersection(D,mz)=dz);
        Assert(0,LoB(M,q+1)=LoB(D,q+1));
        if Size(mz)<>Size(nz) then continue; fi;
        cnt[2]:=cnt[2]+1;
        if Size(mz)<Size(M) then cnt[3]:=cnt[3]+1; fi;
        if q>=2 then cnt[4]:=cnt[4]+1; fi;
        if LoB(P,q+1)<>LoB(N,q+1) then cnt[5]:=cnt[5]+1; fi;
        Assert(0,ClosureGroup(D,nz)=N and Intersection(D,nz)=dz);
        Assert(0,LoB(N,q+1)=LoB(D,q+1));
        Assert(0,LoB(P,q+2)=LoB(N,q+2));
        Assert(0,IsSubgroup(nz,CommutatorSubgroup(B,P)));
        if Size(LoB(P,q+2))>1 then cnt[6]:=cnt[6]+1; fi;
      od;
    od;
  od;
end;;
cntB:=[0,0,0,0,0,0];; startB:=Runtime();;
for nB in [32,64,128] do
 for iB in [1..NumberSmallGroups(nB)] do
  if (nB=64 and iB mod 5<>0) or (nB=128 and iB mod 53<>0) then continue; fi;
  if Runtime()-startB>220000 then break; fi;
  pB:=SmallGroup(nB,iB);
  if not IsAbelian(pB) then TestB(pB,cntB); fi;
 od;
 Print(nB," cumulative ",cntB," ms ",Runtime()-startB,"\n");
od;
QUIT;

# Verifier: independent re-implementation of P7's filters (Sections 1, 3, 4)
# with direct |Aut I| (no census), AbelianInvariantsMultiplier and the
# EpimorphismSchurCover-based CoverData/GoodCount of P4 (not SchurExtension).
# Env: VER_M, VER_LO, VER_HI.
Read("../g15/P4_core.g");
LoadPackage("autpgrp");;
SizeScreen([400,50]);;
Hm:=function(a,b) return Product(a,x->Product(b,y->Gcd(x,y))); end;;
Lg:=x->LogInt(x,2);;
# abelian 2-group types of order 2^n with exponent >= 4, descending
ZTypes:=function(n)
  local res,rec2;
  res:=[];
  rec2:=function(rem,maxp,cur)
    local p;
    if rem=0 then Add(res,List(cur,x->2^x)); return; fi;
    for p in [1..Minimum(rem,maxp)] do rec2(rem-p,p,Concatenation(cur,[p])); od;
  end;
  rec2(n,n,[]);
  return Filtered(res,z->z[1]>=4);
end;;
# termwise embedding via counting cyclic factors of order >= 2^k
Emb:=function(a,b)
  local k;
  for k in [1..20] do
    if Number(a,x->x>=2^k)>Number(b,x->x>=2^k) then return false; fi;
  od;
  return true;
end;;
M:=Int(GAPInfo.SystemEnvironment.VER_M);;
LO:=Int(GAPInfo.SystemEnvironment.VER_LO);;
HI:=Minimum(Int(GAPInfo.SystemEnvironment.VER_HI),NrSmallGroups(2^M));;
o:=10-M;;
st:=[0,0,0,0,0,0,0,0,0];;
for i in [LO..HI] do
  I:=SmallGroup(2^M,i);
  if IsAbelian(I) then continue; fi;
  st[1]:=st[1]+1;
  w:=Reversed(SortedList(AbelianInvariants(I)));
  C:=Centre(I); c:=AbelianInvariants(C); u:=Lg(Size(C));
  fr:=fail; mul:=fail; ai:=fail; cd:=fail;
  for n in [Maximum(2,o)..7] do
    if M<=4 and n<>o then continue; fi;
    for z in ZTypes(n) do
      ee:=z[1];
      w0:=ShallowCopy(w); w0[1]:=Maximum(w0[1],ee);
      t0:=Lg(Hm(w0,z)); h:=Lg(Hm(w,z));
      if t0>u+o then continue; fi;
      if h>=n+u then continue; fi;
      if not Emb(c,Concatenation(List(w,x->List(z,y->Gcd(x,y))))) then continue; fi;
      if Length(z)=1 and w[1]<4 then continue; fi;
      st[2]:=st[2]+1;
      if t0-h>o-1 then st[3]:=st[3]+1; continue; fi;
      needphi:=false;
      if h=u+o then needphi:=true; fi;
      if Length(z)=1 and t0=u+o then
        if n=o then st[4]:=st[4]+1; continue; fi;
        needphi:=true;
      fi;
      if needphi then
        if fr=fail then fr:=Exponent(Intersection(C,FrattiniSubgroup(I))); fi;
        if fr<ee then st[5]:=st[5]+1; continue; fi;
      fi;
      if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
      if Maximum(Concatenation([1],mul))<Maximum(Concatenation([1],c)) then st[6]:=st[6]+1; continue; fi;
      if ai=fail then ai:=Size(AutomorphismGroup(I)); fi;
      Q:=ai*Size(AutomorphismGroup(AbelianGroup(z)));
      if Q>=1024*Hm(mul,z) then st[7]:=st[7]+1; continue; fi;
      if cd=fail then cd:=CoverData(I,mul); fi;
      R:=GoodCount(cd,z);
      if Q>1024*R then st[8]:=st[8]+1; continue; fi;
      st[9]:=st[9]+1;
      Print("VKEEP ",[M,i,z,w,c,mul,ai,Q,R],"\n");
    od;
  od;
od;
Print("VDONE ",[M,LO,HI,st],"\n");
QUIT;

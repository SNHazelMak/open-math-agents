SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
if not IsBound(orders) then orders:=[16,32,64,128,256]; fi;
if not IsBound(lo) then lo:=1; fi;
if not IsBound(hi) then hi:=NumberSmallGroups(256); fi;
CheckRank3:=function(n)
  local s,start,i,X,T,A,H,F,J,p,h,f,L,K,x,y,a,u,B,gens,acts,phi;
  s:=[0,0,0,0,0,0]; start:=NanosecondsSinceEpoch();
  for i in [lo..Minimum(hi,NumberSmallGroups(n))] do
    if NanosecondsSinceEpoch()-start>330000000000 then Print("resume ",n," at ",i,"\n"); break; fi;
    X:=SmallGroup(n,i); s[1]:=s[1]+1;
    if RankPGroup(X)>4 then continue; fi;
    if IsElementaryAbelian(DerivedSubgroup(X)) and NilpotencyClassOfGroup(X)<=3 then
      s[2]:=s[2]+1;
      gens:=GeneratorsOfGroup(X);
      phi:=GroupHomomorphismByImages(X,X,gens,List(gens,u->u^4));
      Assert(0,phi<>fail and ForAll(Elements(X),u->Image(phi,u)=u^4));
      if NilpotencyClassOfGroup(X)=3 then
        B:=Centre(X);
        for x in gens do
          for y in gens do
            a:=Comm(Comm(x,y),x);
            if a<>One(X) then
              s[3]:=s[3]+1;
              Assert(0,Comm(x^2,y)=a and ForAll(Elements(X),u->not Comm(u,x) in B or not u^2 in B or Comm((u*x)^2,y)=a));
            fi;
          od;
        od;
      fi;
    fi;
    A:=Filtered(MaximalSubgroups(X),g->RankPGroup(g)<=3);
    for p in Combinations(A,2) do
      H:=p[1]; F:=p[2];
      if IdGroup(H)<>IdGroup(F) then continue; fi;
      s[4]:=s[4]+1;
      if Omega(H,2,1)=Omega(F,2,1) then continue; fi;
      s[5]:=s[5]+1;
      J:=Intersection(H,F); h:=FrattiniSubgroup(H); f:=FrattiniSubgroup(F);
      Assert(0,IsSubgroup(ClosureGroup(h,CommutatorSubgroup(H,X)),FrattiniSubgroup(X)));
      Assert(0,IsSubgroup(ClosureGroup(f,CommutatorSubgroup(F,X)),FrattiniSubgroup(X)));
      if Index(J,FrattiniSubgroup(X))>=4 then
        s[6]:=s[6]+1; Assert(0,h=f and h=FrattiniSubgroup(X));
      fi;
    od;
  od;
  Print(n," [groups, power maps, active pairs, matched maximal pairs, unequal omegas, index at least four] ",s,"\n");
end;;
for n in orders do CheckRank3(n); od;
QUIT;

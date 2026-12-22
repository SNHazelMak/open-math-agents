SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckAdjH:=function(Y,s)
  local ms,t,K,J,I,OK,OJ,E,F;
  s[1]:=s[1]+1;
  ms:=MaximalSubgroups(Y);
  if Length(ms)>20 then ms:=ms{[1..12]}; fi;
  for t in Combinations(ms,2) do
    K:=t[1]; J:=t[2];
    if IdGroup(K)<>IdGroup(J) then continue; fi;
    I:=Intersection(K,J);
    s[2]:=s[2]+1;
    OK:=Omega(Centre(K),2,1); OJ:=Omega(Centre(J),2,1);
    if IsAbelian(K) then
      Assert(0,OK=OJ or Agemo(K,2,1)=Agemo(J,2,1));
      s[3]:=s[3]+1;
    elif not IsSubgroup(I,OK) or not IsSubgroup(I,OJ) then
      Assert(0,DerivedSubgroup(K)=DerivedSubgroup(J));
      s[4]:=s[4]+1;
    else
      E:=Omega(Centre(I),2,1);
      Assert(0,OK=Centralizer(E,K) and OJ=Centralizer(E,J));
      if OK<>OJ then
        s[5]:=s[5]+1;
        Assert(0,Index(Y,Centralizer(Y,E))>=4);
      fi;
    fi;
  od;
  F:=Intersection(List(Filtered(Irr(Y),q->q[1]<=4),KernelOfCharacter));
  if Size(F)>1 then
    s[6]:=s[6]+1;
    for I in Concatenation(ms,[DerivedSubgroup(Y),FrattiniSubgroup(Y)]) do
      E:=Omega(Centre(I),2,1);
      if Size(E)<=16 then Assert(0,IsSubgroup(Centralizer(Y,E),F)); fi;
      if Size(E)<=32 then Assert(0,Index(F,Centralizer(F,E))<=2); fi;
    od;
  fi;
end;;
Print("parents, isomorphic pairs, abelian, split nonabelian, distinct fixed spaces, nontrivial R4\n");
for nh in [16,32,64,128,256,512] do
  sh:=[0,0,0,0,0,0];;
  idsH:=Union([1..Minimum(8,NrSmallGroups(nh))],List([0..18],j->1+QuoInt(j*NrSmallGroups(nh),19)));;
  for ih in idsH do CheckAdjH(SmallGroup(nh,ih),sh); od;
  if nh=128 or nh=512 then CheckAdjH(ExtraspecialGroup(nh,"+"),sh); fi;
  Print(nh," ",sh,"\n");
od;
Print("adjacent done\n");

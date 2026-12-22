SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckFormula:=function(ok,label) if not ok then Error(label);fi;end;;
RunFormula:=function(n,ids)
  local seen,counts,start,i,P,X,subs,H,F,T,U,J,g,h,k,a,b,c,r,y,S,lines,L,R,els,pairs,bad,nonzero,cls;
  seen:=0; counts:=[0,0,0,0,0,0,0]; start:=Runtime(); bad:=0;
  for i in ids do
    if Runtime()-start>30000 then Print("guard before ",i,"\n");break;fi;
    P:=SmallGroup(n,i); X:=DerivedSubgroup(P); seen:=seen+1;
    if Size(X)>=4 then
      subs:=Filtered(NormalSubgroups(P),H->IsSubset(X,H) and Size(H)>=4 and RankPGroup(H)=2);
      for H in subs do
        counts[1]:=counts[1]+1; T:=FrattiniSubgroup(H);
        CheckFormula(IsSubset(T,CommutatorSubgroup(X,H)),"Lemma 9, action");
        for F in subs do
          counts[2]:=counts[2]+1; U:=Intersection(T,FrattiniSubgroup(F)); J:=Intersection(H,F);
          CheckFormula(IsSubset(U,CommutatorSubgroup(H,F)) and IsSubset(U,FrattiniSubgroup(J)),"Lemma 9, intersection");
          if AbelianInvariants(H)=[2,4] and AbelianInvariants(F)=[2,4] and IsAbelian(H) and IsAbelian(F) and Size(U)=1 then
            counts[3]:=counts[3]+1;
            CheckFormula(IsElementaryAbelian(J) and Size(J)<=4 and IsAbelian(ClosureGroup(H,F)),"Corollary 10");
            if Size(J)=4 then CheckFormula(J=ClosureGroup(T,FrattiniSubgroup(F)) and IsSubset(Centre(P),J),"W");fi;
          fi;
        od;
      od;
    fi;
    if not IsAbelian(X) or Exponent(X)<>4 then continue;fi;
    S:=FrattiniSubgroup(X);
    if not IsSubset(Centre(P),S) then continue;fi;
    counts[4]:=counts[4]+1;
    els:=Elements(P); r:=GeneratorsOfGroup(P);
    for a in els do for b in r do for c in r do
      CheckFormula(Comm(a*b,c)^2=Comm(a,c)^2*Comm(b,c)^2,"scalar form");
    od;od;od;
    for L in MaximalSubgroups(S) do
      R:=Filtered(els,a->ForAll(r,b->Comm(a,b)^2 in L));
      CheckFormula(Size(Group(R))=Length(R) and LogInt(n/Length(R),2) mod 2=0,"rank");
      counts[5]:=counts[5]+1;
    od;
    if not IsSubset(Centre(P),Omega(X,2)) then continue; fi;
    counts[6]:=counts[6]+1;
    for a in els do for b in r do
      CheckFormula((a*b)^4=a^4*b^4*Comm(b,a)^2 and (a*b)^8=a^8*b^8 and a^4 in Centre(P),"fourth/eighth powers");
      if Order(Comm(b,a))=4 then counts[7]:=counts[7]+1; fi;
    od;od;
  od;
  Print(n," groups=",seen," subgroups,pairs,unequal,forms,ranks,powers,nonzero corrections=",counts," ms=",Runtime()-start,"\n");
end;;
for n8 in [16,32,64,128,256] do
  if n8<=64 then ids8:=[1..NrSmallGroups(n8)];
  elif n8=128 then ids8:=Filtered([1..NrSmallGroups(n8)],i->i mod 7=1);
  else ids8:=Filtered([1..NrSmallGroups(n8)],i->i<=20 or i mod 121=21);fi;
  RunFormula(n8,ids8);
od;
Print("done\n");
QUIT;

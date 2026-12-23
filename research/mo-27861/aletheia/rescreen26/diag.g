Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
Diag:=function()
 local n,c0,c1,c2,p,i,P,Zc,A;
 for n in [8,16,32,64,128,27,81,243,729] do
  c0:=0; c1:=0; c2:=0; p:=3; if n mod 2=0 then p:=2; fi;
  for i in [1..NumberSmallGroups(n)] do
   P:=SmallGroup(n,i); Zc:=Center(P);
   if IsAbelian(P) or not IsElementaryAbelian(Zc) or Size(Zc)<=p or not IsSubgroup(FrattiniSubgroup(P),Zc) then continue; fi;
   c0:=c0+1; A:=AutSucc(P);
   if IsPGroup(A) and PrimePGroup(A)=p then c1:=c1+1; fi;
  od;
  Print(n," total ",NumberSmallGroups(n)," centerpref ",c0," edgePautpref ",c1,"\n");
 od;
end;
Diag();
QUIT;

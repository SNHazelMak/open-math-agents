Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
Print("GAP ",GAPInfo.Version,"\n");

# Test the final step on its own, including cases with V:M = 1.
N3last:=function(Y,V,p,A)
  local pi,Q,W,gens,central,B,b,M,k,d,J,t,z2,e,rk;
  pi:=NaturalHomomorphismByNormalSubgroup(Y,V);
  Q:=Image(pi); gens:=GeneratorsOfGroup(Y);
  W:=Filtered(A,a->ForAll(gens,y->y^-1*Image(a,y) in V));
  if p^LogInt(Length(W),p)<>Length(W) then return [1,0,0,0,0]; fi;
  W:=Group(W);
  rk:=X->Length(AbelianInvariants(X));
  B:=Intersection(V,Centre(Y)); b:=rk(B); d:=rk(Q);
  M:=Filtered(AsList(Centre(V)),v->ForAll(gens,y->Comm(v,y) in B));
  k:=Size(V)/Length(M);
  J:=Product(AbelianInvariants(Q),i->Product(AbelianInvariants(B),j->Gcd(i,j)));
  if Size(W) mod (J*k)<>0 or J<p^(d*b) then Error("inner-shear product"); fi;
  z2:=Filtered(AsList(V),v->ForAll(gens,y->Comm(v,y) in B));
  e:=rk(Y)*rk(Intersection(Omega(B,p,1),FrattiniSubgroup(Y)));
  if Size(W)<p^e*Size(V)/Length(z2) then Error("second centre"); fi;
  central:=IsAbelian(W) and ForAll(GeneratorsOfGroup(W),
    a->ForAll(gens,y->y^-1*Image(a,y) in B));
  if central then return [1,1,0,0,0]; fi;
  if Size(W)<J*Maximum(p,k) then Error("strict shear bound"); fi;
  t:=[1,1,1,0,0];
  if k=1 then t[4]:=1; fi;
  if Size(W)=J*Maximum(p,k) then t[5]:=1; fi;
  return t;
end;
N3lastRun:=function()
  local n,i,Y,V,p,A,stats,tot;
  tot:=[0,0,0,0,0];
  Print("[covers,p-group W,noncentral W,noncentral and V=M,sharp noncentral]\n");
  for n in [16,32,81] do
    stats:=[0,0,0,0,0]; p:=SmallestPrimeDivisor(n);
    for i in [1..NrSmallGroups(n)] do
      Y:=SmallGroup(n,i); A:=fail;
      for V in NormalSubgroups(Y) do
        if IsTrivial(V) or IsAbelian(Y/V) then continue; fi;
        if A=fail then A:=AsList(AutomorphismGroup(Y)); fi;
        stats:=stats+N3last(Y,V,p,A);
      od;
    od;
    Print(n," ",stats,"\n"); tot:=tot+stats;
  od;
  Print("total ",tot,"\n");
  if Minimum(tot)=0 then Error("missing sample"); fi;
end;
N3lastRun();
Print("N3 CHECK4 PASS\n");
QUIT_GAP(0);

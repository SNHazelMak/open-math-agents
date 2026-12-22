SizeScreen([4000,24]);
LoadPackage("smallgrp");
KTest := function(n)
  local i,P,F,Q,hom,Ns,Ms,N,M,G,ks,cfg,eqk,eqinv,both,tot,L,inv,kn,km;
  cfg:=0; eqk:=0; eqinv:=0; both:=0;
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    F:=FrattiniSubgroup(P);
    if Index(P,F) < 8 then continue; fi;
    L:=Filtered(NormalSubgroups(P), x->Index(P,x)=4);
    Ns:=Filtered(L, x->IsSubgroup(x,F));
    Ms:=Filtered(L, x->IsCyclic(P/x));
    for N in Ns do for M in Ms do
      if Size(ClosureGroup(M,N))<>n then continue; fi;
      if IdGroup(M)<>IdGroup(N) then continue; fi;
      cfg:=cfg+1;
      G:=Filtered(IntermediateSubgroups(P,N).subgroups, x->Index(P,x)=2);
      ks:=List(G, x->Length(ConjugacyClasses(x)));
      inv:=List(G, x->Number(x, y->y^2=One(P)));
      if Length(Set(ks))=1 then eqk:=eqk+1; Print("EQK ",n," ",i," ",ks," inv ",inv," ab ",List(G,AbelianInvariants),"\n"); fi;
      if Length(Set(inv))=1 then eqinv:=eqinv+1; fi;
    od; od;
  od;
  Print("order ",n," cfg ",cfg," eqk ",eqk," eqinv ",eqinv,"\n");
end;
KTest(64); KTest(128);
QUIT;

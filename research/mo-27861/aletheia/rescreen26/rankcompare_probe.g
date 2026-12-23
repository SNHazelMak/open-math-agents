for P in AllSmallGroups(32) do
 if not IsAbelian(P) then
  r1:=Maximum(List(Filtered(List(ConjugacyClassesSubgroups(P),Representative),
       H->IsAbelian(H) and Exponent(H)=2),H->LogInt(Size(H),2)));
  r2:=Maximum(List(Filtered(SubgroupsSolvableGroup(P,rec(consider:=ElementaryAbelianConsider)),
       H->IsAbelian(H) and Exponent(H)=2),H->LogInt(Size(H),2)));
  if r1<>r2 then Print("DIFF ",IdGroup(P)," ",r1," ",r2,"\n"); fi;
 fi;
od;
QUIT_GAP(0);

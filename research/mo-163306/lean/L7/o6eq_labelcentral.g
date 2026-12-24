# L7 screen for Lemma L (leaf_O6_plane_s1_eq draft, section 2):
# if F < J are CD members of a normal subgroup Xn of P, both normal in P,
# with [J:F] = 2, then the label [J, C_X(F)] has order 2 and is central in P.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CDMembers:=function(Xn)
  local subs,w,m;
  subs:=List(ConjugacyClassesSubgroups(Xn),Elements);
  subs:=Concatenation(subs);
  w:=List(subs,L->Size(L)*Size(Centralizer(Xn,L)));
  m:=Maximum(w);
  return Filtered(subs,L->Size(L)*Size(Centralizer(Xn,L))=m);
end;;
tested:=0;; fails:=0;; normalpairs:=0;;
for n in [32,64] do
  for i in [1..NumberSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if IsAbelian(P) then continue; fi;
    for Xn in Filtered(MaximalSubgroups(P),Xn->not IsAbelian(Xn)) do
      mem:=CDMembers(Xn);
      mem:=Filtered(mem,F->IsNormal(P,F));
      for F in mem do for J in mem do
        if IsSubgroup(J,F) and Size(J)=2*Size(F) then
          normalpairs:=normalpairs+1;
          lab:=CommutatorSubgroup(J,Centralizer(Xn,F));
          tested:=tested+1;
          if not (Size(lab)=2 and IsSubgroup(Centre(P),lab)) then
            fails:=fails+1; Print("FAIL ",[n,i]," ",Size(lab),"\n");
          fi;
        fi;
      od; od;
    od;
  od;
  Print("order ",n," done: tested ",tested," fails ",fails,"\n");
od;
Print("labelcentral: tested ",tested," fails ",fails,"\n");
QUIT;


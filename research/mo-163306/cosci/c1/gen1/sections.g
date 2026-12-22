SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
SecProbe:=function(P,M,N)
 local mk,A,B,z,r,s,n0,seen;
 mk:=function(T)
   local Z;
   Z:=Filtered(Elements(Centre(T)),z->Order(z)=2);
   return List(Z,z->T/Subgroup(T,[z]));
 end;
 A:=mk(M); B:=mk(N);
 Print("sizes ",Size(P)," ",Size(M)," lines ",Length(A)," ",Length(B)," types ",AbelianInvariants(M)," ",AbelianInvariants(N),"\n");
 seen:=0;
 for r in A do for s in B do
   if EvInv(r)=EvInv(s) and EvIso(r,s) then
       seen:=seen+1;
       Print("common ",Size(r)," ",AbelianInvariants(r)," ",List(LowerCentralSeries(r),Size),"\n");
       return;
   fi;
 od; od;
 Print("NONE\n");
end;;
if not IsBound(OnlyPairs) then
for name in ["cand_128_1621","cand_256_53064","cand_256_53089"] do
  Read(Concatenation("aletheia/r8_yes/",name,".g")); L:=Marking8();; SecProbe(L[1],L[2],L[3]);
od;
Read("aletheia/r7_yes/cand_f1_128_1617_1.g");
L:=BuildF1_128(1617,1);; SecProbe(L[1],L[2],L[3]);
Print("DONE\n");
fi;

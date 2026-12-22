CheckPair := function(G)
  local A, Ap, B, Bp, outG, outA;
  A := AutomorphismGroup(G);
  Ap := Image(IsomorphismPermGroup(A));
  B := AutomorphismGroup(Ap);
  Bp := Image(IsomorphismPermGroup(B));
  outG := Size(A) / (Size(G) / Size(Centre(G)));
  outA := Size(B) / (Size(Ap) / Size(Centre(Ap)));
  Print(IdGroup(G)," order=",Size(G)," -> ",Size(A)," -> ",Size(B),
    " |Out|/|Z|=",outG,"/",Size(Centre(G))," and ",
    outA,"/",Size(Centre(Ap)),
    " firstIso=",IsomorphismGroups(G,Ap)<>fail,
    " secondIso=",IsomorphismGroups(Ap,Bp)<>fail,
    " return=",IsomorphismGroups(G,Bp)<>fail,"\n");
end;
CheckPair(SmallGroup(12,1));
CheckPair(SmallGroup(12,5));
CheckPair(SmallGroup(48,28));
CheckPair(SmallGroup(240,90));

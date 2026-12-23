Read("independent.g");;
Read("../../../../aletheia/r9_yes/cand_Q256.g");;
Read("../../../../evolve/evaluate.g");;
RefAll:=function(P)
  local Ms,tt,M,Gs,tr,N,L,H,rows,s,mi,ni,gi,guard,i,invG;
  if not IsPcGroup(P) then P:=Image(IsomorphismPcGroup(P)); fi;
  Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
  mi:=List(Ms,EvInv); invG:=List(tt[1],EvInv);
  rows:=[];
  for tr in tt[2] do
    N:=tr[1]; Gs:=tt[1]{tr[2]}; gi:=invG{tr[2]};
    if Length(Set(gi))<>1 then continue; fi;
    ni:=EvInv(N);
    for i in [1..Length(Ms)] do
      M:=Ms[i];
      if ClosureGroup(M,N)<>P or AbelianInvariants(M)<>AbelianInvariants(N) or Size(Centre(M))<>Size(Centre(N)) then continue; fi;
      H:=RefA(M); L:=RefA(N); guard:=Length(H)=1 and Length(L)=1;
      if guard then
        Add(rows,[EvMatch(mi[i],ni),AbelianInvariants(H[1]),AbelianInvariants(L[1])]);
      else
        Add(rows,[EvMatch(mi[i],ni),Length(H),Length(L)]);
      fi;
    od;
  od;
  Print("count ",Length(rows)," all [MNmatch, H_ab,L_ab] or [MNmatch,#AmaxM,#AmaxN]: ",Collected(rows),"\n");
end;;
Print("Q256 "); RefAll(Candidate());
Print("53064 "); RefAll(Marking8()[1]);
Read("../../../../aletheia/r8_yes/cand_128_1621.g");;
Print("1621 "); RefAll(Candidate());
QUIT;

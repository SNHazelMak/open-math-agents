Read("cosci/c4/test3/max.g");;
Direct3:=function(P,M,N)
 local w,t,r,s,G;
 Assert(0,Index(P,M)=4 and Index(P,N)=4 and ClosureGroup(M,N)=P);
 w:=First(GeneratorsOfGroup(Soc2(N)),x->not x in M);
 Print("order ",Size(P)," escape ",w<>fail," kernel classes ",List([M,N],NilpotencyClassOfGroup)," B sizes ",List([M,N],X->Size(Soc2(X))),"\n");
 if w=fail or EvInv(M)<>EvInv(N) then return;fi;
 t:=EvTriples(P);r:=First(t[2],x->x[1]=N);G:=t[1]{r[2]};
 if EvIso(M,N) then s:=New3();Check3(P,M,N,G,w,s);Print("eligible ",s,"\n");fi;
end;;
for f3 in ["cosci/c1/test1/cand_cross.g","cosci/c1/test1/cand_stem.g"] do
 Read(f3);P3:=Candidate();a3:=Pcgs(P3);n3:=Length(a3);
 M3:=Subgroup(P3,a3{Difference([1..n3],[3,9])});N3:=Subgroup(P3,a3{[3..n3]});
 Print(f3," ");Direct3(P3,M3,N3);
od;
Read("cosci/c1/test3/cand_h1weak.g");;A3:=H1Data();;
Print("h1weak ");Direct3(A3.P,A3.M,A3.N);
for f3 in ["aletheia/r8_yes/cand_chain_22.g","aletheia/r8_yes/cand_chain_24.g","aletheia/r8_yes/cand_chain_42.g","aletheia/r8_yes/cand_chain_44.g",
"aletheia/r8_yes/cand_256_53089.g"] do
 Read(f3);A3:=Marking8();Print(f3," ");Direct3(A3[1],A3[2],A3[3]);
od;

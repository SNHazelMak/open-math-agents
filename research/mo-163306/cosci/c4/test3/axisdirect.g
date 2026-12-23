Read("cosci/c4/test3/graded.g");;
N3:=fail;;M3:=fail;;P3:=fail;;
for f3 in ["cosci/c1/test3/cand_axis1.g","cosci/c1/test3/cand_axis2.g"] do
 Read(f3);P3:=Candidate();Ms3:=EvKernelsToC4(P3);t3:=EvTriples(P3);
 for r3 in t3[2] do
  N3:=r3[1];if Size(DerivedSubgroup(N3))<>16 then continue;fi;
  M3:=First(Ms3,m->ClosureGroup(m,N3)=P3 and AbelianInvariants(m)=AbelianInvariants(N3) and EvIso(m,N3));
  if M3=fail then continue;fi;
  w3:=First(GeneratorsOfGroup(Soc2(N3)),x->not x in M3);s3:=New3();
  if w3<>fail then Check3(P3,M3,N3,t3[1]{r3[2]},w3,s3);fi;
  Print(f3," original marking escape ",w3<>fail," ",s3,"\n");
  break;
 od;
od;

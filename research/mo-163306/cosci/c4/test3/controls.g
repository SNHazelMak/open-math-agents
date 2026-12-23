Read("cosci/c4/test3/graded.g");;
for f3 in ["aletheia/r9_yes/cand_Q128.g","aletheia/r9_yes/cand_Q256.g","aletheia/r9_yes/cand_R53066.g",
"aletheia/r8_yes/cand_128_1621.g","aletheia/r8_yes/cand_256_53064.g"] do
 Read(f3);P3:=Candidate(); if not IsPcGroup(P3) then P3:=Image(IsomorphismPcGroup(P3));fi;
 s3:=New3();Print(f3," size ",Size(P3)," ");
 Parent3(P3,s3);
 Print(s3,"\n");
od;

SizeScreen([4000,24]);;
root := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r3_yes/";;
Read(Concatenation(root,"cand_amalgam_1024_1139.g"));;
P1 := Candidate();;
bases := ShallowCopy(AmFirst.G);;
Read(Concatenation(root,"cand_product_512.g"));;
Add(bases,Candidate());;
code := ReplacedString(StringFile(Concatenation(root,"amalgam3.g")), "IdGroup(Y)", "Size(Y)");;
Read(InputTextString(code));;
for i in [1..Length(bases)] do
  Y := bases[i];
  if Size(Y) <> 512 then Error("unexpected base order"); fi;
  ca := AmC4Kernels(Y);; cb := AmV4Kernels(Y);;
  ts := Intersection(Set(List(ca,IdGroup)),Set(List(cb,IdGroup)));
  Print("BASE ",i," rank=",RankPGroup(Y)," derived=",Size(DerivedSubgroup(Y)),
        " number of kernels=",[Length(ca),Length(cb)]," common types=",ts,"\n");
  if i <= 3 and ts <> [] and Size(DerivedSubgroup(Y)) >= 4 then
    if IsBound(AmFirst) then Unbind(AmFirst); fi;
    AmT0 := NanosecondsSinceEpoch();; AmTmax := 15*10^9;;
    s := AmSearchY(Y,1,1);
    Print("SEARCH ",i," built=",s.built," B=",s.thmB," C=",s.centralD," rank=",s.rank2,
          " sep=",s.sep," invEq=",s.invEq," capped=",s.capped," timeout=",s.timeout,
          " bigC=",s.bigC," c1=",Set(s.c1),"\n");
    if s.invEq > 0 then Print("UNRESOLVED equal vectors in base ",i,"\n"); fi;
  fi;
od;
QUIT;

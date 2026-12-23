MaxSig:=X->Collected(List(MaximalSubgroups(X),H->AbelianInvariants(H)));;
Rep:=function(name,P,M,N)
  local h,Gs,S;
  h:=NaturalHomomorphismByNormalSubgroup(P,N);
  Gs:=List(Filtered(AllSubgroups(Image(h)),U->Size(U)=2),U->PreImage(h,U));
  S:=List(Gs,MaxSig);
  Print(name," |P|=",Size(P)," dG=",List(Gs,g->Length(AbelianInvariants(g/FrattiniSubgroup(g))))," Sig equal? ",Length(Set(S))=1,"\n");
  Print("   sigs: ",S,"\n");
end;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r8_yes/cand_128_1621.g");; m:=Marking8();; Rep("cand_128_1621",m[1],m[2],m[3]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r8_yes/cand_256_53064.g");; m:=Marking8();; Rep("cand_256_53064",m[1],m[2],m[3]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r9_yes/cand_Q256.g");; m:=Marking9();; Rep("cand_Q256",m[1],m[2],m[3]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r9_yes/cand_R53066.g");; m:=Marking9();; Rep("cand_R53066",m[1],m[2],m[3]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c1/test1/cand_stem.g");; P:=Candidate();; a:=Pcgs(P);;
Rep("cand_stem",P,Subgroup(P,a{[1,2,4,5,6,7,8,10,11,12]}),Subgroup(P,a{[3..12]}));
QUIT;

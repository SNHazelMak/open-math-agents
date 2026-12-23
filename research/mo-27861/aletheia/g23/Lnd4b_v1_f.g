Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lnd4b_v1lib.g");;

# Section 5 formula: for rigid rho:D->Q and nilpotent X, successor of D x X is D x F_A(X).
VFam := function(tag,D,M,orders)
  local n,i,X,Y,e,f,P,N,s,pred,A,hp,per,piD,RD;
  piD := NaturalHomomorphismByNormalSubgroup(D,M);
  piD := piD*IsomorphismPermGroup(Image(piD));
  RD := VRel(D,M,piD,Image(piD),AutomorphismGroup(D));
  if Size(RD)<>Size(M) then Error("base not rigid"); fi;
  if Size(Intersection(M,Centre(D)))<>1 then Error("M meets Z(D)"); fi;
  A := CommutatorFactorGroup(D);
  Print(tag," rigid OK, Dab=",AbelianInvariants(D),"\n");
  for n in orders do for i in [1..NumberSmallGroups(n)] do
    X := Image(IsomorphismPermGroup(SmallGroup(n,i)));
    if not IsNilpotentGroup(X) then continue; fi;
    Y := DirectProduct(D,X); e := Embedding(Y,1); f := Embedding(Y,2);
    N := ClosureGroup(Image(e,M),Image(f));
    s := VSucc(Y,N);
    pred := Size(D)*VHomOrder(A,Centre(X))*Size(AutomorphismGroup(X));
    if Size(s.T)<>pred then Print("FAIL order ",tag,[n,i],"\n"); Error("succ order"); fi;
    hp := Intersection(s.NT,VHyp(s.T));
    if Size(hp)*Size(M)<>Size(s.NT) then Print("FAIL hyper ",tag,[n,i],"\n"); fi;
    per := Size(s.T)=Size(Y) and VPairIso(Y,N,s.T,s.NT);
    if per then Print(tag," X=",[n,i]," FIXED\n"); fi;
    if per and not (n=1 or (n=2 and Number(AbelianInvariants(D),k->k mod 2=0)=1)
         or Number(AbelianInvariants(D),k->Gcd(k,n)>1)=0) then
      Print("PREDICTION FAILURE fixed ",tag,[n,i],"\n"); fi;
  od; od;
  Print(tag," family done\n");
end;;

S4 := SymmetricGroup(4); V := Group((1,2)(3,4),(1,3)(2,4));
VFam("S4/S3",S4,V,[1..16]);
F := Group(List([2..5],j->(1,2)*(2*j-1,2*j)));
D := ClosureGroup(Group((1,3,5,7,9)(2,4,6,8,10),(1,3,5)(2,4,6)),F);
VFam("2^4:A5",D,F,[1..8]);
# non-rigid control: A4 -> C3 with V4 kernel: A4 over C3 has outer automorphism (from S4)? check flag
VFam("S3xS3/S3xS3",DirectProduct(SymmetricGroup(3),SymmetricGroup(3)),Group(()),[1..16]);
Print("END\n");
QUIT_GAP(0);



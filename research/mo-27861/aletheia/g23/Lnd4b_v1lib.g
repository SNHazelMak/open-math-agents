# Independent verifier library for Lnd4b (ver1). Right-action conventions:
# pairs (q,a) with pi(a(y)) = pi(y)^q ; Delta(x) = (pi x, y -> y^x).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

VHyp := function(G)
  local s; s := UpperCentralSeriesOfGroup(G);
  return First(s, u -> ForAll(s, v -> Size(v) <= Size(u)));
end;;

VNice := function(G)
  if IsSolvableGroup(G) then return IsomorphismPcGroup(G); fi;
  if IsPermGroup(G) then return SmallerDegreePermutationRepresentation(G); fi;
  return IsomorphismPermGroup(G);
end;;

VOnSub := function(U,a) return Image(a,U); end;;

# relative automorphisms R = {a in Aut P : pi a = pi}
VRel := function(P,N,pi,Q,A)
  local AN,hom,el;
  AN := Stabilizer(A,N,VOnSub);
  el := Elements(Q);
  hom := ActionHomomorphism(AN,el,function(q,a)
     return Image(pi,Image(a,PreImagesRepresentative(pi,q))); end);
  return Kernel(hom);
end;;

# successor; returns rec(T,NT, edge data)
VSucc := function(P,N)
  local pi,Q,A,R,ap,Y,e,f,g,d,Rim,T,H,HT,W,DNH,lhs,rhs,iso,Tn,NTn,pr;
  pi := NaturalHomomorphismByNormalSubgroup(P,N);
  pi := pi*IsomorphismPermGroup(Image(pi));
  Q := Image(pi);
  A := AutomorphismGroup(P);
  R := VRel(P,N,pi,Q,A);
  ap := IsomorphismPermGroup(A);
  Y := DirectProduct(Q,Image(ap)); e := Embedding(Y,1); f := Embedding(Y,2);
  g := GeneratorsOfGroup(P);
  if Length(g)=0 then g := [One(P)]; fi;
  d := GroupHomomorphismByImages(P,Y,g,List(g,x->
        Image(e,Image(pi,x))*Image(f,Image(ap,ConjugatorAutomorphism(P,x)))));
  if d=fail then Error("Delta not hom"); fi;
  Rim := Image(f,Image(ap,R));
  T := ClosureGroup(Image(d),Rim);
  if Size(T)<>Size(Q)*Size(R) then Error("successor order"); fi;
  pr := RestrictedMapping(Projection(Y,1),T);
  if Kernel(pr)<>Rim then Error("kernel"); fi;
  if Kernel(d)<>Intersection(N,Centre(P)) then Error("ker Delta"); fi;
  # formula (1)
  H := Intersection(N,VHyp(P));
  HT := Intersection(Rim,VHyp(T));
  W := PreImage(d,Intersection(Image(d),HT));
  if not IsSubgroup(H,W) then Error("W not in H"); fi;
  DNH := ClosureGroup(HT,Image(d,N));
  lhs := Size(Rim)/Size(HT);
  rhs := Size(N)/Size(H)*Index(H,W)*Index(Rim,DNH);
  if lhs<>rhs then Error("FORMULA (1) FAILS"); fi;
  iso := VNice(T);
  Tn := Image(iso); NTn := Image(iso,Rim);
  return rec(T:=Tn,NT:=NTn,iW:=Index(H,W),i2:=Index(Rim,DNH));
end;;

VPairIso := function(P1,N1,P2,N2)
  local iso,U,A2;
  if Size(P1)<>Size(P2) or Size(N1)<>Size(N2) then return false; fi;
  if IdGroupsAvailable(Size(P1)) and IdGroup(P1)<>IdGroup(P2) then return false; fi;
  iso := IsomorphismGroups(P1,P2);
  if iso=fail then return false; fi;
  U := Image(iso,N1);
  if U=N2 then return true; fi;
  A2 := AutomorphismGroup(P2);
  return RepresentativeAction(A2,U,N2,VOnSub)<>fail;
end;;

VHomOrder := function(A,Z)
  local a,b;
  return Product(List(AbelianInvariants(A),a->
     Product(List(AbelianInvariants(Z),b->Gcd(a,b)))));
end;;

# predictions of Lnd4b for a periodic cover (P,N); returns list of failures
VPredict := function(P,N)
  local H,phi,D,M,pi,Q,fails,K,p,e,Ab,RD,piD,AD,Hp;
  fails := [];
  H := Intersection(N,VHyp(P));
  phi := NaturalHomomorphismByNormalSubgroup(P,H);
  D := Image(phi); M := Image(phi,N);
  if Size(Intersection(M,Centre(D)))<>1 then Add(fails,"M cap Z(D)"); fi;
  if not IsNilpotentGroup(H) then Add(fails,"H nilp"); fi;
  K := First(NormalSubgroups(P),K->Size(K)*Size(H)=Size(P)
        and Size(Intersection(K,H))=1 and IsSubgroup(Centralizer(P,H),K));
  if K=fail then Add(fails,"no direct complement D x H"); fi;
  Ab := AbelianInvariants(D);
  for p in PrimeDivisors(Size(H)) do
    e := Number(Ab,n->n mod p=0);
    Hp := SylowSubgroup(H,p);
    if not (e=0 or (p=2 and e=1 and Size(Hp)=2)) then
      Add(fails,Concatenation("table p=",String(p)," e=",String(e)," |Hp|=",String(Size(Hp)))); fi;
  od;
  if Intersection(N,Centre(P))<>Centre(H) then Add(fails,"C<>Z(H)"); fi;
  if Size(Centre(N))<>Size(Centre(M))*Size(Centre(H)) then Add(fails,"Z(N) split"); fi;
  piD := NaturalHomomorphismByNormalSubgroup(D,M);
  piD := piD*IsomorphismPermGroup(Image(piD));
  AD := AutomorphismGroup(D);
  RD := VRel(D,M,piD,Image(piD),AD);
  if Size(RD)<>Size(M) then Add(fails,"rigidity"); fi;
  return rec(fails:=fails,H:=H,D:=D,M:=M,Ab:=Ab);
end;;

VSuccOrderPredicted := function(P,N)
  local H,phi,D;
  H := Intersection(N,VHyp(P));
  phi := NaturalHomomorphismByNormalSubgroup(P,H);
  D := Image(phi);
  return VHomOrder(CommutatorFactorGroup(D),Centre(H))*Size(AutomorphismGroup(H));
end;;

VScan := function(orders,bound)
  local n,i,P,N,s,s2,per,pr,cnt,found,hsz;
  cnt := 0; found := 0;
  for n in orders do
    for i in [1..NumberSmallGroups(n)] do
      P := SmallGroup(n,i);
      if not IsSolvableGroup(P) then P := Image(IsomorphismPermGroup(P)); fi;
      for N in NormalSubgroups(P) do
        cnt := cnt+1;
        s := VSucc(P,N);
        per := 0;
        if Size(s.T)=Size(P) and Size(s.NT)=Size(N) and VPairIso(P,N,s.T,s.NT) then
          per := 1;
        elif Size(s.T)<=bound then
          s2 := VSucc(s.T,s.NT);
          if Size(s2.T)=Size(P) and Size(s2.NT)=Size(N) and VPairIso(P,N,s2.T,s2.NT) then
            per := 2; fi;
        fi;
        if per>0 and Size(N)>1 then
          found := found+1;
          pr := VPredict(P,N);
          hsz := Size(Intersection(s.NT,VHyp(s.T)));
          if hsz<>VSuccOrderPredicted(P,N) then Add(pr.fails,"H+ order <> |F_A(H)|"); fi;
          Print("PERIODIC per=",per," P=",[n,i]," |N|=",Size(N)," |H|=",Size(pr.H),
            " Hid=",IdGroup(pr.H)," Dab=",pr.Ab," |M|=",Size(pr.M),
            " idx=",[s.iW,s.i2]," fails=",pr.fails,"\n");
          if Length(pr.fails)>0 then Print("PREDICTION FAILURE\n"); fi;
        fi;
      od;
    od;
    Print("done order ",n," pairs=",cnt," periodic=",found,"\n");
  od;
end;;


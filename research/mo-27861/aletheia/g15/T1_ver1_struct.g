# T1 verifier 1: independent checks of the general lemmas used in T1.
# Part A: for every noncyclic 2-group G of order 4..64 and every alpha in Zc(Aut G):
#   alpha fixes G/Phi(G) and Zc(G)[2] pointwise, alpha(x)=x f(x) with f(G) <= Zc cap Phi,
#   and Order(alpha) divides exp f(G).
# Part B: for P noncyclic 2-group of order 8..64 with Aut P a 2-group and noncyclic centre,
#   twists A in [[2],[4],[2,4],[8]], build Xg=F_A(P) independently and test:
#   Zc(Xg)=U x W, d(Xg)=d(C)+d(B), d(U)>=d(A), U[2]<=Xg' when U cyclic,
#   |Out Xg| >= |Hom(C,W)| (times 2 if A=C2), central automorphisms >= |Hom(X_ab,Zc)|/2^delta,
#   T cap Inn = Zc(Xg/Zc) in size.
SizeScreen([200,40]);;
if not IsBound(PartAOrders) then PartAOrders:=[4,8,16,32,64]; fi;
if not IsBound(AutLimit) then AutLimit:=2^14; fi;
LogT := n -> LogInt(n,2);;
HomCount := function(L,R)
  return Product(AbelianInvariants(L),a->Product(AbelianInvariants(R),b->Gcd(a,b)));
end;;
fails:=[];; nA:=0;; nB:=0;; nBaut:=0;;
for n in PartAOrders do
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    if IsCyclic(G) then continue; fi;
    AG:=AutomorphismGroup(G); CA:=Centre(AG);
    if Size(CA)<=512 then els:=Elements(CA); else els:=GeneratorsOfGroup(CA); fi;
    Ph:=FrattiniSubgroup(G); Zc:=Centre(G); Om:=Omega(Zc,2,1);
    for al in els do
      nA:=nA+1;
      if ForAny(GeneratorsOfGroup(G),x->not x^-1*Image(al,x) in Ph) then Add(fails,["Phi",n,i]); fi;
      if ForAny(GeneratorsOfGroup(Om),z->Image(al,z)<>z) then Add(fails,["Om",n,i]); fi;
      fimg:=Group(Concatenation([One(G)],List(GeneratorsOfGroup(G),x->x^-1*Image(al,x))));
      if not IsSubgroup(Intersection(Zc,Ph),fimg) then Add(fails,["fimg",n,i]); fi;
      if Exponent(fimg) mod Order(al)<>0 then Add(fails,["ord",n,i]); fi;
    od;
  od;
od;
Print("Part A alphas tested=",nA," fails=",fails,"\n");

BuildFA := function(P,B,inv)
  local Zc,iso,H,parts,M,emb,gens,src,act,acts,mu,Xg,pc;
  Zc:=Centre(P);
  iso:=IsomorphismPermGroup(B); H:=Image(iso);
  parts:=List(inv,m->Omega(Zc,2,LogT(m)));
  M:=DirectProduct(parts);
  gens:=[]; src:=[];
  for emb in [1..Length(parts)] do
    for i in GeneratorsOfGroup(parts[emb]) do
      Add(gens,Image(Embedding(M,emb),i)); Add(src,[emb,i]);
    od;
  od;
  act:=a->GroupHomomorphismByImages(M,M,gens,
        List(src,s->Image(Embedding(M,s[1]),Image(a,s[2]))));
  acts:=List(GeneratorsOfGroup(H),h->act(PreImagesRepresentative(iso,h)));
  mu:=GroupHomomorphismByImages(H,Group(acts),GeneratorsOfGroup(H),acts);
  Xg:=SemidirectProduct(H,mu,M); pc:=IsomorphismPcGroup(Xg);
  return [Image(pc),Image(pc,Image(Embedding(Xg,1))),Image(pc,Image(Embedding(Xg,2)))];
end;;

CountDelta := function(Xg)
  local Zc,d,j,J;
  Zc:=Centre(Xg); d:=0;
  for j in Set(List(Elements(Zc),Order)) do
    if j=1 then continue; fi;
    J:=ClosureGroup(DerivedSubgroup(Xg),Agemo(Xg,2,LogT(j)));
    if ForAny(Elements(Zc),x->Order(x)=j and not x^(j/2) in J) then d:=d+1; fi;
  od;
  return d;
end;;

for n in [8,16,32,64] do
  for i in [1..NrSmallGroups(n)] do
    P:=SmallGroup(n,i);
    if IsCyclic(P) or IsCyclic(Centre(P)) then continue; fi;
    B:=AutomorphismGroup(P);
    if Size(B)<>2^LogT(Size(B)) then continue; fi;
    Print("#P ",n," ",i," |B|=",Size(B),"\n");
    for inv in [[2],[4],[2,4],[8]] do
      if Maximum(inv)>Exponent(Centre(P)) then continue; fi;
      data:=BuildFA(P,B,inv); Xg:=data[1]; BH:=data[2]; M:=data[3];
      nB:=nB+1;
      Zc:=Centre(Xg); U:=Intersection(Zc,M); W:=Intersection(Zc,BH);
      C:=M/CommutatorSubgroup(M,BH);
      if Size(Zc)<>Size(U)*Size(W) then Add(fails,["UW",n,i,inv]); fi;
      if Length(AbelianInvariants(Xg))<>Length(AbelianInvariants(C))+Length(AbelianInvariants(BH)) then
        Add(fails,["dX",n,i,inv]); fi;
      if Length(AbelianInvariants(U))<Length(inv) then Add(fails,["dU",n,i,inv]); fi;
      if IsCyclic(U) and not IsCyclic(M) and
         not IsSubgroup(DerivedSubgroup(Xg),Omega(U,2,1)) then Add(fails,["U2",n,i,inv]); fi;
      if Size(Xg)<=AutLimit then
        nBaut:=nBaut+1;
        AX:=AutomorphismGroup(Xg);
        out:=Size(AX)*Size(Zc)/Size(Xg);
        lower:=HomCount(C,W); if inv=[2] then lower:=2*lower; fi;
        if out<lower then Add(fails,["out",n,i,inv,out,lower]); fi;
        Inn:=InnerAutomorphismsAutomorphismGroup(AX);
        T:=Centralizer(AX,Inn);
        if Size(AX)=2^LogT(Size(AX)) and Size(T)*2^CountDelta(Xg)<HomCount(Xg,Zc) then Add(fails,["T",n,i,inv]); fi;
        Iq:=Xg/Zc;
        if Size(Intersection(T,Inn))<>Size(Centre(Iq)) then Add(fails,["TInn",n,i,inv]); fi;
      fi;
    od;
  od;
od;
Print("Part B F_A builds=",nB," with Aut Xg computed=",nBaut," fails=",fails,"\n");
if fails=[] then Print("T1 VER1 STRUCT PASS\n"); else Print("T1 VER1 STRUCT FAIL\n"); fi;
QUIT;







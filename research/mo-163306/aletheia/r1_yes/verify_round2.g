SizeScreen([4000,24]);;
Read("derived_check.g");;

R2Overgroups := function(P, N)
  local f, Q;
  f := NaturalHomomorphismByNormalSubgroup(P,N);
  Q := Image(f);
  return List(Difference(Elements(Q),[One(Q)]), q -> PreImage(f,Subgroup(Q,[q])));
end;;

R2PowerCount := function(H, k)
  return Number(Elements(H), x -> x^(2^k) = One(H));
end;;

R2Check := function(P, counts)
  local M, N, D, G, f, k, obs, pred, pd, W, H, c, qp, Ms;
  Ms := C4Kernels(P);
  if IsEmpty(Ms) then return; fi;
  pd := DerivedSubgroup(P);
  for N in KleinKernels(P) do
    G := R2Overgroups(P,N);
    for M in Ms do
      if IdGroup(M) <> IdGroup(N) then continue; fi;
      counts[1] := counts[1]+1;
      D := Intersection(M,N);
      W := DerivedSubgroup(M);
      if W = pd then
        f := NaturalHomomorphismByNormalSubgroup(P,pd);
        k := JumpK(Image(f),Image(f,N));
        Assert(0,k <> fail);
        Assert(0,ForAll(G, H -> DerivedSubgroup(H) = pd));
        obs := SortedList(List(G, H -> R2PowerCount(Image(f,H),k)));
        c := R2PowerCount(Image(f,N),k);
        Assert(0,obs = [c,c,2*c]);
        counts[2] := counts[2]+1;
      fi;
      if Index(P,D) <> 16 then continue; fi;
      if IsSubset(Centre(P),D) then
        k := First([1..LogInt(Exponent(N),2)], j -> R2PowerCount(N,j) > R2PowerCount(D,j));
        Assert(0,k <> fail);
        obs := SortedList(List(G, H -> R2PowerCount(H,k)));
        c := R2PowerCount(N,k);
        pred := [c,c,c+2*R2PowerCount(D,k)];
        Assert(0,obs = pred);
        counts[3] := counts[3]+1;
      fi;
      if Subgroup(D,Filtered(Elements(D),x -> x^2 = One(D))) = D then
        Assert(0,IsEmpty(ComplementClassesRepresentatives(M,D)));
        counts[4] := counts[4]+1;
      fi;
      if W = DerivedSubgroup(N) then
        f := NaturalHomomorphismByNormalSubgroup(M,W);
        qp := Image(f);
        k := JumpK(qp,Image(f,D));
        Assert(0,k <> fail);
        obs := SortedList(List(G, H -> R2PowerCount(Image(f,Intersection(M,H)),k)));
        c := R2PowerCount(Image(f,D),k);
        Assert(0,obs = [c,c,2*c]);
        counts[5] := counts[5]+1;
      fi;
      if W <> pd and not IsSubset(Centre(P),D) and
         Length(Set(List(G, H -> R2PowerCount(H,1)))) = 1 then
        counts[6] := counts[6]+1;
        Print("R2 equal-c1: ",IdGroup(P)," M=",GeneratorsOfGroup(M)," N=",GeneratorsOfGroup(N)," c1=",
              List(G,H -> R2PowerCount(H,1))," Gi=",List(G,IdGroup)," derived=",Size(W),"/",Size(pd),"\n");
      fi;
    od;
  od;
end;;

SetAssertionLevel(1);;
for ord in [16,32,64,128,256] do
  R2counts := [0,0,0,0,0,0];;
  if ord <= 64 then
    for id in [1..NumberSmallGroups(ord)] do R2Check(SmallGroup(ord,id),R2counts); od;
  elif ord = 128 then
    for id in [302,306,462,463,696,1018,1077,1614,1615,1647] do
      R2Check(SmallGroup(ord,id),R2counts);
    od;
  else
    for g in [[32,22],[64,111],[128,696],[128,1018]] do
      P := DirectProduct(SmallGroup(g[1],g[2]),CyclicGroup(256/g[1]));
      R2Check(P,R2counts);
    od;
  fi;
  Print("R2 counts (pairs, B, C, D eligible, corollary 5, equal-c1 residual) ",ord,": ",R2counts,"\n");
od;

# The ordinary Frattini condition on the free group is not mod-two parity.
F := FreeGroup("a","b");; a := F.1;; b := F.2;;
S := SymmetricGroup(3);; f := GroupHomomorphismByImages(F,S,[a,b],[(1,2),(1,2,3)]);;
U := Stabilizer(S,1);; w := a^5*b^-1*a^-1*b^-1*a*b^2;;
Assert(0,IsSurjective(f) and Index(S,U)=3);
Assert(0,not Image(f,b^2) in U);
Assert(0,Image(f,a^-1*w)=Image(f,b^2));
# Try all generating assignments in S3 to check the actual canonical F2 word.
for x in Elements(S) do
  for y in Elements(S) do
    if Size(Group(x,y)) <> 6 then continue; fi;
    f := GroupHomomorphismByImages(F,S,[a,b],[x,y]);
    if not Image(f,a^-1*w) in U then
      Print("R2 F2 actual word fails ordinary Frattini: a=",x," b=",y," a^-1*w=",Image(f,a^-1*w),"\n");
    fi;
  od;
od;
Print("R2 finite checks complete\n");
QUIT;

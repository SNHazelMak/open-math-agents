# Round 12 NO, Part II screens for order 8192 (|N| = 2^11).
SizeScreen([4000,24]);
LoadPackage("smallgrp");
T0:=Runtime();
# (a) abelian types Y=N/F of order 32,64,128 with rank>=4 and a C4 quotient;
#     for each, the kernel types D/F of epimorphisms Y->C4, and whether
#     Phi(Y) meets the kernel trivially (i.e. B cap D = F).
types := function(n)
  local parts, res, pa, Y, gens, imgs, C4, homs, h, K, data, tup, ok;
  res:=[];
  for pa in Partitions(LogInt(n,2)) do
    if Length(pa)<4 or Maximum(pa)<2 then continue; fi;
    Y:=AbelianGroup(List(pa,k->2^k)); gens:=GeneratorsOfGroup(Y);
    C4:=CyclicGroup(IsPcGroup,4);
    data:=[];
    for tup in Tuples(AsList(C4),Length(gens)) do
      if not ForAll([1..Length(gens)], i-> tup[i]^(Order(gens[i]))=One(C4)) then continue; fi;
      h:=GroupHomomorphismByImages(Y,C4,gens,tup);
      if h=fail or Size(Image(h))<>4 then continue; fi;
      K:=Kernel(h);
      AddSet(data,[AbelianInvariants(K), Size(Intersection(K,FrattiniSubgroup(Y)))=1]);
    od;
    Add(res,[List(pa,k->2^k), Length(pa), data]);
  od;
  return res;
end;
for n in [32,64,128] do
  for x in types(n) do
    Print("(a) |N/F|=",n," type ",x[1]," d(N)=",x[2],
          "  [D/F type, B cap D = F?] = ",x[3],"\n");
  od;
od;
# (b) candidate F with d(F)=2 and noncyclic Phi(F) (Round 8 Cor 28 needs both),
#     orders 16, 32, 64.
for n in [16,32,64] do
  l:=Filtered([1..NrSmallGroups(n)], i-> RankPGroup(SmallGroup(n,i))=2
       and not IsCyclic(FrattiniSubgroup(SmallGroup(n,i))));
  Print("(b) order ",n,": d=2 and noncyclic Phi: ",Length(l)," ids ",
        List(l, i->[i, StructureDescription(SmallGroup(n,i))]),"\n");
od;
# (c) elementary F of order 16 or 32 count check is trivial; record d(F)>=3 groups of order 16
l:=Filtered([1..NrSmallGroups(16)], i-> RankPGroup(SmallGroup(16,i))>=3);
Print("(c) order 16 with d>=3: ", List(l,i->[i,StructureDescription(SmallGroup(16,i))]),"\n");
Print("CPU ms = ", Runtime()-T0, "\nPART2 DONE\n");
QUIT;

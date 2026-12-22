# Run in g10. Distinguish T1 alone from the conjunction used by revised check 3.
SizeScreen([160,24]);;
edges := NewDictionary([1,1],true);;
keys := [];;
input := InputTextFile("../../search/edges_le511.txt");;
while true do
  line := ReadLine(input);
  if line=fail then break; fi;
  if line[1]='#' then continue; fi;
  v := List(SplitString(Chomp(line)," "),Int);
  key := v{[1,2]};
  if KnowsDictionary(edges,key) then Error("Duplicate source"); fi;
  Add(keys,key);
  AddDictionary(edges,key,v{[3,4]});
od;
CloseStream(input);
cache := NewDictionary([1,1],true);;
InspectNode := function(key)
  local G, S, data;
  if not KnowsDictionary(cache,key) then
    G := SmallGroup(key[1],key[2]);
    S := Last(DerivedSeriesOfGroup(G));
    data := [Index(G,FittingSubgroup(G)),IsTrivial(Intersection(S,Centre(G))),Index(G,RadicalGroup(G))];
    AddDictionary(cache,key,data);
  fi;
  return LookupDictionary(cache,key);
end;;
two := Filtered(keys,k->KnowsDictionary(edges,LookupDictionary(edges,k)));;
onlyF := 0;; both := 0;; allthree := 0;; fixed := 0;;
for k in two do
  k1 := LookupDictionary(edges,k);
  a := InspectNode(k); b := InspectNode(k1); d := InspectNode(LookupDictionary(edges,k1));
  if a[1]=b[1] and b[1]=d[1] then
    onlyF := onlyF+1;
    if a[2] and b[2] then
      both := both+1;
      if a[3]=b[3] and b[3]=d[3] then
        allthree := allthree+1;
        if k=k1 then fixed := fixed+1; fi;
      fi;
    else
      Print("T1 alone extra: ", k, " -> ", k1, "\n");
    fi;
  fi;
od;
Print("[nodes, pairs, T1 only, T1+T2, T1+T2+S, fixed] ",[Length(keys),Length(two),onlyF,both,allthree,fixed],"\n");

# Direct factors of a fixed point need not be unique as embedded subgroups.
D := SymmetricGroup(5);; H := CyclicGroup(IsPermGroup,2);;
G := DirectProduct(D,H);; P := Image(Embedding(G,1));; K := Image(Embedding(G,2));;
j := GeneratorsOfGroup(K)[1];;
W := Group(List(GeneratorsOfGroup(P),u->u*j^((1-SignPerm(u))/2)));;
Print("S5 x C2: [fixed, P<>W, P~W, P.W intersection order, W direct complement to K] ",
  [IsomorphismGroups(G,Image(IsomorphismPermGroup(AutomorphismGroup(G))))<>fail,P<>W,
   IsomorphismGroups(P,W)<>fail,Size(Intersection(P,W)),
   IsNormal(G,W) and IsTrivial(Intersection(W,K)) and ClosureGroup(W,K)=G],"\n");
D := MathieuGroup(11);; H := DihedralGroup(IsPermGroup,8);; G := DirectProduct(D,H);;
Print("M11 x D8: [perfect D, R(D)=1, |D|, |Aut D|, |Aut H|, |Aut G|] ",
  [IsPerfectGroup(D),IsTrivial(RadicalGroup(D)),Size(D),Size(AutomorphismGroup(D)),
   Size(AutomorphismGroup(H)),Size(AutomorphismGroup(G))],"\n");
Print("DONE\n");
QUIT;

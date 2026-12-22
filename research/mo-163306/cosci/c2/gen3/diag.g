SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;

Names:=["size","ab","Zab","LCS","DS","exp","d","Dab","Phiab","UCS","Om1","Ago1","CDab","cc"];;

BestPair:=function(P)
 local Ms,tt,best,tr,c2,j,s,invN,m;
 Ms:=EvKernelsToC4(P);
 tt:=EvTriples(P);
 best:=fail;
 for tr in tt[2] do
  c2:=Filtered([1..Length(Ms)],j->Size(ClosureGroup(Ms[j],tr[1]))=Size(P));
  if c2=[] then continue; fi;
  invN:=EvInv(tr[1]);
  for j in c2 do
   s:=EvMatch(EvInv(Ms[j]),invN);
   if best=fail or s>best[1] then
    best:=[s,Ms[j],tr[1],List(tr[2],i->tt[1][i])];
   fi;
  od;
 od;
 return best;
end;;

Dump:=function(tag,P)
 local bp,M,N,G,D,T,V,i,a,v,act,K,t2,lines,x;
 bp:=BestPair(P);
 M:=bp[2]; N:=bp[3]; G:=bp[4]; D:=Intersection(M,N);
 Print("TAG ",tag," |P| ",Size(P)," classP ",NilpotencyClassOfGroup(P),
       " dP ",RankPGroup(P)," |D| ",Size(D),"\n");
 Print("sizes M N G ",List(Concatenation([M,N],G),Size),"\n");
 Print("class ",List(Concatenation([M,N],G),NilpotencyClassOfGroup),"\n");
 Print("|derived| ",List(Concatenation([M,N],G),X->Size(DerivedSubgroup(X))),
       " types ",List(Concatenation([M,N],G),X->AbelianInvariants(DerivedSubgroup(X))),"\n");
 Print("|Phi| ",List(Concatenation([M,N],G),X->Size(FrattiniSubgroup(X))),"\n");
 Print("|Ago| ",List(Concatenation([M,N],G),X->Size(Agemo(X,2,1))),"\n");
 Print("|Om1| ",List(Concatenation([M,N],G),X->Size(Omega(X,2,1))),"\n");
 Print("Z ",List(Concatenation([M,N],G),X->AbelianInvariants(Centre(X))),"\n");
 Print("ab ",List(Concatenation([M,N],G),AbelianInvariants),"\n");
 Print("CPM ",Size(Centralizer(P,M))," ZM ",Size(Centre(M)),
       " CPN ",Size(Centralizer(P,N))," ZN ",Size(Centre(N)),"\n");
 T:=Concatenation([M,N],G);
 V:=List(T,EvInv);
 for i in [1..14] do
  a:=List(V,x->x[i]);
  if a[1]<>a[2] or Length(Set(a{[3..5]}))>1 then
   Print("FAIL ",i," ",Names[i]," ",a,"\n");
  fi;
 od;
 # action of each G\N line on N/D: centralize or invert
 act:=[];
 for v in G do
  x:=First(GeneratorsOfGroup(v),y->not y in N);
  if x=fail then x:=First(AsList(v),y->not y in N); fi;
  Add(act,[Order(x),
           ForAll(GeneratorsOfGroup(N),g->g^-1*g^x in D),
           ForAll(GeneratorsOfGroup(N),g->g*g^x in D)]);
 od;
 Print("line action on N/D [order of a lift, centralizes, inverts] ",act,"\n");
 Print("N/D ",AbelianInvariants(N/D)," M/D ",AbelianInvariants(M/D),"\n");
 Print("d(M') ",RankPGroup(DerivedSubgroup(M))," d(N') ",RankPGroup(DerivedSubgroup(N)),
       " |J| ",Size(Intersection(DerivedSubgroup(M),DerivedSubgroup(N))),
       " |P'| ",Size(DerivedSubgroup(P)),"\n");
 Print("faithful ",not IsSubset(DerivedSubgroup(N),CommutatorSubgroup(N,P)),"\n");
 Print("C4-kernels ",List([M,N],X->Length(EvKernelsToC4(X))),
       " D is C4-kernel of N ",D in EvKernelsToC4(N),
       " of M ",D in EvKernelsToC4(M),"\n");
 Print("im(v-1) on Nab ",List(G,function(v)
   local x,hom,A;
   x:=First(GeneratorsOfGroup(v),y->not y in N);
   if x=fail then x:=First(AsList(v),y->not y in N); fi;
   hom:=NaturalHomomorphismByNormalSubgroup(N,DerivedSubgroup(N));
   A:=Image(hom);
   return [Size(A),Size(Subgroup(A,List(GeneratorsOfGroup(N),g->Image(hom,g^-1*g^x))))];
  end),"\n");
end;;

Read("cosci/c1/test1/cand_stem.g");;
Print("loaded stem\n");
Dump("STEM",Candidate());;
Read("aletheia/r8_yes/cand_256_53064.g");;
Print("loaded 53064\n");
Dump("A53064",Candidate());;
Print("visited 2\n");
QUIT;

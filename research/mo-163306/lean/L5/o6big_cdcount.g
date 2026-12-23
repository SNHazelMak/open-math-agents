SizeScreen([4000,24]);
LoadPackage("smallgrp");
bad:=0; tested:=0;
for n in [16,32,64] do
 for id in [1..NrSmallGroups(n)] do
  G:=SmallGroup(n,id);
  subs:=Concatenation(List(ConjugacyClassesSubgroups(G),Elements));
  w:=List(subs,S->Size(S)*Size(Centralizer(G,S)));
  m:=Maximum(w);
  mem:=subs{Filtered([1..Length(subs)],i->w[i]=m)};
  K:=First(mem,S->ForAll(mem,T->IsSubset(T,S)));
  H:=First(mem,S->ForAll(mem,T->IsSubset(S,T)));
  minm:=Number(mem,S->Size(S)=2*Size(K));
  idx2:=Number(mem,S->Size(S)=Size(H)/2);
  cs:=Filtered(Elements(H),c->not c in K and c^2 in K and Index(H,Centralizer(H,c))=2);
  cnt:=Length(cs)/Size(K);
  tested:=tested+1;
  if cnt<>minm or minm<>idx2 then bad:=bad+1; Print("FAIL ",[n,id,minm,idx2,cnt],"\n"); fi;
 od;
od;
Print("tested ",tested," bad ",bad,"\n");

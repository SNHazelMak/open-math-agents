Read("cosci/c4/test1/lib.g");;
Marking8:=fail;;Marking9:=fail;;
# A normal X has P-normal extremal pair. Intersect the cores of
# element centralizers; this computes m,H,K but not the entire lattice.
CorePolar4:=function(P)
 local els,cc,lat,c,i,g,d;
 els:=AsSSortedList(P);
 cc:=Set(ConjugacyClasses(P),cl->BlistList(els,AsList(Core(P,Centralizer(P,Representative(cl))))));
 lat:=[BlistList(els,els)];
 for c in cc do
  lat:=Union(lat,List(lat,x->IntersectionBlist(x,c)));
 od;
 d:=List(lat,a->BlistList(els,AsList(Centralizer(P,Subgroup(P,ListBlist(els,a))))));
 Assert(0,Set(d)=lat);
 return rec(P:=P,els:=els,lat:=lat,dual:=d,cache:=NewDictionary(lat[1],true));
end;;
CoreCheck4:=function(path)
 local d,P,M,N,G,p,r,st,ok;
 Read(path);
 if StartsWith(path,"aletheia/r8") then d:=Marking8();else d:=Marking9();fi;
 P:=d[1];M:=d[2];N:=d[3];
 Assert(0,IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2] and ClosureGroup(M,N)=P);
 G:=Filtered(MaximalSubgroups(P),g->IsSubset(g,N));Assert(0,Length(G)=3);
 p:=CorePolar4(P);st:=Stats4();ok:=Plane4(p,N,G,st);
 r:=List(Concatenation([P,Intersection(M,N),M,N],G),X->CD4(p,X));
 Print("near ",path," ",Size(P)," core-polar ",Length(p.lat)," [P D M N G...] m,H,K ",
 List(r,c->[c.m,SizeBlist(c.H),SizeBlist(c.K)])," local,one,both,full=", [st.localOk,st.one,st.both,st.full],"\n");
end;;
for f4 in ["aletheia/r8_yes/cand_128_1621.g","aletheia/r8_yes/cand_256_53064.g",
 "aletheia/r8_yes/cand_256_53089.g","aletheia/r9_yes/cand_Q128.g","aletheia/r9_yes/cand_Q256.g",
 "aletheia/r9_yes/cand_R53066.g","aletheia/r8_yes/cand_chain_22.g","aletheia/r8_yes/cand_chain_24.g",
 "aletheia/r8_yes/cand_chain_42.g","aletheia/r8_yes/cand_chain_44.g"] do CoreCheck4(f4);od;

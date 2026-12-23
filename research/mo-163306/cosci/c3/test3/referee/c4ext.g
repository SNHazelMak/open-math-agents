SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("aletheia/r9_yes/cand_R53066.g");;
orig:=Marking9();;
pi:=NaturalHomomorphismByNormalSubgroup(orig[1],LowerCentralSeries(orig[1])[3]);;
B:=Image(pi);; mb:=Image(pi,orig[2]);; nb:=Image(pi,orig[3]);;
W:=DerivedSubgroup(B);;
pg:=Pcgs(B);;
a:=pg[5];; bb:=pg[6];; x:=pg[4];; y:=pg[2]*pg[3];; t:=pg[1];;
c:=Comm(a,bb);; w:=a^2;; r:=t^2;;
# Central extensions by C4, split and several central products. Full preimages
# contain the kernel. Compare characteristic quotients by the third term.
test:=function(name,P,L,M,N)
 local MS,NS,TM,TN,YM,YN,iso,ord;
 MS:=PreImage(GroupHomomorphismByImages(M,P,GeneratorsOfGroup(M),GeneratorsOfGroup(M)));
 # M,N already subgroups of P in the constructions below.
 return 0;
end;;
run:=function(name,P,L,M,N,xx,yy)
 local TM,TN,Gs,YM,YN;
 TM:=LowerCentralSeries(M)[3];; TN:=LowerCentralSeries(N)[3];;
 YM:=M/TM;; YN:=N/TN;;
 Gs:=[ClosureGroup(N,[xx]),ClosureGroup(N,[yy]),ClosureGroup(N,[xx*yy])];
 Print(name," |P|=",Size(P)," |L|=",Size(L)," |M*|=",Size(M)," |N*|=",Size(N),
       " iso ",IsomorphismGroups(M,N)<>fail,
       " |T_M|=",Size(TM)," |T_N|=",Size(TN),
       " |Z(Y_M)|=",Size(Centre(YM))," |Z(Y_N)|=",Size(Centre(YN)),
       " G-third ",List(Gs,h->Size(LowerCentralSeries(h)[3])),"\n");
end;;
# Split: B x C4. Kernel is the second factor.
C:=CyclicGroup(4);; z:=GeneratorsOfGroup(C)[1];;
D:=DirectProduct(B,C);;
eB:=Embedding(D,1);; eC:=Embedding(D,2);;
run("split",D,Image(eC,C),ClosureGroup(Image(eB,mb),Image(eC,C)),ClosureGroup(Image(eB,nb),Image(eC,C)),Image(eB,x),Image(eB,y));
# Nonsplit central products (B x C4)/<(s, z^2)>, kernel image of C4.
for pair in [["w",w],["r",r],["c",c]] do
  s:=pair[2];
  D:=DirectProduct(B,C);;
  eB:=Embedding(D,1);; eC:=Embedding(D,2);;
  ker:=Subgroup(D,[Image(eB,s)*Image(eC,z)^2]);;
  q:=NaturalHomomorphismByNormalSubgroup(D,ker);;
  P:=Image(q);;
  L:=Image(q,Image(eC,C));;
  M:=Image(q,ClosureGroup(Image(eB,mb),Image(eC,C)));;
  N:=Image(q,ClosureGroup(Image(eB,nb),Image(eC,C)));;
  run(Concatenation("fold-",pair[1]),P,L,M,N,Image(q,Image(eB,x)),Image(q,Image(eB,y)));
od;
QUIT;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
Read("aletheia/r8_yes/build.g");;
Info1:=function(tag,P,M,N)
 local D,G,H,i,j,Z,ZP;
 D:=Intersection(M,N);
 G:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));
 H:=List(G,X->Intersection(X,M));
 Print(tag," |P| ",Size(P)," class M N ",NilpotencyClassOfGroup(M)," ",NilpotencyClassOfGroup(N),"\n");
 Print(tag," H5: EvInv H_v pairwise equal ",List([[1,2],[1,3],[2,3]],p->EvInv(H[p[1]])=EvInv(H[p[2]])),"\n");
 if Size(H[1])<=256 then Print(tag," H5: IdGroup H_v ",List(H,IdGroup)," IdGroup G_v n/a size ",Size(G[1]),"\n");
 else Print(tag," H5: H_v sizes ",List(H,Size),"\n"); fi;
 Print(tag," H5: H_v invariants ",List(H,X->[AbelianInvariants(X),AbelianInvariants(Centre(X)),List(LowerCentralSeries(X),Size),Size(Omega(X,2,1))]),"\n");
 Print(tag," H9: rank Phi(M)^ab, Phi(N)^ab ",List([M,N],X->Length(AbelianInvariants(FrattiniSubgroup(X)))),
   " Phi^ab ",List([M,N],X->AbelianInvariants(FrattiniSubgroup(X))),"\n");
 ZP:=Centre(P);
 Print(tag," H7: Z(P) ",AbelianInvariants(ZP)," Z(P)<=D ",IsSubset(D,ZP)," orders in Z(P) outside D ",Set(Filtered(AsList(ZP),x->not x in D),Order),"\n");
 Print(tag," H7: #C4-kernels M' with M'N=P and M'cap N=D ",Number(EvKernelsToC4(P),X->ClosureGroup(X,N)=P and Intersection(X,N)=D),"\n");
 Print(tag," LCS M ",List(LowerCentralSeries(M),Size)," N ",List(LowerCentralSeries(N),Size)," G ",List(G,X->List(LowerCentralSeries(X),Size)),"\n");
 Print(tag," Z M N ",AbelianInvariants(Centre(M))," ",AbelianInvariants(Centre(N)),"\n");
 return [G,H];
end;;
m:=Build8(128,1621,[[65,52,21,24],[114,17,59,26],[2,47,97,23],6]);;
r1:=Info1("A1621",m[1],m[2],m[3]);;
# H12: quotient orders
g5:=LowerCentralSeries(m[3])[5];;
Print("H12 A1621 |gamma5(N)| ",Size(g5)," normal ",IsNormal(m[1],g5)," |P/g5| ",Size(m[1])/Size(g5),"\n");
m2:=Build8(256,53064,[[250,21,25,29,6],[116,20,27,88,6],[2,138,76,27,6],36]);;
r2:=Info1("A53064",m2[1],m2[2],m2[3]);;
g5b:=LowerCentralSeries(m2[3])[5];;
Print("H12 A53064 |gamma5(N)| ",Size(g5b)," normal ",IsNormal(m2[1],g5b)," |P/g5| ",Size(m2[1])/Size(g5b),"\n");
# H5 exact on 53064 if invariants equal
H:=r2[2];;
if EvInv(H[1])=EvInv(H[2]) then Print("H5 53064 iso H1 H2 ",IsomorphismGroups(H[1],H[2])<>fail,"\n"); fi;
if EvInv(H[1])=EvInv(H[3]) then Print("H5 53064 iso H1 H3 ",IsomorphismGroups(H[1],H[3])<>fail,"\n"); fi;
# stem
Read("cosci/c1/test1/cand_stem.g");;
S:=Candidate();;
Ms:=EvKernelsToC4(S);; tt:=EvTriples(S);;
best:=fail;;
for tr in tt[2] do
 for M in Ms do
  if ClosureGroup(M,tr[1])=S and EvInv(M)=EvInv(tr[1]) then best:=[M,tr[1]]; fi;
 od;
od;
Print("stem marking found ",best<>fail,"\n");
rs:=Info1("STEM",S,best[1],best[2]);;
Gs:=rs[1];;
g3:=List(Gs,X->LowerCentralSeries(X)[3]);;
Print("stem |gamma3(G_v)| ",List(g3,Size),"\n");
odd:=First(g3,X->Size(X)=2);;
Print("H12 stem odd gamma3 normal in P ",IsNormal(S,odd)," |S/odd| ",Size(S)/2,"\n");
if IsNormal(S,odd) then
 Q1:=S/odd;; Q2:=m2[1]/g5b;;
 Print("H12 compare quotients (stem/odd vs A53064/g5): ab ",AbelianInvariants(Q1)," ",AbelianInvariants(Q2),
  " rank ",RankPGroup(Q1)," ",RankPGroup(Q2)," LCS ",List(LowerCentralSeries(Q1),Size)," ",List(LowerCentralSeries(Q2),Size),
  " Z ",AbelianInvariants(Centre(Q1))," ",AbelianInvariants(Centre(Q2)),"\n");
fi;
Print("H5 stem: H_v EvInv eq ",List([[1,2],[1,3],[2,3]],p->EvInv(rs[2][p[1]])=EvInv(rs[2][p[2]])),"\n");
Print("visited 3 candidate groups\n");
QUIT;

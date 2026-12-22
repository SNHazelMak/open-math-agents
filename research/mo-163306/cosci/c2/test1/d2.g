Read("cosci/c2/test1/rootlib.g");;
# Lemma P3 check: RtSig is computable from class sizes, element orders and the class 2-power map.
RtSigCl:=function(X)
 local cl,sz,pm,r,res,Z,C,rec1;
 cl:=ConjugacyClasses(X);sz:=List(cl,Size);
 pm:=List(cl,c->PositionProperty(cl,d->Representative(c)^2 in d));
 r:=List([1..Length(cl)],k->Sum(Filtered([1..Length(cl)],c->pm[c]=k),c->sz[c]/sz[k]));
 res:=[];
 for Z in [1..Length(cl)] do
  if IsOne(Representative(cl[Z])) or r[Z]=0 then continue;fi;
  rec1:=[Order(Representative(cl[Z])),sz[Z],r[Z],
    Collected(Concatenation(List(Filtered([1..Length(cl)],c->pm[c]=Z),c->ListWithIdenticalEntries(sz[c]/sz[Z],[sz[c],r[c]]))))];
  Append(res,ListWithIdenticalEntries(sz[Z],rec1));
 od;
 return Collected(res);
end;;
st:=Runtime();;cnt:=0;bad:=0;
for n in [16,32,64,128] do
 for i in [1..NrSmallGroups(n)] do
  if n=128 and i mod 10<>0 then continue;fi;
  Xg:=SmallGroup(n,i);cnt:=cnt+1;
  if RtSigCl(Xg)<>RtSig(Xg) then bad:=bad+1;Print("MISMATCH ",[n,i],"\n");fi;
 od;
od;
Print("P3 check visited ",cnt," groups, mismatches ",bad,", time ",Runtime()-st,"\n");
# diagnosis: which RtSig records differ
Skip1:=true;;
Read("cosci/c2/gen1/check.g");;
Diff:=function(a,b) return [Filtered(a,x->not x in b),Filtered(b,x->not x in a)]; end;;
for m1 in [A1,A2] do
 Print("A control |P|=",Size(m1[1]),": RtSig(M) minus RtSig(N), RtSig(N) minus RtSig(M):\n",Diff(RtSig(m1[2]),RtSig(m1[3])),"\n");
 Print(" inv counts M,N ",List([m1[2],m1[3]],X->Number(X,x->Order(x)<=2)),"  |Z|,|Z2| ",List([m1[2],m1[3]],X->List(UpperCentralSeries(X),Size)),"\n");
od;
G1:=OurG(B1);;
Print("B control: G1 vs G2 ",Diff(RtSig(G1[1]),RtSig(G1[2])),"\nG1 vs G3 ",Diff(RtSig(G1[1]),RtSig(G1[3])),"\n");

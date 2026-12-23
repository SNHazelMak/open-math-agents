Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([2000,1000]);;

# Basis 1,s,...,s^(k-1); L is indexed by degree plus one.
L2form:=function(k,m,bit)
  local L,B,i,j,value;
  L:=List([1..k],i->0);
  if m>0 then L[2*m]:=1; fi;
  if m>1 then L[2*m-2]:=bit; fi;
  value:=function(i,j)
    local n;
    n:=i+j-1;
    if n>k then return 0; fi;
    if i=1 then return L[n]; fi;
    return Sum([0..k-n],t->Binomial(i+t-2,t)*L[n+t]) mod 2;
  end;
  for i in Reversed([1..QuoInt(k+1,2)]) do L[2*i-1]:=value(i,i); od;
  B:=List([1..k],i->List([1..k],j->value(i,j)));
  if RankMat(B*One(GF(2)))<>2*m or B<>TransposedMat(B) or
     ForAny([1..k],i->B[i][i]<>0) then Error("form"); fi;
  return B;
end;;

L2pc:=function(d,k,m,bit,delta)
  local f,g,col,B,i,j,z;
  B:=L2form(k,m,bit);
  f:=FreeGroup(IsSyllableWordsFamily,k+2);
  g:=GeneratorsOfGroup(f);
  z:=g[k+2];
  col:=SingleCollector(f,Concatenation([2^d],List([1..k+1],i->2)));
  SetPower(col,1,z);
  for i in [1..k] do
    if i>1 and B[i-1][i]=1 then SetPower(col,i+1,z); fi;
    if i<k then SetConjugate(col,i+1,1,g[i+1]*g[i+2]);
    elif delta=1 then SetConjugate(col,i+1,1,g[i+1]*z); fi;
    for j in [1..i-1] do
      if B[i][j]=1 then SetConjugate(col,i+1,j+1,g[i+1]*z); fi;
    od;
  od;
  return RefinedPcGroup(GroupByRws(col));
end;;

L2test:=function(d,k)
  local m,bit,delta,par,P,A,gain,pc,s,n,Z,W,c,seen,records,expF;
  seen:=[];
  records:=[];
  for m in [0..QuoInt(k,2)] do
    for bit in [0..Minimum(1,Maximum(0,m-1))] do
      for delta in [0..Minimum(1,k-2*m)] do
        par:=[d,k,m,bit,delta];
        P:=L2pc(d,k,m,bit,delta);
        s:=PCentralSeries(P,2);
        n:=Size(P);
        if n<>2^(d+k+1) or Length(s)<>d+2 or Size(s[d+1])<>2 then Error("order/series ",par); fi;
        gain:=k-1-Maximum(0,m-2);
        if k=2*m then gain:=gain-1; fi;
        A:=AutSucc(P);
        if Size(A)<>n*2^gain then Error("gain ",par," got ",Size(A)); fi;
        c:=NilpotencyClassOfGroup(P);
        Z:=AbelianInvariants(Centre(P));
        W:=AbelianInvariants(Centre(A));
        expF:=Exponent(Intersection(Centre(A),FrattiniSubgroup(A)));
        pc:=CodePcGroup(P);
        Print("PC ",par," ",[n,Size(A),gain,c,Z,W,AbelianInvariants(A),expF]," ",pc,"\n");
        if gain<=0 then
          if Size(AutomorphismGroup(A))<>64*n then Error("second gain ",par); fi;
          Print("HIT ",par," ",[n,Size(A),Size(AutomorphismGroup(A))],"\n");
        fi;
        if ForAny(seen,Q->IsomorphismGroups(P,Q)<>fail) then Error("duplicate ",par); fi;
        Add(seen,P);
        Add(records,[n,Size(A),gain,c,Z,W]);
      od;
    od;
  od;
  if Length(seen)<>Maximum(3,2*k-2) then Error("count"); fi;
  return records;
end;;

L2all:=[];;
for k in [2,3,4,5] do
  for d in [Maximum(k+1,9-k)..12-k] do Append(L2all,L2test(d,k)); od;
od;
Print("TOTAL ",Length(L2all)," GAINS ",Collected(List(L2all,r->r[3])),"\n");
L2target:=Filtered(L2all,r->r[1]>=4096 and Maximum(r[5])>2 and
          (Length(r[5])>1 or r[4]>=3) and Maximum(r[5])=Maximum(r[6]));;
Print("TARGET ",Length(L2target)," ",Collected(List(L2target,r->[r[1],r[3]])),"\n");
Print("MIXED ",Length(Filtered(L2target,r->2 in r[5])),"\n");
for k in [6,7,8] do
  P:=L2pc(k+1,k,QuoInt(k,2),1,0);
  g:=k-1-Maximum(0,QuoInt(k,2)-2);
  if k mod 2=0 then g:=g-1; fi;
  if Size(AutomorphismGroup(P))<>Size(P)*2^g then Error("higher gain"); fi;
  Print("HIGH ",[k,Size(P),Size(AutomorphismGroup(P)),g],"\n");
od;
Print("PC CHECK PASS\n");
QUIT_GAP(0);

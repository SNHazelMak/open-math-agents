Read("Lp5c_check.g");;
EA15:=function(P,id)
  local Ms,M,A;
  Ms:=Filtered(NormalSubgroups(P),M->IsElementaryAbelian(M) and IsCyclic(P/M));
  Print("SEED ",id," cyclic quotient kernels ",List(Ms,Size),"\n");
end;;
for pair15 in [[256,328],[256,330],[512,871],[512,1714]] do
  EA15(SmallGroup(pair15[1],pair15[2]),pair15);
od;
Test15:=function(k,N,s)
  local f,g,C,j,P,Y,K,r,H,a;
  f:=FreeGroup(IsSyllableWordsFamily,k+1);
  g:=GeneratorsOfGroup(f);
  C:=SingleCollector(f,Concatenation([N],List([1..k],i->2)));
  if s=1 then SetPower(C,1,g[k+1]); fi;
  for j in [2..k] do SetConjugate(C,j,1,g[j]*g[j+1]); od;
  P:=RefinedPcGroup(GroupByRws(C));
  Y:=AutSucc(P);
  H:=N*2^(2*k-2);
  if k=N then H:=H/2; fi;
  if not IsPGroup(Y) or not Size(Y) in [H,2*H] then ScreenFail("stabilizer index"); fi;
  if k>N/2+1 and Size(Y)<>H then ScreenFail("uniqueness"); fi;
  if k=N and N>=8 and RankPGroup(Y)<4 then ScreenFail("rank dY full"); fi;
  if k<N and N>=8 and RankPGroup(Y)<3 then ScreenFail("rank dY short"); fi;
  if N<=8 and k<8 then a:=Rank5(Y,2,k+1); else a:="not computed"; fi;
  Print("TOP ",[k,N,s]," ",Data5(P,k)," |A|=",Size(Y)," index=",Size(Y)/H," d(A)=",RankPGroup(Y)," min(a(A),k+1)=",a,"\n");
end;;
for pair15 in [[3,4],[4,4],[5,8],[6,8],[7,8],[9,16],[10,16]] do
  for s15 in [0,1] do Test15(pair15[1],pair15[2],s15); od;
od;
ScreenPass();

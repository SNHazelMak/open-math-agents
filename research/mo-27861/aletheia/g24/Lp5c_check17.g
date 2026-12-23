Read("Lp5c_check.g");;
Max17:=function(P,id)
  local rank,classes,N,ms,M,Q,c;
  rank:=Rank5(P,2,infinity);
  classes:=Filtered(ConjugacyClassesSubgroups(P),c->Size(Representative(c))=2^rank and IsElementaryAbelian(Representative(c)));
  ms:=[];
  for c in classes do
    M:=Representative(c);
    N:=NormalClosure(P,M);
    Q:=P/N;
    Add(ms,[Size(c),Size(N),Size(DerivedSubgroup(N)),SafeId(Q),Index(M,Intersection(M,FrattiniSubgroup(P)))]);
  od;
  if IsEmpty(ms) then ScreenFail("maxima"); fi;
  Print("MAX ",id," ",ms,"\n");
end;;
for pair17 in [[256,328],[256,330],[512,871],[512,1714]] do
  Max17(SmallGroup(pair17[1],pair17[2]),pair17);
od;
X17:=AutSucc(SmallGroup(256,328));;
Y17:=AutSucc(SmallGroup(256,330));;
f17:=IsomorphismGroups(X17,Y17);;
if f17=fail then
  Print("AUTOMORPHISM GROUPS NONISOMORPHIC\n");
else
  if not IsBijective(f17) then ScreenFail("Aut isomorphism"); fi;
  Print("AUTOMORPHISM GROUPS ISOMORPHIC ",List(GeneratorsOfGroup(X17),g->Image(f17,g)),"\n");
fi;
ScreenPass();

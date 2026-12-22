SizeScreen([4000,24]);;
Read("amalgam.g");;
Read("../../evolve/evaluate.g");;
Sample512 := function(i)
  local st,r,j,a,cs,ev,gi,cl,rank;
  Unbind(AmFirst);
  st := AmSearchY(SmallGroup(128,i),2,2);
  if not IsBound(AmFirst) then
    Print("BASE ",i," no build; ",st,"\n");
    return;
  fi;
  r:=AmFirst;
  j:=DerivedSubgroup(r.N);
  a:=Size(r.P)/Number(Elements(r.P),p->ForAll(GeneratorsOfGroup(r.N),n->Comm(n,p) in j));
  cs:=List(r.G,H->List([1..LogInt(Exponent(r.P),2)],k->Number(Elements(H),x->x^(2^k)=One(H))));
  cl:=NilpotencyClassOfGroup(r.P); rank:=Length(AbelianInvariants(r.P));
  gi := List(r.G,IdGroup);
  ev := EvEvaluate(r.P);
  Print("BASE ",i," size=",Size(r.P)," N/M'=",Size(j)," P'=",Size(DerivedSubgroup(r.P)),
    " central D=",IsSubset(Centre(r.P),r.D)," action=",a," class=",cl," rank=",rank,
    " Gi=",gi," c=",cs," evaluator=",ev," sample built=",st.built,
    " invariant match=",st.invEq," cap=",st.capped,"\n");
end;;
for i in [1044,1045,1076,1647] do
  if Runtime()>240000 then break; fi;
  Sample512(i);
od;
QUIT;

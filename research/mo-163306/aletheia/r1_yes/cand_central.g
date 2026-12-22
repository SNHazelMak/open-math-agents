# Case 2 with M,N both C_(2^(e+1)) x C_(2^(e+2)).
# This construction is ruled out by the power-count obstruction in review_1.md.
CentralBuild := function(e)
  local F,gens,t,a,b,d,c,R,H,h,P,g;
  F:=FreeGroup("t","a","b","d","c"); gens:=GeneratorsOfGroup(F);
  t:=gens[1]; a:=gens[2]; b:=gens[3]; d:=gens[4]; c:=gens[5];
  R:=[d^(2^e),c^(2^(e+1)),t^4*d^-1,a^2*d^-1,b^2*c^-1,
      Comm(a,b),Comm(t,a)*d^(-2^(e-1)),Comm(t,b)*c^(-2^e),
      Comm(d,c)];
  Append(R,List([t,a,b],g->Comm(d,g)));
  Append(R,List([t,a,b],g->Comm(c,g)));
  H:=F/R; h:=EpimorphismPGroup(H,2,e+3); P:=Image(h);
  g:=List(GeneratorsOfGroup(H),u->Image(h,u));
  return [P,Subgroup(P,g{[2,3,4,5]}),Subgroup(P,g{[1,4,5]})];
end;

Candidate := function()
  return CentralBuild(2)[1];
end;

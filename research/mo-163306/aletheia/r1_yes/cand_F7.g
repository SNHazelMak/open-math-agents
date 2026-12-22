# F7: retain chosen dimensions of the fixed and irreducible summands
# in the last lower exponent-2 central layer of a symmetric presentation.
F7Base := function(m,k,mode)
  local F,gens,t,a,b,s,S,R,Q,h,P,f,E,Eold,x,W1,W2;
  F:=FreeGroup("t","a","b"); gens:=GeneratorsOfGroup(F);
  t:=gens[1]; a:=gens[2]; b:=gens[3];
  s:=GroupHomomorphismByImages(F,F,gens,[t,b,(a*b)^-1]);
  S:=w->[w,Image(s,w),Image(s,Image(s,w))];
  R:=Concatenation([t^(2^m)],S(a^(2^k)));
  if mode="a" then Append(R,S(Comm(a,b)^2));
  elif mode="t" then Append(R,S(Comm(a,t)^2));
  elif mode="flat" then Append(R,S(Comm(a,t))); fi;
  Q:=F/R; h:=EpimorphismPGroup(Q,2,3); P:=Image(h);
  f:=List(GeneratorsOfGroup(Q),g->Image(h,g));
  s:=GroupHomomorphismByImagesNC(P,P,f,[f[1],f[3],(f[2]*f[3])^-1]);
  E:=P;
  for x in [1..2] do
    Eold:=E;
    E:=ClosureGroup(CommutatorSubgroup(Eold,P),Agemo(Eold,2,1));
  od;
  W1:=Subgroup(P,List(Pcgs(E),x->x*Image(s,x)*Image(s,Image(s,x))));
  W2:=Subgroup(P,List(Pcgs(E),x->x^-1*Image(s,x)));
  return [P,f,s,W1,W2];
end;

F7Quotient := function(base,seed,keep1,keep2)
  local P,f,s,W1,W2,U,rt,H,h,t,N,U1,U2,x;
  P:=base[1]; f:=base[2]; s:=base[3]; W1:=base[4]; W2:=base[5];
  if keep1>LogInt(Size(W1),2) or keep2>LogInt(Size(W2),4) then return fail; fi;
  rt:=RandomSource(IsMersenneTwister,seed);
  U1:=TrivialSubgroup(P);
  while 2^keep1*Size(U1)<Size(W1) do
    x:=Random(rt,W1);
    U1:=ClosureGroup(U1,x);
  od;
  U2:=TrivialSubgroup(P);
  while 4^keep2*Size(U2)<Size(W2) do
    x:=Random(rt,W2);
    U2:=ClosureGroup(ClosureGroup(U2,x),Image(s,x));
  od;
  U:=ClosureGroup(U1,U2);
  h:=NaturalHomomorphismByNormalSubgroup(P,U); H:=Image(h);
  t:=Image(h,f[1]); N:=ClosureGroup(FrattiniSubgroup(H),t);
  return [H,N];
end;

Candidate := function()
  return F7Quotient(F7Base(2,2,"a"),11,1,0)[1];
end;

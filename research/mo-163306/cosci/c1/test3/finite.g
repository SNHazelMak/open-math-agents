SizeScreen([4000,24]);;
OnlyFunctions:=true;;
Read("cosci/c1/gen1/probe.g");;
Deg2CoreH:=X->Intersection(List(Filtered(Irr(X),chi->chi[1]<=2),KernelOfCharacter));;
FiniteCheckH:=function(P,s)
  local cls,n,x,Y,W,C,H,D,I,K,M,L,T,m,z,a;
  s[1]:=s[1]+1;
  cls:=ConjugacyClasses(P);
  n:=Maximum(List(cls,Size));
  x:=Representative(First(cls,c->Size(c)=n));
  Y:=RightTransversal(P,Centralizer(P,x));
  W:=Intersection(List(Y,y->Centralizer(P,y)));
  C:=Subgroup(P,List(Y,y->Comm(x,y)));
  Assert(0,IsNormal(P,C) and IsSubgroup(C,CommutatorSubgroup(W,P)));
  Assert(0,Index(P,W)<=n^n and Index(C,Centre(C))<=n^n);
  if Size(C)>1 then s[2]:=s[2]+1; fi;
  I:=Irr(P); m:=Maximum(List(I,chi->chi[1]));
  Assert(0,Length(cls)*m^2>=Size(P));
  a:=Log2Int(2*m^2);
  Assert(0,Sum(Filtered(cls,c->Size(c)<=2^a),Size)*2*m^2>=Size(P));
  D:=DerivedSubgroup(P);
  H:=D;
  for z in I do
    if Size(H)=1 then break; fi;
    if not IsSubgroup(KernelOfCharacter(z),H) then
      H:=Intersection(H,KernelOfCharacter(z));
      s[3]:=s[3]+1;
    fi;
  od;
  Assert(0,Size(H)=1);
  if ForAny(I,chi->chi[1]=4) then return; fi;
  K:=Deg2CoreH(P);
  M:=MaximalSubgroups(P);
  if Length(M)>35 then M:=M{[1..4]}; fi;
  for L in M do
    Assert(0,Deg2CoreH(L)=K);
    s[4]:=s[4]+1;
    if DerivedSubgroup(L)=K then
      Assert(0,not ForAny(CharacterDegrees(L),q->q[1]=2));
      if Length(AbelianInvariants(L))>5 then continue; fi;
      for T in EvKernelsToC4(L) do
        Assert(0,DerivedSubgroup(T)=K);
        s[5]:=s[5]+1;
      od;
    fi;
  od;
end;;
Print("parents, nontrivial commutator images, detecting steps, no-4 maximal tests, no-2 cyclic tests\n");
for nnH in [16,32,64,128,256,512] do
  sh:=[0,0,0,0,0];;
  idsH:=Union([1..Minimum(7,NrSmallGroups(nnH))],List([0..13],j->1+QuoInt(j*NrSmallGroups(nnH),14)));;
  for idH in idsH do FiniteCheckH(SmallGroup(nnH,idH),sh); od;
  Print(nnH," ",sh,"\n");
od;
Print("finite checks done\n");

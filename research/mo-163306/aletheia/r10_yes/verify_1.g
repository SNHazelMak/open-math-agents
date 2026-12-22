SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
VC := CyclicGroup(IsPcGroup,4);; vc := MinimalGeneratingSet(VC)[1];;
VV := ElementaryAbelianGroup(IsPcGroup,4);; vv := MinimalGeneratingSet(VV);;

VerifyMarked := function(P,a,b,u,wi,counts)
  local g,phi,nu,s,M,N,D,over,ab,X,maps,fixed,w;
  g := [a,b,u];
  phi := GroupHomomorphismByImages(P,VC,g,[vc^2,One(VC),vc]);
  nu := GroupHomomorphismByImages(P,VV,g,[vv[1],vv[2],One(VV)]);
  if phi=fail or nu=fail then return; fi;
  w := [One(P),a^2,Comm(a,b),a^4,a^2*b^2,Comm(a,u)][wi];
  s := GroupHomomorphismByImages(P,P,g,[b,(a*b)^-1,u*w]);
  if s=fail or not IsBijective(s) then Error("transporter"); fi;
  M := Kernel(phi); N := Kernel(nu); D := Intersection(M,N);
  over := List([a,b,a*b],x->ClosureGroup(N,x));
  if Image(s,N)<>N or Length(Set(over))<>3 or List(over,H->Image(s,H))<>over{[2,3,1]}
     or Length(Set(over,IdGroup))<>1 then Error("L1"); fi;
  if ClosureGroup(M,N)<>P or Index(P,D)<>16 or AbelianInvariants(P/D)<>[2,2,4] then Error("L2"); fi;
  ab := NaturalHomomorphismByNormalSubgroup(P,DerivedSubgroup(P));
  X := AbelianInvariants(Group(Image(ab,a),Image(ab,b)));
  if Length(X)<>2 or X[1]<>X[2] then Error("L3"); fi;
  if Image(s,D)<>D then Error("L4"); fi;
  maps := List(Cartesian([0,2],[0,2]),t->GroupHomomorphismByImages(P,VC,g,[vc^t[1],vc^t[2],vc]));
  if fail in maps then Error("L5 maps"); fi;
  fixed := Filtered(List(maps,Kernel),H->Image(s,H)=H);
  if fixed<>[Kernel(maps[1])] or M in fixed or (IsAbelian(D) and IdGroup(M)=IdGroup(N)) then Error("L5"); fi;
  counts[wi] := counts[wi]+1;
  if Order(a)=2 and Order(b)=2 and Comm(a,b)=One(P) and w=One(P) and Comm(a,u)=One(P)
     and Comm(b,u)=One(P) then counts[7] := counts[7]+1; fi;
end;;

# One generating triple per Aut(P)-orbit. Transport a,b first, then use
# the pointwise stabilizer of (a,b) to search for the prescribed image of u.
VerifyGroup := function(P,counts)
  local A,E,H,K,J,Ph,oa,ob,ou,i,j,k,a,b,u,r,t,c,ws,w,notA,notAB;
  if Length(AbelianInvariants(P))<>3 or Maximum(AbelianInvariants(P))<4 or Length(PCentralSeries(P,2))>5 then return; fi;
  A := AutomorphismGroup(P);
  if Size(A) mod 3<>0 then return; fi;
  E := Elements(P); Ph := FrattiniSubgroup(P);
  H := Action(A,E,function(z,h) return Image(h,z); end);
  for oa in Orbits(H,[1..Size(P)]) do
    i := oa[1]; a := E[i]; if a in Ph then continue; fi;
    K := Stabilizer(H,i); notA := ClosureGroup(Ph,a);
    for ob in Orbits(K,oa) do
      j := ob[1]; b := E[j]; if b in notA then continue; fi;
      c := Position(E,(a*b)^-1);
      r := RepresentativeAction(H,i,j);
      t := RepresentativeAction(K,j,c^(r^-1));
      if t=fail then continue; fi;
      t := t*r; J := Stabilizer(K,j); notAB := ClosureGroup(notA,b);
      for ou in Orbits(J,[1..Size(P)]) do
        k := ou[1]; u := E[k]; if u in notAB then continue; fi;
        ws := [One(P),a^2,Comm(a,b),a^4,a^2*b^2,Comm(a,u)];
        for w in [1..6] do
          if Position(E,u*ws[w])^(t^-1) in ou then VerifyMarked(P,a,b,u,w,counts); fi;
        od;
      od;
    od;
  od;
end;;
VerifyRange := function(n,lo,hi)
  local i,start,counts;
  start := Runtime(); counts := [0,0,0,0,0,0,0];
  for i in [lo..hi] do
    if Runtime()-start>390000 then Print("Incomplete: resume at ",n,",",i,"\n"); return; fi;
    VerifyGroup(SmallGroup(n,i),counts);
    if i mod 500=0 then Print(n," to ",i," counts ",counts," ms ",Runtime()-start,"\n"); fi;
  od;
  Print(n," ids ",lo," through ",i," counts ",counts," ms ",Runtime()-start,"\n");
end;;
# For order 256 run separate processes, e.g. VRanges:=[[256,1,1200]];; Read("verify_1.g");
if not IsBound(VRanges) then VRanges := List([16,32,64,128],n->[n,1,NrSmallGroups(n)]); fi;
for vr in VRanges do CallFuncList(VerifyRange,vr); od;
QUIT;

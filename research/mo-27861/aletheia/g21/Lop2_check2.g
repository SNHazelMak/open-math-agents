Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([240,10000]);
# For every nonabelian input with S <= Phi, compute cocycle dimension from
# the commuting-generator and order-p relations of the Frattini quotient.
Lop2module:=function(P,p)
 local F,K,S,d,k,r,gs,b,M,N,i,j,L,H,R,mat,z,h,c,q,J;
 F:=FrattiniSubgroup(P); S:=Omega(Centre(P),p,1);
 if not IsSubgroup(F,S) then return fail; fi;
 gs:=MinimalGeneratingSet(P); d:=Length(gs);
 K:=Omega(Centre(F),p,1); b:=Pcgs(K); k:=Length(b);
 r:=LogInt(Size(S),p); q:=GF(p); J:=IdentityMat(k,q);
 M:=List(gs,x->List(b,y->ExponentsOfPcElement(b,y^x)*One(q))-J);
 N:=List(M,x->x^(p-1));
 L:=[];
 for i in [1..d] do
  R:=NullMat(k,k*d,q); R{[1..k]}{[(i-1)*k+1..i*k]}:=TransposedMat(N[i]);
  Append(L,R);
  for j in [i+1..d] do
   R:=NullMat(k,k*d,q);
   R{[1..k]}{[(i-1)*k+1..i*k]}:=TransposedMat(M[j]);
   R{[1..k]}{[(j-1)*k+1..j*k]}:=-TransposedMat(M[i]);
   Append(L,R);
  od;
 od;
 z:=d*k-RankMat(L); h:=z-k+r; c:=NilpotencyClassOfGroup(P);
 if h<0 or k<r+(r-h)*(p^d-1) or (h<r and c<=p) or (h<=r and c<p) then Error("rank loss bound"); fi;
 if h<=r then
  # Check the necessity of a nonzero product of p-1 differences.
  H:=[J];
  for i in [1..p-1] do
   H:=Filtered(List(Cartesian(H,M),a->a[1]*a[2]),a->not IsZero(a));
  od;
  if Length(H)=0 then Error("short module"); fi;
 fi;
 if c=2 and r>=2 and d*r<=d+r then
  if d<>2 or r<>2 then Error("parameters"); fi;
  # In this case Omega_1(P) is a subgroup (odd p, class two).
  H:=Omega(P,p,1);
  if IsAbelian(H) and Size(H)>p^3 then Error("exceptional rank"); fi;
  if Size(H)>p^4 then Error("exceptional Omega size"); fi;
 fi;
 return [d,r,k,h,c];
end;
Lop2modules:=function(p,n,lo,hi)
 local i,P,R,ct,cl,tie,drop,exc;
 ct:=0; cl:=0; tie:=0; drop:=0; exc:=0;
 for i in [lo..hi] do
  P:=SmallGroup(p^n,i);
  if IsAbelian(P) then continue; fi;
  R:=Lop2module(P,p);
  if R=fail then continue; fi;
  ct:=ct+1;
  if R[5]=2 then
   cl:=cl+1;
   if R[1]=2 and R[2]=2 then exc:=exc+1; fi;
  fi;
  if R[4]=R[2] then tie:=tie+1; fi;
  if R[4]<R[2] then drop:=drop+1; fi;
 od;
 Print("MODULE ",[p,n,lo,hi]," tested=",ct," class2=",cl," exceptional=",exc," h=r=",tie," h<r=",drop," runtime=",Runtime(),"\n");
end;
if not IsBound(Lop2library) then
 for j in [1..5] do Lop2modules(5,j,1,NrSmallGroups(5^j)); od;
 for j in [1..6] do Lop2modules(3,j,1,NrSmallGroups(3^j)); od;
 for j in [0..QuoInt(NrSmallGroups(2187)-1,500)] do
  Lop2modules(3,7,1+500*j,Minimum(500*j+500,NrSmallGroups(2187)));
 od;
 Print("COMPLETE\n");
 QUIT_GAP(0);
fi;

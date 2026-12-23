LOC2_LIBRARY_MODE:=true;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Loc2_check1.g");;

WeylAction:=function(a,c,d)
  local B,T,def,q,k,u,v,sl,i,j;
  B:=SatoBrackets();
  T:=List([1..38],i->ZeroV(38));
  T[1]:=c*EVec(38,2); T[2]:=a*c*EVec(38,1);
  T[3]:=d*EVec(38,4); T[4]:=a*d*EVec(38,3);
  def:=[
    [5,1,2],[6,1,3],[7,1,4],[8,2,4],
    [9,1,6],[10,1,7],[11,1,8],[12,2,8],
    [13,3,6],[14,3,7],[15,3,8],[16,4,8],
    [17,1,9],[18,1,10],[19,1,11],[20,1,12],[21,2,12],
    [22,1,17],[23,1,18],[24,1,19],[25,1,20],[26,1,21],[27,2,21],
    [28,3,17],[29,3,18],[30,3,19],[31,3,20],[32,3,21],[33,4,21],
    [34,1,29],[35,1,30],[36,1,31],[37,1,32],[38,1,33]
  ];
  for q in def do
    k:=q[1]; u:=q[2]; v:=q[3];
    T[k]:=BrV(B,T[u],T[v]);
  od;
  sl:=IdentityMat(3);
  sl[1]:=-EVec(3,1); sl[2]:=a*EVec(3,3); sl[3]:=a*EVec(3,2);
  return Concatenation(
    List([1..3],i->Concatenation(sl[i],ZeroV(38))),
    List([1..38],i->Concatenation(ZeroV(3),T[i])));
end;;

IsLieHom:=function(M,T)
  local n,A,bad,i,j;
  n:=Length(M); bad:=0;
  for i in [1..n] do for j in [1..n] do
    A:=BrV(M,T[i],T[j])-Sum(List([1..n],k->M[i][j][k]*T[k]));
    if A<>ZeroV(n) then bad:=bad+1; fi;
  od; od;
  return bad=0;
end;;

CrossCorrection:=function(M,v)
  local n,z,i,j;
  n:=Length(v); z:=ZeroV(n);
  for i in [1..n] do for j in [i+1..n] do
    z:=z+v[i]*v[j]*M[i][j];
  od; od;
  return -z/2;
end;;

ExpVector:=function(P,M,v)
  local g,z,n;
  n:=Length(v); g:=Pcgs(P);
  z:=CrossCorrection(M,v);
  return Product(List([1..n],i->g[i]^v[i]))
       *Product(List([1..n],i->g[i]^z[i]));
end;;

MapRat:=function(x,prime,r) return x mod prime^r; end;;

FiniteBracketMatrix:=function(M,prime,r)
  return List(M,row->List(row,x->MapRat(prime^2*10*x,prime,r)));
end;;

LayerImages:=function(P,WM,FM,prime,r)
  local C,a;
  C:=[];
  for a in [0..r-1] do
    Append(C,List([1..41],i->ExpVector(P,FM,WM[i])^(prime^a)));
  od;
  return C;
end;;

M:=SatoMatrix();;
for c in [1,5,1/5,25,1/25] do for d in [1,5,1/5,25,1/25] do
  W0:=WeylAction(-1,c,d);
  if IsLieHom(M,W0) and
      ForAll(Flat(W0),x->DenominatorRat(x) mod 5<>0) then
    Print("5-ADIC WEYL ",[c,d],"\n");
  fi;
od; od;
p:=3;; r:=3;;
W:=WeylAction(-1,-1,-1);
P:=ClassTwoPGroup(p,r);
WM:=List(W,row->List(row,x->MapRat(x,p,r)));
FM:=FiniteBracketMatrix(M,p,r);
C:=LayerImages(P,WM,FM,p,r);
H:=GroupHomomorphismByImagesNC(P,P,Pcgs(P),C);
Print("p=",p," r=",r,
      " Liehom=",IsLieHom(M,W),
      " maphom=",IsGroupHomomorphism(H),
      " injective=",IsInjective(H),
      " fourth-power?=",H^4=IdentityMapping(P),
      " square-nontrivial?=",H^2<>IdentityMapping(P),
      "\n");
Print("CHECK 3 END\n");
quit;

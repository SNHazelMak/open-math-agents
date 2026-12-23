Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([150,100]);
Print("GAP ",GAPInfo.Version,"\n");
N3tensor:=function()
  local F,T,L,W,v,s,h,H,A,e,U,t,g,G,proj,Z2,rows,k,gen,im;
  F:=GF(2);
  T:=List(Tuples(Elements(F),6),x->[x{[1,2]},x{[3,4]},x{[5,6]}]);
  # V has a two-dimensional fixed quotient and a one-dimensional kernel.
  # Choose a triangular basis on S. All eight pairs act on Hom(V,S).
  L:=[];
  for W in Tuples(Elements(F),3) do
    v:=IdentityMat(3,F); v[1][3]:=W[1]; v[2][3]:=W[2];
    s:=IdentityMat(2,F); s[1][2]:=W[3];
    Add(L,PermList(List(T,x->Position(T,v^-1*x*s))));
  od;
  A:=Group(L);
  if Size(A)<>8 then Error("tensor action"); fi;
  U:=Group(List(T,y->PermList(List(T,x->Position(T,x+y)))));
  rows:=[];
  for H in AllSubgroups(A) do
    t:=LogInt(Size(Centralizer(U,H)),2);
    g:=LogInt(Size(H),2);
    if t*2^g<6 then Error("fixed multiplicity"); fi;
    if not [g,t] in [[2,2],[1,3]] then continue; fi;
    G:=ClosureGroup(U,H);
    proj:=NaturalHomomorphismByNormalSubgroup(G,Centre(G));
    Z2:=PreImage(proj,Centre(Image(proj)));
    if g=2 then
      if not IsSubgroup(U,Z2) or Index(G,Z2)<8 or IsSubgroup(Z2,U) then Error("case A"); fi;
    elif not IsSubgroup(Centre(G),CommutatorSubgroup(U,H)) or
         Size(CommutatorSubgroup(U,H))<>8 then Error("case B"); fi;
    Add(rows,[g,t,SafeId(G),Index(G,Z2)]);
  od;
  Print("tensor subgroups=",Length(AllSubgroups(A)),", [g,t,Id(E:H),second-centre index]=",Collected(rows),"\n");
  if Set(List(rows,x->x[1]))<>[1,2] then Error("missing sharp cases"); fi;
end;
N3tensor();

# Small versions of the central extension obstruction. Coordinates of a
# normal form are a,b,x,z,L1,L2,L3,L4. The five relation values lie in
# <L1,L2>. Multiplication adds a bilinear carry to the central coordinates.
N3model:=function(eps,rel)
  local F,tu,basis,mul,y,r,G,U,L,aut,M,ord,sw,con,xx,bb,aa,zz,elt,i;
  F:=GF(2); tu:=Tuples(Elements(F),8); basis:=IdentityMat(8,F);
  mul:=function(u,v)
    local w,coeff;
    w:=u+v;
    w[4]:=w[4]+u[2]*v[1]+eps*(u[1]*v[1]+u[2]*v[2]);
    coeff:=[u[1]*v[1],u[2]*v[2],u[3]*v[3],u[3]*v[1],u[3]*v[2]];
    w{[5,6]}:=w{[5,6]}+coeff*rel;
    return w;
  end;
  r:=List(basis,v->PermList(List(tu,u->Position(tu,mul(u,v)))));
  G:=Group(r); L:=Group(r{[5..8]}); U:=Group(r{[3,5,6,7,8]});
  if Size(G)<>256 or not IsSubgroup(Centre(G),L) or Comm(r[1],r[2])<>r[4] or
     SafeId(G/U)<>[8,3+eps] or not IsElementaryAbelian(L) then Error("normal forms"); fi;
  sw:=ShallowCopy(r); sw[7]:=r[8]; sw[8]:=r[7]*r[8];
  aut:=GroupHomomorphismByImages(G,G,r,sw);
  if aut=fail or not IsBijective(aut) or Order(aut)<>3 or
     not ForAll(r,y->y^-1*Image(aut,y) in U) then Error("relative order-three action"); fi;
  return [SafeId(G),SafeId(G/U),RankMat(rel),Order(aut)];
end;
N3models:=function()
  local eps,i,rows,m;
  rows:=[];
  for eps in [0,1] do
    for m in [ [[0,0],[0,0],[0,0],[0,0],[0,0]],
               [[1,0],[1,0],[0,0],[1,0],[0,0]],
               [[1,0],[1,1],[1,0],[0,1],[1,1]] ] do
      Add(rows,N3model(eps,m*One(GF(2))));
    od;
  od;
  Print("central extension models [Id,Id quotient,relation rank,relative automorphism order]=",rows,"\n");
end;
N3models();
Print("N3 CHECK3 PASS\n");
QUIT_GAP(0);

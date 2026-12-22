SizeScreen([4000,24]);;
CheckQ:=function()
  local Y,B,A,Z,S,I,p,t,W,V,v,act,ds,ys,r,L,sz,sy,co,Qs,Q,T,n,g,U,h,a,m,b,
    H,F,J,C,K,X,f,j,lines,ps,c,results,tag;
  Y:=AbelianGroup(IsPcGroup,[4,4,2,2]);
  B:=FrattiniSubgroup(Y); p:=Elements(Y);
  A:=Action(AutomorphismGroup(Y),p,function(x,b) return Image(b,x); end);
  Z:=First(AllSubgroups(Y),x->Index(Y,x)=4 and IsCyclic(Y/x));
  S:=Stabilizer(A,Set(Elements(Z),x->Position(p,x)),OnSets);
  t:=First(p,x->not x^2 in Z);
  W:=Stabilizer(S,Set(Elements(Z),x->Position(p,t*x)),OnSets);
  act:=function(v,z) return Subgroup(Y,List(GeneratorsOfGroup(z),x->x^-1*p[Position(p,x)^v])); end;
  r:=z->LogInt(Index(ClosureGroup(z,B),B),2);
  n:=0;
  for V in List(ConjugacyClassesSubgroups(W),Representative) do
    if Size(V)<>4 or Exponent(V)<>2 then continue; fi;
    I:=Filtered(Elements(V),x->Order(x)=2);
    ds:=List(I,v->act(v,Z)); ys:=List(I,v->act(v,Y));
    if Length(Set(ys,r))<>1 or r(ys[1])=0 then continue; fi;
    sz:=Group(Concatenation(List(ds,Elements))); sy:=Group(Concatenation(List(ys,Elements)));
    co:=Set(ys,x->AbelianInvariants(Y/x));
    if r(sz)<1 or r(sy)<2 or Length(co)<>1 then continue; fi;
    Qs:=Filtered(AllSubgroups(Z),x->Size(x)=8 and IsSubgroup(x,sz) and ClosureGroup(x,B)=ClosureGroup(sz,B));
    if Length(Qs)<>1 or not IsElementaryAbelian(Qs[1]) then Error("Q not forced"); fi;
    Q:=Qs[1]; T:=Intersection(B,Q); n:=n+1;
    L:=Group(Concatenation(List(I,v->Elements(act(v,Q)))));
    if Size(sz)=4 and Size(L)<>1 then Error("moving Q"); fi;
    if Size(sz)=8 and (Size(L)<>2 or T<>L or Length(Set(ys))<>3 or
       not ForAll(ys,x->Size(x)=4 and IsSubgroup(x,T) and IsSubgroup(Q,x))) then Error("row 11 planes"); fi;
    Print("co=",co[1]," SigmaZ=",Size(sz)," SigmaY=",Size(sy)," Qs=",List(Qs,AbelianInvariants)," [Q,V]=",Size(L)," distinct images=",Length(Set(ys)),"\n");
  od;
  if n<>4 then Error("class count"); fi;
  U:=AbelianGroup(IsPcGroup,[4,4]); m:=0;
  for a in Elements(AutomorphismGroup(U)) do
    if 4 mod Order(a)<>0 then continue; fi;
    h:=x->Subgroup(U,List(GeneratorsOfGroup(x),z->z^-1*Image(a,z)));
    if Size(h(U))=8 and Index(ClosureGroup(h(U),FrattiniSubgroup(U)),FrattiniSubgroup(U))=2 then
      if h(h(U))<>FrattiniSubgroup(U) then Error("second image"); fi;
      m:=m+1;
    fi;
  od;
  Print("U=[4,4] |Delta U|=8 cases=",m,"\n");
  # Every possible abelian X of this type is the indicated amalgam:
  # identify a square in H with a nonsquare involution in F.
  X:=AbelianGroup(IsPcGroup,[4,4,2,2,2]);
  g:=IndependentGeneratorsOfAbelianGroup(X);
  f:=Filtered(g,x->Order(x)=4); j:=Filtered(g,x->Order(x)=2);
  H:=Subgroup(X,[f[1],j[1],j[2]]); F:=Subgroup(X,[f[2],f[1]^2,j[3]]);
  J:=Intersection(H,F); results:=[];
  for K in Filtered(AllSubgroups(H),x->Size(x)=4 and IsSubgroup(x,J) and IsElementaryAbelian(x)) do
    lines:=Filtered(MaximalSubgroups(H),x->IsSubgroup(x,K));
    ps:=SortedList(List(lines,x->Size(FrattiniSubgroup(ClosureGroup(F,x)))));
    if ps<>[2,4,4] then Error("squares"); fi;
    Add(results,ps);
  od;
  Print("derived squares over elementary K_M: ",Collected(results),"\nDONE review2_order8.g\n");
end;;
CheckQ();
QUIT;

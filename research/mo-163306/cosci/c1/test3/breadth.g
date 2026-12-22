SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
WidthSub:=function(X,a)
  local C;
  C:=ConjugacyClasses(X);
  return NormalClosure(X,Subgroup(X,List(Filtered(C,c->Size(c)<=2^a),Representative)));
end;;
TestWidth:=function(P,s)
  local Zp,b,ms,A,X,Y,B,T,a,U,R,Q,lo,hi,g,xx,pg,f,k,cs,gens,H,q,m,cs2;
  s[1]:=s[1]+1;
  Zp:=Centre(P); m:=Index(P,Zp); b:=Log2Int(m);
  Assert(0,Size(DerivedSubgroup(P))<=2^(b*(b-1)/2));
  pg:=GeneratorsOfGroup(P);
  f:=GroupHomomorphismByImages(P,Zp,pg,List(pg,x->x^m));
  Assert(0,f<>fail and ForAll(ConjugacyClasses(P),c->Image(f,Representative(c))=Representative(c)^m));
  if Size(Image(f))>1 then s[2]:=s[2]+1; fi;
  H:=TrivialSubgroup(P); gens:=[];
  for g in pg do
    if not g in ClosureGroup(H,Zp) then H:=ClosureGroup(H,g); Add(gens,g); fi;
  od;
  Assert(0,Size(ClosureGroup(H,Zp))=Size(P) and Length(gens)<=b and
    Length(AbelianInvariants(Intersection(H,Zp)))<=b+b*(b-1)/2);
  ms:=MaximalSubgroups(P); X:=ms[1]; Y:=First(ms,t->t<>X);
  if Y=fail then return; fi;
  for A in [X,Intersection(X,Y)] do
    for a in [0,1,2] do
      U:=WidthSub(P,a);
      R:=WidthSub(A,4*a);
      Q:=WidthSub(P,4*a+2);
      Assert(0,IsSubgroup(R,Intersection(U,A)) and IsSubgroup(Intersection(Q,A),R));
      s[3]:=s[3]+1;
      if U=Q and U<>P then s[4]:=s[4]+1; fi;
    od;
  od;
  B:=Intersection(X,Y);
  if IsAbelian(B) then
    T:=First(pg,u->not u in B);
    g:=First(pg,u->not u in ClosureGroup(B,T));
    q:=List([T,g,T*g],x->1/Size(CommutatorSubgroup(B,Group(x))));
    Assert(0,Size(B)*(1-Sum(q)+2/Size(CommutatorSubgroup(B,P)))=4*Sum(Filtered(CharacterDegrees(P),w->w[1]=4),w->w[2]));
    s[5]:=s[5]+1;
  fi;
end;;
Print("groups, nontrivial power homs, breadth chains, proper plateaux, free orbit tests\n");
for ns in [16,32,64,128,256,512] do
  stH:=[0,0,0,0,0];;
  idsH:=Union([1..Minimum(12,NrSmallGroups(ns))],List([0..11],j->1+QuoInt(j*NrSmallGroups(ns),12)));;
  for iiH in idsH do TestWidth(SmallGroup(ns,iiH),stH); od;
  Print(ns," ",stH,"\n");
od;
Print("breadth done\n");

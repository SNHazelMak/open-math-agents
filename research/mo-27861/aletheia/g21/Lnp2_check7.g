Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([180,100]);;

# Avoid using any known kernel-order or central-exponent bound for
# class two. Enumerate via the actual common fixed subgroup.
LnpAllFixed:=function(N,p,c)
  local Z,i,A,Y,L,F,B,I,x,y,z,v,U,V,H,W,T,f,g,ok,G,sets;
  c[1]:=c[1]+1; Z:=Centre(N);
  if Index(N,Z)<p^3 then return; fi;
  c[2]:=c[2]+1;
  L:=ShallowCopy(MaximalSubgroups(N));
  if Index(N,Z)>=p^4 then
    for H in MaximalSubgroups(N) do
      for W in MaximalSubgroups(H) do if not W in L then Add(L,W); fi; od;
    od;
  fi;
  if Index(N,Z)>=p^5 then Error("need deeper subgroups"); fi;
  A:=AutomorphismGroup(N);
  I:=Subgroup(A,List(GeneratorsOfGroup(N),n->ConjugatorAutomorphism(N,n)));
  for F in L do
    if not IsSubgroup(F,Z) or Index(F,Z)<p^2 then continue; fi;
    c[3]:=c[3]+1;
    if not IsSubgroup(F,Centralizer(N,F)) then continue; fi;
    c[4]:=c[4]+1;
    B:=A;
    for z in GeneratorsOfGroup(F) do
      B:=Stabilizer(B,z,function(x,g) return Image(g,x); end);
    od;
    if Index(B,Intersection(I,B)) mod p^2<>0 then continue; fi;
    c[5]:=c[5]+1;
    v:=Filtered(AsList(SylowSubgroup(B,p)),x->Order(x)=p and not x in I);
    sets:=[];
    for x in v do
      for y in v do
        if x*y<>y*x or y in Group(x) then continue; fi;
        U:=Group(x,y);
        if Size(Intersection(U,I))<>1 or U in sets then continue; fi;
        Add(sets,U);
        if ForAny(AsList(N),n->not n in F and Image(x,n)=n and Image(y,n)=n) then continue; fi;
        c[6]:=c[6]+1;
        T:=Subgroup(N,Concatenation(List([x,y],g->List(AsList(N),n->Image(g,n)*n^-1))));
        if not IsSubgroup(F,T) or not IsAbelian(T) then continue; fi;
        c[7]:=c[7]+1;
        # F contains a subgroup mapping bijectively to Q/Z(Q) modulo Z(N).
        if not ForAny(AsList(F),a->Order(a)=p and not a in Z and
          ForAny(AsList(F),b->Order(b)=p and a*b=b*a and not b in ClosureGroup(Z,a))) then continue; fi;
        c[8]:=c[8]+1;
        if Exponent(Z)>p then c[9]:=c[9]+1; fi;
      od;
    od;
  od;
end;;
LnpShort:=function(p,e)
  local i,h,c;
  c:=[0,0,0,0,0,0,0,0,0];
  for h in [0..e-3] do
    for i in [1..NrSmallGroups(p^h)] do
      LnpAllFixed(SmallGroup(p^h,i),p,c);
    od;
    Print("through ",p^h," ",c,"\n");
  od;
  if c[9]<>0 then Error("residue"); fi;
end;;
Print("[kernel types, index, possible F, centralizer, image size, fixed exactly, square-zero, internal plane, long centre]\n");
LnpShort(2,8);
LnpShort(3,6);
Print("Lnp2 CHECK7 PASS\n");
QUIT_GAP(0);

# Complement lifts in the centre action and generator cost. Run from g19.
U1Library:=true;;
Read("U1_check.g");;
U1Rank:=G->Length(AbelianInvariants(G));;
U1Diff:=function(M,B)
  return Group(Concatenation([One(M)],Concatenation(List(GeneratorsOfGroup(B),a->
      List(GeneratorsOfGroup(M),v->v^-1*Image(a,v))))));
end;;
U1Coinv:=function(X,B,m)
  local S,M,D,T,c,d;
  S:=U1S(X); M:=Omega(Centre(X),2,LogInt(m,2));
  D:=U1Diff(S,B); T:=ClosureGroup(U1Diff(M,B),Agemo(M,2,1));
  c:=LogInt(Index(S,D),2); d:=LogInt(Index(M,T),2);
  U1Need(d>=c,"loss of coinvariants");
  return [c,d];
end;;
U1Lifts:=function(data,m)
  local X,C,N,B,S,U,J,u,G,gs,ls,g,p,b,h,d,s,diag,lift,t,bs,r,Q,H,stats;
  X:=data[1]; C:=data[2]; N:=data[3]; S:=U1S(X);
  U:=Intersection(Centre(X),N); J:=Intersection(Centre(X),C);
  U1Need(U1Low(X,m)=1 and Size(J)>1 and IsCyclic(U) and not IsCyclic(N),"single short");
  u:=First(Elements(U),x->Order(x)=2); B:=AutomorphismGroup(X);
  U1Need(U1Two(Size(B)) and U1Acts(B,Group(u)),"model action");
  gs:=GeneratorsOfGroup(N); ls:=GeneratorsOfGroup(C); g:=Concatenation(gs,ls);
  p:=GroupHomomorphismByImages(X,C,g,Concatenation(List(gs,v->One(C)),ls));
  bs:=GeneratorsOfGroup(B); t:=First(bs,b->Image(b,u)<>u);
  G:=List(bs,function(b) if Image(b,u)=u then return b*t; fi; return b; end);
  Add(G,t);
  U1Need(ForAll(G,b->Image(b,u)<>u) and ForAll(bs,b->b in G or b*t in G),"movers do not generate");
  for b in G do
    h:=GroupHomomorphismByImages(C,C,ls,List(ls,x->Image(p,Image(b,x))));
    U1Need(IsBijective(h),"projection");
    d:=v->PreImagesRepresentative(h,Image(p,Image(b,v)));
    s:=GroupHomomorphismByImages(X,X,g,Concatenation(List(gs,v->v*d(v)),ls));
    U1Need(IsBijective(s) and m mod Order(s)=0,"shear");
    diag:=GroupHomomorphismByImages(X,X,g,Concatenation(List(gs,v->Image(b,v*d(v)^-1)),List(ls,x->Image(h,x))));
    U1Need(diag<>fail and IsBijective(diag),"diagonal factor");
    lift:=s*diag;
    U1Need(Image(lift,C)=C and ForAll(GeneratorsOfGroup(S),z->Image(lift,z)=Image(b,z)),"stabilizer lift");
  od;
  U1Need(ForAny(gs,v->C^v<>C),"complement normal");
  Q:=Image(IsomorphismPcGroup(B)); H:=Image(ActionHomomorphism(B,Elements(S),OnPoints));
  r:=U1Coinv(X,B,m);
  U1Need(U1Rank(Q)>=U1Rank(H)+1,"extra generator");
  stats:=[m,Size(X),Size(B),Size(H),U1Rank(Q),U1Rank(H),r[1],r[2]];
  Print("[m, |X|, |B|, |H|, d(B), d(H), socle coinv, module coinv] = ",stats,"\n");
end;;
U1Rows:=function(D,m,tag)
  local e,T,C,N;
  U1Lifts(D,m);
  T:=DirectProduct(D[1],CyclicGroup(2*m)); e:=Embedding(T,1);
  C:=ClosureGroup(Image(e,D[2]),Image(Embedding(T,2)));
  N:=Image(e,D[3]); U1Lifts([T,C,N],m);
end;;
for m in [2,4] do U1RowControl(m); od;
U1Census5:=function()
  local n,i,X,B,m,stats,c;
  stats:=[0,0,0,0];
  for n in [8,16,32,64] do
    for i in [1..NrSmallGroups(n)] do
      X:=SmallGroup(n,i); if IsCyclic(Centre(X)) then continue; fi;
      for m in [2,4] do
        if U1Low(X,m)<>1 then continue; fi;
        B:=AutomorphismGroup(X); if not U1Two(Size(B)) then continue; fi;
        c:=U1Coinv(X,B,m);
        stats[m/2]:=stats[m/2]+1;
        if c[2]>c[1] then stats[3]:=stats[3]+1; fi;
        if c[1]>=2 then stats[4]:=stats[4]+1; fi;
      od;
    od;
  od;
  Print("coinvariants [m2,m4,strict,multiple] = ",stats,"\n");
end;;
U1Census5();;
Print("U1 CHECK5 PASS\n");
QUIT_GAP(0);

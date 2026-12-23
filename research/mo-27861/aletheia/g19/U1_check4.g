# Two invariant characters give two independent shears. Run from g19.
U1Library:=true;;
Read("U1_check.g");;
U1Shift:=function(Y,v,J)
  local a;
  a:=GeneratorsOfGroup(Y);
  return GroupHomomorphismByImages(Y,Y,a,List(a,x->x*v^U1Bit(not x in J)));
end;;
U1Pair:=function(Y,A,J,K,counts)
  local S,u,g,iso,B,act,mu,T,e,f,W,V,gens,a,b,images,delta,s,r,line,D,D2,L;
  S:=U1S(Y); g:=GeneratorsOfGroup(S);
  U1Need(ForAll([J,K],H->IsSubgroup(H,Centre(Y)) and ForAll(GeneratorsOfGroup(A),a->Image(a,H)=H)),
         "character hypotheses");
  u:=First(Elements(S),z->Order(z)=2 and ForAll(GeneratorsOfGroup(A),a->Image(a,z)=z));
  U1Need(u<>fail,"fixed involution");
  iso:=IsomorphismPermGroup(A); B:=Image(iso);
  act:=List(GeneratorsOfGroup(B),b->GroupHomomorphismByImages(S,S,g,List(g,z->Image(PreImagesRepresentative(iso,b),z))));
  mu:=GroupHomomorphismByImages(B,Group(act),GeneratorsOfGroup(B),act);
  T:=SemidirectProduct(B,mu,S); e:=Embedding(T,1); f:=Embedding(T,2);
  W:=Intersection(Image(e),Centre(T)); V:=Intersection(Image(f),Centre(T));
  gens:=Concatenation(List(g,z->Image(f,z)),GeneratorsOfGroup(Image(e)));
  line:=[];
  for r in [J,K] do
    delta:=v->Image(e,Image(iso,U1Shift(Y,v,r)));
    U1Need(ForAll(g,v->delta(v) in Centralizer(Image(e),Image(f))),"module centralization");
    images:=Concatenation(List(g,z->Image(f,z)*delta(z)),GeneratorsOfGroup(Image(e)));
    s:=GroupHomomorphismByImages(T,T,gens,images);
    U1Need(s<>fail and IsBijective(s) and Order(s)=2,"not an involutory shear");
    Add(line,Image(f,u)^-1*Image(s,Image(f,u)));
  od;
  U1Need(Size(Group(line))=4 and IsSubgroup(W,Group(line)),"independence");
  counts[1]:=counts[1]+1;
  if Size(U1S(T))=8 then
    U1Need(Size(V)=2 and U1S(W)=Group(line),"rank three");
    counts[2]:=counts[2]+1;
  fi;
end;;
U1Cases:=function()
  local n,i,Y,A,L,small,J,K,counts;
  counts:=[0,0];
  for n in [8,16,32,64] do
    for i in [1..NrSmallGroups(n)] do
      Y:=SmallGroup(n,i); if IsAbelian(Y) then continue; fi;
      A:=AutomorphismGroup(Y); if not U1Two(Size(A)) then continue; fi;
      L:=Filtered(MaximalSubgroups(Y),H->IsSubgroup(H,Centre(Y)) and ForAll(GeneratorsOfGroup(A),a->Image(a,H)=H));
      if Length(L)<2 then continue; fi;
      small:=Group(Filtered(Elements(Y),x->x^2=One(Y)));
      J:=First(L,H->not IsSubgroup(H,small)); K:=First(L,H->IsSubgroup(H,small));
      if J<>fail and K<>fail then U1Pair(Y,A,J,K,counts); fi;
    od;
  od;
  Print("full Aut pairs [tested,rank3] = ",counts,"\n");
end;;
U1PairModel:=function()
  local Y,x,y,u,z,J,K,S,A,t,b,stats;
  Y:=DirectProduct(SmallGroup(16,6),CyclicGroup(2));
  x:=First(Elements(Image(Embedding(Y,1))),a->Order(a)=8);
  y:=First(Elements(Image(Embedding(Y,1))),a->Order(a)=2 and not a in Group(x));
  u:=First(Elements(Image(Embedding(Y,2))),a->Order(a)=2);
  z:=x^4;
  U1Need(x^y=x^5,"modular model");
  J:=Group(x,u); K:=Group(x^2,y,u); S:=U1S(Y);
  t:=GroupHomomorphismByImages(Y,Y,[x,y,u],[x,y,u*z]);
  A:=Group(Concatenation([t],List(GeneratorsOfGroup(S),v->U1Shift(Y,v,J)),List(GeneratorsOfGroup(S),v->U1Shift(Y,v,K))));
  U1Need(Size(A)=32 and not y in J and ForAll(Elements(Y),v->Order(v)<>2 or v in K),"model detection");
  stats:=[0,0]; U1Pair(Y,A,J,K,stats);
  U1Need(stats=[1,1],"model failed");
  Print("modular model [tested,rank3] = ",stats,"\n");
end;;
U1CountRuns:=function(n)
  local bits,marked,required,tally,i,j,sharp;
  tally:=0; sharp:=0;
  for bits in [0..2^n-1] do
    marked:=i->QuoInt(bits,2^(i mod n)) mod 2=1;
    if ForAny([0..n-1],i->marked(i) and marked(i+2)) then continue; fi;
    required:=Number([0..n-1],i->marked(i) and marked(i+3) and marked(i+4));
    j:=Number([0..n-1],marked);
    U1Need(5*(3*n-j+required)>=13*n,"cyclic count");
    if 5*(3*n-j+required)=13*n then sharp:=sharp+1; fi;
    tally:=tally+1;
  od;
  return [n,tally,sharp];
end;;
U1PairModel();;
U1Cases();;
Print("cyclic count [period,admissible,sharp] = ",List([1..14],U1CountRuns),"\n");
Print("U1 CHECK4 PASS\n");
QUIT_GAP(0);

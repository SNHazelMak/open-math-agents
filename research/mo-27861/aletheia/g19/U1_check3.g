# Intrinsic first-layer action quotient. Run from g19.
U1Library:=true;;
Read("U1_check.g");;
U1Layer:=function(Y,S)
  local D,D2;
  D:=CommutatorSubgroup(S,Y); D2:=CommutatorSubgroup(D,Y);
  return [D,D2,Subgroup(Y,Filtered(Elements(Y),x->
    ForAll(GeneratorsOfGroup(S),v->Comm(v,x) in D2)))];
end;;

U1Transport:=function(data,m,counts,model)
  local Y,B,M,S,K,W,C,R,g,gens,pr,layer,D,D2,L,F,T,small,A,alpha,images,
        delta,h,a,fix,J,xi,ss,z,lift,good,hh;
  Y:=data[1]; B:=data[2]; M:=data[3]; S:=Omega(M,2,1);
  K:=Centralizer(B,M); W:=Intersection(K,Centre(B));
  if Size(W)=1 then return; fi;
  C:=Centralizer(B,K); R:=U1S(B);
  if not (IsSubgroup(K,R) and IsSubgroup(Agemo(W,2,LogInt(m,2)),R)
          and IsSubgroup(Centralizer(B,S),C)
          and ForAll(Elements(C),b->Order(b)<>2 or b in K)) then return; fi;
  counts[1]:=counts[1]+1;
  layer:=U1Layer(Y,S); D:=layer[1]; D2:=layer[2]; L:=layer[3];
  U1Need(IsNormal(Y,L) and IsElementaryAbelian(Y/L),"elementary layer quotient");
  if Size(D)=1 then return; fi;
  counts[2]:=counts[2]+1;
  U1Need(Size(L)<Size(Y),"empty first layer");
  hh:=Concatenation(GeneratorsOfGroup(B),GeneratorsOfGroup(M));
  pr:=GroupHomomorphismByImages(Y,B,hh,Concatenation(GeneratorsOfGroup(B),List(GeneratorsOfGroup(M),x->One(Y))));
  A:=AutomorphismGroup(Y); gens:=GeneratorsOfGroup(S);
  for alpha in GeneratorsOfGroup(A) do
    g:=GroupHomomorphismByImages(B,B,GeneratorsOfGroup(B),List(GeneratorsOfGroup(B),b->Image(pr,Image(alpha,b))));
    U1Need(g<>fail and IsBijective(g),"projected automorphism");
    delta:=v->PreImagesRepresentative(g,Image(pr,Image(alpha,v)));
    U1Need(ForAll(GeneratorsOfGroup(M),v->delta(v) in C and Image(g,delta(v)) in Centralizer(B,S)),"scalar kernel");
    U1Need(ForAll(gens,v->delta(v) in K),"socle graph");
    images:=List(gens,v->Image(alpha,v*delta(v)^-1));
    h:=GroupHomomorphismByImages(S,S,gens,images);
    U1Need(h<>fail and IsBijective(h),"intertwiner");
    U1Need(ForAll(gens,v->ForAll(GeneratorsOfGroup(B),b->
      Image(h,v^b)=Image(h,v)^Image(g,b))),"transport action");
    U1Need(Image(alpha,L)=L and Image(h,D)=D and Image(h,D2)=D2,"characteristic quotient");
    if Image(alpha,M)<>M then counts[3]:=counts[3]+1; fi;
  od;
  small:=Filtered(Elements(Y),x->x^m=One(Y));
  if not U1Two(Size(A)) or Size(ClosureGroup(L,Group(small)))<Size(Y) then return; fi;
  counts[4]:=counts[4]+1;
  good:=Filtered(MaximalSubgroups(Y),J->IsSubgroup(J,L) and
    ForAll(GeneratorsOfGroup(A),a->Image(a,J)=J));
  U1Need(Length(good)>0,"missing invariant character");
  ss:=Filtered(Elements(U1S(Y)),z->Order(z)=2 and ForAll(GeneratorsOfGroup(A),a->Image(a,z)=z));
  U1Need(Length(ss)>0,"missing fixed target");
  F:=Omega(Centre(Y),2,LogInt(m,2)); T:=IsomorphismPcGroup(A);
  fix:=Filtered(Elements(Centre(Image(T))),a->ForAll(GeneratorsOfGroup(F),z->Image(PreImagesRepresentative(T,a),z)=z));
  for J in good do
    U1Need(IsSubgroup(J,Centre(Y)) and ForAny(small,v->not v in J),"detection");
    z:=ss[1]; xi:=GroupHomomorphismByImages(Y,Y,hh,List(hh,h->h*z^U1Bit(not h in J)));
    lift:=Image(T,xi);
    U1Need(lift in fix and not ForAny(fix,a->a^m=lift),"missing short shift");
    counts[5]:=counts[5]+1;
  od;
  if model then
    Print("model [m, |Y|, |Aut Y|, |S|, |D|, |D2|, index, invariant] = ",
          [m,Size(Y),Size(A),Size(S),Size(D),Size(D2),Index(Y,L),Length(good)],"\n");
  fi;
end;;

U1Census3:=function(tw)
  local n,i,X,B,m,Z,M,K,C,counts,scalar,Y,extra,S,E,Q,t,L,D,small,a;
  m:=Maximum(tw); counts:=[0,0,0,0,0]; extra:=[0,0,0,0,0];
  for n in [2,4,8,16,32,64,128] do
    for i in [1..NrSmallGroups(n)] do
      X:=SmallGroup(n,i); Z:=Centre(X); S:=U1S(X); E:=Exponent(Z);
      if n=128 and (E<=m or Maximum(AbelianInvariants(X))<E or Size(S)<4) then continue; fi;
      B:=AutomorphismGroup(X); if not U1Two(Size(B)) then continue; fi;
      M:=Omega(Z,2,LogInt(m,2)); K:=Subgroup(B,Filtered(Elements(Centre(B)),a->
        ForAll(GeneratorsOfGroup(M),z->Image(a,z)=z)));
      if E>m and Exponent(K)=E then
        extra[1]:=extra[1]+1;
        Q:=ActionHomomorphism(B,AsList(M),OnPoints);
        C:=Centralizer(B,Kernel(Q));
        U1Need(not U1Acts(C,S),"centralizer on socle");
        for t in Elements(C) do
          scalar:=First([1,5..E+1],k->ForAll(GeneratorsOfGroup(Z),z->Image(t,z)=z^k));
          U1Need(scalar<>fail and (Order(t)<>2 or t in Kernel(Q)),"kernel scalar");
        od;
        extra[2]:=extra[2]+Size(C);
      fi;
      if Size(B)*Product(tw,a->Size(Omega(Z,2,LogInt(a,2))))>1024 then continue; fi;
      Y:=U1Twist(X,B,tw);
      U1Transport(Y,m,counts,false);
      if U1Low(Y[1],m)<>1 or Size(Intersection(Centre(Y[1]),Y[2]))=1 then continue; fi;
      extra[3]:=extra[3]+1;
      Q:=AutomorphismGroup(Y[1]); S:=U1S(Y[1]); Z:=Centre(Y[1]);
      M:=U1S(Intersection(Z,Y[3])); C:=U1S(Intersection(Z,Y[2]));
      t:=First(Elements(M),x->Order(x)=2);
      D:=Group(List(GeneratorsOfGroup(S),x->One(S)));
      for a in GeneratorsOfGroup(Q) do
        D:=ClosureGroup(D,Group(List(GeneratorsOfGroup(S),x->x^-1*Image(a,x))));
      od;
      if D<>C then continue; fi;
      extra[4]:=extra[4]+1;
      small:=Filtered(Elements(Q),a->a^m=One(Q) and ForAll(GeneratorsOfGroup(C),v->Image(a,v)=v));
      L:=Group(List(small,a->t^-1*Image(a,t)));
      U1Need(L=C,"small translations do not span");
      extra[5]:=extra[5]+Size(L);
    od;
  od;
  Print("twist ",tw," [hyp,active,moved-generators,detected,characters] = ",counts,
        " [full,scalar,short1,cyclic,translation sizes] = ",extra,"\n");
end;;

# Rank-three module: an upper unitriangular group of order eight acts
# on C_m x C2 x C2 and on the same module with long factor doubled.
U1UT:=function(k)
  local V,g,a,b;
  V:=AbelianGroup(IsPermGroup,[k,2,2]); g:=GeneratorsOfGroup(V);
  a:=GroupHomomorphismByImages(V,V,g,[g[1],g[2]*g[1]^(k/2),g[3]]);
  b:=GroupHomomorphismByImages(V,V,g,[g[1],g[2],g[3]*g[2]]);
  return [V,a,b];
end;;
U1Model:=function(m)
  local big,sm,H,B,proj,Q,A,mu,Y,stats;
  big:=U1UT(2*m); sm:=U1UT(m);
  H:=Group(big[2],big[3]); B:=SemidirectProduct(H,big[1]); proj:=Projection(B);
  Q:=Group(sm[2],sm[3]);
  mu:=GroupHomomorphismByImages(H,Q,[big[2],big[3]],[sm[2],sm[3]]);
  Y:=U1Prod(B,sm[1],x->Image(mu,Image(proj,x)));
  stats:=[0,0,0,0,0]; U1Transport(Y,m,stats,true);
  U1Need(stats[4]>0 and stats[5]>0,"inactive rank-three model");
end;;
for m in [2,4] do U1Model(m); od;
U1Rows:=function(D,m,tag)
  local stats;
  stats:=[0,0,0,0,0]; U1Transport(D,m,stats,true);
  U1Need(stats[4]>0 and stats[5]>0,"inactive rank-two model");
end;;
for m in [2,4] do U1RowControl(m); od;
for tw in [[2],[4],[2,2]] do U1Census3(tw); od;
Print("U1 CHECK3 PASS\n");
QUIT_GAP(0);

# Stand-alone GAP 4.16 screen. All orders, ranks and inequalities are exact.
SizeScreen([200,40]);;
T1Two := n -> n=2^LogInt(n,2);;
T1Rank := G -> Length(AbelianInvariants(G));;
T1Hom := function(L,R)
  return Product(AbelianInvariants(L),a->Product(AbelianInvariants(R),b->Minimum(a,b)));
end;;
T1Acts := function(B,L)
  return ForAny(GeneratorsOfGroup(B),a->ForAny(GeneratorsOfGroup(L),z->Image(a,z)<>z));
end;;

# The short-generator bound on I=G/Z(G), tested without any tower hypotheses.
T1Quot := function(G)
  local I,Q,v,h,ab,dp;
  I:=G/Centre(G); Q:=I/Centre(I);
  if Size(Q)=1 then return true; fi;
  v:=LogInt(Size(Q),2); h:=LogInt(Exponent(Q),2);
  ab:=Reversed(SortedList(AbelianInvariants(G)));
  dp:=2^Sum([h..v-1]);
  return Size(DerivedSubgroup(I))<=dp and
    Size(I)<=dp*Exponent(Q)*ab[2]*Product(ab{[2..Length(ab)]});
end;;

# Build F_A(P) with the actual diagonal postcomposition action.
T1Build := function(P,B,inv)
  local iso,H,parts,M,gens,labels,i,f,acts,mu,Y,pc;
  iso:=IsomorphismPermGroup(B); H:=Image(iso);
  parts:=List(inv,m->Omega(Centre(P),2,LogInt(m,2)));
  M:=DirectProduct(parts); labels:=[];
  for i in [1..Length(parts)] do
    Append(labels,List(GeneratorsOfGroup(parts[i]),z->[i,z]));
  od;
  gens:=List(labels,p->Image(Embedding(M,p[1]),p[2]));
  f:=a->GroupHomomorphismByImages(M,M,gens,
          List(labels,p->Image(Embedding(M,p[1]),Image(a,p[2]))));
  acts:=List(GeneratorsOfGroup(H),g->f(PreImagesRepresentative(iso,g)));
  mu:=GroupHomomorphismByImages(H,Group(acts),GeneratorsOfGroup(H),acts);
  Y:=SemidirectProduct(H,mu,M); pc:=IsomorphismPcGroup(Y);
  return [Image(pc),Image(pc,Image(Embedding(Y,1))),Image(pc,Image(Embedding(Y,2)))];
end;;

T1Edge := function(P,B,inv,full,cnt)
  local data,Y,H,M,Z,U,W,C,AY,out,lower,m,F,T,K,inner,soc,w,u;
  data:=T1Build(P,B,inv); Y:=data[1]; H:=data[2]; M:=data[3];
  Z:=Centre(Y); U:=Intersection(Z,M); W:=Intersection(Z,H);
  C:=M/CommutatorSubgroup(M,H); m:=Maximum(inv);
  if Size(Z)<>Size(U)*Size(W) or T1Rank(U)<Length(inv) or
     T1Rank(Y)<>T1Rank(C)+T1Rank(H) or T1Rank(Y)<3 then return "split ranks"; fi;
  if m=2 and not IsSubgroup(Z,Centre(H)) then return "centre action"; fi;
  if not T1Quot(Y) then return "successor quotient"; fi;
  AY:=AutomorphismGroup(Y); out:=Size(AY)*Size(Z)/Size(Y);
  lower:=T1Hom(C,W);
  if m=2 then lower:=2*lower; fi;
  if out mod lower<>0 then return "off-diagonal outer subgroup"; fi;
  cnt[1]:=cnt[1]+1;
  if m>2 then cnt[2]:=cnt[2]+1; fi;
  if Length(inv)>1 then cnt[3]:=cnt[3]+1; fi;
  if full then cnt[4]:=cnt[4]+1; fi;
  if T1Rank(U)=1 and T1Rank(W)=1 and Exponent(W)>m then
    if not IsSubgroup(DerivedSubgroup(Y),Omega(U,2,1)) then return "short socle"; fi;
    soc:=Omega(Z,2,1);
    if T1Acts(AY,soc) then
      cnt[5]:=cnt[5]+1;
      if m=2 and out mod (2*lower)<>0 then return "rank-two action factor"; fi;
      if Exponent(Intersection(Z,FrattiniSubgroup(Y)))=Exponent(W) and
        Size(AY)<2*T1Hom(Y,Z)*Size(Y/Z)/Size(Centre(Y/Z)) then return "extra index"; fi;
    fi;
    if out=2 and Size(U)=2 then
      if T1Acts(AY,Omega(Z,2,LogInt(m,2))) then return "outer two action"; fi;
      inner:=InnerAutomorphismsAutomorphismGroup(AY);
      if not ForAny(Elements(Centre(AY)),x->Order(x)=2 and not x in inner) then
        return "outer two splitting";
      fi;
    fi;
  fi;
  if full and T1Two(Size(AY)) and Exponent(Centre(AY))>=Exponent(Z) then
    return "unexpected high-exponent successor through 128";
  fi;
  return "";
end;;

# Independent enumeration of the relaxed inequalities in the last proof step.
T1Arithmetic := function()
  local r,d,v,h,b,lo,base,extra;
  for r in [2..3] do
    for d in [3..4] do
      for v in [2..4] do
        for b in Tuples([1..3],d-1) do
          extra:=Sum(b)-(d-1);
          if r=2 then
            base:=12+2*(d-3); lo:=3+2*(d-1)+v+extra;
          else
            base:=13+3*(d-3); lo:=3+3*(d-1)-2+v+extra;
          fi;
          if base+v+extra>16 then continue; fi;
          for h in [1..v-1] do
            if h+Sum([h..v-1])+Maximum(b)+Sum(b)>=lo then return false; fi;
          od;
        od;
      od;
    od;
  od;
  return true;
end;;

T1Run := function()
  local cnt,n,i,P,Z,B,E,CB,F,inv,twists,full,why,aut,omega,V,T,L,hom,j,J,delta;
  cnt:=[0,0,0,0,0];
  if not T1Arithmetic() then return "inequality enumeration"; fi;
  for n in [4,8,16,32,64,128] do
    for i in [1..NrSmallGroups(n)] do
      P:=SmallGroup(n,i);
      if IsCyclic(P) then continue; fi;
      if not T1Quot(P) then return "input quotient"; fi;
      Z:=Centre(P); E:=Exponent(Z);
      if n>64 and (E<4 or T1Rank(Z)<2) then continue; fi;
      B:=AutomorphismGroup(P);
      if not T1Two(Size(B)) then continue; fi;
      CB:=Centre(B); omega:=Omega(Z,2,1);
      if T1Acts(CB,omega) then return "Omega fixed by central automorphisms"; fi;
      if not IsAbelian(P) then
        hom:=T1Hom(P,Z); delta:=0;
        for j in Set(AbelianInvariants(Z)) do
          J:=ClosureGroup(DerivedSubgroup(P),Agemo(P,2,LogInt(j,2)));
          if ForAny(Elements(Z),x->Order(x)=j and not x^(j/2) in J) then delta:=delta+1; fi;
        od;
        if n<=32 then
          L:=InnerAutomorphismsAutomorphismGroup(B);
          T:=Centralizer(B,L);
          if Size(T)*2^delta<>hom then return "central kernel"; fi;
        fi;
        if Size(B)*2^delta<hom*Size(P/Z)/Size(Centre(P/Z)) then return "central size"; fi;
        if Exponent(CB)>=E and (Exponent(Intersection(Z,FrattiniSubgroup(P)))<E or
          Maximum(AbelianInvariants(P))<E or hom/2^delta<E*2^(T1Rank(P)*T1Rank(Z)-2)) then
          return "large central exponent";
        fi;
      fi;
      if T1Rank(Z)<2 then continue; fi;
      twists:=Filtered(Combinations(List([1..LogInt(E,2)],j->2^j)),
                       a->a<>[] and (Maximum(a)<E or n<=32));
      for inv in twists do
        full:=Maximum(inv)<E and Exponent(CB)>=E and not
              T1Acts(CB,Omega(Z,2,LogInt(Maximum(inv),2)));
        # For m=2 the previous fixed-Omega test makes this exact. At m>2
        # also test the pointwise kernel, even if the full centre acts.
        if Maximum(inv)>2 and Maximum(inv)<E and Exponent(CB)>=E then
          F:=GeneratorsOfGroup(Omega(Z,2,LogInt(Maximum(inv),2)));
          full:=ForAny(Elements(CB),a->Order(a)>=E and ForAll(F,z->Image(a,z)=z));
        fi;
        if full or Size(B)*Product(inv,m->Size(Omega(Z,2,LogInt(m,2))))<=1024 then
          why:=T1Edge(P,B,inv,full,cnt);
          if why<>"" then return Concatenation(why," ",String([n,i,inv])); fi;
        fi;
      od;
    od;
  od;
  if cnt[1]<20 or cnt[2]=0 or cnt[3]=0 or cnt[4]<>11 then
    return Concatenation("coverage ",String(cnt));
  fi;
  return "";
end;;
T1Result:=T1Run();;
if T1Result="" then Print("SCREEN PASS\n"); else Print("SCREEN FAIL ",T1Result,"\n"); fi;
QUIT;

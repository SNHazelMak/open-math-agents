SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

I := X -> Number(X, x -> x^2 = One(x));;
ck := function(X,k) return Number(X, x -> x^(2^k) = One(x)); end;;
profiles := function(X)
  return List([1..LogInt(Exponent(X),2)], k -> ck(X,k));
end;;
stats := [];;
bad := 0;;
check := function(test, label, tag)
  if not test then
    bad := bad+1;
    Print("FAIL ",label," ",tag,"\n");
  fi;
end;;
scan := function(P, tag)
  local f,A,Ms,Ns,M,N,D,K,G,Gs,F,DP,R,t,U,B,S,d,c,q,j,k,m,e,H,HV,HC,
        pr,ir,alpha,start,et,ht,all,example,common,quot;
  DP := DerivedSubgroup(P);
  f := NaturalHomomorphismByNormalSubgroup(P,DP);
  A := Image(f);
  if Exponent(A)<4 then return; fi;
  e := LogInt(Exponent(P),2);
  Ms := Set(List(GQuotients(A,CyclicGroup(4)), g -> PreImage(f,Kernel(g))));
  Ns := Set(List(GQuotients(A,ElementaryAbelianGroup(4)), g -> PreImage(f,Kernel(g))));
  et := [];
  if IsSubgroup(Centre(P), DP) and Exponent(DP) <= 2 then
    for k in [2..e] do
      S := Filtered(AsList(P), x -> x^(2^k)=One(x));
      H := Group(S);
      check(Size(H)=Length(S),"torsion subgroup",[tag,k]);
      Add(et,H);
    od;
  fi;
  for N in Ns do
    Gs := Filtered(MaximalSubgroups(P), G -> IsSubgroup(G,N));
    B := List(Gs, DerivedSubgroup);
    for M in Ms do
      D := Intersection(M,N);
      if Index(P,D)<>16 then continue; fi;
      stats[1] := stats[1]+1;
      F := DerivedSubgroup(N);
      R := ClosureGroup(F,DerivedSubgroup(M));
      K := First(MaximalSubgroups(P), G -> IsSubgroup(G,M));
      t := First(AsList(N), x -> not x in K);
      U := List(Gs, G -> First(AsList(Intersection(G,M)), x -> not x in D));
      check(ForAll(AsList(D), d -> IsOne(d) or ForAll(GeneratorsOfGroup(P), c -> Comm(d,c) in R)),
             "Lemma 9 centrality",tag);
      if DerivedSubgroup(M)=F then
        stats[2] := stats[2]+1;
        q := List(U, u -> Comm(t,u));
        check(ForAll([1..3], j -> B[j]=ClosureGroup(F,q[j])),
              "Lemma 3 derived groups",tag);
        check(ForAll(q, d -> d^2 in F) and DP=ClosureGroup(F,q),
              "Lemma 3 image",tag);
        if Length(Set(List(B,Size)))=1 then
          check(Index(DP,F) in [1,4],"Proposition 4 sizes",tag);
          if Index(DP,F)=4 and IdGroup(M)=IdGroup(N) then
            stats[3] := stats[3]+1;
            f := NaturalHomomorphismByNormalSubgroup(P,F);
            check(Length(Set(List(Gs,G->profiles(Image(f,G)))))>1,
                  "Proposition 5 quotient profiles",tag);
            if Size(F)=2 then
              stats[7] := stats[7]+1;
              if ForAll(B,X->Exponent(X)=2) then
                check(IsAbelian(DP) and Exponent(DP)=2, "addendum elementary P'",tag);
              fi;
              check(ForAll([1..3], j -> Size(CommutatorSubgroup(B[j],Gs[j])) in [1,2]),
                    "addendum third lower-central term",tag);
            fi;
          fi;
        fi;
      fi;
      if Size(F)=2 and Size(DerivedSubgroup(M))=2 and IsSubgroup(Centre(P),DP)
         and Exponent(DP)=4 then
        stats[8] := stats[8]+1;
        check(Length(Set(List(B,Exponent)))>1,"addendum exp-4 separation",tag);
      fi;
      if IsEmpty(et) then continue; fi;
      all := I(M)=I(N) and Length(Set(List(Gs,I)))=1;
      for k in [2..e] do
        S := et[k-1];
        c := List(Gs,G->ck(G,k));
        if ck(M,k)=ck(N,k) and Length(Set(c))=1 then
          stats[4] := stats[4]+1;
          H := ClosureGroup(S,D);
          HV := Index(Intersection(H,M),D);
          HC := Index(Intersection(H,N),D);
          check(Index(H,D) in [1,16] or
                (Index(H,D)=8 and HV=2 and HC=2 and not IsSubgroup(K,H)),
                "Theorem 7 subgroup classification",[tag,k]);
        else
          all := false;
        fi;
      od;
      if all then
        stats[5] := stats[5]+1;
        S := et[1];
        alpha := List(Gs,G->Number(AsList(Intersection(G,M)),d->not d in D and IsOne(d^2)));
        check(ForAny(AsList(S),d->not d in K and d^2 in Centre(P) and not IsOne(d^2))
              and Length(Set(alpha))=1 and I(D)=3*alpha[1] and alpha[1]>0
              and ClosureGroup(S,D)=P and not IsAbelian(D),
              "Theorem 7 conclusions",tag);
        if IdGroup(M)=IdGroup(N) then
          stats[6] := stats[6]+1;
          check(Length(Set(List(Gs,IdGroup)))>1 or Size(DP)>4,
                "Theorem 8",tag);
        fi;
      fi;
    od;
  od;
end;;

catalogue := function(order,ids)
  local i;
  stats := [0,0,0,0,0,0,0,0];
  for i in ids do scan(SmallGroup(order,i),[order,i]); od;
  Print("catalogue ",order," groups ",Length(ids)," counts ",stats,"\n");
end;;

if not IsBound(ControlsOnly) then
  catalogue(16,[1..NrSmallGroups(16)]);
  catalogue(32,[1..NrSmallGroups(32)]);
  catalogue(64,[1..NrSmallGroups(64)]);
  catalogue(128,[302,462,486,696,1018,1023,1044,1077,1614,1615,1647,2328]);
  catalogue(256,[1,112,300,900,3060,6739,13340,16000,30000,56092]);
fi;

# Remark 6, realized by a concrete group rather than just formal abelian presentations.
controls := function()
local X,g,h,T,tr,act,P,a,u1,u2,t,D,M,N,Gs,B8,Q8,Y,zD,zQ,Z0,fp,Y0;
X := DirectProduct(CyclicGroup(4),CyclicGroup(4),CyclicGroup(2));
g := List([1..3],k->Image(Embedding(X,k),MinimalGeneratingSet(Source(Embedding(X,k)))[1]));
h := GroupHomomorphismByImages(X,X,g,[g[1],g[2]*g[1]^2,g[3]*g[2]^2]);
T := CyclicGroup(4);;
tr := MinimalGeneratingSet(T)[1];
act := GroupHomomorphismByImages(T,Group(h),[tr],[h]);;
P := SemidirectProduct(T,act,X);;
a := Image(Embedding(P,2),g[1]);;
u2 := Image(Embedding(P,2),g[2]);;
u1 := Image(Embedding(P,2),g[3]);;
t := Image(Embedding(P,1),tr);;
D := Group(a,u2^2);;
M := Group(a,u2,u1);;
N := Group(a,u2^2,t);;
Gs := List([u1,u2,u1*u2],u->ClosureGroup(N,u));;
Print("abelianization control: ",[IdGroup(P),IdGroup(M),IdGroup(N),AbelianInvariants(D),
       List(Gs,G->AbelianInvariants(G)),List(Gs,profiles)],"\n");
check(Size(P)=128 and IdGroup(M)=IdGroup(N) and
      ForAll(Gs,G->AbelianInvariants(G)=[2,4,4]) and Length(Set(List(Gs,profiles)))>1,
      "Remark 6 example",IdGroup(P));
stats := [0,0,0,0,0,0,0,0];;
scan(P,["abel-example"]);
Print("abelianization scan ",stats,"\n");

# Non-vacuous Theorem 7: (D8 central product Q8) direct product C4,
# with D the D8 factor and M the central product.
B8 := DihedralGroup(8);;
Q8 := QuaternionGroup(8);;
Y := DirectProduct(B8,Q8);;
zD := GeneratorsOfGroup(Centre(B8))[1];;
zQ := GeneratorsOfGroup(Centre(Q8))[1];;
Z0 := Group(Image(Embedding(Y,1),zD)*Image(Embedding(Y,2),zQ));;
fp := NaturalHomomorphismByNormalSubgroup(Y,Z0);;
Y0 := Image(fp);;
P := DirectProduct(Y0,T);;
M := Image(Embedding(P,1),Y0);;
D := Image(Embedding(P,1), Image(fp,Image(Embedding(Y,1),B8)));;
N := ClosureGroup(D,Image(Embedding(P,2),T));;
Gs := Filtered(MaximalSubgroups(P), G->IsSubgroup(G,N));;
Print("full-profile control: ",[IdGroup(P),IdGroup(M),IdGroup(N),IdGroup(D),
       profiles(M),profiles(N),List(Gs,profiles)],"\n");
check(Size(P)=128 and Index(P,D)=16 and profiles(M)=profiles(N) and
      ForAll(Gs,G->profiles(G)=profiles(Gs[1])) and IdGroup(M)<>IdGroup(N),
      "full-profile example",IdGroup(P));
stats := [0,0,0,0,0,0,0,0];;
scan(P,["profile-example"]);
Print("full-profile scan ",stats,"\n");
end;;
controls();
Print("failures ",bad,"\n");
QUIT;

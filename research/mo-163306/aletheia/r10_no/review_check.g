SizeScreen([4000,24]);;
ReviewSmall := function(n,limit)
  local t0,i,P,N,M,F,H,X,D,g,t,T,U,G,K,ab,cs,V,q,kt,kc,q4,ell,mm,cc,ee,nn,full,el,ids,id,j,ms,sy,over;
  t0:=Runtime(); ell:=0; mm:=0; cc:=0; ee:=0; nn:=0; full:=0;
  for i in [1..NrSmallGroups(n)] do
    if Runtime()-t0 > limit then break; fi;
    P:=SmallGroup(n,i); nn:=nn+1; X:=DerivedSubgroup(P);
    el:=Filtered(Elements(P),z->Order(z)=2);
    ms:=MaximalSubgroups(P);
    for N in ms do
      g:=First(el,z->not z in N);
      if g=fail then continue; fi;
      # Different exterior lifts differ by inner action on N, hence agree on Y.
      F:=DerivedSubgroup(N);
      T:=ClosureGroup(F,List(GeneratorsOfGroup(N),z->Comm(z,g)));
      if T<>X or AbelianInvariants(P)<>SortedList(Concatenation([2],AbelianInvariants(N/T))) then
        Error("Lemma 2 ",n," ",i);
      fi;
      ell:=ell+1;
    od;
    if not ForAny(AbelianInvariants(P),z->z>=4) or Length(ms)<7 then continue; fi;
    q:=NaturalHomomorphismByNormalSubgroup(P,X); K:=Image(q);
    q4:=Set(Concatenation(List(MaximalSubgroups(K),MaximalSubgroups)));
    kt:=List(Filtered(q4,z->IsCyclic(K/z)),z->PreImage(q,z));
    kc:=List(Filtered(q4,z->not IsCyclic(K/z)),z->PreImage(q,z));
    ids:=List(kt,IdGroup);
    for N in kc do
      if Runtime()-t0 > limit then nn:=nn-1; break; fi;
      F:=DerivedSubgroup(N);
      V:=Filtered(ms,z->IsSubgroup(z,N));
      cs:=[]; ab:=[];
      for G in V do
        g:=First(el,z->z in G and not z in N);
        if g=fail then break; fi;
        T:=ClosureGroup(F,List(GeneratorsOfGroup(N),z->Comm(z,g)));
        Add(cs,AbelianInvariants(N/T)); Add(ab,AbelianInvariants(G));
      od;
      if Length(cs)=3 and Length(Set(ab))=1 then
        cc:=cc+1;
        if Length(Set(cs))<>1 then Error("Corollary 3 ",n," ",i); fi;
      fi;
      id:=IdGroup(N);
      over:=fail;
      for j in Positions(ids,id) do
        M:=kt[j];
        D:=Intersection(M,N);
        if Index(N,D)<>4 then continue; fi;
        if over=fail then over:=Length(Set(List(V,IdGroup))); fi;
        if over=1 then full:=full+1; fi;
        H:=DerivedSubgroup(M); t:=First(GeneratorsOfGroup(N),z->not z^2 in D);
        if AbelianInvariants(M)<>AbelianInvariants(N) or not t^4 in M or
           not ForAll(GeneratorsOfGroup(M),z->Comm(z,t) in D and Comm(z,t^4) in H) then
          Error("Lemma 4(a,b) ",n," ",i);
        fi;
        U:=ClosureGroup(H,List(GeneratorsOfGroup(M),z->Comm(z,t)));
        T:=ClosureGroup(F,CommutatorSubgroup(N,P));
        if U<>X or Index(U,H)<Index(T,F) then Error("Lemma 4(c,d) ",n," ",i); fi;
        mm:=mm+1; if Length(cs)=3 then ee:=ee+1; fi;
      od;
    od;
  od;
  Print(n," groups=",nn,"/",NrSmallGroups(n)," L2=",ell," C3=",cc," L4=",mm,
        " (3 split=",ee,") witnesses=",full," ms=",Runtime()-t0,"\n");
end;;
for n in [16,32,64] do ReviewSmall(n,30000); od;
ReviewSmall(128,270000);
ReviewSmall(256,95000);
QUIT;

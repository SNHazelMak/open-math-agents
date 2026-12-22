SizeScreen([4000,24]);;
Review2Small:=function(n,limit,first)
  local i,P,X,mx,N,M,G,el,g,ab,co,T,H,F,B,D,V,t,q,Y,Q,ns,ms,u,s,v,j,
    tested,l2,c3,l4,l6,splits,start,ids,allG,HF,seen,im,delta;
  tested:=0; l2:=0; c3:=0; l4:=0; l6:=0; splits:=0; start:=Runtime();
  im:=function(A,K,x) return ClosureGroup(K,List(GeneratorsOfGroup(A),a->Comm(a,x))); end;
  for i in [first..NrSmallGroups(n)] do
    if Runtime()-start>limit then break; fi;
    P:=SmallGroup(n,i); X:=DerivedSubgroup(P); mx:=MaximalSubgroups(P);
    el:=Filtered(Elements(P),a->Order(a)=2);
    for N in mx do
      g:=First(el,a->not a in N);
      if g=fail then continue; fi;
      T:=im(N,DerivedSubgroup(N),g);
      if T<>X or SortedList(Concatenation([2],AbelianInvariants(N/T)))<>AbelianInvariants(P)
        then Error("L2 ",n," ",i); fi;
      l2:=l2+1;
    od;
    tested:=tested+1;
    if Length(mx)<7 or not ForAny(AbelianInvariants(P),a->a>=4) then continue; fi;
    q:=NaturalHomomorphismByNormalSubgroup(P,X); Y:=Image(q);
    Q:=Set(Concatenation(List(MaximalSubgroups(Y),MaximalSubgroups)));
    ns:=List(Filtered(Q,a->IsElementaryAbelian(Y/a)),a->PreImage(q,a));
    ms:=List(Filtered(Q,a->IsCyclic(Y/a)),a->PreImage(q,a));
    ids:=List(ms,IdGroup);
    for N in ns do
      if Runtime()-start>limit then tested:=tested-1; break; fi;
      F:=DerivedSubgroup(N); B:=FrattiniSubgroup(N);
      V:=Filtered(mx,a->IsSubgroup(a,N)); co:=[]; ab:=[];
      for G in V do
        g:=First(el,a->a in G and not a in N);
        if g=fail then break; fi;
        T:=im(N,F,g);
        Add(co,AbelianInvariants(N/T)); Add(ab,AbelianInvariants(G));
      od;
      if Length(ab)=3 and Length(Set(ab))=1 then
        c3:=c3+1;
        if Length(Set(co))<>1 then Error("C3 ",n," ",i); fi;
      fi;
      for j in Positions(ids,IdGroup(N)) do
        M:=ms[j]; D:=Intersection(M,N);
        if Index(N,D)<>4 then continue; fi;
        H:=DerivedSubgroup(M); HF:=ClosureGroup(H,F);
        t:=First(GeneratorsOfGroup(N),a->not a^2 in D);
        u:=im(D,H,t); v:=im(M,H,t);
        if AbelianInvariants(N)<>AbelianInvariants(M) or not t^4 in M
          or not ForAll(GeneratorsOfGroup(M),a->Comm(a,t) in D and Comm(a,t^4) in H)
          or v<>X or u<>HF then Error("L4 ",n," ",i); fi;
        l4:=l4+1;
        s:=CommutatorSubgroup(D,M); T:=CommutatorSubgroup(N,M);
        if not IsSubgroup(HF,s) or not IsSubgroup(X,T) or not IsSubgroup(X,HF)
          or Index(HF,F)<>Index(u,H) or Index(X,F)<>Index(v,H)
          or Index(H,Intersection(F,H))<>Index(u,H) then Error("L6 ",n," ",i); fi;
        l6:=l6+1;
        if Length(ab)=3 then
          splits:=splits+1;
          if ClosureGroup(B,s)<>ClosureGroup(B,H) or ClosureGroup(B,T)<>ClosureGroup(B,X)
            or ClosureGroup(B,X)<>FrattiniSubgroup(P) then Error("L6iii ",n," ",i); fi;
        fi;
        if Length(Set(List(V,IdGroup)))=1 then Error("unexpected witness ",n," ",i); fi;
      od;
    od;
  od;
  Print(n," start=",first," completed=",tested," L2=",l2," C3=",c3," L4=",l4,
        " L6(i,ii,iv)=",l6," split triples=",splits," ms=",Runtime()-start,"\n");
end;;
Review2Abelian:=function()
  local Y,Z,U,Q,n,k,m;
  Y:=AbelianGroup(IsPcGroup,[8,2,2,2]); n:=0; k:=0; m:=0;
  for U in AllSubgroups(Y) do
    if Index(Y,U)=4 and IsElementaryAbelian(Y/U) and Exponent(U)=8 then
      if AbelianInvariants(U)<>[2,8] then Error("L1"); fi; n:=n+1;
      for Q in AllSubgroups(U) do
        if Size(Q)=4 then
          k:=k+1;
          if not ForAll(Elements(Y),a->a^4 in Q) then Error("A5"); fi;
        fi;
      od;
    fi;
  od;
  Y:=AbelianGroup(IsPcGroup,[4,4,2,2]);
  for U in AllSubgroups(Y) do
    if AbelianInvariants(U)=[4,4] then
      for Q in MaximalSubgroups(U) do
        m:=m+1;
        if AbelianInvariants(Q)<>[2,4] then Error("C7a"); fi;
      od;
    fi;
  od;
  Print("L1=",n," A5=",k," C7a=",m,"\n");
end;;
Review2Abelian();
Review2Small(16,5000,1);
Review2Small(32,12000,1);
Review2Small(64,45000,1);
Review2Small(128,36000,2149);
Review2Small(256,50000,26000);
Print("DONE review2_small.g\n");
QUIT;

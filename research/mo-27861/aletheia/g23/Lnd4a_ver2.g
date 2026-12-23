# Independent check: enumerate relative automorphisms by lifting generators
# through small fibres, without an automorphism-group algorithm.
V2assert := function(ok,msg)
  if not ok then Error(msg); fi;
end;;

V2relative := function(P,N,g)
  local rows,t,f;
  rows:=[];
  for t in Cartesian(List(g,x->List(Elements(N),n->x*n))) do
    f:=GroupHomomorphismByImages(P,P,g,t);
    if f<>fail and IsBijective(f) then Add(rows,f); fi;
  od;
  return rows;
end;;

V2sweep := function()
  local n,P,N,pi,Q,g,p,d,V,rows,S,R,D,J,F,E,c,sc,ec,vc,w,strict,
        tight,noncentral,flat,primes,bases;
  sc:=0; ec:=0; strict:=0; tight:=0; noncentral:=0; flat:=0;
  primes:=[]; bases:=[];
  for n in [36,40,48,54] do
    for P in AllSmallGroups(n) do
      g:=SmallGeneratingSet(P);
      for N in NormalSubgroups(P) do
        if Size(N)=1 or Size(N)^Length(g)>2048 then continue; fi;
        for p in PrimeDivisors(Size(N)) do
          if Index(P,N) mod p^2<>0 then continue; fi;
          pi:=NaturalHomomorphismByNormalSubgroup(P,N);
          Q:=Image(pi);
          d:=Number(AbelianInvariants(Q),a->a mod p=0);
          if d<2 then continue; fi;
          AddSet(primes,p); AddSet(bases,IdGroup(Q)); sc:=sc+1;
          V:=Subgroup(P,Filtered(Elements(Intersection(Centre(P),N)),x->x^p=One(P)));
          vc:=Size(V);
          rows:=V2relative(P,N,g);
          R:=Group(rows);
          V2assert(Length(rows)=Size(R),"relative group");
          # Central corrections that descend through the quotient are exactly the shears.
          S:=Subgroup(R,Filtered(rows,f->ForAll(GeneratorsOfGroup(N),x->Image(f,x)=x)
                       and ForAll(g,x->x^-1*Image(f,x) in V)));
          V2assert(Size(S)=vc^d,"shear count");
          for E in AllSubgroups(N) do
            if not IsAbelian(E) or p mod Exponent(E)<>0 then continue; fi;
            c:=Centralizer(P,E);
            if Image(pi,c)<>Q then continue; fi;
            ec:=ec+1;
            D:=Subgroup(R,List(Elements(E),x->InnerAutomorphism(P,x)));
            F:=ClosureGroup(D,S);
            V2assert(Size(Intersection(D,S))=1 and IsAbelian(F) and p mod Exponent(F)=0,"lift");
            # Conjugating by each element of the centralizer must fix F.
            J:=List(GeneratorsOfGroup(c),x->InnerAutomorphism(P,x));
            V2assert(ForAll(J,a->ForAll(GeneratorsOfGroup(F),b->a*b=b*a)),"centralizer");
            w:=Size(Intersection(E,V));
            V2assert(Size(F)*w=Size(E)*vc^d and Size(F)>=Size(E)*vc^(d-1),"order");
            if w<Size(E) then noncentral:=noncentral+1; fi;
            if vc>1 then
              V2assert(Size(F)>=p*Size(E),"strict");
              strict:=strict+1;
              if Size(F)=Size(E)*vc^(d-1) then tight:=tight+1; fi;
            elif Size(E)>1 then flat:=flat+1;
            fi;
          od;
        od;
      od;
    od;
  od;
  Print("mixed: covers=",sc," admissible=",ec," strict=",strict," sharp=",tight,
        " noncentral=",noncentral," flat nontrivial=",flat," primes=",primes,
        " base types=",Length(bases),"\n");
end;;

V2boundaries := function()
  local P,Q,g,a,b,N,pi,A,rawlifts,orders,G,H,im,q,f,pairs,D,T,u,v,j,proj,iso;
  P:=DihedralGroup(IsPcGroup,32);
  a:=First(Elements(P),x->Order(x)=16);
  b:=First(Elements(P),x->Order(x)=2 and x<>a^8);
  N:=Subgroup(P,[a^4]); pi:=NaturalHomomorphismByNormalSubgroup(P,N);
  Q:=Image(pi); A:=AutomorphismGroup(P);
  rawlifts:=Filtered(Elements(A),f->ForAll([a,b],x->Image(pi,Image(f,x))=Image(pi,x)^Image(pi,a)));
  orders:=Collected(List(rawlifts,Order));
  V2assert(IdGroup(Q)=[8,3] and Size(Intersection(N,Centre(P)))=2 and
           Length(rawlifts)>0 and ForAll(rawlifts,f->4 mod Order(f)<>0),"successor lacks section");
  Print("D32 -> D8: automorphism orders above a rotation: ",orders,"\n");

  # Drop ALL surjectivity assumptions; look for a return over the diagonal S3.
  G:=SymmetricGroup(3); Q:=DirectProduct(G,G);
  P:=DirectProduct(G,CyclicGroup(IsPermGroup,2));
  u:=Embedding(Q,1); v:=Embedding(Q,2); proj:=Projection(P,1);
  g:=GeneratorsOfGroup(P);
  pi:=GroupHomomorphismByImages(P,Q,g,List(g,x->Image(u,Image(proj,x))*Image(v,Image(proj,x))));
  H:=Image(pi); A:=AutomorphismGroup(P); j:=IsomorphismPermGroup(A);
  D:=DirectProduct(Q,Image(j)); pairs:=[];
  for q in Elements(Q) do
    for f in Elements(A) do
      if ForAll(g,x->Image(pi,Image(f,x))=Image(pi,x)^q) then
        Add(pairs,Image(Embedding(D,1),q)*Image(Embedding(D,2),Image(j,f)));
      fi;
    od;
  od;
  T:=Subgroup(D,pairs);
  iso:=IsomorphismGroups(P,T);
  V2assert(Size(H)=6 and Normalizer(Q,H)=H and Size(T)=Length(pairs) and iso<>fail
           and Image(Projection(D,1),T)=H and Size(Centre(P))=2 and Kernel(pi)=Centre(P)
           and Image(iso,Kernel(pi))=Kernel(RestrictedMapping(Projection(D,1),T)),"nononto return");
  Print("nononto: |P|=",Size(P)," |Q|=",Size(Q)," |image|=",Size(H)," |T|=",Size(T),
        " return modulo Aut(diag S3) (all inner)\n");

  Q:=ElementaryAbelianGroup(4);
  P:=DirectProduct(Q,CyclicGroup(2));
  N:=Kernel(Projection(P,1));
  A:=Group(V2relative(P,N,GeneratorsOfGroup(P)));
  V2assert(Size(A)=4 and Exponent(A)=2 and Size(P)=8,"weak return");
  Print("C2^3 -> C2^2: successor C2^4 admits onto non-isomorphic return\n");
end;;
V2boundaries();
V2sweep();
Print("Lnd4a VER2 PASS\n");
QUIT;

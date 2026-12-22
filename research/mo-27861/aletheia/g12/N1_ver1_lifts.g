SizeScreen([210,100]);;
Print("GAP ",GAPInfo.Version,"\n");
BruteLifts:=function()
 local n,i,P,A,N,pi,Q,elts,lifted,F,T,a,x,phi,lambdas,
       cases,nonabelian,strict,witness,tests;
 cases:=0; nonabelian:=0; strict:=0; tests:=0; witness:=fail;
 for n in Concatenation([1..12],[16,32]) do
   for i in [1..NrSmallGroups(n)] do
     P:=SmallGroup(n,i);
     if not IsNilpotentGroup(P) then continue; fi;
     A:=AutomorphismGroup(P);
     if Size(A)>128 then continue; fi;
     for N in NormalSubgroups(P) do
       if n=32 and (Size(N)<>4 or IsSubgroup(N,DerivedSubgroup(P))) then continue; fi;
       pi:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=Image(pi); elts:=Elements(Q);
       lifted:=Filtered(Elements(A),a->Image(a,N)=N);
       F:=function(a,q) return Image(pi,Image(a,PreImagesRepresentative(pi,q))); end;
       lambdas:=Set(List(lifted,a->List(elts,q->F(a,q))));
       T:=Filtered(Cartesian(elts,lifted),x->ForAll(elts,q->F(x[2],q)=q^x[1]));
       if Size(T)*Length(lambdas)<>Size(Q)*Length(lifted) then Error("T size"); fi;
       if not ForAll(elts,q->List(elts,x->x^q) in lambdas) then Error("inner does not lift"); fi;
       for a in SmallGeneratingSet(Group(lifted)) do
         for x in T do
           phi:=[F(a,x[1]),x[2]^a];
           if not phi in T then Error("conjugate missing"); fi;
           tests:=tests+1;
         od;
       od;
       if IsAbelian(Q) and Length(lambdas)<Size(AutomorphismGroup(Q)) then
         strict:=strict+1;
         if witness=fail then witness:=[[n,i],IdGroup(Q),Length(lambdas),Size(AutomorphismGroup(Q))]; fi;
       fi;
       cases:=cases+1;
       if not IsAbelian(Q) then nonabelian:=nonabelian+1; fi;
     od;
   od;
 od;
 Print("covers=",cases," nonabelian Q=",nonabelian," conjugate membership tests=",tests,
       " strict on abelian Q=",strict," first [P,Q,Lambda,AutQ]=",witness,"\nDONE\n");
end;;
BruteLifts();
QUIT;

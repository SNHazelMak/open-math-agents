LoadPackage("autpgrp");;
Scan := function(abc)
  local A,U,T,reps,h,G,R,j,n,pow2,smallest,hits,near,ab,np2,minp2;
  A:=AbelianGroup(IsPcGroup,abc);
  U:=AutomorphismGroup(A);
  T:=CyclicGroup(IsPcGroup,2);
  reps:=Filtered(List(ConjugacyClasses(U),Representative),x->Order(x)<=2);
  n:=2*Size(A); smallest:=infinity; minp2:=infinity; hits:=0; near:=0; np2:=0;
  Print("FAMILY ",abc," |G|=",n," actions=",Length(reps),"\n");
  for j in [1..Length(reps)] do
    h:=reps[j];
    G:=SemidirectProduct(T,GroupHomomorphismByImages(T,U,[T.1],[h]),A);
    R:=AutomorphismGroupPGroup(G);
    pow2:=Set(Factors(R.size))=[2];
    if pow2 then
      np2:=np2+1;
      if R.size<minp2 then minp2:=R.size; fi;
    fi;
    if R.size<smallest then smallest:=R.size; fi;
    if R.size<n then
      near:=near+1;
      Print(" SHRINK j=",j," aut=",R.size," pow2=",pow2,
            " class=",NilpotencyClassOfGroup(G),
            " z=",AbelianInvariants(Centre(G)),
            " ab=",AbelianInvariants(G/DerivedSubgroup(G)),"\n");
    fi;
    if R.size=n then
      hits:=hits+1;
      Print(" EQUAL j=",j," aut=",R.size," pow2=",pow2,
            " class=",NilpotencyClassOfGroup(G),
            " z=",AbelianInvariants(Centre(G)),
            " ab=",AbelianInvariants(G/DerivedSubgroup(G)),"\n");
    fi;
    if pow2 and R.size>n and R.size<=4*n then
      Print(" GROW4 j=",j," aut=",R.size,
            " class=",NilpotencyClassOfGroup(G),
            " z=",AbelianInvariants(Centre(G)),
            " ab=",AbelianInvariants(G/DerivedSubgroup(G)),"\n");
    fi;
  od;
  Print("SUMMARY ",abc," hits=",hits," shrink=",near," smallest=",smallest,
        " aut2=",np2," minaut2=",minp2,"\n");
end;;
for abc in [[128,4,2],[256,4,2],[64,8,2],[128,8,2],[128,4,4]] do
  Scan(abc);
od;
Print("DONE\n");
QUIT;

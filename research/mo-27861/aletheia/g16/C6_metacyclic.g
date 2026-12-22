LoadPackage("autpgrp");;

BuildMetaExt := function(A,h,z,q)
  local F,x,t,e,ez,pcgs,a;
  F:=FreeGroup("x","t");; x:=F.1; t:=F.2;
  pcgs:=Pcgs(A); a:=LogInt(Size(A),2);
  e:=Sum([1..a],i->ExponentsOfPcElement(pcgs,h(A.1))[i]*2^(i-1));
  ez:=Sum([1..a],i->ExponentsOfPcElement(pcgs,z)[i]*2^(i-1));
  return Image(IsomorphismPcGroup(
    F/[x^(2^a),t^-1*x*t*x^((-e) mod 2^a),t^q*x^((-ez) mod 2^a)]));
end;

CocycleMeta := function(A,h,q)
  local fixed,norm;
  fixed:=Subgroup(A,Filtered(Elements(A),x->h(x)=x));
  norm:=Subgroup(A,List(Elements(A),x->Product([0..q-1],i->Image(h^i,x))));
  return List(RightCosets(fixed,norm),Representative);
end;

MetaRow := function(logord,q)
  local A,U,reps,j,h,zs,k,P,AR,eligible,equalAll,extensions;
  A:=CyclicGroup(IsPcGroup,2^(logord-LogInt(q,2)));
  U:=AutomorphismGroup(A);
  reps:=Filtered(List(ConjugacyClasses(U),Representative),
                x->Order(x)<=q and q mod Order(x)=0);
  extensions:=0; eligible:=0; equalAll:=0;
  Print("META q=",q," |P|=",2^logord," actions=",Length(reps),"\n");
  for j in [1..Length(reps)] do
    h:=reps[j]; zs:=CocycleMeta(A,h,q);
    for k in [1..Length(zs)] do
      P:=BuildMetaExt(A,h,zs[k],q); extensions:=extensions+1;
      if Size(P)<>2^logord then Error("meta wrong size"); fi;
      if NilpotencyClassOfGroup(P)>=3 and Exponent(Centre(P))>=4 and
         Size(P)/Size(Centre(P))>=16 then
        eligible:=eligible+1; AR:=AutomorphismGroupPGroup(P);
        if AR.size=Size(P) then
          equalAll:=equalAll+1;
          Print(" META_HIT q=",q," order=",2^logord," j=",j," k=",k,
                " split=",IsOne(zs[k])," Z=",AbelianInvariants(Centre(P)),
                " U=",AbelianInvariants(P/DerivedSubgroup(P)),
                " class=",NilpotencyClassOfGroup(P),"\n");
        fi;
      fi;
    od;
  od;
  Print("META_SUMMARY q=",q," order=",2^logord," extensions=",extensions,
        " eligible=",eligible," equal_eligible=",equalAll,"\n");
end;

for lo in [9..12] do MetaRow(lo,Q0); od;
Print("META_DONE\n"); QUIT;

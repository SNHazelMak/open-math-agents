SearchRow := function(a,b,q)
  local A,U,reps,j,h,zs,k,P,AR,fp,asize,count,nonsplit,eligible,equalAll,unique;
  A:=AbelianGroup(IsPcGroup,[2^a,2^b]); U:=AutomorphismGroup(A);
  reps:=Filtered(List(ConjugacyClasses(U),Representative),x->Order(x)<=q and IsInt(Order(x)) and q mod Order(x)=0);
  Print("ROW q=",q," a=",a," b=",b," actions=",Length(reps),"\n");
  unique:=[]; count:=0; nonsplit:=0; eligible:=0; equalAll:=0;
  for j in [1..Length(reps)] do
    h:=reps[j]; zs:=CocycleReps(A,h,q);
    Print(" ACTION ",j," cocycles=",Length(zs),"\n");
    for k in [1..Length(zs)] do
      P:=BuildCyclicExt(A,h,zs[k],q); count:=count+1;
      if not IsOne(zs[k]) then nonsplit:=nonsplit+1; fi;
      if Size(P)<>2^(a+b+LogInt(q,2)) then Error("wrong extension order"); fi;
      if NilpotencyClassOfGroup(P)>=3 and
         Exponent(Centre(P))>=4 and Size(P)/Size(Centre(P))>=16 then
        eligible:=eligible+1;
        AR:=AutomorphismGroupPGroup(P); asize:=AR.size;
        if asize=Size(P) then
          equalAll:=equalAll+1;
          fp:=C6Fingerprint(P);
          Print(" HIT j=",j," k=",k," split=",IsOne(zs[k])," fp=",fp,"\n");
          if ForAll(unique,Q->IsomorphismGroups(P,Q)=fail) then Add(unique,P); fi;
        fi;
      fi;
    od;
  od;
  Print("SUMMARY q=",q," a=",a," b=",b," extensions=",count," nonsplit=",nonsplit,
        " eligible=",eligible," equal_eligible=",equalAll,
        " unique_hits=",Length(unique),"\n");
  return unique;
end;

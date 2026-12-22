# Independent local checks for the analytic bound, not a scan capped at a tower order.
SizeScreen([190,40]);;
T1Check := function(n)
  local i,G,Z,I,Q,v,h,V,ab,zz,a,b,F,D,j,delta,B,L,T,c,g,az,first,
        hom,eq,act,cyc,nonab,class3,twos,exact,high,larger,outer,fac;
  nonab:=0; class3:=0; twos:=0; exact:=0; high:=0; larger:=0; outer:=0;
  for i in [1..NrSmallGroups(n)] do
    G:=SmallGroup(n,i);
    if IsAbelian(G) then continue; fi;
    nonab:=nonab+1;
    Z:=Centre(G); I:=G/Z; Q:=I/Centre(I);
    ab:=Reversed(SortedList(AbelianInvariants(G)));
    zz:=AbelianInvariants(Z);
    if Size(Q)>1 then
      class3:=class3+1; v:=LogInt(Size(Q),2); h:=LogInt(Exponent(Q),2);
      if Size(DerivedSubgroup(I))>2^Sum([h..v-1]) then Error("derived bound ",n," ",i); fi;
      if Size(I)>2^(Sum([h..v-1])+h)*ab[2]*Product(ab{[2..Length(ab)]}) then
        Error("combined bound ",n," ",i);
      fi;
    fi;
    # Test every automorphism group through 64, and every potential high-centre
    # case through 128, independently of the stored census.
    if n>64 and (Length(zz)<2 or Maximum(zz)<4) then continue; fi;
    B:=AutomorphismGroup(G);
    if Size(B)<>2^LogInt(Size(B),2) then continue; fi;
    twos:=twos+1; F:=FrattiniSubgroup(G);
    delta:=0;
    for j in Set(zz) do
      D:=ClosureGroup(DerivedSubgroup(G),Agemo(G,2,LogInt(j,2)));
      if ForAny(Elements(Z),z->Order(z)=j and not z^(j/2) in D) then delta:=delta+1; fi;
    od;
    hom:=Product(ab,a->Product(zz,b->Minimum(a,b)));
    if Size(B)*2^delta<hom*Size(Q) then Error("central count ",n," ",i); fi;
    if n<=64 then
      L:=InnerAutomorphismsAutomorphismGroup(B); T:=Centralizer(B,L);
      if Size(T)*2^delta<>hom or Size(Intersection(T,L))<>Size(Centre(I)) then
        Error("central kernel ",n," ",i);
      fi;
      exact:=exact+1;
    fi;
    az:=Omega(Z,2,1);
    if not ForAll(GeneratorsOfGroup(Centre(B)),a->
         ForAll(GeneratorsOfGroup(az),z->Image(a,z)=z)) then Error("fixed Omega ",n," ",i); fi;
    if Exponent(Centre(B))>=Exponent(Z) and Exponent(Z)>1 then
      high:=high+1;
      if Exponent(Intersection(Z,F))<>Exponent(Z) or ab[1]<Exponent(Z) then
        Error("exponent propagation ",n," ",i);
      fi;
      if hom/2^delta<Exponent(Z)*2^(Length(zz)*Length(ab)-2) then
        Error("uniform bound ",n," ",i);
      fi;
      if Maximum(zz)>=4 and Length(zz)=2 then larger:=larger+1; fi;
    fi;
    if Length(zz)=2 and zz[1]<>zz[2] and Size(Intersection(az,DerivedSubgroup(G)))=4 then
      act:=ForAny(GeneratorsOfGroup(B),a->ForAny(GeneratorsOfGroup(az),z->Image(a,z)<>z));
      if act then
        outer:=outer+1;
        if Size(B)*2^delta<2*hom*Size(Q) then Error("extra action ",n," ",i); fi;
      fi;
    fi;
  od;
  Print(n," nonabelian=",nonab," class>=3=",class3," Aut2-tested=",twos,
    " kernel=",exact," high=",high," high-noncyclic-rank2=",larger," action-index=",outer,"\n");
end;;
for n in [8,16,32,64,128] do T1Check(n); od;
Print("T1 CHECK PASS\n");
QUIT;

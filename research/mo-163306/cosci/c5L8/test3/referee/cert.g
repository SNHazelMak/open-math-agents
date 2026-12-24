SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Independent certificate for H4.1--H4.3, not a witness search.
# Enumerates normal index-4 cyclic-quotient subgroups of Y0 x C2^d.

Cert:=function()
  local a, b, y0, x, d, z, zz, n1019, n2151, j, cyc, ab, bad, sqOut, phi, der;
  a:=SmallGroup(128,1019); b:=SmallGroup(128,2151);
  Print("Phi orders ",Size(FrattiniSubgroup(a))," ",Size(FrattiniSubgroup(b)),
        " derived ",Size(DerivedSubgroup(a))," ",Size(DerivedSubgroup(b)),"\n");
  Assert(0,Size(FrattiniSubgroup(a))=8 and Size(FrattiniSubgroup(b))=4);
  Assert(0,Size(DerivedSubgroup(a))=4 and Size(DerivedSubgroup(b))=2);
  y0:=DirectProduct(a,CyclicGroup(2));
  Assert(0,IdGroup(y0)=[256,27002]);
  Assert(0,IsElementaryAbelian(Centre(y0)) and Index(y0,Centre(y0))=8);
  Assert(0,Size(FrattiniSubgroup(y0))=8 and Size(DerivedSubgroup(y0))=4);
  zz:=Filtered(AsList(Centre(y0)),u->Order(u)=2 and u<>One(y0));
  n1019:=Number(zz,u->IdGroup(y0/Subgroup(y0,[u]))=[128,1019]);
  n2151:=Number(zz,u->IdGroup(y0/Subgroup(y0,[u]))=[128,2151]);
  Print("nonzero central involutions ",Length(zz)," to 1019 ",n1019," to 2151 ",n2151,"\n");
  Assert(0,n1019=24 and n2151=1);
  z:=First(zz,u->IdGroup(y0/Subgroup(y0,[u]))=[128,2151]);
  Print("2151 deletion in derived ",z in DerivedSubgroup(y0)," in Frattini ",z in FrattiniSubgroup(y0),"\n");
  Assert(0,z in DerivedSubgroup(y0));
  # The N-side kernel lies in Phi; only the 24 M-side deletions split.
  Assert(0,z in FrattiniSubgroup(y0));
  for d in [0..2] do
    if d=0 then x:=y0;
    else x:=DirectProduct(y0,ElementaryAbelianGroup(2^d)); fi;
    phi:=FrattiniSubgroup(x); der:=DerivedSubgroup(x);
    Assert(0,Size(phi)=8 and Size(der)=4);
    Assert(0,IsElementaryAbelian(Centre(x)) and Index(x,Centre(x))=8);
    cyc:=0; ab:=0; bad:=0; sqOut:=0;
    for j in NormalSubgroups(x) do
      if Index(x,j)=4 and IsCyclic(x/j) then
        cyc:=cyc+1;
        if IsAbelian(j) then
          ab:=ab+1;
          if ForAny(AsList(j),g->not g^2 in der) then
            sqOut:=sqOut+1;
          else
            bad:=bad+1;
            Print("COUNTEREXAMPLE d=",d," abelian J with J^2 <= X'\n");
          fi;
        fi;
      fi;
    od;
    Print("d=",d," |X|=",Size(x)," cyclic-index-4 normals ",cyc,
          " abelian ",ab," with square outside derived ",sqOut," bad ",bad,"\n");
    Assert(0,bad=0 and cyc>0);
  od;
end;;
Cert();
QUIT;

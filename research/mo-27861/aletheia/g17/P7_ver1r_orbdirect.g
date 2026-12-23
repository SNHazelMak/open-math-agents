# Verifier: per-orbit direct check of P7 Section 5 on the rows with few orbits.
# For EVERY orbit, build a representative, compute |Aut P| directly and compare
# with 2^h Q / b; also check centre, central quotient and min |Aut P| >= 2048.
Read("../g16/P5_check.g");
OnBreak:=function() Print("BREAKERROR\n"); FORCE_QUIT_GAP(1); end;;
CosetTableDefaultMaxLimit:=2^26;;
rows:=[[4,3,[64]],[5,9,[32]],[5,24,[32]],[6,8,[16]],[7,65,[8]],[7,75,[8]],
       [8,94,[4]],[8,103,[4]],[8,192,[4]],[8,194,[4]],[8,332,[4]],[8,333,[4]],[8,396,[4]],
       [6,67,[16]],[4,3,[32,2]]];;
bad:=0;; tot:=0;;
for row in rows do
  m:=row[1]; i:=row[2]; z:=row[3];
  I:=SmallGroup(2^m,i); ZG:=AbelianGroup(z);
  c:=P5Cover(I,Maximum(Exponent(ZG),Maximum(Concatenation([1],AbelianInvariantsMultiplier(I)))));
  t:=P5Orbits(c,ZG);
  mn:=infinity; ids:=[];
  for o in t.orbs do
    P:=P5Build(c,ZG,t.good[Minimum(o)]);
    a:=Size(AutomorphismGroup(P)); tot:=tot+1;
    if a*Length(o)<>t.h*t.both or IdGroup(P/Centre(P))<>[2^m,i]
       or AbelianInvariants(Centre(P))<>AbelianInvariants(ZG) then
      bad:=bad+1; Print("BAD ",[m,i,z,Length(o),a,t.h*t.both],"\n");
    fi;
    mn:=Minimum(mn,a);
  od;
  Print("ROW ",[m,i,z]," orbits ",Length(t.orbs)," marked ",Length(t.good)," minAut ",mn,"\n");
od;
Print("ORBDIRECT total ",tot," bad ",bad,"\n");
QUIT;

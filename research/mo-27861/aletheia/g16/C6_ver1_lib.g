LoadPackage("autpgrp");;
VBuild := function(gens,ords,th,z,q)
  local n,F,X,t,lookup,W,rels,i,j,tup,g;
  n:=Length(gens); F:=FreeGroup(n+1); X:=GeneratorsOfGroup(F){[1..n]}; t:=F.(n+1);
  lookup:=NewDictionary(gens[1],true);
  for tup in Cartesian(List(ords,o->[0..o-1])) do
    g:=Product([1..n],i->gens[i]^tup[i]);
    AddDictionary(lookup,g,Product([1..n],i->X[i]^tup[i]));
  od;
  W:=g->LookupDictionary(lookup,g);
  rels:=List([1..n],i->X[i]^ords[i]);
  for i in [1..n] do for j in [i+1..n] do Add(rels,Comm(X[i],X[j])); od; od;
  for i in [1..n] do Add(rels,t^-1*X[i]*t/W(Image(th,gens[i]))); od;
  Add(rels,t^q/W(z));
  return Image(IsomorphismPcGroup(F/rels));
end;
VRow := function(ords,q,ctl)
  local A,gens,U,ths,th,z,fix,P,tot,elig,hit,raw,m;
  A:=AbelianGroup(ords); gens:=GeneratorsOfGroup(A);
  if List(gens,Order)<>ords or Size(A)<>Product(ords) then Error("gens"); fi;
  m:=Product(ords)*q;
  U:=AutomorphismGroup(A);
  ths:=Filtered(Elements(U),x->IsOne(x^q));
  tot:=0; elig:=0; hit:=0; raw:=0;
  for th in ths do
    fix:=Filtered(Elements(A),x->Image(th,x)=x);
    for z in fix do
      P:=VBuild(gens,ords,th,z,q); tot:=tot+1;
      if Size(P)<>m then Error("size"); fi;
      if ctl then
        if AutomorphismGroupPGroup(P).size=m then raw:=raw+1; fi;
      fi;
      if NilpotencyClassOfGroup(P)>=3 and Exponent(Centre(P))>=4 and Size(P)/Size(Centre(P))>=16 then
        elig:=elig+1;
        if AutomorphismGroupPGroup(P).size=m then hit:=hit+1;
          Print("HIT ",ords," q=",q," ",AbelianInvariants(Centre(P)),"\n"); fi;
      fi;
    od;
  od;
  Print("VROW ords=",ords," q=",q," thetas=",Length(ths)," pairs=",tot," eligible=",elig," hits=",hit," unfiltered_equal=",raw,"\n");
end;
VRowSample := function(ords,q,N)
  local A,gens,U,ths,th,z,fix,P,tot,elig,hit,m,k;
  A:=AbelianGroup(ords); gens:=GeneratorsOfGroup(A);
  if List(gens,Order)<>ords then Error("gens"); fi;
  m:=Product(ords)*q; U:=AutomorphismGroup(A);
  ths:=Filtered(Elements(U),x->IsOne(x^q));
  tot:=0; elig:=0; hit:=0;
  for k in [1..N] do
    th:=Random(ths); fix:=Filtered(Elements(A),x->Image(th,x)=x); z:=Random(fix);
    P:=VBuild(gens,ords,th,z,q); tot:=tot+1;
    if Size(P)<>m then Error("size"); fi;
    if NilpotencyClassOfGroup(P)>=3 and Exponent(Centre(P))>=4 and Size(P)/Size(Centre(P))>=16 then
      elig:=elig+1;
      if AutomorphismGroupPGroup(P).size=m then hit:=hit+1; Print("HIT\n"); fi;
    fi;
  od;
  Print("VSAMPLE ords=",ords," q=",q," thetas=",Length(ths)," sampled=",tot," eligible=",elig," hits=",hit,"\n");
end;

Read("../screenlib.g");;
ScreenSelfTest();

VerifyL2p2 := function()
  local n,i,id,p,c,z,d,e,m,a,b,iso,t,h,k,alpha,f,s,gens,om,vals,x,
        eq,low,expected,file,line,fields,nontrivial,counts,high,maps,
        moving,largerPower,orderTest,small,controls;
  expected := [];
  file := InputTextFile("L2p2_check2.out");
  while not IsEndOfStream(file) do
    line := ReadLine(file);
    if line <> fail and StartsWith(line,"LOW ") then
      fields := SplitString(line,""," ,[]\n\r");
      if fields[4] <> "classAut=2" then ScreenFail("LOW line"); fi;
      Add(expected,[Int(fields[2]),Int(fields[3])]);
    fi;
  od;
  CloseStream(file);
  low := []; eq := []; counts := [0,0]; high := 0; maps := 0;
  nontrivial := 0; moving := fail; largerPower := fail; small := [0,0,0,0];
  controls := [ [16,8], [32,9], [64,6] ];
  for n in [8,16,32,64,128] do
    for i in [1..NrSmallGroups(n)] do
      id := [n,i]; p := SmallGroup(n,i); c := NilpotencyClassOfGroup(p);
      if c=3 and (n<128 or i<=497) then
        a := AutomorphismGroup(p);
        if Size(a) <> 2^LogInt(Size(a),2) then continue; fi;
        b := Image(IsomorphismPcGroup(a));
        if not IsAbelian(b) and IsSubgroup(Centre(b),DerivedSubgroup(b)) then
          Add(low,id);
          if id in controls then Print(id, ": class 3 to 2, |Aut|=",Size(b),"\n"); fi;
        fi;
        continue;
      fi;
      if c<>2 then continue; fi;
      a := AutomorphismGroup(p);
      if Size(a) <> 2^LogInt(Size(a),2) then continue; fi;
      z := Centre(p); d := DerivedSubgroup(p); e := Exponent(z); m := Exponent(d);
      if Exponent(p/z)<>m then ScreenFail("commutator exponent"); fi;
      counts[1] := counts[1]+1;
      if Size(z)<=4 then
        if Size(z)=2 then k:=1;
        elif e=4 then k:=2;
        elif z=FrattiniSubgroup(p) then k:=3;
        else k:=4; fi;
        small[k] := small[k]+1;
      fi;
      if e=2 then counts[2] := counts[2]+1; continue; fi;
      high := high+1;
      iso := IsomorphismPcGroup(a); b := Image(iso);
      s := Exponent(Centre(b)); orderTest := Exponent(b/DerivedSubgroup(b));
      if s=e then Add(eq,[n,i,e,orderTest]); fi;
      if Minimum(s,orderTest)>=e then ScreenFail("high non-drop"); fi;
      gens := GeneratorsOfGroup(p);
      h := ClosureGroup(d,List(gens,x->x^m));
      k := ClosureGroup(d,List(gens,x->x^e));
      om := Filtered(Elements(z),x->x^m=One(p));
      for t in Elements(Centre(b)) do
        maps := maps+1;
        alpha := PreImagesRepresentative(iso,t);
        f := x->x^-1*Image(alpha,x);
        vals := List(gens,f);
        if not ForAll(vals,x->x in z and x in h) or not ForAll(om,x->f(x)=One(p)) then
          ScreenFail(Concatenation("unsquared or Omega ",String(id)));
        fi;
        if m=e then
          if Order(t)>1 then nontrivial := nontrivial+1; fi;
          if Maximum(List(vals,Order))<>Order(t) or
             not ForAll(gens,x->Image(alpha^-1,x)=x*f(x)^-1) then
            ScreenFail("order or inverse");
          fi;
        else
          if moving=fail and ForAny(GeneratorsOfGroup(z),x->f(x)<>One(p)) then moving:=id; fi;
          if largerPower=fail and ForAny(vals,x->not x in k) then largerPower:=id; fi;
        fi;
      od;
    od;
    Print("through ",n,": [total,E=2]=",counts,", high=",high,", maps=",maps,
          ", class 3 to 2 (prefix)=",Length(low),"\n");
  od;
  if low<>expected or Length(low)<>252 or not IsSubset(low,controls) then
    ScreenFail("LOW records differ");
  fi;
  Print("All 252 LOW rows matched, stopping at ",Last(low),"\n");
  Print("Higher centre equalities [n,i,E,abelian exponent]: ",eq,"\n");
  Print("Small centre classes: ",small,"; nonidentity m=E maps: ",nontrivial,"\n");
  Print("First moving centre: ",moving,"; first failure replacing m by E: ",largerPower,"\n");
  if counts<>[865,655] or high<>210 or maps<>10394 or nontrivial<>24 or
     small<>[1,3,87,1] or Length(eq)<>5 or moving=fail then ScreenFail("counts"); fi;
end;;
VerifyL2p2();
ScreenPass();

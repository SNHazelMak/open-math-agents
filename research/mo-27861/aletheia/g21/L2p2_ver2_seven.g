Read("../screenlib.g");;
ScreenSelfTest();

CheckSeven := function()
  local ps,p,d,e,m,z,pi,b,be,bm,iso,t,alpha,x,v,ex,failures,count,all;
  ps := List([[64,28],[128,45],[128,107],[128,130],[128,841]],id->SmallGroup(id[1],id[2]));
  Add(ps,DirectProduct(ps[1],CyclicGroup(4)));
  Add(ps,DirectProduct(ps[1],CyclicGroup(8)));
  all := 0;
  for p in ps do
    z := Centre(p); d := DerivedSubgroup(p); e := Exponent(z); m := Exponent(d);
    pi := NaturalHomomorphismByNormalSubgroup(p,d); b := Image(pi);
    be := Subgroup(b,Set(Elements(b),x->x^e));
    bm := Subgroup(b,Set(Elements(b),x->x^m));
    iso := IsomorphismPcGroup(AutomorphismGroup(p));
    failures := 0; count := 0; ex := fail;
    for t in Elements(Centre(Image(iso))) do
      alpha := PreImagesRepresentative(iso,t);
      count := count+1;
      v := Set(Elements(p), x->x^-1*Image(alpha,x));
      if not ForAll(v,x->Image(pi,x) in bm) then ScreenFail("main containment"); fi;
      if not ForAll(v,x->Image(pi,x) in be) then
        failures := failures+1;
        if m=e then ScreenFail("equal exponent containment"); fi;
        if ex=fail then
          x := First(v,x->not Image(pi,x) in be);
          ex := [Order(t),Order(x),Size(Kernel(pi))*Size(be),Exponent(PreImage(pi,be))];
        fi;
      fi;
    od;
    all := all+count;
    Print("order ",Size(p),", id ",SafeId(p),", [m,E,total,failed E-test] = ",
          [m,e,count,failures],"\n");
    if ex<>fail then
      Print("Witness: [ord alpha,ord f(x),size and exponent of E-power-derived] = ",ex,"\n");
    fi;
  od;
  Print("All ",all," actions pass the m-test; E-test required only if m=E.\n");
end;;
CheckSeven();
ScreenPass();

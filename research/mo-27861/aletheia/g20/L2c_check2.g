Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([50,50]);;

Is2Power := function(n)
  return n > 0 and Set(Factors(n)) = [2];
end;;

Shapes := [
  [128,4,2],
  [256,4,2],
  [64,8,2],
  [128,8,2],
  [128,4,4]
];;

CheckShape := function(inv)
  local A,U,T,reps,i,h,phi,G,B,n,nb,all,classes,two,bad;
  A := AbelianGroup(IsPcGroup,inv);
  U := AutomorphismGroup(A);
  T := CyclicGroup(IsPcGroup,2);
  reps := Filtered(List(ConjugacyClasses(U),Representative),
                   h -> Order(h)<=2);
  classes := [];
  two := 0;
  bad := 0;
  n := 2*Size(A);
  for i in [1..Length(reps)] do
    h := reps[i];
    phi := GroupHomomorphismByImages(T,U,[T.1],[h]);
    if phi = fail then Error("bad C2 action"); fi;
    G := SemidirectProduct(T,phi,A);
    B := AutSucc(G);
    nb := Size(B);
    if nb = 0 then Error("zero automorphism group"); fi;
    if Is2Power(nb) then
      two := two+1;
      if nb <= n then
        bad := bad+1;
        Print("BAD ",inv," action=",i," |G|=",n," |Aut G|=",nb,"\n");
      fi;
    fi;
    Add(classes,rec(action:=i,aut:=nb,binary:=Is2Power(nb)));
  od;
  all := Minimum(List(classes,r->r.aut));
  Print("INDEPENDENT ",inv," |G|=",n," action classes=",Length(reps),
        " binary successors=",two," min|Aut|=",all,
        " nonincreasing binary=",bad,"\n");
  if bad <> 0 or all <= n then Error("unexpected nonincreasing edge"); fi;
end;;

for shape in Shapes do CheckShape(shape); od;
Print("L2c CHECK2 PASS\n");
QUIT;

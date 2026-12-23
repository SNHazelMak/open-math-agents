# Verifier V4: independent orbit count of u-invariant alternating forms under f_{r,a}
for k in [2..11] do
  Fq := GF(2); o := One(Fq);
  # R = F2[s]/(s^k); elements as coefficient vectors length k
  Mul := function(a,b) local c,i,j; c:=List([1..k],i->0*o);
    for i in [1..k] do for j in [1..k-i+1] do c[i+j-1]:=c[i+j-1]+a[i]*b[j]; od; od; return c; end;
  Pow := function(a,n) local r; r:=List([1..k],i->0*o); r[1]:=o; while n>0 do r:=Mul(r,a); n:=n-1; od; return r; end;
  u := List([1..k],i->0*o); u[1]:=o; if k>1 then u[2]:=o; fi;
  one := List([1..k],i->0*o); one[1]:=o;
  q := 1; while q<k do q:=2*q; od;
  # f_{r,a}: s^{i-1} -> a*(u^r-1)^{i-1}; matrix rows = images
  FM := function(r,a) local t; t := Pow(u, r mod (2*q)) - one;
    return List([1..k],i->Mul(a,Pow(t,i-1))); end;
  U := FM(1,one); # sanity: s^{i-1}->s^{i-1}
  Ev := function(i) local v; v:=List([1..k],j->0*o); v[i]:=o; return v; end;
  Uu := List([1..k],i->Mul(u, Ev(i)));  # multiplication by u
  # invariant alternating forms: solve linear system on upper-triangular entries
  pairs := Combinations([1..k],2);
  basis := List(pairs,function(p) local B; B:=NullMat(k,k,Fq); B[p[1]][p[2]]:=o; B[p[2]][p[1]]:=o; return B; end);
  sys := List(basis,B->Concatenation(Uu*B*TransposedMat(Uu)-B));
  if Length(sys)=0 then inv:=[NullMat(k,k,Fq)]; else
    ns := NullspaceMat(sys);
    inv := List(Enumerator(VectorSpace(Fq,ns,Zero(Fq)*[1..Length(pairs)])),c->Sum([1..Length(pairs)],t->c[t]*basis[t])+NullMat(k,k,Fq));
  fi;
  gens := Concatenation([FM(-1,one),FM(5,one),FM(3,one)],
          List([1..k-1],j->FM(1,one+Ev(j+1))));
  # orbits of forms B -> F B F^T
  inv := Set(inv);
  orbs := [];
  rest := ShallowCopy(inv);
  while Length(rest)>0 do
    orb := [rest[1]]; i := 1;
    while i<=Length(orb) do
      for g in gens do B := g*orb[i]*TransposedMat(g); if not B in orb then Add(orb,B); fi; od;
      i := i+1;
    od;
    if not IsSubset(inv,orb) then Error("not invariant"); fi;
    Add(orbs,[RankMat(orb[1]),Length(orb)]);
    SubtractSet(rest,orb);
  od;
  Print("K ",k," #forms ",Length(inv)," orbits[rank,size] ",Collected(orbs),"\n");
  for t in orbs do m:=t[1]/2; if t[2]<>2^Maximum(0,m-2) then Print("  ORBIT SIZE MISMATCH ",t,"\n"); fi; od;
od;
QUIT_GAP(0);


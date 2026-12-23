Read("census.g");;
Read("G1_lib.g");;

VerifyIndependently := function(n,i,census,s)
  local p,z,phi,b,a,inn,outer,gens,j,k,t,y,f,e,u,d,r,fix,hom,w,zd,h2;
  p:=SmallGroup(n,i);
  if IsAbelian(p) then return; fi;
  z:=Centre(p); phi:=FrattiniSubgroup(p); b:=DerivedSubgroup(p);
  a:=AutomorphismGroup(p); inn:=InnerAutomorphismsAutomorphismGroup(a);
  outer:=Index(a,inn);
  if Size(a)<>census then Error("census mismatch ",n," ",i); fi;
  s.direct:=s.direct+1;
  gens:=MinimalGeneratingSet(p);
  e:=Exponent(z); u:=p/b; d:=Length(gens);
  k:=Size(Centre(p/z));
  # Count homomorphisms by torsion sizes instead of cyclic-factor gcd products.
  hom:=Product(AbelianInvariants(u),l->Number(Elements(z),x->x^l=One(p)));
  w:=p/ClosureGroup(z,b); zd:=Intersection(z,b);
  h2:=Product(AbelianInvariants(w),l->Number(Elements(zd),x->x^l=One(p)));
  if k>h2 then Error("B ",n," ",i); fi;
  if IsSubgroup(phi,z) then
    if hom>outer*k or (Exponent(u)>=e and outer*k<Size(z)*2^(d-1)) then
      Error("A ",n," ",i);
    fi;
  else
    # Deliberately include elementary centres: the involution comes from P'.
    t:=First(Elements(zd),x->Order(x)=2);
    if t=fail or not t in phi then Error("missing central involution"); fi;
    y:=First(Elements(z),x->not x in phi);
    j:=First(MaximalSubgroups(p),m->not y in m);
    f:=GroupHomomorphismByImages(p,p,gens,List(gens,function(x)
      if x in j then return x; else return x*t; fi;
    end));
    if f=fail or not IsBijective(f) or Image(f,y)<>y*t or outer<4 then
      Error("strong C ",n," ",i);
    fi;
    if e=2 then s.e2:=s.e2+1; else s.e4:=s.e4+1; fi;
  fi;
  if outer=2 then
    fix:=ForAll(GeneratorsOfGroup(a),alpha->ForAll(GeneratorsOfGroup(z),x->Image(alpha,x)=x));
    r:=ClosureGroup(b,Subgroup(p,List(gens,x->x^e)));
    if not fix or not IsSubgroup(phi,z) or not IsSubgroup(r,z)
       or hom<>Product(AbelianInvariants(w),l->Number(Elements(z),x->x^l=One(p)))
       or hom>2*k or (Exponent(u)>=e and k<Size(z)*2^(d-2)) then
      Error("strong D ",n," ",i);
    fi;
    Add(s.two,[n,i,e]);
  fi;
end;;

RunG1Verification:=function()
  local n,orders,indices,i,s;
  s:=rec(direct:=0,e2:=0,e4:=0,two:=[]);
  for n in [8,16,32,64,128,256] do
    orders:=CensusOrders(n);
    if n<256 then indices:=[1..NrSmallGroups(n)];
    else indices:=Union([1..100],[27940..28100],[55993..56092],[1,201..56001]); fi;
    for i in indices do
      G1Check(n,i,orders[i]);
      if n<=64 or (n=128 and i mod 47=1) or (n=256 and i mod 2000=1) then
        VerifyIndependently(n,i,orders[i],s);
      fi;
    od;
    Print("through ",n,": ",G1Count.tot,"; direct ",s.direct,"\n");
  od;
  Print(G1Count,"\n",s,"\n");
  if G1Count.v1+G1Count.v2+G1Count.v3+G1Count.v4<>0 or G1Count.out2<>2
     or s.two<>[[8,3,2],[16,8,2]] or Minimum(s.e2,s.e4)=0 then Error("failed verification"); fi;
  Print("G1 VERIFICATION PASS\n");
end;;
RunG1Verification();
QUIT;

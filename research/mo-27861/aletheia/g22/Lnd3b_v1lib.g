# Verifier library (independent of author's code): successor cover T_Q(P) and m_p.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

# d_p(Q) = dim Hom(Q,C_p)
VDp := function(Q,p) return Number(AbelianInvariants(Q), i->i mod p = 0); end;

# V = elements of order dividing p in ker(pi) cap Z(P)
VV := function(P,pi,p)
  local C;
  C := Intersection(Kernel(pi), Centre(P));
  return Subgroup(C, Filtered(AsList(C), x->x^p=One(C)));
end;

# m_p(pi) by full enumeration of subgroup classes of the kernel (kernel-conjugacy suffices)
VMp := function(S,pi,p)
  local K, Q, best, E;
  K := Kernel(pi); Q := Image(pi); best := 1;
  for E in List(ConjugacyClassesSubgroups(K), Representative) do
    if Size(E) > best and IsAbelian(E) and (IsTrivial(E) or Exponent(E)=p) then
      if Size(Image(pi, Centralizer(S,E))) = Size(Q) then best := Size(E); fi;
    fi;
  od;
  return best;
end;

# Successor: T = {(q,f) : f in Aut P, f stabilises N, induced map = conj by q} (GAP right conventions)
VSucc := function(P,pi)
  local N,Q,A,AN,isoA,ANp,AQ,isoQ,AQp,gQ,lifts,fimgs,f,phi,InnQ,conj,Pre,D,e1,e2,gens,q,T,rho,z;
  N := Kernel(pi); Q := Image(pi);
  A := AutomorphismGroup(P);
  AN := Stabilizer(A, N, function(S,a) return Image(a,S); end);
  isoA := IsomorphismPermGroup(AN); ANp := Image(isoA);
  AQ := AutomorphismGroup(Q); isoQ := IsomorphismPermGroup(AQ); AQp := Image(isoQ);
  gQ := GeneratorsOfGroup(Q);
  lifts := List(gQ, x->PreImagesRepresentative(pi,x));
  fimgs := [];
  for f in GeneratorsOfGroup(AN) do
    Add(fimgs, Image(isoQ, GroupHomomorphismByImages(Q,Q,gQ,List(lifts,l->Image(pi,Image(f,l))))));
  od;
  phi := GroupHomomorphismByImages(ANp, AQp, List(GeneratorsOfGroup(AN),f->Image(isoA,f)), fimgs);
  if phi = fail then Error("phi"); fi;
  conj := GroupHomomorphismByImages(Q, AQp, gQ, List(gQ, g->Image(isoQ, ConjugatorAutomorphism(Q,g))));
  InnQ := Image(conj);
  Pre := PreImage(phi, InnQ);
  D := DirectProduct(Q, ANp); e1 := Embedding(D,1); e2 := Embedding(D,2);
  gens := [];
  for f in GeneratorsOfGroup(Pre) do
    q := PreImagesRepresentative(conj, Image(phi,f));
    Add(gens, Image(e1,q)*Image(e2,f));
  od;
  for z in GeneratorsOfGroup(Centre(Q)) do Add(gens, Image(e1,z)); od;
  T := Subgroup(D, gens);
  rho := RestrictedMapping(Projection(D,1), T);
  # sanity: |T| = |Q| * |R(P)|, R = kernel of phi
  if Size(T) <> Size(Q)*Size(Kernel(phi)) then Error("Tsize"); fi;
  return rho;
end;

# Run one cover; returns record
VCheck := function(P,pi,p,maxK)
  local Q,d,V,m,rho,T,mp,ok;
  Q := Image(pi); d := VDp(Q,p); V := VV(P,pi,p);
  m := VMp(P,pi,p);
  rho := VSucc(P,pi); T := Source(rho);
  if Size(Kernel(rho)) > maxK then return [d,Size(V),m,"skip",Size(Kernel(rho))]; fi;
  mp := VMp(T,rho,p);
  ok := Size(V)*mp >= Size(V)^d * m;
  if not ok then Print("VIOLATION ", [Size(P), SafeId(P), Size(Kernel(pi)), p, d, Size(V), m, mp], "\n"); fi;
  return [d,Size(V),m,mp,Size(Kernel(rho)),ok,rho];
end;

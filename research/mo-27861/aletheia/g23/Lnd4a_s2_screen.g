Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

CheckL4 := function(ok, label)
  if not ok then ScreenFail(label); fi;
end;;

CoverL4 := function(pi,p)
  local P,Q,N,V,h,d;
  P:=Source(pi); Q:=Range(pi); N:=Kernel(pi);
  CheckL4(Image(pi)=Q,"projection not onto");
  V:=Subgroup(P,Filtered(Elements(Intersection(Center(P),N)),x->x^p=One(P)));
  h:=Length(AllHomomorphisms(Q,CyclicGroup(p)));
  d:=LogInt(h,p);
  CheckL4(p^d=h and d>=2,"bad base rank");
  return rec(P:=P,Q:=Q,N:=N,V:=V,d:=d,p:=p,pi:=pi);
end;;

AdmissibleL4 := function(c,E)
  return IsSubgroup(c.N,E) and IsAbelian(E) and c.p mod Exponent(E)=0
     and Image(c.pi,Centralizer(c.P,E))=c.Q;
end;;

# Enumerate the defining pairs, not a presentation inferred from the claim.
NextL4 := function(c,tag)
  local A,i,j,D,b1,b2,g,qs,targets,pairs,rel,shears,f,images,a,r,T,pi,n,S;
  A:=AutomorphismGroup(c.P);
  i:=IsomorphismPermGroup(A); j:=IsomorphismPermGroup(c.Q);
  D:=DirectProduct(Image(j),Image(i));
  b1:=Embedding(D,1); b2:=Embedding(D,2);
  g:=GeneratorsOfGroup(c.P); qs:=Elements(c.Q);
  # GAP composes maps on the right, so represent the automorphism by its inverse.
  targets:=List(qs,q->List(g,x->Image(c.pi,x)^q));
  pairs:=[]; rel:=[]; shears:=[];
  for f in A do
    images:=List(g,x->Image(c.pi,Image(f,x)));
    if images in targets then
      a:=Image(b2,Image(i,f));
      for r in Positions(targets,images) do
        Add(pairs,Image(b1,Image(j,qs[r]))*a);
        if qs[r]=One(c.Q) then
          Add(rel,a);
          # A shear fixes N pointwise and differs from identity by values in V.
          if ForAll(GeneratorsOfGroup(c.N),x->Image(f,x)=x)
             and ForAll(g,x->Image(f,x)*x^-1 in c.V) then Add(shears,a); fi;
        fi;
      od;
    fi;
  od;
  T:=Subgroup(D,SmallGeneratingSet(Group(pairs)));
  pi:=RestrictedMapping(Projection(D,1),T)*InverseGeneralMapping(j);
  n:=CoverL4(pi,c.p);
  CheckL4(Size(T)=Length(pairs) and Set(Elements(n.N))=Set(rel),Concatenation(tag," pullback"));
  S:=Subgroup(T,shears);
  CheckL4(Size(S)=Length(shears) and Size(S)=Size(c.V)^c.d,Concatenation(tag," shear count"));
  return rec(next:=n,S:=S,delta:=x->Image(b2,Image(i,InnerAutomorphism(c.P,x))));
end;;

statsL4:=rec(steps:=0,tests:=0,noncentral:=0,partial:=0,lost:=0,twists:=0,nonabelian:=0);;
LiftL4 := function(c,t,E,tag)
  local diagonal,F,v,e,w;
  diagonal:=List(Elements(E),t.delta);
  F:=Subgroup(t.next.P,Concatenation(diagonal,GeneratorsOfGroup(t.S)));
  e:=Size(E); v:=Size(c.V); w:=Size(Intersection(E,c.V));
  CheckL4(AdmissibleL4(t.next,F),Concatenation(tag," nonadmissible lift"));
  CheckL4(Size(F)*w=e*v^c.d,Concatenation(tag," wrong exact lift order"));
  CheckL4(Size(F)>=e*v^(c.d-1),Concatenation(tag," weak growth"));
  if v>1 then
    CheckL4(Size(F)>=c.p*e,Concatenation(tag," missing factor p: E=",String(e)," V=",String(v)," lift=",String(Size(F))));
  fi;
  statsL4.tests:=statsL4.tests+1;
  if w<e then statsL4.noncentral:=statsL4.noncentral+1; fi;
  if 1<w and w<e and w<v then statsL4.partial:=statsL4.partial+1; fi;
  if v=1 and e>1 and Size(F)=e then statsL4.lost:=statsL4.lost+1; fi;
  return F;
end;;

# An isomorphism preserving kernels induces the allowed base twist.
ReturnsL4 := function(c,n)
  local iso;
  if Size(c.P)<>Size(n.P) then return false; fi;
  iso:=IsomorphismGroups(c.P,n.P);
  if iso=fail then return false; fi;
  return n.N in Orbit(AutomorphismGroup(n.P),Image(iso,c.N),function(H,a) return Image(a,H); end);
end;;

ChainL4 := function(pi,p,depth,tag)
  local c,initial,E,bound,history,k,label,t,H,F,a,old,m;
  c:=CoverL4(pi,p); initial:=c;
  E:=c.V; bound:=p; history:=[];
  for k in [0..depth] do
    label:=Concatenation(tag," k=",String(k));
    CheckL4(AdmissibleL4(c,E),Concatenation(label," invalid chain witness"));
    if Size(initial.V)>1 then
      CheckL4(Size(E)>=bound,Concatenation(label," chain bound"));
    fi;
    for old in history do
      if Size(Intersection(old.N,Center(old.P))) mod p=0 then
        CheckL4(not ReturnsL4(old,c),Concatenation(label," periodic cover"));
      fi;
    od;
    Add(history,c);
    if k=depth then break; fi;
    t:=NextL4(c,label);
    statsL4.steps:=statsL4.steps+1;
    if not IsAbelian(c.Q) then statsL4.nonabelian:=statsL4.nonabelian+1; fi;
    F:=LiftL4(c,t,E,label);
    for H in AllSubgroups(c.N) do
      if H<>E and AdmissibleL4(c,H) then LiftL4(c,t,H,label); fi;
    od;
    E:=F;
    bound:=bound*Size(c.V)^(c.d-1);
    c:=t.next;
    if k+1<depth then
      a:=First(GeneratorsOfGroup(AutomorphismGroup(c.Q)),x->not IsOne(x));
      CheckL4(a<>fail,"no nontrivial twist");
      c:=CoverL4(c.pi*a,p);
      statsL4.twists:=statsL4.twists+1;
    fi;
  od;
  m:=LogInt(Size(initial.N),p);
  CheckL4(p^m<=Size(initial.N) and p^(m+1)>Size(initial.N),"integer lap bound");
  return history;
end;;

ProjectionL4 := function(Q,N)
  return Projection(DirectProduct(Q,N),1);
end;;

h4:=ChainL4(ProjectionL4(SmallGroup(4,2),CyclicGroup(2)),2,2,"binary coordinate");;
CheckL4(Size(h4[1].N)=2 and Size(h4[1].V)=2 and h4[1].d=2 and
        Size(h4[1].N)<2*Size(h4[1].V)^(h4[1].d-1),"zero-step sharpness");
h4:=ChainL4(ProjectionL4(SmallGroup(9,2),CyclicGroup(3)),3,2,"ternary coordinate");;
CheckL4(Size(h4[1].V)=3 and Size(h4[2].N)=18 and Size(Center(h4[2].N))=1
        and Size(h4[2].V)=1,"loss of central divisibility");
h4:=ChainL4(ProjectionL4(SmallGroup(4,2),CyclicGroup(6)),2,1,"mixed kernel");;
CheckL4(Size(h4[1].N)=6 and 2^LogInt(Size(h4[1].N),2)<>6,"nonintegral log");
h4:=ChainL4(ProjectionL4(SmallGroup(8,5),CyclicGroup(2)),2,1,"rank three");;
CheckL4(h4[1].d=3,"rank three control");
q8L4:=SmallGroup(8,4);;
h4:=ChainL4(ProjectionL4(q8L4,SmallGroup(8,3))*NaturalHomomorphismByNormalSubgroup(q8L4,Center(q8L4)),2,1,"partial overlap");;

d8L4:=SmallGroup(8,3);; d16L4:=DihedralGroup(IsPcGroup,16);;
h4:=ChainL4(IdentityMapping(d8L4),2,1,"identity");;
CheckL4(Size(h4[1].V)=1 and ReturnsL4(h4[1],h4[2]),"identity return control");
h4:=ChainL4(NaturalHomomorphismByNormalSubgroup(d16L4,Center(d16L4)),2,2,"dihedral quotient");;
CheckL4(IdGroup(h4[1].Q)=[8,3] and Size(h4[1].V)=2,"dihedral quotient control");
h4:=ChainL4(ProjectionL4(d8L4,SmallGroup(6,1)),2,1,"centerless kernel");;
CheckL4(Size(h4[1].V)=1 and ReturnsL4(h4[1],h4[2]),"nontrivial return control");

# Sample different kernel and quotient types for each library source group.
SweepL4 := function()
  local order,P,N,pi,Q,key,seen,p,h;
  for order in [8,16,24,27,32] do
    Print("Testing quotient types at order ",order,"\n");
    for P in AllSmallGroups(order) do
      seen:=[]; p:=PrimeDivisors(order)[1];
      for N in NormalSubgroups(P) do
        if Size(N)=1 or Index(P,N)<p^2 then continue; fi;
        pi:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=Image(pi);
        if order=32 and IsAbelian(Q) then continue; fi;
        key:=[IdGroup(N),IdGroup(Q)];
        if key in seen or Length(AllHomomorphisms(Q,CyclicGroup(p)))<p^2 then continue; fi;
        Add(seen,key);
        h:=ChainL4(pi,p,1,Concatenation(String(IdGroup(P)),":",String(key)));
      od;
    od;
  od;
end;;
SweepL4();
Print("Lnd4a ",statsL4,"\n");
CheckL4(statsL4.noncentral>0 and statsL4.partial>0 and statsL4.lost>0 and
        statsL4.twists>=3 and statsL4.nonabelian>2,"insufficient coverage");
ScreenPass();

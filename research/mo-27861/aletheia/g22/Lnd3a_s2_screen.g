Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

Check3 := function(ok,msg)
  if not ok then ScreenFail(msg); fi;
end;;

Split3 := function(Q,N,u,v)
  local act,D,b,e,iso,P,pi,s;
  act:=GroupHomomorphismByImages(Q,AutomorphismGroup(N),u,v);
  Check3(act<>fail,"fixture action");
  D:=SemidirectProduct(Q,act,N);
  b:=Projection(D); e:=Embedding(D,1);
  iso:=IsomorphismPcGroup(D); P:=Image(iso);
  pi:=InverseGeneralMapping(iso)*b; s:=e*iso;
  return rec(P:=P,Q:=Q,N:=Kernel(pi),pi:=pi,s:=s);
end;;

Section3 := function(c,s)
  return s<>fail and IsGroupHomomorphism(s) and
    ForAll(c.Q,x->Image(c.pi,Image(s,x))=x);
end;;

H3 := function(c,s)
  return Section3(c,s) and
    IsTrivial(CommutatorSubgroup(Image(s,DerivedSubgroup(c.Q)),c.N)) and
    IsTrivial(CommutatorSubgroup(Image(s),Centre(c.N)));
end;;

# Determine R as the pointwise stabilizer of quotient fibres, independently
# of whether a splitting is available. GAP automorphisms act on the right:
# the second component stored here is f^-1, so pair multiplication is ordinary.
Step3 := function(c)
  local P,Q,N,A,R,B,i,D,pair,lifts,T,pi,pr,d;
  P:=c.P; Q:=c.Q; N:=c.N;
  A:=Stabilizer(AutomorphismGroup(P),Set(N),OnSets);
  R:=Kernel(ActionHomomorphism(A,List(RightCosets(P,N),Set),OnSets));
  B:=ClosureGroup(R,InnerAutomorphismsAutomorphismGroup(AutomorphismGroup(P)));
  i:=IsomorphismPcGroup(B);
  D:=DirectProduct(Q,Image(i));
  pair:=function(q,a)
    return Image(Embedding(D,1),q)*Image(Embedding(D,2),Image(i,a));
  end;
  lifts:=List(GeneratorsOfGroup(P),x->pair(Image(c.pi,x),InnerAutomorphism(P,x)));
  T:=Subgroup(D,Concatenation(lifts,List(GeneratorsOfGroup(R),a->pair(One(Q),a))));
  pi:=RestrictedMapping(Projection(D,1),T);
  pr:=RestrictedMapping(Projection(D,2),T);
  d:=rec(P:=T,Q:=Q,N:=Kernel(pi),pi:=pi,proj:=pr,pair:=pair,R:=R);
  Check3(Size(T)=Size(Q)*Size(R) and IsSurjective(pi),"successor fibres");
  Check3(ForAll(GeneratorsOfGroup(T),t->ForAll(GeneratorsOfGroup(P),
    x->Image(c.pi,x^PreImagesRepresentative(i,Image(pr,t)))=
       Image(c.pi,x)^Image(pi,t))),"pair compatibility");
  Print("Step ",Size(P)," over ",Size(Q),": R=",Size(R),"\n");
  return d;
end;;

# Build the specified automorphism from the decomposition, and then check
# the formula on the whole group. The right action is psi_(q^-1).
Psi3 := function(c,d,s)
  local P,Q,G,imgs,q,formula,a,h;
  P:=c.P; Q:=c.Q; G:=GeneratorsOfGroup(P); imgs:=[];
  for q in GeneratorsOfGroup(Q) do
    formula:=function(y)
      local x;
      x:=Image(c.pi,y);
      return y/Image(s,x)*Image(s,x^q);
    end;
    a:=GroupHomomorphismByImages(P,P,G,List(G,formula));
    Check3(a<>fail and IsBijective(a) and ForAll(P,y->y^a=formula(y)),
           "psi is not the stated automorphism");
    Add(imgs,d.pair(q,a));
  od;
  h:=GroupHomomorphismByImages(Q,d.P,GeneratorsOfGroup(Q),imgs);
  Check3(Section3(d,h),"psi section");
  return h;
end;;

CheckH3 := function(c)
  local d,h,D,L,U,moved,g,fixed,commutes;
  Check3(H3(c,c.s),"input H fixture");
  d:=Step3(c); h:=Psi3(c,d,c.s);
  Check3(H3(d,h),"H not inherited");
  D:=DerivedSubgroup(c.Q);
  L:=CommutatorSubgroup(D,c.Q);
  U:=Image(h);
  moved:=0;
  for g in d.R do
    Check3(ForAll(L,x->Image(c.s,x)^g=Image(c.s,x)),"relative map moved gamma_3");
    fixed:=ForAll(D,x->Image(c.s,x)^g=Image(c.s,x));
    commutes:=ForAll(GeneratorsOfGroup(U),z->Comm(z,d.pair(One(c.Q),g))=One(d.P));
    Check3(fixed=commutes,"psi centralizer mismatch");
    if not fixed then moved:=moved+1; fi;
  od;
  Print("gamma_3 size ",Size(L),", movers of derived section ",moved,"\n");
  return moved;
end;;

Reflections3 := function(D)
  local x,y;
  x:=First(D,z->Order(z)=2 and not z in Centre(D));
  y:=First(D,z->Order(z)=2 and Order(x*z)=Size(D)/2);
  return [x,y];
end;;

Shears3 := function(Q)
  local D,C,N,u,v,z,a,b;
  D:=SmallGroup(8,3); C:=SmallGroup(2,1);
  N:=DirectProduct(D,C);
  u:=List(Reflections3(D),x->Image(Embedding(N,1),x));
  z:=Image(Embedding(N,2),GeneratorsOfGroup(C)[1]);
  v:=[u[1],u[2],z];
  a:=GroupHomomorphismByImages(N,N,v,[u[1]*z,u[2],z]);
  b:=GroupHomomorphismByImages(N,N,v,[u[1],u[2]*z,z]);
  return Split3(Q,N,Reflections3(Q),[a,b]);
end;;

# An S3 action on the generalized dihedral group of the 3-by-3 plane.
# One reflection flips the second coordinate and a shear fixes the first.
Displacements3 := function()
  local N,Q,b,y,x,c,d,S,Z,F,J,g,t,movers,sharp,r,js,ds,rj,rn;
  N:=SmallGroup(18,4); Q:=SmallGroup(6,1);
  b:=GeneratorsOfGroup(N);
  y:=GroupHomomorphismByImages(N,N,b,[b[1],b[2],b[3]^-1]);
  x:=GroupHomomorphismByImages(N,N,b,[b[1],b[2],b[2]*b[3]]);
  c:=Split3(Q,N,GeneratorsOfGroup(Q),[y,x]);
  N:=c.N; Z:=Centre(N); S:=Image(c.s); F:=Centralizer(N,S);
  Check3(Section3(c,c.s) and IsSubgroup(Centre(c.P),Z) and not H3(c,c.s),
         "non-H fixture");
  js:=Filtered(NormalSubgroups(N),J->IsSubgroup(F,J) and
    ForAll(N,t->t in F or ForAny(F,f->not Comm(t,f) in J)));
  Check3(ForAny(js,J->Size(J)>1),"no nontrivial J");
  d:=Step3(c); movers:=0; sharp:=0;
  r:=function(B,g)
    return Length(Set(List(B,b->RightCoset(Z,b^g/b))));
  end;
  for g in d.R do
    if ForAny(DerivedSubgroup(S),x->x^g<>x) then
      movers:=movers+1;
      ds:=Filtered(List(S,x->x^g/x),t->not t in F);
      rn:=r(N,g);
      for J in js do
        rj:=r(J,g);
        Check3(rj<rn and ForAny(ds,t->t in N and
          Length(Set(List(J,j->Comm(t,j))))<=rj),"displacement bound");
        if rn=rj+1 then sharp:=sharp+1; fi;
      od;
    fi;
  od;
  Print("Admissible J sizes ",List(js,Size),", movers ",movers,", sharp ",sharp,"\n");
  Check3(movers>0 and sharp>0,"no sharp displacement examples");
end;;

Twists3 := function()
  local N,Q,P,c,d,x,q,s,t,h,twists,moved;
  Q:=SmallGroup(3,1); q:=GeneratorsOfGroup(Q)[1];
  moved:=0;
  for N in AllSmallGroups(Size,27,IsAbelian,false) do
    P:=DirectProduct(Q,N);
    c:=rec(P:=P,Q:=Q,pi:=Projection(P,1),N:=Image(Embedding(P,2)));
    d:=Step3(c);
    twists:=0;
    for x in Filtered(c.N,n->Order(n)=3 and not n in Centre(c.N)) do
      s:=GroupHomomorphismByImages(Q,P,[q],[Image(Embedding(P,1),q)*x]);
      Check3(H3(c,s) and not IsTrivial(CommutatorSubgroup(Image(s),c.N)),
             "order-81 twist");
      t:=GroupHomomorphismByImages(Q,d.P,[q],[d.pair(q,InnerAutomorphism(P,Image(s,q)))]);
      Check3(Section3(d,t),"induced twist is not a section");
      if not IsTrivial(CommutatorSubgroup(Image(t),d.N)) then
        twists:=twists+1;
      fi;
      h:=Psi3(c,d,s);
      Check3(Section3(c,Embedding(P,1)) and
             IsTrivial(CommutatorSubgroup(Image(Embedding(P,1)),c.N)) and
             IsTrivial(CommutatorSubgroup(Image(h),d.N)),"alternate direct sections");
    od;
    Print("Noncentral induced twists for ",IdGroup(P),": ",twists,"\n");
    moved:=moved+twists;
  od;
  Check3(moved>=2,"too few noncentral induced twists");
end;;

# For a class-two quotient, killing Q' refers to the automorphism
# component of the section; its first component is necessarily the identity map.
ClassTwo3 := function(c)
  local d,e,f,h,k,g,iso;
  Check3(IsSubgroup(Centre(c.Q),DerivedSubgroup(c.Q)) and not IsAbelian(c.Q),
         "class-two fixture");
  d:=Step3(c); e:=Step3(d);
  # Conjugate the first coordinate only; no splitting of d is required.
  g:=GeneratorsOfGroup(d.P);
  k:=function(q)
    local a;
    a:=GroupHomomorphismByImages(d.P,d.P,g,
      List(g,t->t*d.pair(Comm(Image(d.pi,t),q),One(d.R))));
    Check3(a<>fail and IsBijective(a),"coordinate action");
    return e.pair(q,a);
  end;
  h:=GroupHomomorphismByImages(c.Q,e.P,GeneratorsOfGroup(c.Q),List(GeneratorsOfGroup(c.Q),k));
  Check3(Section3(e,h) and IsTrivial(Image(e.proj,Image(h,DerivedSubgroup(c.Q)))),
         "second successor section");
  f:=Step3(e);
  Check3(H3(f,Psi3(e,f,h)),"third successor H");
  iso:=IsomorphismGroups(d.P,e.P);
  Check3(iso<>fail and ForAny(AutomorphismGroup(d.P),
    a->ForAll(g,t->Image(d.pi,t)=Image(e.pi,Image(iso,t^a)))),"fixed cover fixture");
  Check3(ForAny(AllHomomorphisms(c.Q,Centralizer(d.P,d.N)),a->Section3(d,a)),
         "periodic cover not direct");
  Print("Fixed cover checked over Q\n");
end;;

Check3(CheckH3(Shears3(SmallGroup(16,7)))>0,"no class-three derived movers");
Displacements3();
Twists3();
q3:=SmallGroup(8,3);; n3:=SmallGroup(3,1);; a3:=AutomorphismGroup(n3);;
ClassTwo3(Split3(q3,n3,Reflections3(q3),[First(a3,x->Order(x)=2),One(a3)]));
ScreenPass();

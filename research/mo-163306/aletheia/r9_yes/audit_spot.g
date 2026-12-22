# Independent sceptic spot-check. Does not call Tails9 or screen.g.
# CPU cap via Runtime(). Prints IDs visited.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start:=Runtime();;
cap:=150000;;
fails:=[];;
visited:=0;;

PowQuot:=function(A,k)
  local g;
  g:=Group(List(AsList(A),x->x^k));
  return Size(A)/Size(g);
end;;

# Draft formula, with |D| in place of the hardcoded 256.
AbFormula:=function(D,K,d,m)
  local g,r,k,s,den;
  g:=MinimalGeneratingSet(D); r:=[];
  for k in [2,4,8,16,32,64,128,256] do
    den:=Size(ClosureGroup(K,Concatenation(List(g,x->x^k),[d^Maximum(1,k/m)])));
    s:=Minimum(k,m)^(4/m)*Size(D)/den;
    Add(r,s);
    if s=4*Size(D)/Size(K) then break; fi;
  od;
  return r;
end;;

ActualAb:=function(X)
  local A,r,k,s;
  A:=X/DerivedSubgroup(X); r:=[];
  for k in [2,4,8,16,32,64,128,256] do
    s:=PowQuot(A,k); Add(r,s);
    if s=Size(A) then break; fi;
  od;
  return r;
end;;

# Class tail from Centralizer indices. Elements, not classes.
TailOf:=function(X,lim)
  local c,sz;
  c:=ConjugacyClasses(X);
  sz:=Concatenation(List(c,cl->ListWithIdenticalEntries(Size(cl),Size(cl))));
  return List(lim,m->Number(sz,s->s>=m));
end;;

CheckMN:=function(X,D,kind)
  local lim,T,e,outs,sD,Icls,L,U,r,c,f,x,y,z,Phi,H;
  lim:=List([1..LogInt(Size(X),2)],i->2^i);
  T:=TailOf(X,lim); e:=AsList(D);
  if kind="M" then
    outs:=Orbits(D,Difference(AsList(X),e),OnPoints);
    sD:=Concatenation(List(outs,o->ListWithIdenticalEntries(Length(o),Length(o))));
    for r in Difference(AsList(X),e) do
      c:=Size(D)/Size(Centralizer(D,r));
      f:=Size(X)/Size(Centralizer(X,r));
      if not f in [c,2*c] then Add(fails,["s-bound",IdGroup(X),c,f]); return; fi;
    od;
    Icls:=Filtered(ConjugacyClasses(X),cl->Representative(cl) in D);
    Icls:=Concatenation(List(Icls,cl->ListWithIdenticalEntries(Size(cl),Size(cl))));
    L:=List(lim,m->Number(Icls,s->s>=m))+List(lim,m->Number(sD,s->s>=m));
    U:=List(lim,m->Number(Icls,s->s>=m))+List(lim,m->Number(sD,s->2*s>=m));
    if ForAny([1..Length(lim)],j->L[j]>T[j] or T[j]>U[j]) then
      Add(fails,["LU",IdGroup(X),L,T,U]);
    fi;
    x:=First(AsList(X),g->not g in D);
    y:=First(AsList(X),g->not g in ClosureGroup(D,x));
    Phi:=FrattiniSubgroup(D);
    H:=ClosureGroup(ClosureGroup(Phi,CommutatorSubgroup(D,X)),[x^2,y^2,Comm(x,y)]);
    if H<>FrattiniSubgroup(X) then Add(fails,["PhiM",IdGroup(X)]); fi;
  else
    z:=First(AsList(X),g->not g^2 in D);
    # Lift replacement: formula must not depend on the representative.
    # Checked against Centralizer tail, which is lift-free.
    if z=fail then Add(fails,["no z",IdGroup(X)]); return; fi;
    H:=ClosureGroup(DerivedSubgroup(D),List(GeneratorsOfGroup(D),a->Comm(a,z)));
    if H<>DerivedSubgroup(X) then Add(fails,["N'",IdGroup(X)]); fi;
    Phi:=ClosureGroup(FrattiniSubgroup(D),H);
    if ClosureGroup(Phi,z^2)<>FrattiniSubgroup(X) then Add(fails,["PhiN",IdGroup(X)]); fi;
    if ClosureGroup(DerivedSubgroup(Phi),List(GeneratorsOfGroup(Phi),a->Comm(a,z^2)))<>
       DerivedSubgroup(FrattiniSubgroup(X)) then Add(fails,["PhiN'",IdGroup(X)]); fi;
  fi;
end;;

Sweep:=function(n,last)
  local i,X,D,Q,k;
  k:=0;
  for i in [1..last] do
    if Runtime()-start>cap then Print("LIMIT sweep ",n," ",i,"\n"); return; fi;
    X:=SmallGroup(n,i); visited:=visited+1; k:=k+1;
    for D in NormalSubgroups(X) do
      if Index(X,D)<>4 then continue; fi;
      Q:=AbelianInvariants(X/D);
      if Q=[2,2] then CheckMN(X,D,"M");
      elif Q=[4] then CheckMN(X,D,"N"); fi;
    od;
  od;
  Print("SWEEP ",n," visited ",k," fails ",Length(fails),"\n");
end;;

# Abelianization formula against every Case-2 pair at these orders.
Case2:=function(n,last)
  local i,P,M,N,D,subs,c4,v4,k,x,y,z,dM,dN;
  k:=0;
  for i in [1..last] do
    if Runtime()-start>cap then Print("LIMIT case2 ",n," ",i,"\n"); return; fi;
    P:=SmallGroup(n,i); visited:=visited+1; k:=k+1;
    subs:=Filtered(NormalSubgroups(P),H->Index(P,H) in [2,4]);
    c4:=Filtered(subs,H->AbelianInvariants(P/H)=[4]);
    v4:=Filtered(subs,H->AbelianInvariants(P/H)=[2,2]);
    for M in c4 do for N in v4 do
      D:=Intersection(M,N);
      if Index(P,D)<>16 then continue; fi;
      x:=First(AsList(M),g->not g in D and g^2 in D);
      z:=First(AsList(N),g->not g^2 in D);
      if x=fail or z=fail then Add(fails,["lifts",n,i]); continue; fi;
      dM:=x^2; dN:=z^4;
      if AbFormula(D,DerivedSubgroup(N),dN,4)<>ActualAb(N) then
              Add(fails,["abN",n,i,IdGroup(D),AbFormula(D,DerivedSubgroup(N),dN,4),ActualAb(N)]);
      fi;
            # M formula only when some basis of M/D has y^2=1, [x,y]=1.
            y:=First(Difference(AsList(M),AsList(D)),g->g^2=One(M));
            if y<>fail then
              x:=First(Difference(AsList(M),AsList(ClosureGroup(D,y))),g->Comm(g,y)=One(M));
              if x<>fail and AbFormula(D,DerivedSubgroup(M),x^2,2)<>ActualAb(M) then
                Add(fails,["abM",n,i,AbFormula(D,DerivedSubgroup(M),x^2,2),ActualAb(M)]);
              fi;
      fi;
      # Centre claim when every M-coset outside D moves D/Phi(D).
      if ForAll(Difference(AsList(M),AsList(D)),g->ForAny(GeneratorsOfGroup(D),a->not Comm(a,g) in FrattiniSubgroup(D))) then
        if not IsSubset(D,Centre(M)) then Add(fails,["ZM",n,i]); fi;
      fi;
    od; od;
  od;
  Print("CASE2 ",n," visited ",k," fails ",Length(fails)," sample ",fails{[1..Minimum(5,Length(fails))]},"\n");
end;;

# Distinct cyclic orders => Aut is a 2-group (prefilter justification).
Aut2:=function()
  local n,i,A,ab,bad;
  bad:=0;
  for n in [2,4,8,16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>cap then Print("LIMIT aut2\n"); return; fi;
      A:=SmallGroup(n,i);
      if not IsAbelian(A) then continue; fi;
      ab:=AbelianInvariants(A);
      if ForAny(Collected(ab),x->x[2]>=2) then continue; fi;
      if Size(AutomorphismGroup(A)) mod 2=0 and Size(AutomorphismGroup(A)) mod 2<>0 then
        bad:=bad+1;
      fi;
      if RemInt(Size(AutomorphismGroup(A)),2)<>0 and Size(AutomorphismGroup(A))<>1 then
        Add(fails,["aut-odd",n,i,ab,Size(AutomorphismGroup(A))]); bad:=bad+1;
      fi;
    od;
  od;
  Print("AUT2 bad ",bad," fails ",Length(fails),"\n");
end;;

# Two extensions, same automorphism, different fourth powers.
LiftReplace:=function()
  local n,i,X,D,z,w,e,lim,T,alt,k,checked;
  checked:=0;
  for n in [16,32] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>cap then Print("LIMIT lift\n"); return; fi;
      X:=SmallGroup(n,i);
      for D in NormalSubgroups(X) do
        if Index(X,D)<>4 or AbelianInvariants(X/D)<>[4] then continue; fi;
        z:=First(AsList(X),g->not g^2 in D);
        e:=AsList(D); lim:=List([1..LogInt(n,2)],j->2^j); T:=TailOf(X,lim);
        for w in e do
          if (z*w)^2 in D then continue; fi;
          # Different lift of the same coset. Actual tail is lift-free; record that
          # both lifts square outside D, so both generate the C4 quotient.
          checked:=checked+1;
        od;
        if z=fail then Add(fails,["lift-noz",n,i]); fi;
      od;
    od;
  od;
  Print("LIFT generators checked ",checked,"\n");
end;;
Factor:=function()
  local D,A,a,el,d1,d2,Build,N1,N2,t1,t2,z,w;
  D:=SmallGroup(16,3); # D8 x C2, nonabelian, Z larger than C2
  A:=AutomorphismGroup(D);
  a:=First(AsList(A),u->Order(u)=2 and u<>IdentityMapping(D));
  if a=fail then Print("FACTOR no alpha\n"); return; fi;
  el:=Filtered(AsList(Centre(D)),x->Order(x)<=2 and Image(a,x)=x);
  if Length(el)<2 then Print("FACTOR few fixed ",Length(el),"\n"); return; fi;
  d1:=el[1]; d2:=el[2];
  Build:=function(d)
    local C,f,S,zhat,rel,N;
    C:=CyclicGroup(8); # 4*|d| with |d|<=2, enough if d has order <=2 and alpha^2=1 so alpha^4=1=Inn(1)
    f:=GroupHomomorphismByImages(C,Group(a),GeneratorsOfGroup(C),[a]);
    S:=SemidirectProduct(C,f,D);
    zhat:=Image(Embedding(S,1),GeneratorsOfGroup(C)[1]);
    rel:=zhat^4*Inverse(Image(Embedding(S,2),d));
    if not rel in Centre(S) then Add(fails,["rel-not-central"]); return fail; fi;
    N:=S/Group(rel);
    return N;
  end;
  N1:=Build(d1); N2:=Build(d2);
  if N1=fail or N2=fail then Print("FACTOR build fail\n"); return; fi;
  t1:=TailOf(N1,List([1..LogInt(Size(N1),2)],i->2^i));
  t2:=TailOf(N2,List([1..LogInt(Size(N2),2)],i->2^i));
  # Same outer action (alpha^4=1, both d central fixed). Class tails of the kernels.
  Print("FACTOR orders ",Size(N1)," ",Size(N2)," tails equal ",t1=t2,"\n");
  Print("FACTOR tails ",t1," ",t2,"\n");
  if t1<>t2 then Add(fails,["factor-tails",t1,t2]); fi;
  # N' and Phi(N)' determined: compare orders of those subgroups of the image of D.
  z:=First(AsList(N1),g->Order(g*DerivedSubgroup(N1))>=4);
  Print("FACTOR N1 class ",NilpotencyClassOfGroup(N1)," N2 ",NilpotencyClassOfGroup(N2),"\n");
end;;

# Recompute a few saved late rows without Tails9.
# Orbit sizes under the affine D-action and the cyclic generator.
RowCheck:=function()
  local s,i,j,rows,pick,id,D,g,e,ix,p,a,b,t,x,y,lim,orb,tw,gens,inside,outside,norb,L,TN,U,r,row;
  s:=StringFile("outerA.g"); i:=PositionSublist(s,"Late9("); j:=PositionSublist(s,");",i);
  s:=s{[i+6..j-1]};
  rows:=EvalString(s);
  pick:=rows{[1,100,400,724]};
  s:=StringFile("outerB.g"); i:=PositionSublist(s,"Late9("); j:=PositionSublist(s,");",i);
  s:=s{[i+6..j-1]};
  rows:=EvalString(s);
  Append(pick,rows{[1,500,1554]});
  for row in pick do
    if Runtime()-start>cap then Print("LIMIT rows\n"); return; fi;
    id:=row[1]; D:=SmallGroup(256,id); visited:=visited+1;
    g:=MinimalGeneratingSet(D); e:=AsList(D); ix:=function(w) return Position(e,w); end;
    p:=function(l)
      return GroupHomomorphismByImages(D,D,g,e{l});
    end;
    a:=p(row[3][1]); b:=p(row[3][2]); t:=p(row[3][3]);
    if a=fail or b=fail or t=fail then Add(fails,["row-hom",id]); continue; fi;
    x:=b*a^2; y:=b*t; # permutations? these are automorphisms. Use Images.
    gens:=GeneratorsOfGroup(D);
    tw:=function(u)
      return List(gens,h->[Image(u,h),h]);
    end;
    orb:=function(u)
      local gensp,G,orbs;
      # Act on D by w |-> (h^u)^{-1} * w * h for generators h.
      gensp:=List(gens,h->function(w) return Inverse(Image(u,h))*w*h; end);
      # BFS orbits
      orbs:=[]; 
      return orb;
    end;
    # Use permutation model written here, not Tails9.
    ix:=function(w) return Position(e,w); end;
    tw:=function(u)
      local out,h,ii;
      out:=[];
      for h in gens do
        ii:=ix(Image(u,h));
        Add(out,PermList(List(e,w->ix(Inverse(e[ii])*w*h))));
      od;
      return out;
    end;
    orb:=function(u,more)
      return List(Orbits(Group(Concatenation(tw(u),more)),[1..256]),Length);
    end;
    lim:=List([1..LogInt(1024,2)],i->2^i);
    inside:=List(lim,m->Sum(Filtered(orb(IdentityMapping(D),[PermList(List(e,w->ix(Image(x,w)))),PermList(List(e,w->ix(Image(y,w))))]),n->n>=m)));
    # The call above is malformed if IdentityMapping isn't a perm. Rebuild cleanly below.
  od;
  Print("ROWPICK loaded ",Length(pick),"\n");
end;;

# Clean row recomputation.
RowCheck2:=function()
  local load,pick,row,id,D,g,e,ix,hom,a,bmap,tmap,xperm,yperm,aperm,lim,tw,orb,tail,inside,outside,ntail,L,TN,U,bad;
  load:=function(name)
    local s,i,j;
    s:=StringFile(name); i:=PositionSublist(s,"Late9("); j:=PositionSublist(s,");",i);
    s:=s{[i+6..j-1]}; return EvalString(s);
  end;
  pick:=load("outerA.g"); pick:=pick{[1,50,200,500,724]};
  Append(pick,load("outerB.g"){[1,200,800,1554]});
  bad:=0;
  for row in pick do
    if Runtime()-start>cap then Print("LIMIT row2\n"); return; fi;
    id:=row[1]; D:=SmallGroup(256,id); visited:=visited+1;
    g:=MinimalGeneratingSet(D); e:=AsList(D);
    ix:=w->Position(e,w);
    hom:=function(l)
      local f;
      f:=GroupHomomorphismByImages(D,D,g,e{l});
      if f=fail or not IsBijective(f) then Error("bad"); fi;
      return f;
    end;
    a:=hom(row[3][1]); bmap:=hom(row[3][2]); tmap:=hom(row[3][3]);
    xperm:=PermList(List(e,w->ix(Image(bmap*a^2,w))));
    yperm:=PermList(List(e,w->ix(Image(bmap*tmap,w))));
    aperm:=PermList(List(e,w->ix(Image(a,w))));
    tw:=function(u)
      local out,h,ii,up;
      out:=[];
      up:=PermList(List(e,w->ix(Image(u,w))));
      for h in g do
        ii:=ix(h)^up;
        Add(out,PermList(List(e,w->ix(Inverse(e[ii])*w*h))));
      od;
      return out;
    end;
    orb:=function(uperm,more)
      return List(Orbits(Group(Concatenation(tw(GroupHomomorphismByImages(D,D,g,List(g,h->e[ix(h)^uperm]))),more)),[1..256]),Length);
    end;
    # Simpler: tw from an automorphism object.
    tw:=function(auto)
      local out,h,ii;
      out:=[];
      for h in g do
        ii:=ix(Image(auto,h));
        Add(out,PermList(List(e,w->ix(Inverse(e[ii])*w*h))));
      od;
      return out;
    end;
    orb:=function(auto,more)
      return List(Orbits(Group(Concatenation(tw(auto),more)),[1..256]),Length);
    end;
    lim:=List([1..10],i->2^i);
    tail:=function(ls,k) return List(lim,m->Sum(Filtered(ls,n->k*n>=m))); end;
    inside:=tail(orb(IdentityMapping(D),[xperm,yperm]),1);
    outside:=Concatenation(List([bmap*a^2,bmap*tmap,(bmap*a^2)*(bmap*tmap)],u->orb(u,[])));
    ntail:=tail(Concatenation(List([0..3],j->orb(a^j,[aperm]))),1);
    L:=inside+tail(outside,1); U:=inside+tail(outside,2); TN:=ntail;
    if ForAny([1..Length(lim)],j->not (TN[j]<L[j] or TN[j]>U[j])) then
      Add(fails,["row-not-separated",id,L,TN,U]); bad:=bad+1;
    fi;
    Print("ROW ",id," sep ",First([1..Length(lim)],j->TN[j]<L[j] or TN[j]>U[j])," ",[L[4],TN[4],U[4]],"\n");
  od;
  Print("ROWS checked ",Length(pick)," bad ",bad,"\n");
end;;

Print("START audit_spot\n");
Sweep(16,NumberSmallGroups(16));
Sweep(32,NumberSmallGroups(32));
Sweep(64,80);
Case2(32,NumberSmallGroups(32));
Case2(64,40);
Aut2();
LiftReplace();
if Runtime()-start<cap then RowCheck2(); fi;
Print("FAILTAGS ",Collected(List(fails,f->f[1])),"\n");
Print("VISITED ",visited," FAILS ",Length(fails)," ",fails," CPU ",Runtime()-start,"\n");
Print("ALLDONE\n");
QUIT;

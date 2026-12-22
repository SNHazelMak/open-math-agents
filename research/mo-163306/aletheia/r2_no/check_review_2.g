SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

bad := 0;;
check := function(test,label)
  if not test then bad := bad+1; Print("FAIL ",label,"\n"); fi;
end;;
torsion := function(G,k)
  return Filtered(AsList(G),x->IsOne(x^(2^k)));
end;;
third := G -> CommutatorSubgroup(DerivedSubgroup(G),G);;
squares := G -> Group(List(AsList(G),x->x^2));;
same := xs -> Length(Set(xs))=1;;

# Count the radical of the commutator form directly, working with full
# preimages in the group rather than choosing a vector-space basis.
forms := function(G)
  local f,l,z;
  f := DerivedSubgroup(G);
  z := GeneratorsOfGroup(G);
  return List(Filtered(MaximalSubgroups(f),l->Index(f,l)=2),l->
    [l,Group(Filtered(AsList(G),x->ForAll(z,y->Comm(x,y) in l)))]);
end;;

counts := [];;
scan := function(n,ids)
  local i,p,pd,ab,q,ms,ns,m,g,gs,d,f,h,r,k,u,w,es,c,ss,ii,
        t,ts,cs,aa,bb,tt,j,center,ee,e,prof,nprof,mid,nid,hom,
        powers,iv,lift,dl,rz,scalar,cr,cm,cn,cvs,gu,gg,iso,cc,mm;
  counts := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
  for i in ids do
    p := SmallGroup(n,i);
    pd := DerivedSubgroup(p);
    ab := NaturalHomomorphismByNormalSubgroup(p,pd);
    q := Image(ab);
    if Exponent(q)<4 or Length(AbelianInvariants(q))<3 then continue; fi;
    ms := Set(List(GQuotients(q,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns := Set(List(GQuotients(q,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    center := Centre(p);
    e := LogInt(Exponent(p),2);
    if IsSubgroup(center,pd) and Exponent(pd)<=2 then
      es := List([1..e],j->torsion(p,j));
      for j in [2..e] do
        check(Size(Group(es[j]))=Length(es[j]),["Lemma 2",n,i,j]);
      od;
    else
      es := [];
    fi;
    prof := g->List([1..e],j->Length(torsion(g,j)));
    for g in ns do
      nprof := prof(g);
      nid := IdGroup(g);
      gs := Filtered(MaximalSubgroups(p),x->IsSubgroup(x,g));
      ss := List(gs,DerivedSubgroup);
      tt := List(gs,third);
      iso := same(List(gs,IdGroup));
      f := DerivedSubgroup(g);
      cs := List(gs,prof);
      for m in ms do
        d := Intersection(m,g);
        if Index(p,d)<>16 then continue; fi;
        counts[1] := counts[1]+1;
        k := First(MaximalSubgroups(p),x->IsSubgroup(x,m));
        t := First(g,x->not x in k);
        check(ForAll(Difference(AsList(p),AsList(k)),x->x^2 in g and not x^2 in d),
              ["Lemma 1",n,i]);
        u := List(gs,x->First(Intersection(m,x),y->not y in d));
        h := DerivedSubgroup(m);
        r := ClosureGroup(f,h);
        c := List(u,x->Comm(t,x));
        if h=f then
          counts[2] := counts[2]+1;
          check(ss=List(c,x->ClosureGroup(f,x)) and ClosureGroup(f,c)=pd and
                ForAll(c,x->x^2 in f),["Lemma 3",n,i]);
          if same(List(ss,Size)) then
            check(Index(pd,f) in [1,4],["Proposition 4 sizes",n,i]);
            if Index(pd,f)=4 and IdGroup(m)=nid then
              counts[3] := counts[3]+1;
              hom := NaturalHomomorphismByNormalSubgroup(p,f);
              check(not same(List(gs,x->IdGroup(Image(hom,x)))),["Proposition 5",n,i]);
            fi;
          fi;
        fi;
        if not IsEmpty(es) then
          powers := prof(m);
          for j in [2..e] do
            ee := Group(es[j]);
            dl := ClosureGroup(ee,d);
            check(ForAll([1..3],ii->cs[ii][j]*Size(g)=
                    Size(Intersection(ee,g))*Size(Intersection(gs[ii],ClosureGroup(ee,g)))),
                  ["Theorem 7 audit: projection formula",n,i,j]);
            if powers[j]=nprof[j] and same(List(cs,x->x[j])) then
              counts[4] := counts[4]+1;
              check(Index(dl,d) in [1,16] or
                    (Index(dl,d)=8 and not IsSubgroup(k,dl) and
                       Index(Intersection(dl,m),d)=2 and Index(Intersection(dl,g),d)=2),
                    ["Theorem 7 classification",n,i,j]);
            fi;
          od;
          if powers=nprof and same(cs) then
            counts[5] := counts[5]+1;
            iv := List(gs,x->Number(Intersection(x,m),y->not y in d and IsOne(y^2)));
            check(Size(ClosureGroup(Group(es[2]),d))=n and not IsAbelian(d) and
                  ForAny(es[2],x->not x in k and x^2 in center and not IsOne(x^2)) and
                  same(iv) and Length(torsion(d,1))=3*iv[1],["Theorem 7 conclusions",n,i]);
          fi;
        fi;
        if Size(h)=2 and Size(f)=2 then
          counts[6] := counts[6]+1;
          if IdGroup(m)=nid and same(cs) then
            counts[7] := counts[7]+1;
            check(not iso,["Theorem 11",n,i]);
            ts := Filtered(torsion(g,2),x->not x in k);
            check(not IsEmpty(ts),["Theorem 11 Step A",n,i]);
          fi;
          if h<>f then
            counts[8] := counts[8]+1;
            check(IsAbelian(d),["Step B abelian D",n,i]);
            aa := List(c,x->Comm(x,t));
            bb := List([1..3],j->Comm(c[j],u[j]));
            check(aa[3]=aa[1]*aa[2] and bb[3]=bb[1]*bb[2] and
                  tt=List([1..3],j->Group(aa[j],bb[j])),["Step B linearity and third terms",n,i]);
            if same(List(tt,Size)) then
              counts[9] := counts[9]+1;
              check(ForAll(tt,x->Size(x)=1) and c[3]^2=c[1]^2*c[2]^2 and
                    ForAll(c,x->x^2 in f),["Step B square linearity",n,i]);
              if same(List(ss,Exponent)) then
                check(t^2 in center,["Step B central square",n,i]);
              else
                counts[10] := counts[10]+1;
              fi;
            fi;
          elif ForAll([1..3],j->Size(ss[j])=4 and Exponent(ss[j])=2 and Size(tt[j])=1)
               and not IsAbelian(d) then
            counts[11] := counts[11]+1;
            for j in [1..3] do
              scalar := forms(gs[j]);
              check(Index(gs[j],First(scalar,x->x[1]=f)[2])=4,
                    ["Step C rank-2 form",n,i]);
              check(ForAll(Filtered(scalar,x->x[1]<>f),x->Index(gs[j],x[2])>=Index(d,Centre(d))),
                    ["Step C rank restriction",n,i]);
            od;
            if Index(d,Centre(d))=4 and IsSubgroup(center,Centre(d)) and IdGroup(m)=nid then
              counts[12] := counts[12]+1;
              cr := Centralizer(p,d);
              cm := Intersection(cr,m); cn := Intersection(cr,g);
              cvs := List(gs,x->Intersection(cr,x));
              check(ClosureGroup(d,cr)=p and cm=Centre(m) and cn=Centre(g),
                    ["Step C centralizer decomposition",n,i]);
              for j in [1..3] do
                gu := gs[j];
                rz := Set(List(Filtered(forms(gu),x->Index(gu,x[2])=4),x->x[2]));
                check(rz=Set([ClosureGroup(d,Centre(gu)),cvs[j]]),["Step C radical recovery",n,i]);
              od;
            fi;
          fi;
        fi;
        if Size(h)=4 and Size(f)=4 and h<>f and Size(pd)>=16 and IdGroup(m)=nid then
          counts[13] := counts[13]+1;
        fi;
        if h=f and Size(f)=4 and Exponent(f)=2 then
          j := CommutatorSubgroup(f,p);
          if Size(j)=2 and IdGroup(m)=nid then
            counts[14] := counts[14]+1;
            check(third(m)=j and third(g)=j and ForAll(tt,x->IsSubgroup(f,x) and IsSubgroup(x,j)),
                  ["Strengthening: common Klein-four descent",n,i]);
          fi;
        fi;
        if Size(pd)=8 and Size(f)=4 and Size(h)=4 and h<>f and
           IsAbelian(pd) and Exponent(pd)=2 and Size(third(m))=1 and Size(third(g))=1 then
          if same(List(ss,Size)) and same(List(tt,Size)) then
            counts[15] := counts[15]+1;
            if not IsSubgroup(center,pd) then
              counts[16] := counts[16]+1;
              check(ForAll(ss,x->x=pd) and ForAll(tt,x->x=Intersection(f,h)) and
                    CommutatorSubgroup(h,g)=Intersection(f,h),["Strengthening: order-eight class 3",n,i]);
            fi;
          fi;
        fi;
      od;
    od;
    for r in Filtered(NormalSubgroups(p),x->Size(x)=4 and Exponent(x)=2) do
      counts[17] := counts[17]+1;
      check(Size(CommutatorSubgroup(r,p))<=2,["Theorem 12 Klein-four action",n,i]);
    od;
    for r in Filtered(MaximalSubgroups(p),IsCyclic) do
      if not IsCyclic(p) then
        counts[18] := counts[18]+1;
        check(squares(p)=squares(r),["Theorem 12 cyclic index-two",n,i]);
      fi;
    od;
  od;
  Print("order ",n," groups ",Length(ids)," counts ",counts{[1..18]},"\n");
end;;

for k in [16,32,64] do scan(k,[1..NrSmallGroups(k)]); od;
scan(128,[302,462,486,696,1015,1018,1023,1044,1077,1614,1615,1647,2162,2328]);
scan(256,[1,112,900,3060,3704,6739,13340,16000,30000,56092]);
Print("failures ",bad,"\n");
if bad>0 then FORCE_QUIT_GAP(1); fi;
QUIT;

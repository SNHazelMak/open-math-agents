# Reflection screen: run in mo-163306. Globals: ord, lo, hi, doFS, doPar, doNiel, tlimit (ms).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
if not IsBound(lo) then lo:=1; fi;
if not IsBound(hi) then hi:=100000; fi;
if not IsBound(doFS) then doFS:=true; fi;
if not IsBound(doPar) then doPar:=true; fi;
if not IsBound(doNiel) then doNiel:=false; fi;
if not IsBound(tlimit) then tlimit:=600000; fi;

ShortList256 := function()
  local ids, f, s, line, w;
  ids := [];
  for f in ["search/out/pair_8_w0.txt","search/out/pair_8_w1.txt"] do
    s := InputTextFile(f);
    while true do
      line := ReadLine(s); if line=fail then break; fi;
      w := SplitString(line," \n");
      if w[1]="PAIR" then AddSet(ids,Int(w[3])); fi;
    od;
    CloseStream(s);
  od;
  return ids;
end;;

Tr := function(G,H)
  local reps,p,gs,fn,ig;
  reps:=List(RightCosets(G,H),Representative);
  p:=NaturalHomomorphismByNormalSubgroup(H,DerivedSubgroup(H));
  gs:=GeneratorsOfGroup(G);
  fn:=function(x)
    return Product(reps,r->Image(p,r*x/First(reps,s->r*x/s in H)));
  end;
  ig:=Group(List(gs,fn));
  return [AbelianInvariants(H),AbelianInvariants(ig),AbelianInvariants(Image(p)/ig)];
end;;
FS:=function(G)
  local tbl,chi,inds;
  tbl:=CharacterTable(G); chi:=Irr(tbl);
  inds:=List([1..Log2Int(Exponent(G))],k->Indicator(tbl,chi,2^k));
  return Collected(List([1..Length(chi)],i->[chi[i][1],Conductor(ValuesOfClassFunction(chi[i])),List(inds,v->v[i])]));
end;;
Id := function(H) if Size(H)<=256 then return IdGroup(H); else return [Size(H),AbelianInvariants(H)]; fi; end;;

C := rec(marks:=0, h10:=rec(), h5viol:=0, h5flag:=0, h5:=rec(), h1elig:=0, h1eq:=0, h1ex:=[], h2eq:=0, h2ex:=[],
         h3elig:=0, h3bad:=0, h3ex:=[], niel:=0, nielbad:=0);;
Bump := function(r,key) if IsBound(r.(key)) then r.(key):=r.(key)+1; else r.(key):=1; fi; end;;



TestMark := function(n,i,P,M,N,G)
  local D,hom,A,Us,others,k,j,ex,opp,flag,ZN,ZM,CM,cpn,idx,out,ok,abeq,fs,tr,lay,bv,Hv,ord2,a,u,v,ok2,
        elsD,cellsOf,x,y,xv,key,h,Hgen,orbit;
  C.marks:=C.marks+1;
  D:=Intersection(M,N);
  # H10
  ZN:=Centre(N); ZM:=Centre(M); CM:=Centralizer(P,M);
  cpn:=Centralizer(P,N)=ZN; idx:=Size(CM)/Size(ZM);
  ok:=ForAll(GeneratorsOfGroup(CM),g->g in M or (g in N and not g in D and g^2 in D));
  # stronger: every element of CM\M in cell (2,0)
  out:=Filtered(AsList(RightTransversal(CM,ZM)),g->not g in M);
  ok:=ForAll(out,g->g in N and not g in D and g^2 in D);
  key:=Concatenation("CPN=ZN:",String(cpn),"_idx",String(idx),"_cell20:",String(ok));
  Bump(C.h10,key);
  if cpn and (idx<>2 or not ok) and not IsBound(C.h10ex) then C.h10ex:=[n,i,idx,ok]; fi;
  # H5
  hom:=NaturalHomomorphismByNormalSubgroup(P,D); A:=Image(hom);
  Us:=Set(List(Filtered(Elements(A),a->Order(a)=4),a->PreImage(hom,Subgroup(A,[a]))));
  if Length(Us)=4 then
    others:=Filtered(Us,u->u<>N);
    for k in [1..3] do
      j:=First(others,u->IsSubgroup(G[k],u));
      ex:=Difference(others,[j]);
      opp:=ClosureGroup(ex[1],ex[2]);
      flag:=Id(j)=Id(N);
      if flag then C.h5flag:=C.h5flag+1;
        if Id(opp)<>Id(G[k]) then C.h5viol:=C.h5viol+1; if not IsBound(C.h5ex) then C.h5ex:=[n,i,k]; fi; fi;
      fi;
      Bump(C.h5,Concatenation("flag",String(flag),"_opp",String(Id(opp)=Id(G[k]))));
    od;
  fi;
  abeq:=Length(Set(G,AbelianInvariants))=1;
  if abeq and not IsAbelian(N) then
    C.h1elig:=C.h1elig+1;
    if doFS then
      fs:=List(G,FS);
      if Length(Set(fs))=1 then C.h1eq:=C.h1eq+1; Add(C.h1ex,[n,i,List(G,Id)]); fi;
    fi;
    tr:=List(G,g->Collected(List(EvKernelsToC4(g),h->Tr(g,h))));
    if Length(Set(tr))=1 then C.h2eq:=C.h2eq+1; Add(C.h2ex,[n,i,List(G,Id)]); fi;
    if doPar then
      lay:=Filtered(NormalSubgroups(P),h->(Size(h)=n/4 or Size(h)=n/8) and not IsSubgroup(N,h));
      bv:=List(G,g->Set(Filtered(Collected(List(Filtered(lay,h->IsSubgroup(g,h)),Id)),t->IsOddInt(t[2])),t->t[1]));
      if Length(Set(bv))=1 then
        C.h3elig:=C.h3elig+1;
        Hv:=List(G,g->Intersection(g,M));
        if Length(Set(Hv,Id))>1 then C.h3bad:=C.h3bad+1; Add(C.h3ex,[n,i,List(G,Id),List(Hv,Id)]); fi;
      fi;
    fi;
  fi;
  if doNiel then
    # x(u,v) over cells of A depends only on <u,v>?
    elsD:=List(Elements(A),a->Filtered(AsList(P),x->Image(hom,x)=a));
    xv:=rec();
    for u in [1..Length(elsD)] do for v in [1..Length(elsD)] do
      h:=Subgroup(A,[Elements(A)[u],Elements(A)[v]]);
      key:=String(Elements(h));
      a:=Sum(elsD[u],x->Number(elsD[v],y->x*y=y*x));
      if IsBound(xv.(key)) then
        if xv.(key)<>a then C.nielbad:=C.nielbad+1; fi;
      else xv.(key):=a; fi;
    od; od;
    C.niel:=C.niel+1;
  fi;
end;;

Run := function(n)
  local ids,i,P,Ms,tt,tr,M,id,start,k,F;
  if n=256 then ids:=ShortList256(); else ids:=[1..NumberSmallGroups(n)]; fi;
  ids:=ids{[lo..Minimum(hi,Length(ids))]};
  start:=Runtime();
  for k in [1..Length(ids)] do
    i:=ids[k]; P:=SmallGroup(n,i);
    if Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),a->a mod 4=0) then continue; fi;
    Ms:=EvKernelsToC4(P); tt:=EvTriples(P);
    for tr in tt[2] do
      id:=IdGroup(tr[1]);
      for M in Ms do
        if IdGroup(M)=id and Size(ClosureGroup(M,tr[1]))=n then
          TestMark(n,i,P,M,tr[1],tt[1]{tr[2]});
        fi;
      od;
    od;
    if Runtime()-start>tlimit then Print("partial through index ",k," id ",i,"\n"); break; fi;
  od;
  Print("ORDER ",n," time ",Runtime()-start,"\n");
  Print(C,"\n");
end;;
Run(ord);
QUIT;

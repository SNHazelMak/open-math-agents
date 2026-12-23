SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

CheckActions := function(G,L,dual,labels)
 local total,cs,elem,a,j,k,J,g,i,lens,C,H,V,act,abst,changes,
       trans,B,A,S,lo,newlo,newhi,p,q,HG;
 total:=labels[Length(L)];
 if ForAny(total,p->p[1]<>2) then return [0,0,0,0]; fi;
 cs:=Filtered(Set(total),a->Number(total,t->t=a)=2 and IsSubgroup(Centre(G),a[2]));
 elem:=Filtered([1..Length(L)],i->IsElementaryAbelian(L[i]));
 J:=TrivialSubgroup(G);
 for j in elem do J:=ClosureGroup(J,L[j]); od;
 act:=0; changes:=0; abst:=0; trans:=0;
 for a in cs do
   lens:=List(labels,l->Number(l,t->t=a));
   for j in elem do
     C:=L[j];
     for g in GeneratorsOfGroup(J) do
       act:=act+1;
       H:=C^g;
       if H<>C then
         changes:=changes+1;
         if lens[Position(L,Intersection(C,H))]<>lens[j] then Error("elementary action"); fi;
       fi;
     od;
   od;
 od;
 if L[Length(L)]<>G then return [act,changes,0,0]; fi;
 # No d in G can move a CD member only in a central plane whose
 # nonidentity elements have not appeared below this member.
 if Size(Centre(G))<=8 then
   for V in Filtered(AllSubgroups(Centre(G)),v->Size(v)=4 and IsElementaryAbelian(v)) do
     HG:=NaturalHomomorphismByNormalSubgroup(G,V);
     for j in [1..Length(L)] do
       if ForAny(labels[j],t->IsSubgroup(V,t[2])) then continue; fi;
       abst:=abst+1;
       if Size(Centralizer(Image(HG),Image(HG,L[j])))*4<>Size(dual[j]) then Error("absence"); fi;
     od;
   od;
 fi;
 # Check descending monochrome cyclic sections via proper CD tops.
 for i in [1..Length(L)-1] do
   H:=L[i]; S:=dual[i];
   if not IsNormal(G,H) or S<>Centre(H) or not IsElementaryAbelian(S) then continue; fi;
   for j in elem do
     A:=dual[j]; lo:=Position(L,A);
     for k in [lo+1..Length(L)] do
       B:=L[k];
       if Size(B)<>4*Size(A) or not IsSubgroup(B,A) or not IsNormal(B,A) or not IsCyclic(B/A) then continue; fi;
       p:=ShallowCopy(labels[k]);
       for q in labels[lo] do Remove(p,Position(p,q)); od;
       if Length(Set(p))<>1 or p[1] in labels[Position(L,S)] then continue; fi;
       newlo:=ClosureGroup(Intersection(A,H),S);
       newhi:=ClosureGroup(Intersection(B,H),S);
       if Size(newhi)<>4*Size(newlo) or not IsNormal(newhi,newlo) or not IsCyclic(newhi/newlo) or not IsElementaryAbelian(Centralizer(H,newlo)) then Error("cyclic descent"); fi;
       trans:=trans+1;
     od;
   od;
 od;
 return [act,changes,abst,trans];
end;;

# Independently traverse the CD covers of each small group. Store the
# multiset at each vertex, testing path independence at every merge.
CheckColours := function(G)
 local cs,lat,c,add,A,B,m,L,D,dual,P,i,j,k,r,s,t,
       labels,steps,merges,channels,q;
 cs:=Set(List(Elements(G),g->Centralizer(G,g)));
 lat:=[G];
 for c in cs do
   add:=List(lat,H->Intersection(c,H));
   lat:=Set(Concatenation(lat,add));
 od;
 m:=Maximum(List(lat,H->Size(H)*Size(Centralizer(G,H))));
 L:=Filtered(lat,H->Size(H)*Size(Centralizer(G,H))=m);
 SortBy(L,Size);
 dual:=List(L,H->Centralizer(G,H));
 labels:=[[]]; steps:=0; merges:=0; channels:=[0,0];
 for i in [2..Length(L)] do
   B:=L[i]; P:=[];
   for j in Reversed([1..i-1]) do
     A:=L[j];
     if not IsSubgroup(B,A) or ForAny(P,k->IsSubgroup(L[k],A)) then continue; fi;
     Add(P,j); steps:=steps+1;
     q:=Index(B,A);
     D:=CommutatorSubgroup(B,dual[j]);
     if Size(D)=1 or (q=2 and Size(D)<>2) then Error("colour size"); fi;
     t:=ShallowCopy(labels[j]); Add(t,[q,D]); Sort(t);
     if IsBound(labels[i]) then
       merges:=merges+1;
       if t<>labels[i] then Error("path dependence"); fi;
     else
       labels[i]:=t;
     fi;
   od;
 od;
 # Compare interval and endpoint colours with those computed from the
 # full lattice in both cyclic and Klein-four CD-top sections.
 if L[Length(L)]=G then
   for j in [1..Length(L)] do
     A:=L[j];
     if Index(G,A)<>4 or not IsNormal(G,A) or dual[j]<>Centre(A) or not IsElementaryAbelian(dual[j]) then continue; fi;
     P:=Filtered([1..Length(L)],k->Size(L[k])=2*Size(A) and IsSubgroup(L[k],A));
     if IsCyclic(G/A) and Length(P)<>1 then Error("cyclic CD length"); fi;
     for k in P do
       r:=CommutatorSubgroup(L[k],dual[j]);
       s:=CommutatorSubgroup(G,dual[k]);
       if IsCyclic(G/A) and r<>s then Error("cyclic double colour"); fi;
       t:=ShallowCopy(labels[j]);
       Add(t,[2,r]); Add(t,[2,s]); Sort(t);
       if t<>labels[Length(L)] then Error("top segment"); fi;
       if IsCyclic(G/A) then channels:=channels+[1,0]; else channels:=channels+[0,1]; fi;
     od;
   od;
 fi;
 return Concatenation([1,steps,merges],channels,CheckActions(G,L,dual,labels));
end;;
for n in [8,16,32,64] do
  counts:=[0,0,0,0,0,0,0,0,0];
  for i in [1..NrSmallGroups(n)] do
    counts:=counts+CheckColours(SmallGroup(n,i));
  od;
  Print(n," groups, covers, merges, cyclic, plane chains, actions, changed subgroups, absence, descents: ",counts,"\n");
od;
for i in [6,7] do
  Print("SG(32,",i,") x D8: ",CheckColours(DirectProduct(SmallGroup(32,i),SmallGroup(8,3))),"\n");
od;
QUIT;

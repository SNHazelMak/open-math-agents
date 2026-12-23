SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("aletheia/r9_yes/cand_R53066.g");;
Read("evolve/evaluate.g");;
term:=function(g,i)
 local z;
 z:=LowerCentralSeries(g);
 return z[Minimum(i+1,Length(z))];
end;;
prez:=function(g,h,i)
 local q,y,u;
 q:=NaturalHomomorphismByNormalSubgroup(g,h);
 y:=Image(q);
 u:=UpperCentralSeries(y);
 return PreImage(q,u[Maximum(1,Length(u)-i)]);
end;;
checks:=function(g)
 local m,pair,n,tt,gs,ms,k,tc,tcg,tn,tm,pn,pm,i,counts;
 counts:=[1,0,0,0,0,0,0,0];
 if not ForAny(AbelianInvariants(g),v->v>=4) or Length(AbelianInvariants(g))<3 then return counts; fi;
 ms:=EvKernelsToC4(g); tt:=EvTriples(g);
 for pair in tt[2] do
  n:=pair[1];gs:=tt[1]{pair[2]};
  for i in [1..Minimum(4,NilpotencyClassOfGroup(g))] do
   tc:=term(g,i); tn:=term(n,i); tcg:=List(gs,u->term(u,i));
   pn:=prez(g,tn,i);
   counts[2]:=counts[2]+1;
   if not IsSubset(n,pn) then
    counts[3]:=counts[3]+1;
    Assert(0,ForAll([1..3],j->IsSubset(n,Intersection(pn,gs[j])) or tcg[j]=tn));
    if Length(Set(List(tcg,Size)))=1 then
     Assert(0,tc=tn); counts[4]:=counts[4]+1;
     if Size(tc)>1 then counts[5]:=counts[5]+1; fi;
    fi;
   fi;
  od;
 od;
 for m in ms do
  k:=ClosureGroup(m,FrattiniSubgroup(g));
  for i in [1..Minimum(4,NilpotencyClassOfGroup(g))] do
   tc:=term(g,i); tm:=term(m,i);
   pm:=prez(g,tm,i);
   counts[6]:=counts[6]+1;
   if not IsSubset(k,pm) then
    Assert(0,tc=tm); counts[7]:=counts[7]+1;
    if Size(tc)>1 then counts[8]:=counts[8]+1; fi;
   fi;
  od;
 od;
 return counts;
end;;
for size in [16,32,64,128,256,512] do
 ids:=[1..NumberSmallGroups(size)];
 if size>=128 then
  ids:=Set(Concatenation([1..12],List([1..40],i->QuoInt(NumberSmallGroups(size)*i,40))));
 fi;
 counts:=List([1..8],x->0);
 for id in ids do
  gp:=SmallGroup(size,id);
  if Length(AbelianInvariants(gp))<=5 then counts:=counts+checks(gp); fi;
 od;
 Print("order ",size," ",counts,"\n");
od;
QUIT;

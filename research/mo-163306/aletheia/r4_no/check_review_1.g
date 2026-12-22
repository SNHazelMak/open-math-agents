SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
ClockR4 := function()
  if IsBoundGlobal("NanosecondsSinceEpoch") then
    return QuoInt(CallFuncList(ValueGlobal("NanosecondsSinceEpoch"),[]),1000000);
  fi;
  return Runtime();
end;;
BeginR4 := ClockR4();;
tagR4:=[];;
statsR4 := rec(pairs:=0,unions:=0,squeezes:=0,ce:=0,allLifts:=0,equal4:=0,
    equalI:=0,marked:=0,nontrivialFourth:=0,splitFourth:=0,lines:=0,nontrivialBeta:=0,
    nontrivialSquare:=0,zeroBetaSplit:=0,nonzeroBetaSplit:=0,oneLine:=0);;
RequireR4 := function(cond,reason)
  if not cond then Print("FAIL ",tagR4," ",reason,"\n"); QUIT_GAP(1); fi;
end;;
GuardR4 := function()
  if ClockR4()-BeginR4>260000 then
    Print("Guard reached during ",tagR4,"; partial: ",statsR4,"\n"); QUIT_GAP(0);
  fi;
end;;
NewR4 := function(p,m,n,d,gs)
  local groups,els,images,h,j,r,z,ts,t,u,us,c,q,i,g,line,b,k,im,inn,id,phi,
    x,y,a,bins,F,ex,count,lg,eq4,delta,w,mixed,odd,sp,ss,e,cb,root,cm,td,tm,xy,cv;
  statsR4.pairs:=statsR4.pairs+1;
  groups:=Concatenation([p,m,n],gs); els:=List(groups,AsList);
  for F in [s->Group(List(s,x->x^2)),s->Group(List(s,x->x^4)),
            s->Group(Filtered(s,x->IsOne(x^2))),s->Group(Filtered(s,x->IsOne(x^4)))] do
    images:=List(els,F); h:=images[3];
    RequireR4(images[1]=Group(Concatenation([One(p)],Concatenation(List(images{[4..6]},GeneratorsOfGroup)))),"union");
    statsR4.unions:=statsR4.unions+1;
    if Size(images[2])=Size(h) and ForAll(images{[4..6]},a->Size(a)=Size(h)) then
      RequireR4(ForAll(images,a->a=h) and IsNormal(p,h),"squeeze");
      statsR4.squeezes:=statsR4.squeezes+1;
    fi;
  od;
  r:=ClosureGroup(DerivedSubgroup(m),DerivedSubgroup(n)); z:=Centre(p);
  if not IsSubgroup(z,r) or Exponent(r)>2 then return; fi;
  ts:=Filtered(els[3],x->IsOne(x^4) and not x^2 in d);
  if ts=[] then return; fi;
  statsR4.ce:=statsR4.ce+1;
  phi:=Set(List(AsList(d),x->x^4)); k:=Number(AsList(d),x->IsOne(x^4));
  RequireR4(ForAll(AsList(d),x->x^2 in z) and ForAll(els[2],x->x^4 in z),"central powers");
  RequireR4(ForAll(els[2],x->ForAll(GeneratorsOfGroup(m),y->(x*y)^4=x^4*y^4)),"fourth homomorphism");
  im:=Filtered(els[2],x->IsOne(x^2)); inn:=Filtered(els[3],x->IsOne(x^2));
  id:=Filtered(AsList(d),x->IsOne(x^2));
  RequireR4(Length(inn)=2*Length(id) and Number(els[3],x->IsOne(x^4))=4*k,"axis counts");
  eq4:=Number(els[2],x->IsOne(x^4))=4*k;
  RequireR4(eq4=(Set(List(els[2],x->x^4))=phi),"equal kernel counts");
  if eq4 then statsR4.equal4:=statsR4.equal4+1; fi;
  us:=List(gs,g->First(AsList(Intersection(m,g)),x->not x in d));
  if Length(im)=Length(inn) then
    statsR4.equalI:=statsR4.equalI+1; td:=Group(id); tm:=Group(im);
    if Size(tm)=Size(Group(inn)) then
      statsR4.oneLine:=statsR4.oneLine+1;
      RequireR4(Index(tm,td)=2 and Intersection(tm,d)=td
        and Number(gs,g->ForAny(im,x->x in g and not x in d))=1,"one involution line");
    fi;
  fi;
  for t in ts do
    GuardR4(); statsR4.allLifts:=statsR4.allLifts+1;
    RequireR4(t^2 in Centralizer(n,d),"even axis");
    for x in els[2] do
      c:=Comm(x,t);
      RequireR4(IsOne(c^4) and c in d and c^2 in z and Comm(t^2,x)=c^2*Comm(c,t)
        and (t^2*x)^2=x^2*Comm(t^2,x) and (t^2*x)^4=x^4
        and (t*x)^4=x^4*c^2 and (t^-1*x)^4=x^4*c^2,"power identities");
    od;
  od;
  t:=ts[1]; bins:=[];
  for i in [1..3] do
    u:=us[i]; g:=gs[i]; c:=Comm(u,t); b:=Comm(t^2,u); q:=c^2;
    line:=List(AsList(d),x->u*x); odd:=Concatenation(List(line,x->t*x),List(line,x->t^-1*x));
    RequireR4(ForAll(line,x->Comm(x,t)^2=q and Comm(t^2,x)=b)
      and Number(line,x->x^2=b)=Number(line,x->IsOne((t^2*x)^2)),"coset constants");
    RequireR4(Agemo(g,2,2)=Group(Concatenation(phi,[q,u^4])),"general fourth subgroup");
    if eq4 then
      RequireR4(Agemo(g,2,2)=Group(Concatenation(phi,[q])),"special fourth subgroup");
      Add(bins,q in phi);
      count:=Collected(List(AsList(g),x->x^4));
      RequireR4(Set(List(Filtered(count,xy->xy[2]>4*k),xy->xy[1]))=phi,"majority fourth fibers");
      RequireR4(Number(AsList(g),x->IsOne(x^4))=6*k+2*k*Number([q],x->x in phi),"line counts");
      if Length(phi)>1 then statsR4.nontrivialFourth:=statsR4.nontrivialFourth+1; fi;
      if not q in phi then
        statsR4.splitFourth:=statsR4.splitFourth+1;
        RequireR4(Set(Filtered(AsList(g),x->not x^4 in phi))=Set(odd)
          and ForAll(count,xy->xy[2] in [6*k,2*k]),"split fourth fibers");
      fi;
    fi;
    if ForAny(AsList(g),x->not x in n and IsOne(x^2)) then
      statsR4.lines:=statsR4.lines+1;
      if not IsOne(b) then statsR4.nontrivialBeta:=statsR4.nontrivialBeta+1; fi;
      if not IsOne(q) then statsR4.nontrivialSquare:=statsR4.nontrivialSquare+1; fi;
      RequireR4(Comm(c,u)=q and ForAll(AsList(d),x->IsOne(Comm(c,x)))
        and CommutatorSubgroup(DerivedSubgroup(g),g)=Group(q,b),"third term and diagonal");
      RequireR4(ForAll(odd,x->Comm(c,x)=b),"mixed commutator");
      if eq4 and not q in phi then
        if IsOne(b) then statsR4.zeroBetaSplit:=statsR4.zeroBetaSplit+1;
        else statsR4.nonzeroBetaSplit:=statsR4.nonzeroBetaSplit+1; fi;
        RequireR4(IsOne(b)=ForAll(odd,x->x in Centralizer(g,DerivedSubgroup(g))),"intrinsic beta");
      fi;
    fi;
  od;
  if eq4 then
    RequireR4((Length(Set(bins))=1)=(Length(Set(List(gs,g->Number(AsList(g),x->IsOne(x^4)))) )=1),"dichotomy");
    RequireR4(Agemo(p,2,2)=Group(Concatenation(phi,List(us,u->Comm(u,t)^2))),"ambient powers");
  fi;
end;;
ScanR4 := function(order,ids,limit)
  local i,p,a,ab,ms,ns,m,n,d,gs,j;
  for i in ids do
    tagR4:=[order,i]; GuardR4();
    p:=SmallGroup(order,i);
    ab:=NaturalHomomorphismByNormalSubgroup(p,DerivedSubgroup(p)); a:=Image(ab);
    if Exponent(a)<4 or Length(AbelianInvariants(a))<3 then continue; fi;
    ms:=Set(List(GQuotients(a,CyclicGroup(4)),x->PreImage(ab,Kernel(x))));
    ns:=Set(List(GQuotients(a,ElementaryAbelianGroup(4)),x->PreImage(ab,Kernel(x))));
    j:=0;
    for n in ns do
      gs:=Filtered(MaximalSubgroups(p),x->IsSubgroup(x,n));
      for m in ms do
        d:=Intersection(m,n);
        if Index(p,d)=16 then
          GuardR4(); NewR4(p,m,n,d,gs); j:=j+1;
          if j>=limit then break; fi;
        fi;
      od;
      if j>=limit then break; fi;
    od;
    if order>64 then Print("ID ",tagR4," tested ",j," pairs\n"); fi;
  od;
  Print("Completed ",order," on ",Length(ids)," IDs. Cumulative: ",statsR4,"\n");
end;;
ScanR4(16,[1..NrSmallGroups(16)],100000);
ScanR4(32,[1..NrSmallGroups(32)],100000);
ScanR4(128,[456,462,696,1614,1615,2162],18);
ScanR4(256,[1529,13406,14764,26979],20);
ScanR4(64,[1..NrSmallGroups(64)],100000);
QUIT;

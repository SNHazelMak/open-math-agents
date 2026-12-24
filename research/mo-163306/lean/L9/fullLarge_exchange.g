SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
ExchangeTest:=function()
  local g,n,i,c,series,j,hyp,orig,b,f,x,counts,start,test,low,prod,fr;
  counts:=[0,0,0,0,0,0];
  start:=Runtime();
  low:=function(h,r)
    local seq;
    seq:=LowerCentralSeriesOfGroup(h);
    if Length(seq)<r then return TrivialSubgroup(h); fi;
    return seq[r];
  end;
  prod:=function(a,b) return ClosureGroup(a,b); end;
  test:=function(g,hyp,orig,b,f,c)
    local k,l,other,x,a,e,n,d,aa,bb,j,y;
    e:=orig[1]; n:=orig[2]; k:=low(n,c);
    x:=b;
    for j in [1..c-1] do x:=CommutatorSubgroup(x,g); od;
    if IsSubgroup(k,x) then return; fi;
    counts[2]:=counts[2]+1;
    for other in hyp do
      l:=low(other[2],c);
      if l=k or Size(l)<>Size(k) or not IsSubgroup(Centre(g),l) then continue; fi;
      if IsSubgroup(other[1],f) or IsSubgroup(other[2],f) then continue; fi;
      if Intersection(other[1],f)=Intersection(other[2],f) then continue; fi;
      counts[3]:=counts[3]+1;
      d:=Intersection(other[1],other[2]);
      Assert(0,IsSubgroup(d,b));
      Assert(0,IsSubgroup(l,x));
      Assert(0,IsSubgroup(Centre(g),x));
      Assert(0,low(g,c+1)=TrivialSubgroup(g));
      Assert(0,IsSubgroup(low(d,c),x));
      aa:=Intersection(n,other[1]); bb:=Intersection(n,other[2]);
      Assert(0,prod(low(aa,c),x)=l and prod(low(bb,c),x)=l);
      Assert(0,prod(k,l)=low(g,c));
      if Size(k)>1 then counts[4]:=counts[4]+1; fi;
      if c>=3 then counts[5]:=counts[5]+1; fi;
      if Size(Intersection(x,k))>1 then counts[6]:=counts[6]+1; fi;
    od;
  end;
  for n in [16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>22000 then break; fi;
      if n=128 and i mod 17<>0 then continue; fi;
      g:=SmallGroup(n,i); if IsAbelian(g) then continue; fi;
      series:=LowerCentralSeriesOfGroup(g);
      c:=Length(series)-1;
      fr:=FrattiniSubgroup(g);
      if Index(g,fr)<16 then continue; fi;
      for c in Set([Maximum(2,c-1),c]) do
        hyp:=Filtered(Arrangements(MaximalSubgroups(g),2),
          a->low(a[1],c)=low(a[2],c) and IsSubgroup(Centre(g),low(a[1],c))
            and low(a[1],c)<>low(g,c));
        if Length(hyp)=0 then continue; fi;
        for b in Filtered(NormalSubgroups(g),IsAbelian) do
          for orig in hyp do
            if IsSubgroup(orig[2],b) then continue; fi;
            f:=Intersection(Centralizer(g,b),orig[2]);
            counts[1]:=counts[1]+1;
            test(g,hyp,orig,b,f,c);
          od;
        od;
      od;
    od;
  od;
  for g in [DirectProduct(DihedralGroup(8),DihedralGroup(8)),
             DirectProduct(DihedralGroup(16),DihedralGroup(16)),
             DirectProduct(DihedralGroup(32),DihedralGroup(32))] do
    c:=NilpotencyClassOfGroup(g);
    hyp:=Filtered(Arrangements(MaximalSubgroups(g),2),a->
          low(a[1],c)=low(a[2],c) and low(a[1],c)<>low(g,c));
    for j in [1,2] do
      b:=Image(Embedding(g,j));
      for x in Filtered(MaximalSubgroups(b),IsAbelian) do
        for orig in hyp do
          if not IsSubgroup(orig[2],x) then
            f:=Intersection(Centralizer(g,x),orig[2]);
            test(g,hyp,orig,x,f,c);
          fi;
        od;
      od;
    od;
  od;
  Print("exchange ",counts," CPU ms ",Runtime()-start,"\n");
end;;
ExchangeTest();
RelativeTest:=function()
  local g,n,i,j,f,m,h,b,kg,kh,kf,kn,kj,s,cent,d,v,ct,
      count,start,r,cands,prod,comm,z,all;
  prod:=function(a,b) return ClosureGroup(a,b); end;
  comm:=function(a,b,r)
    local t;
    for t in [1..r] do a:=CommutatorSubgroup(a,b); od;
    return a;
  end;
  count:=[0,0,0,0,0,0]; start:=Runtime();
  for n in [16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>19000 then break; fi;
      if n=128 and i mod 29<>0 then continue; fi;
      g:=SmallGroup(n,i);
      if IsAbelian(g) then continue; fi;
      all:=NormalSubgroups(g);
      for j in all do
        if IsAbelian(j) then continue; fi;
        cands:=Filtered(MaximalSubgroups(g),m->IsSubgroup(m,j));
        for s in Arrangements(cands,2) do
          m:=s[1]; h:=s[2];
          for r in [1,2] do
            kn:=comm(m,j,r); kh:=comm(h,j,r);
            if Size(kn)<>Size(kh) then continue; fi;
            kg:=comm(g,j,r); kj:=comm(j,j,r);
            Assert(0,kg=prod(kn,kh));
            Assert(0,Index(kn,Intersection(kn,kh))=Index(kg,kn));
            count[1]:=count[1]+1;
            if kg=kn then continue; fi;
            count[2]:=count[2]+1;
            for f in all do
              if not IsSubgroup(m,f) or IsSubgroup(h,f) then continue; fi;
              kf:=comm(f,j,r);
              Assert(0,Index(kf,Intersection(kf,kj))>=Index(kg,kn));
              count[3]:=count[3]+1;
            od;
          od;
        od;
        if j=g then continue; fi;
        z:=Centre(j);
        if not ForAll(Filtered(all,k->IsSubgroup(j,k)),
           k->Size(k)*Size(Centralizer(j,k))<=Size(j)*Size(z)) then continue; fi;
        ct:=Filtered(AsList(j),v->Index(j,Centralizer(j,v))=2);
        if Length(ct)=0 then continue; fi;
        for b in all do
          if not IsAbelian(b) or IsSubgroup(j,b) then continue; fi;
          count[4]:=count[4]+1;
          for v in ct do
            cent:=Centralizer(j,v);
            if Size(cent)*Size(Centralizer(j,cent))>Size(j)*Size(z) then continue; fi;
            d:=CommutatorSubgroup(Group(v),j);
            Assert(0,Size(d)=2 and IsSubgroup(Centralizer(g,d),b));
            count[5]:=count[5]+1;
            if not IsSubgroup(Centralizer(g,v),b) then count[6]:=count[6]+1; fi;
          od;
        od;
      od;
    od;
  od;
  Print("relative and label tests ",count," CPU ms ",Runtime()-start,"\n");
  s:=List([1..3],i->IdentityMat(4,GF(2)));
  for i in [1..3] do s[i][i][i+1]:=One(GF(2)); od;
  g:=Group(s);
  j:=ClosureGroup(DerivedSubgroup(g),Group(s[1],s[3]));
  h:=DirectProduct(g,g);
  f:=Image(Embedding(h,1));
  m:=prod(f,Image(Embedding(h,2),j));
  b:=prod(Image(Embedding(h,2)),Image(Embedding(h,1),j));
  z:=Intersection(m,b);
  for r in [1,2] do
    kn:=comm(m,z,r); kh:=comm(b,z,r); kg:=comm(h,z,r);
    kf:=comm(f,z,r); kj:=comm(z,z,r);
    Assert(0,Size(kn)=Size(kh) and kg=prod(kn,kh) and kg<>kn);
    Assert(0,Index(kn,Intersection(kn,kh))=Index(kg,kn));
    Assert(0,Index(kf,Intersection(kf,kj))=Index(kg,kn));
    Print("UT4 relative ",r," ",List([kg,kn,kh,kj,kf],Size),"\n");
  od;
end;;
RelativeTest();
IncidenceTest:=function()
  local v,z,p,q,planes,lin,s,t,ls,j,i,h,k,m,n,c,edges;
  v:=AsList(GF(2)^3);
  lin:=AsList(GL(3,2));
  z:=[0,0,1]*One(GF(2));
  p:=[1,0,0]*One(GF(2)); q:=[0,1,0]*One(GF(2));
  ls:=List([p,q,p+q],x->Set([x,z,x+z]));
  planes:=Set(lin,g->Set(ls[1],x->x*g));
  c:=[0,0,0];
  for s in planes do
    for t in Concatenation(planes,[Filtered(v,x->not IsZero(x))]) do
      if t=s or (Length(t)=7 and not z in s) then continue; fi;
      c[1]:=c[1]+1;
      edges:=0;
      for i in [1,2] do
        for j in [i+1..3] do
          if ForAny(lin,h-> Set(t,x->x*h)=t and Set(ls[i],x->x*h)=s
                    and Set(s,x->x*h)=ls[j]) then edges:=edges+1; fi;
        od;
      od;
      c[2]:=c[2]+edges;
      if edges>=2 then c[3]:=c[3]+1; fi;
    od;
  od;
  Print("incidence ",c,"\n");
  Assert(0,c[3]=0);
end;;
IncidenceTest();
LabelTest:=function()
  local n,z,d,e,p,q,old,names,i,j,vec,count,edges,profiles,rels;
  rels:=function(a)
    return Filtered([1..15],x->IsZero(Sum(Filtered([1..4],
        i->RemInt(QuoInt(x,2^(i-1)),2)=1),i->a[i])));
  end;
  for n in [3,4,5] do
    vec:=BasisVectors(Basis(GF(2)^n)); p:=vec[1]; q:=vec[2];
    count:=[0,0,0];
    names:=Filtered(AsList(GF(2)^n),x->not IsZero(x));
    for z in names do
      for d in names do
        for e in names do
          if e in [d,z] or z in [p,q,p+q] then continue; fi;
          old:=List([p,q,p+q],x->[z,x,d,e]);
          profiles:=List(old,x->SortedList(List(Set(x),y->Number(x,t->t=y))));
          if Length(Set(profiles))<>1 then continue; fi;
          Assert(0,ForAll([z,d,e],x->not x in [p,q,p+q]));
          count[1]:=count[1]+1;
          if z=d then
            if Length(Set(old,RankMat))<>1 then continue; fi;
            Assert(0,RankMat([p,q,z,e])=4);
            count[2]:=count[2]+1;
            continue;
          fi;
          edges:=0;
          for i in [1,2] do
            for j in [i+1..3] do
              if ForAny([[3,4,1,2],[3,4,2,1],[4,3,1,2],[4,3,2,1]],
                   perm->rels(old[i])=rels(old[j]{perm})) then edges:=edges+1; fi;
            od;
          od;
          if edges>=2 then
            Assert(0,RankMat([p,q,z,d,e])=5 or
                Set([p,q,p+q])=Set([z+d,d+e,z+e]));
            Assert(0,RankMat([z,d,e])=3);
            count[3]:=count[3]+1;
          fi;
        od;
      od;
    od;
    Print("label tests ",n," ",count,"\n");
  od;
end;;
LabelTest();
SingleTest:=function()
  local n,i,g,low,r,b,k,l,m,a,f,x,t,counts,start,all,mg,other,pow,words;
  counts:=[0,0,0,0,0,0,0]; start:=Runtime();
  pow:=function(h,d) return Subgroup(h,List(AsList(h),y->y^d)); end;
  low:=function(h,c)
    local series;
    series:=LowerCentralSeriesOfGroup(h);
    if Length(series)<c then return TrivialSubgroup(h); fi;
    return series[c];
  end;
  for n in [16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>21000 then break; fi;
      g:=SmallGroup(n,i);
      if IsAbelian(g) then continue; fi;
      mg:=MaximalSubgroups(g);
      words:=List(Concatenation(mg,[g]),h->
          [pow(h,2),pow(h,4),DerivedSubgroup(DerivedSubgroup(h)),
              pow(DerivedSubgroup(h),2)]);
      all:=Filtered(NormalSubgroups(g),IsAbelian);
      for r in Set([Maximum(2,NilpotencyClassOfGroup(g)-1),NilpotencyClassOfGroup(g)]) do
        for m in mg do
          k:=low(m,r);
          if k=low(g,r) then continue; fi;
          other:=Filtered(mg,a->a<>m);
          for b in all do
            if IsSubgroup(m,b) then continue; fi;
            f:=Intersection(m,Centralizer(g,b));
            x:=b;
            for t in [1..r-1] do x:=CommutatorSubgroup(x,g); od;
            for a in other do
              if IsSubgroup(a,f) then continue; fi;
              l:=low(a,r);
              counts[1]:=counts[1]+1;
              Assert(0,IsSubgroup(ClosureGroup(k,l),x));
              Assert(0,ClosureGroup(k,l)=low(g,r));
              Assert(0,not IsSubgroup(k,l));
              if Size(k)=Size(l) then counts[2]:=counts[2]+1; fi;
              if r>2 then counts[3]:=counts[3]+1; fi;
              if IsSubgroup(Centre(g),k) and IsSubgroup(Centre(g),l) then
                Assert(0,IsSubgroup(Centre(g),low(g,r)));
                counts[4]:=counts[4]+1;
              fi;
              if Size(k)>1 and Size(k)=Size(l) then counts[5]:=counts[5]+1; fi;
              for t in [1..4] do
                Assert(0,ClosureGroup(words[Position(mg,m)][t],
                    words[Position(mg,a)][t])=words[Length(words)][t]);
                counts[6]:=counts[6]+1;
                if words[Position(mg,m)][t]<>words[Length(words)][t] then
                  counts[7]:=counts[7]+1;
                fi;
              od;
            od;
          od;
        od;
      od;
    od;
  od;
  Print("single exchange ",counts,"\n");
end;;
SingleTest();
QUIT;

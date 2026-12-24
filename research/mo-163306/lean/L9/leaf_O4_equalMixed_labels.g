SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
em9CD:=function(G)
 local ls,z,ys,weights,mm;
 z:=Centre(G);
 ys:=Filtered(AllSubgroups(G),y->IsSubgroup(y,z));
 weights:=List(ys,y->Size(y)*Size(Centralizer(G,y))); mm:=Maximum(weights);
 return Filtered(ys,y->Size(y)*Size(Centralizer(G,y))=mm);
end;;
em9Check:=function(G,c)
 local l,H,z,k,v,x,y,a,b,e,d,w,p,q,u,f,low,up,lab,cc,labels,idx,elist;
 l:=em9CD(G); H:=First(l,h->Size(h)=Maximum(List(l,Size)));
 if IsAbelian(H) then return;fi;
 c[1]:=c[1]+1;
 z:=Centre(H); cc:=List(l,a->Centralizer(G,a));
 labels:=[];elist:=[];
 for a in l do
   for b in l do
     if b=a or not IsSubgroup(b,a) then continue;fi;
     if ForAny(l,t->t<>a and t<>b and IsSubgroup(t,a) and IsSubgroup(b,t)) then continue;fi;
     d:=CommutatorSubgroup(b,cc[Position(l,a)]); Add(labels,d);
     c[2]:=c[2]+1;
     if not IsSubgroup(z,d) then c[3]:=c[3]+1;fi;
     if not IsElementaryAbelian(d) then c[4]:=c[4]+1;fi;
     if not IsNormal(H,a) or not IsNormal(H,b) then c[5]:=c[5]+1;fi;
     if Index(b,a)=2 then
       c[6]:=c[6]+1; Add(elist,d);
       Assert(0,Size(d)=2);
       if not IsSubgroup(z,d) then c[7]:=c[7]+1;fi;
     fi;
     for y in l do
       if Intersection(b,y)<>a then continue;fi;
       k:=ClosureGroup(b,y); c[8]:=c[8]+1;
       Assert(0,CommutatorSubgroup(k,cc[Position(l,y)])=d and Index(k,y)=Index(b,a));
     od;
   od;
 od;
 if not IsElementaryAbelian(Group(Concatenation(List(labels,GeneratorsOfGroup)))) then c[9]:=c[9]+1;fi;
 if elist<>[] and not IsElementaryAbelian(Group(Concatenation(List(elist,GeneratorsOfGroup)))) then c[10]:=c[10]+1;fi;
end;;
em9cnt:=List([1..10],i->0);;
for em9n in [8,16,32,64,128] do
 for em9i in [1..NrSmallGroups(em9n)] do
   if em9n=128 and em9i mod 67<>1 then continue;fi;
   em9g:=SmallGroup(em9n,em9i); if IsAbelian(em9g) then continue;fi;
   em9Check(em9g,em9cnt);
 od;
 Print("through ",em9n,": ",em9cnt,"\n");
od;
QUIT;

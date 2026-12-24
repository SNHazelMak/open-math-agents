SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
L6Labels:=function(X,es)
  local b,I,u,s;
  b:=TrivialSubgroup(X);
  for I in es do
    for u in Elements(Normalizer(X,I)) do
      s:=CommutatorSubgroup(Group(u),I);
      if Size(s)=2 then b:=ClosureGroup(b,s);fi;
    od;
  od;
  return b;
end;;
L6Bad:=function(X,es)
  local b,I,u,s;
  b:=[];
  for I in es do
    for u in Elements(Normalizer(X,I)) do
      if Order(u)<=2 then continue;fi;
      s:=CommutatorSubgroup(Group(u),I);
      if Size(s)=2 and ForAll(Elements(I),e->Order(u*e)<>2)
        and not s in b then Add(b,s);fi;
    od;
  od;
  return b;
end;;
L6Edges:=function()
  local start,n,j,X,ms,es,L,F,T,a,I,u,S,r,ct,v,h,k,D,B,p,O,old,new;
  start:=Runtime();
  for n in [8,16,32,64] do
    ct:=[0,0,0,0,0,0,0,0];
    for j in [1..NrSmallGroups(n)] do
      if Runtime()-start>350000 then Print("guard ",[n,j,ct],"\n"); return;fi;
      X:=SmallGroup(n,j);
      if IsAbelian(X) then continue;fi;
      # Check the square and commuting-action identities on random tuples.
      for k in [1..40] do
        u:=Random(X); v:=Random(X); h:=Random(X);
        if Order(Comm(u,v))=2 then
          Assert(0,Comm(u,v^2)=Comm(Comm(u,v),v));ct[1]:=ct[1]+1;
        fi;
        if Comm(u,Comm(v,h))=One(X) and Comm(u^v,Comm(v,h))=One(X)
           and Comm(u^h,Comm(v,h))=One(X) and Comm(u^(v*h),Comm(v,h))=One(X)
           and IsAbelian(NormalClosure(X,Group(u))) then
          Assert(0,Comm(Comm(u,v),h)=Comm(Comm(u,h),v));ct[2]:=ct[2]+1;
        fi;
      od;
      es:=Filtered(AllSubgroups(X),IsElementaryAbelian);
      ms:=Filtered(es,I->Size(I)=Maximum(List(es,Size)));
      if ForAny(ms,I->Centralizer(X,I)<>I) then continue;fi;
      L:=L6Labels(X,ms);
      for F in MaximalSubgroups(X) do
        T:=Centre(F);
        if not IsElementaryAbelian(T) then continue;fi;
        S:=CommutatorSubgroup(T,X);
        if Size(S)<>2 then continue;fi;
        a:=Filtered(ms,I->IsSubgroup(F,I));
        r:=L6Labels(F,a);
        if Length(a)<Length(ms) then
          Assert(0,ClosureGroup(r,S)=L);ct[3]:=ct[3]+1;
        fi;
        if IsSubgroup(r,S) then continue;fi;
        old:=L6Bad(F,a);new:=L6Bad(X,ms);
        Assert(0,ForAll(old,d->d in new) and ForAll(new,d->d=S or d in old));
        ct[7]:=ct[7]+1;if S in new then ct[8]:=ct[8]+1;fi;
        for I in a do
          p:=Filtered(ms,B->not IsSubgroup(F,B) and
                      ClosureGroup(Intersection(F,B),T)=I);
          Assert(0,Length(p)<=1);ct[4]:=ct[4]+1;
          if Length(p)=1 then ct[5]:=ct[5]+1;fi;
          for u in Elements(Normalizer(F,I)) do
            if Order(u)>2 and Size(CommutatorSubgroup(Group(u),I))=2 then
              ct[6]:=ct[6]+1;
            fi;
          od;
        od;
      od;
    od;
    Print("order; square, commuting, labels, fibres, positive, non-involutory, delta, new bad: ", [n,ct],"\n");
  od;
  Print("done ms ",Runtime()-start,"\n");
end;;
L6Edges();
QUIT;

# GAP 4.16; permutations act on AsList(D), on the right.
Read("bases.g");;
if not IsBound(Tight8) then Tight8:=false; fi;
Clock8 := function() return IO_gettimeofday().tv_sec - Start8; end;;
Screen8 := function(n,id)
  local D,A,e,ix,g,gi,ii,one,per,der,h,t,T,cl,a,C,L,R,x,b,c,seen,dp,fr,nd,md,d,dl,di,
    st,counts,j,k,ab,ct,t0,steps;
  D:=SmallGroup(n,id); A:=AutomorphismGroup(D);
  if IsAbelian(D) or Size(A) mod 3<>0 or RankPGroup(D)<3 then Print("SKIP ",id,"\n"); return; fi;
  e:=AsList(D); ix:=x->Position(e,x);
  g:=MinimalGeneratingSet(D); gi:=List(g,ix); ii:=[1..n]; one:=ix(One(D));
  per:=u->PermList(List(e,x->ix(Image(u,x))));
  A:=Group(List(GeneratorsOfGroup(A),per));
  dp:=DerivedSubgroup(D); fr:=FrattiniSubgroup(D);
  der:=u->List(gi,i->e[i]^-1*e[i^u]);
  ab:=function(K,d,z)
    local r,k,sz;
    r:=[];
    for k in [2,4,8,16,32,64,128,256] do
      sz:=Minimum(k,z)^(4/z)*n/Size(ClosureGroup(K,Concatenation(List(g,x->x^k),[d^Maximum(1,k/z)])));
      Add(r,sz);
      if sz=4*n/Size(K) then break; fi;
    od;
    return r;
  end;
  ct:=function(u,d) return Number(ii,i->e[i^u]*e[i]*d=One(D)); end;
  # Counts for split and nonsplit parameters, in order: |derived|, ab,
  # derived group, number of involutions, further testing required.
  counts:=[List([1..5],j->0),List([1..5],j->0)];
  st:=[0,0,0,0,0,0]; t0:=Clock8();
  Print("START ",n," ",id," ",Size(A)," ",t0,"\n");
  for h in ConjugacyClasses(SylowSubgroup(A,3)) do
    t:=Representative(h); if Order(t)<>3 then continue; fi;
    if n=128 and Size(ClosureGroup(fr,der(t)))=n then continue; fi;
    if Tight8 and dp=fr and Size(ClosureGroup(fr,der(t)))>n/8 then continue; fi;
    T:=Centralizer(A,t); st[1]:=st[1]+1;
    for cl in ConjugacyClasses(T) do
      if Clock8()>430 then Print("LIMIT ",id,"\n"); return; fi;
      a:=Representative(cl);
      if n mod Order(a)<>0 then continue; fi;
      nd:=ClosureGroup(dp,der(a));
      if Size(nd)<16 or Size(nd)>n/8 then continue; fi;
      if Size(nd)=n/8 and not IsSubset(nd,fr) then continue; fi;
      if ForAll(der(t),v->v in nd) then continue; fi;
      st[2]:=st[2]+1;
      dl:=Filtered(ii,i->i^a=i and i^t=i and ForAll(gi,l->e[l^(a^4)]=e[l]^e[i]));
      if Tight8 then
        dl:=Filtered(dl,i->(dp<>fr or not e[i] in fr) and ct(a^2,e[i])>0);
      fi;
      if dl=[] then continue; fi;
      st[3]:=st[3]+1;
      C:=Centralizer(A,a); L:=Centralizer(T,a);
      R:=RightTransversal(C,L); seen:=[];
      st[4]:=st[4]+Size(R);
      steps:=0;
      for x in R do
        steps:=steps+1;
        if steps mod 512=0 and Clock8()>430 then Print("LIMIT ",id,"\n"); return; fi;
        b:=x^-1*x^t;
        if Order(b)<>2 or b*b^t<>b^(t^2) or b in seen then continue; fi;
        if ForAll(der(b),v->v in nd) then continue; fi;
        Append(seen,Orbit(L,b)); st[5]:=st[5]+1;
        c:=b^t;
        md:=ClosureGroup(dp,Concatenation(der(b*a^2),der(c)));
        for di in dl do
          if di^b<>di then continue; fi;
          d:=e[di]; st[6]:=st[6]+1;
          if di=one then j:=1; else j:=2; fi;
          if Size(nd)<>Size(md) then k:=1;
          elif ab(nd,d,4)<>ab(md,d,2) then k:=2;
          elif IdGroup(nd)<>IdGroup(md) then k:=3;
          elif ct(a^2,d)<>ct(c,One(D))+2*ct(b*a^2,d) then k:=4;
          else k:=5;
          fi;
          counts[j][k]:=counts[j][k]+1;
          if k>=4 then
            Print("ROW ",n," ",id," ",j," ",k," ",Order(a)," ",Order(d)," ",IdGroup(nd)," ",ct(a^2,d)," ",ct(c,One(D))+2*ct(b*a^2,d)," ",[List(gi,i->i^a),List(gi,i->i^b),List(gi,i->i^t),di],"\n");
          fi;
        od;
      od;
    od;
  od;
  Print("DONE ",n," ",id," ",counts[1]," ",counts[2]," ",st," ",Clock8()-t0,"\n");
end;;
Batch8:=function(n,ids)
  local id;
  for id in ids do
    if Clock8()>405 then Print("LIMIT ",id,"\n"); return; fi;
    Screen8(n,id);
    if Clock8()>430 then return; fi;
  od;
  Print("ALLDONE ",n," ",Length(ids)," ",Clock8(),"\n");
end;;

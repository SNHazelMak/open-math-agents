SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

L9Packets:=function(G,A)
  local lines,targets,x,imgs,values,i,chi;
  lines:=[]; targets:=[];
  for x in Elements(A) do
    values:=List(GeneratorsOfGroup(G),g->Comm(x,g));
    imgs:=Filtered(Set(values),z->not IsOne(z));
    if Length(imgs)<>1 or Order(imgs[1])<>2 or not imgs[1] in Centre(G) then continue; fi;
    chi:=List(values,IsOne);
    i:=Position(lines,chi);
    if i=fail then
      Add(lines,chi); Add(targets,[]); i:=Length(lines);
    fi;
    AddSet(targets[i],imgs[1]);
  od;
  return Subgroup(G,Concatenation(Filtered(targets,S->Length(S)>1)));
end;;

L9Restriction:=function()
  local n,i,G,A,H,J,runs,rich,tot,started;
  tot:=[0,0,0]; started:=Runtime();
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>45000 then break; fi;
      G:=SmallGroup(n,i);
      if IsAbelian(G) then continue; fi;
      for A in NormalSubgroups(G) do
        if Size(A)<4 or not IsAbelian(A) then continue; fi;
        J:=L9Packets(G,A);
        for H in MaximalSubgroups(G) do
          if not IsSubset(H,A) then continue; fi;
          tot[1]:=tot[1]+1;
          if Size(J)=1 then continue; fi;
          tot[2]:=tot[2]+1;
          if Index(Centralizer(A,H),Intersection(A,Centre(G)))>2 then continue; fi;
          tot[3]:=tot[3]+1;
          if not IsSubset(L9Packets(H,A),J) then Error("lost packet"); fi;
        od;
      od;
    od;
  od;
  Print("restriction [tests,rich,rich with small fixed jump]=",tot,"\n");
end;;

L9Linear:=function()
  local V,E,id,g,h,j,u,w,c,b,z,y,i,k,Q,N,M,L,test,tally,chi,mov;
  V:=GF(2)^8; E:=Basis(V); id:=IdentityMat(8,GF(2));
  u:=E[4]; w:=E[5]; c:=E[6]; tally:=[0,0,0,0];
  test:=function(ops,dom)
    local pairs,labs,v,val,lab,D,p;
    pairs:=[]; labs:=[];
    for v in dom do
      val:=List(ops,s->v*(s-id));
      D:=Filtered(Set(val),x->not IsZero(x));
      if Length(D)<>1 or not ForAll(ops,s->D[1]*s=D[1]) then continue; fi;
      lab:=List(val,IsZero); p:=Position(labs,lab);
      if p=fail then Add(labs,lab); Add(pairs,[]); p:=Length(labs); fi;
      AddSet(pairs[p],D[1]);
    od;
    return Subspace(V,Concatenation(Filtered(pairs,d->Length(d)>1)));
  end;
  for i in [1..3] do
    for k in [1..3] do
      if i=k then continue; fi;
      for j in [1..3] do
        for mov in [0,1,2] do
          g:=MutableCopyMat(id); h:=MutableCopyMat(id);
          g[7]:=E[7]+E[i]; g[8]:=E[8]+E[k]; h[4]:=u+E[j];
          if mov=0 and j<>i then continue; fi;
          if mov>0 then
            g[6]:=c+w;
            if mov=1 then h[6]:=c+E[First([1..3],a->a<>j)]; fi;
          else
            g[6]:=c+E[6-i-k]; h[6]:=c+E[k];
          fi;
          N:=test([g,h],V);
          for y in [E[7],E[8],E[7]+E[8]] do
            z:=y*(g-id); b:=MutableCopyMat(id);
            b[5]:=w+z;
            if mov>0 then b[6]:=c+y; else b[6]:=c+y*(g-id)+E[6-i-k]; fi;
            if b*g<>g*b or b*h<>h*b then Error("incompatible module"); fi;
            L:=test([g,h,b],V);
            M:=test([g],Subspace(V,E{[1,2,3,4,7,8]}));
            if (mov<2 and N<>L) or (mov=2 and (Dimension(N)<>3 or not IsSubset(N,L))) or M<>L or Dimension(L)<>2 then
              Print([i,k,j,mov],List([N,L,M],q->BasisVectors(Basis(q))),"\n");
              Error("packet test");
            fi;
            tally[1]:=tally[1]+1; tally[2+mov]:=tally[2+mov]+1;
          od;
        od;
      od;
    od;
  od;
  Print("packet models [all,stationary,moving,moving with exterior packet]=",tally,"\n");
end;;

L9Chains:=function()
  local n,i,G,K,p,H,h,phi,E,labels,T,L,A,s,j,J,f,g,hit,bad,counts,started;
  counts:=[0,0,0,0]; started:=Runtime();
  for n in [8,16,32] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>30000 then break; fi;
      G:=SmallGroup(n,i); E:=Elements(G);
      for K in Filtered(NormalSubgroups(G),x->Size(x)=2) do
        p:=NaturalHomomorphismByNormalSubgroup(G,K);
        for H in Filtered(MaximalSubgroups(G),x->IsSubset(x,K)) do
          h:=IsomorphismGroups(Image(p),H); if h=fail then continue; fi;
          phi:=List(E,x->Position(E,Image(h,Image(p,x))));
          T:=[1..n]; s:=0;
          repeat
            L:=T; T:=phi{L}; s:=s+1;
          until Length(Set(T))=Length(Set(L));
          A:=Filtered([1..n],j->IsOne(E[T[j]]));
          counts[1]:=counts[1]+1;
          f:=First(A,j->not IsOne(E[j]) and IsOne(E[phi[j]]));
          hit:=0;
          while f<>fail do
            hit:=hit+1;
            if hit>s then Error("nonterminating lift"); fi;
            g:=f;
            f:=First(A,j->phi[j]=g and Order(E[j])=2);
          od;
          counts[2]:=counts[2]+hit;
          j:=s;
          f:=T;
          while not ForAll(Set(T),g->f[g]=g) do
            f:=f{phi}; j:=j+1;
            if j>s+10000 then Error("large period"); fi;
          od;
          for J in MaximalSubgroups(G) do
            if ForAll(A,j->E[j] in J) then continue; fi;
            labels:=List(E,x->x in J);
            bad:=List([1..n],g->labels[g]=labels[f[g]]);
            if ForAll(bad,x->x) then Error("active difference vanished"); fi;
            while not ForAll(bad{phi},x->x) do bad:=bad{phi}; od;
            if bad<>List(E,x->x in H) then Error("wrong terminal character"); fi;
            counts[3]:=counts[3]+1;
            if Size(Set(T))>1 then counts[4]:=counts[4]+1; fi;
          od;
        od;
      od;
    od;
  od;
  Print("chains [endomorphisms,lift stages,active characters,with stable part]=",counts,"\n");
end;;

L9Linear();;
L9Restriction();;
L9Chains();;
QUIT;

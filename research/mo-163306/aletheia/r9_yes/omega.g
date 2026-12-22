# Heuristic ranking for direct EvInv checks; not used to exclude groups.
OmegaRows9:=function(rows)
  local id,r,ids,D,g,e,h,a,b,t,c,d,ui,K,J,w,u,v,S,T,x,y,ord,nn,mm,ns,ss,cs,n,ct,
    di,hit,Z,nd,md,fr,ix,gi,ii,act,der,target,ops,sh,un,l,kt,rep;
  id:=0; ids:=[]; n:=0; ct:=0; hit:=0;
  for r in rows do
    if Runtime()-start9>cap9 then Print("LIMIT ",n," ",Length(ids)," ",Runtime()-start9,"\n"); return; fi;
    if id<>r[1] then
      id:=r[1]; AddSet(ids,id); D:=SmallGroup(256,id);
      g:=MinimalGeneratingSet(D); e:=AsList(D); ii:=[1..256]; ix:=x->Position(e,x);
      gi:=List(g,ix); Z:=List(Filtered(AsList(Centre(D)),x->Order(x)<=2),ix);
      K:=Omega(D,2,1); fr:=FrattiniSubgroup(D);
      h:=function(xs)
        local f;
        f:=GroupHomomorphismByImagesNC(D,D,g,e{xs});
        return PermList(List(e,x->ix(Image(f,x))));
      end;
      der:=u->List(gi,i->e[i]^-1*e[i^u]);
      ord:=function(op,w) return Filtered(ii,i->w*e[i^op]*e[i]=One(D)); end;
      rep:=function(xs)
        if xs=[] then return 0; fi;
        return 2*Size(ClosureGroup(K,List(xs,i->e[xs[1]]^-1*e[i])));
      end;
    fi;
    n:=n+1; a:=h(r[3][1]); b:=h(r[3][2]); t:=h(r[3][3]); c:=b^t; d:=e[r[3][4]];
    md:=ClosureGroup(DerivedSubgroup(D),Concatenation(der(c),der(b*a^2)));
    if Size(ClosureGroup(fr,Concatenation(der(a),der(b),der(c),[d])))<64 then continue; fi;
    nn:=rep(ord(a^2,d)); hit:=0;
    for ui in Z do
      if ui^a<>ui or ui^b<>ui or ui^c<>ui or not ForAll([ui,ui^t,ui^(t^2)],i->e[i] in md) then continue; fi;
      u:=e[ui]; v:=e[ui^t];
      S:=ord(b*a^2,u*d); T:=ord(c,v);
      if S=[] then
        if nn<>rep(T) then continue; fi;
      else
        if nn<4*Size(K) or nn<2*rep(S) or nn<2*rep(T) then continue; fi;
      fi;
      ct:=ct+1;
      if hit<2 then
        Print("PICK ",id," ",nn," ",Length(S)," ",Length(T)," ",[id,ui,r[3]],"\n");
      fi;
      hit:=hit+1;
    od;
  od;
  Print("ALLDONE ",n," ",Length(ids)," ",ct," ",Runtime()-start9,"\n");
end;;

# Exact N-class tails and lower/upper bounds on M-class tails from actions alone.
Tails9:=function(D)
  local e,ix,I,g,gi,left,right,twisted,orbits,limits,tail;
  e:=AsList(D); ix:=x->Position(e,x); I:=[1..Size(D)];
  g:=MinimalGeneratingSet(D); gi:=List(g,ix);
  left:=[]; right:=List(g,x->PermList(List(e,w->ix(w*x))));
  twisted:=function(u)
    local i,j,out;
    out:=[];
    for j in [1..Length(g)] do
      i:=gi[j]^u;
      if not IsBound(left[i]) then left[i]:=PermList(List(e,w->ix(e[i]^-1*w))); fi;
      Add(out,left[i]*right[j]);
    od;
    return out;
  end;
  orbits:=function(u,more)
    return List(Orbits(Group(Concatenation(twisted(u),more)),I),Length);
  end;
  limits:=List([1..LogInt(4*Size(D),2)],i->2^i);
  tail:=function(l,k) return List(limits,m->Sum(Filtered(l,n->k*n>=m))); end;
  return function(a,x,y)
    local inside,outside,n,lo,hi;
    inside:=tail(orbits((),[x,y]),1);
    outside:=Concatenation(List([x,y,x*y],u->orbits(u,[])));
    n:=tail(Concatenation(List([0..3],j->orbits(a^j,[a]))),1);
    lo:=inside+tail(outside,1); hi:=inside+tail(outside,2);
    return [lo,n,hi];
  end;
end;;

Separate9:=function(r)
  return First([1..Length(r[1])],i->r[1][i]>r[2][i] or r[2][i]>r[3][i]);
end;;

ReplayTails9:=function(rows)
  local n,ids,id,D,g,e,p,tail,a,b,t,j,r,w,hist,row,prev,stat;
  n:=0; ids:=[]; id:=0; hist:=[];
  for row in rows do
    if Runtime()-start9>cap9 then Print("LIMIT ",n," ",Length(ids),"\n"); return; fi;
    if row[1]<>id then
      id:=row[1]; AddSet(ids,id); prev:=[];
      D:=SmallGroup(256,id); g:=MinimalGeneratingSet(D); e:=AsList(D);
      p:=function(l)
        local f;
        f:=GroupHomomorphismByImages(D,D,g,e{l});
        if f=fail or not IsBijective(f) then Error("bad action"); fi;
        return PermList(List(e,w->Position(e,Image(f,w))));
      end;
      tail:=Tails9(D);
    fi;
    if row[3]{[1..3]}<>prev then
      prev:=row[3]{[1..3]};
      a:=p(prev[1]); b:=p(prev[2]); t:=p(prev[3]);
      r:=tail(a,b*a^2,b^t); j:=Separate9(r);
      if j=fail then stat:=[id,0];
      else stat:=[id,2^j,r[1][j],r[2][j],r[3][j]]; fi;
    fi;
    Add(hist,stat); n:=n+1;
  od;
  for w in Collected(hist) do Print("TAIL ",w,"\n"); od;
  Print("ALLDONE ",n," ",Length(ids)," ",Number(hist,w->w[2]=0)," unresolved ",Runtime()-start9,"\n");
end;;

Rows9:=function(name)
  local s,i,j;
  s:=StringFile(name); i:=PositionSublist(s,"Late9("); j:=PositionSublist(s,");",i);
  s:=s{[i+6..j-1]};
  if not ForAll(s,c->c in "0123456789[], \n\r") then Error("bad row data"); fi;
  return EvalString(s);
end;;

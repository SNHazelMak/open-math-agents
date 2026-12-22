# Keep the two kernel actions; change the action on the cyclic lift.
MixedTest9:=function(id,data)
  local D,g,e,h,a,b,t,c,d,Z,F,ix,w,s,u,v,l,k,R,fp,rs;
  D:=SmallGroup(256,id); g:=MinimalGeneratingSet(D); e:=AsList(D); ix:=x->Position(e,x);
  h:=l->GroupHomomorphismByImages(D,D,g,e{l});
  a:=h(data[1]); b:=h(data[2]); t:=h(data[3]); d:=e[data[4]]; c:=b^t;
  F:=ClosureGroup(FrattiniSubgroup(D),Concatenation([d],Concatenation(List([a,b,c],f->List(g,y->y^-1*Image(f,y))))));
  Z:=Centre(D); rs:=[];
  for s in AsList(Z) do
    if s in F or Image(a,s)*s<>One(D) or Image(b,s)*s<>One(D) then continue; fi;
    u:=Image(t,s); v:=Image(t,u);
    if u*Image(c,s)<>v then continue; fi;
    R:=ClosureGroup(F,[s,u]);
    Add(rs,[ix(s),ix(u),Size(R)]);
  od;
  Print("MIX ",id," ",AbelianInvariants(Z)," ",Size(F)," ",Size(Intersection(F,Z))," ",rs,"\n");
end;;

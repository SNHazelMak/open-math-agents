SizeScreen([4000,24]);;
F:=GF(2);;
TestLinear:=function(n)
 local pts,I,cl,h,oo,a,b,t,stats,i,j,x,y,p,q,g,sp,seen,signature;
 I:=IdentityMat(n,F); pts:=Filtered(AsList(F^n),x->not IsZero(x));
 stats:=[0,0,0,0,0]; signature:=[0,0,0];
 for cl in ConjugacyClassesSubgroups(GL(n,2)) do
  h:=Representative(cl); stats[1]:=stats[1]+1;
  oo:=Orbits(h,pts,OnRight);
  t:=List(pts,a->Filtered(pts,x->IsZero(a*x) and I+TransposedMat([x])*[a] in h));
  if Number(oo,p->Length(t[Position(pts,p[1])])>0)>1 then stats[2]:=stats[2]+1; fi;
  for p in oo do for q in oo do
   if p=q then continue; fi;
   seen:=[false,false];
   for a in p do for b in q do
    i:=Position(pts,a); j:=Position(pts,b);
    if ForAny(t[i],x->not IsZero(b*x)) then
     stats[3]:=stats[3]+1; seen[1]:=true;
     Assert(0,IsSubset(t[i],t[j]) and Length(t[i])>Length(t[j]));
    else
     Assert(0,ForAll(t[i],x->IsZero(b*x)));
    fi;
    if ForAny(t[j],x->not IsZero(a*x)) then seen[2]:=true; fi;
   od; od;
   Assert(0,seen<>[true,true]); stats[4]:=stats[4]+1;
   if Length(t[i])>=1 and Length(t[j])>=3 then
    stats[5]:=stats[5]+1;
    if seen[1] then signature[1]:=signature[1]+1;
    elif seen[2] then signature[2]:=signature[2]+1;
    else signature[3]:=signature[3]+1; fi;
   fi;
  od; od;
 od;
 Print(n," [classes, multi, point arrows, orbit pairs, eligible pairs]=",stats," X,Y,O=",signature,"\n");
end;;
TestLinear(3); TestLinear(4);
Example:=function(n,edges,swap)
 local I,gg,h,pts,ts,oa,ob,ta,tb,a,b,mask,X;
 I:=IdentityMat(n,F);
 gg:=List(edges,p->I+TransposedMat([I[p[2]]])*[I[p[1]]]);
 if swap then Add(gg,I{[5,6,7,8,1,2,3,4]}); fi;
 h:=Group(gg); pts:=Filtered(AsList(F^n),x->not IsZero(x));
 ts:=a->Filtered(pts,x->IsZero(x*a) and I+TransposedMat([x])*[a] in h);
 oa:=Orbit(h,I[1],OnRight); ob:=Orbit(h,I[2],OnRight);
 Assert(0,not I[2] in oa);
 ta:=ts(I[1]); tb:=ts(I[2]); Assert(0,Length(ta)>0 and Length(tb)>=3);
 mask:=Set(oa,a->[ForAny(ts(a),x->not IsZero(x*I[2])),ForAny(tb,x->not IsZero(x*a))]);
 Print("edges ",edges," swap=",swap," order=",Size(h)," orbit sizes ",[Length(oa),Length(ob)]," T sizes (incl 0) ",[Length(ta)+1,Length(tb)+1]," X,Y fixed B=",mask,"\n");
 if swap then Assert(0,Length(mask)=2); fi;
end;;
Example(4,[[1,2],[2,3],[2,4]],false);
Example(4,[[1,3],[2,1],[2,4]],false);
Example(4,[[1,3],[2,3],[2,4]],false);
Example(8,[[1,2],[2,3],[2,4]],true);
QUIT;

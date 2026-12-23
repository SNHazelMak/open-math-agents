SizeScreen([4000,24]);;
CheckPlanes:=function()
  local V,f,e,d,zero,F,a,b,c,h,ys,zs,ps,ts,i,J,ranks,k,sets,cosets,
    eligible,tested,one,two,now,el,all,S;
  now:=Runtime(); eligible:=0; tested:=0; one:=0; two:=0;
  f:=GF(2); V:=f^3; el:=Elements(V); zero:=Zero(V);
  e:=Basis(V)[1]; d:=Basis(V)[2]; F:=Subspace(V,[e]);
  for a in el do for b in el do
    zs:=[a,b,a+b];
    if Length(Set(List(zs,x->x in F)))<>1 then continue; fi;
    for c in el do for h in el do
      ys:=[c,h,c+h];
      ts:=List([1..3],i->[zero,zs[i],ys[i]+e,zs[i]+ys[i]+e]);
      if not (d in ts[2] and d in ts[3]) then continue; fi;
      ps:=List([1..3],i->Subspace(V,[zs[i],ys[i]]));
      ranks:=List(ps,S->Dimension(S+F)-1);
      if Length(Set(ranks))>1 then continue; fi;
      eligible:=eligible+1;
      if ranks[1]<>2 then Error("projected plane"); fi;
      if Position(ts[2],d)=Position(ts[3],d) then Error("duplicate lift"); fi;
      if d in zs{[2,3]} then one:=one+1; else two:=two+1; fi;
      for J in [Subspace(V,zs),V] do
        if Length(Set(List(ys,y->y in J)))<>1 then continue; fi;
        if Length(Set(List(ys,y->y+e in J)))<>1 then continue; fi;
        tested:=tested+1;
        if not ForAll(ys,y->y in J) or not d+e in J then Error("joint containment"); fi;
      od;
    od; od;
  od; od;
  Print("Eligible=",eligible," one c=",one," both c=",two," joint=",tested,"\n");
end;;
CheckPlanes();
QUIT;

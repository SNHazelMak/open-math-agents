# Upper central layer and derived-centralizer tests on the elements of D.
Late9:=function(rows)
  local n,D,e,g,gi,ix,ii,one,dp,per,der,cen2,cenD,id,row,ids,counts,a,b,c,t,md,nd,
    am,an,cm,cn,zM,zN,k,an2,am2,cache,prev,ok,ct;
  id:=0; n:=0; ids:=[]; counts:=List([1..5],i->0); cache:=[]; prev:=[];
  for row in rows do
    if Runtime()-start9>cap9 then Print("LIMIT ",n," ",Length(ids)," ",counts," ",Runtime()-start9,"\n"); return; fi;
    n:=n+1;
    if row[1]<>id then
      id:=row[1]; AddSet(ids,id);
      D:=SmallGroup(256,id); e:=AsList(D); g:=MinimalGeneratingSet(D); dp:=DerivedSubgroup(D);
      ix:=x->Position(e,x); gi:=List(g,ix); ii:=[1..256]; one:=ix(One(D));
      per:=function(l)
        local u;
        u:=GroupHomomorphismByImages(D,D,g,e{l});
        if u=fail or not IsBijective(u) then Error("bad map"); fi;
        return PermList(List(e,x->ix(Image(u,x))));
      end;
      der:=u->List(gi,i->e[i]^-1*e[i^u]);
      cen2:=function(ops,cosets)
        local Z,fix;
        Z:=Filtered(AsList(Centre(D)),x->ForAll(ops,u->ix(x)^u=ix(x)));
        fix:=Filtered(ii,l->ForAll(ops,u->e[l]^-1*e[l^u] in Z));
        return Sum(cosets,u->Number(fix,l->ForAll(gi,i->e[i]^-1*e[i^u]^e[l] in Z)));
      end;
      cenD:=function(K,cosets)
        local kg;
        kg:=List(GeneratorsOfGroup(K),ix);
        return Sum(cosets,u->Number(ii,l->ForAll(kg,i->e[i^u]^e[l]=e[i])));
      end;
      prev:=[];
    fi;
    if prev<>row[3] then
      prev:=row[3];
      a:=per(prev[1]); b:=per(prev[2]); t:=per(prev[3]); c:=b^t;
      nd:=ClosureGroup(dp,der(a)); md:=ClosureGroup(dp,Concatenation(der(b*a^2),der(c)));
      if Size(nd)<>Size(md) then Error("derived"); fi;
      am:=[(),b*a^2,c,b*c*a^2]; an:=[(),a,a^2,a^3];
      zM:=cen2([b*a^2,c],am); zN:=cen2([a],an);
      cm:=cenD(md,am); cn:=cenD(nd,an);
      if cm=1024 and IsElementaryAbelian(md) then k:=1;
      elif zM<>zN then k:=2;
      elif cm<>cn then k:=3;
      elif Size(Intersection(md,nd))=1 then k:=4;
      else k:=5; fi;
    fi;
    if row[2]<>0 and not ForAll([row[2],row[2]^t,row[2]^(t^2)],i->e[i] in md) then Error("square not in derived"); fi;
    if k=5 or counts[k]=0 then Print("POST ",id," ",k," ",[zM,zN,cm,cn]," ",row,"\n"); fi;
    counts[k]:=counts[k]+1;
  od;
  Print("ALLDONE ",n," ",Length(ids)," ",counts," ",Runtime()-start9,"\n");
end;;

Read("bases.g");;
RankCheck8:=function(n)
  local Y,A,p,B,h,C,T,a,b,t,d,e,g,j,nd,md,k,L,R,z,ct,count,ord4,ab,u,v,i,ds;
  count:=[0,0,0,0];
  for Y in AllSmallGroups(Size,n,IsAbelian,true) do
    if RankPGroup(Y)>3 then continue; fi;
    count[1]:=count[1]+1;
    A:=AutomorphismGroup(Y);
    if Size(A) mod 12<>0 then continue; fi;
    e:=AsList(Y); g:=MinimalGeneratingSet(Y);
    p:=IsomorphismPermGroup(A); B:=Image(p);
    ab:=function(K,d,z,k)
      return Minimum(k,z)^(4/z)*n/Size(ClosureGroup(K,Concatenation(List(g,x->x^k),[d^Maximum(1,k/z)])));
    end;
    for h in AllHomomorphismClasses(AlternatingGroup(4),B) do
      if Size(Image(h))<>12 then continue; fi;
      count[2]:=count[2]+1;
      b:=PreImagesRepresentative(p,Image(h,(1,2)(3,4)));
      t:=PreImagesRepresentative(p,Image(h,(1,2,3)));
      C:=Centralizer(B,Image(h));
      for j in Filtered(AsList(C),v->v^4=One(B)) do
        a:=PreImagesRepresentative(p,j);
        nd:=Subgroup(Y,List(g,x->x^-1*Image(a,x)));
        if ForAll(g,x->x^-1*Image(b,x) in nd) then continue; fi;
        md:=Subgroup(Y,Concatenation(List([b^t,b*a^2],f->List(g,x->x^-1*Image(f,x)))));
        ds:=Set(e,x->(Image(a^2,x)*x)^-1);
        for d in ds do
          if not ForAll([a,b,t],f->Image(f,d)=d) then continue; fi;
          count[3]:=count[3]+1;
          if ab(nd,d,4,2)=ab(md,d,2,2) then
            count[4]:=count[4]+1;
            if ab(nd,d,4,4)=ab(md,d,2,4) then Error("rank obstruction failed"); fi;
          fi;
        od;
      od;
    od;
  od;
  Print("RANK ",16*n," ",count,"\n");
end;;
for n in [1,2,4,8,16,32,64] do RankCheck8(n); od;
Print("ALLDONE\n");

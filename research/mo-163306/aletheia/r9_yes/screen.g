# Round 8 Lemmas 6-7, with a faithful mod-Frattini action filter and
# comparisons of the Frattini derived groups inside D.
Screen9:=function(id)
  local D,g,A,dp,fr,e,ix,gi,ii,one,per,der,ab,ct,low,st,k,h,t,T,cl,a,nd,dl,C,L,R,seen,x,b,c,
    md,d,di,j,counts,steps,an,am,fn,fm,kn,km,ordn,ordm,cen,cenm,cenn,F,fac,fp,gens,paut,
    fe,fi9,fg,pp,fder,eligible,legal,legalT,ft,fa,ff,shapes,us,ui,qu,quord,qt,quk,rot;
  D:=SmallGroup(256,id); g:=MinimalGeneratingSet(D); A:=AutomorphismGroup(D);
  dp:=DerivedSubgroup(D); fr:=FrattiniSubgroup(D);
  if IsAbelian(D) or dp=fr or Size(A) mod 12<>0 then Error("bad base"); fi;
  fac:=NaturalHomomorphismByNormalSubgroup(D,fr); F:=Image(fac);
  gens:=List(g,y->Image(fac,y));
  fe:=AsList(F); fi9:=x->Position(fe,x); fg:=List(gens,fi9);
  paut:=function(u)
    local uf;
    uf:=GroupHomomorphismByImagesNC(F,F,gens,List(g,y->Image(fac,Image(u,y))));
    return PermList(List(fe,x->fi9(Image(uf,x))));
  end;
  fp:=Group(List(GeneratorsOfGroup(A),paut));
  if Size(fp) mod 12<>0 then Print("SKIP ",id," ",Size(fp),"\n"); return true; fi;
  e:=AsList(D); ix:=x->Position(e,x); gi:=List(g,ix); ii:=[1..256]; one:=ix(One(D));
  us:=List(Filtered(AsList(Centre(D)),x->Order(x)=2),ix); qt:=[0,0,0]; rot:=[0,0,0];
  per:=u->PermList(List(e,x->ix(Image(u,x))));
  A:=Group(List(GeneratorsOfGroup(A),per));
  der:=u->List(gi,i->e[i]^-1*e[i^u]);
  ff:=List(fe,y->ix(PreImagesRepresentative(fac,y)));
  pp:=u->PermList(List(ff,i->fi9(Image(fac,e[i^u]))));
  fder:=u->List(fg,i->fe[i]^-1*fe[i^u]);
  legal:=function(fa,ft)
    local fC,fL,fn,x,fb,fm,counter;
    fn:=Subgroup(F,fder(fa));
    if Size(F)/Size(fn)>16 or Size(F)/Size(fn)<8 then return false; fi;
    fC:=Centralizer(fp,fa); fL:=Centralizer(fC,ft);
    counter:=0;
    for x in RightTransversal(fC,fL) do
      counter:=counter+1;
      if counter mod 256=0 and Runtime()-start9>cap9 then return fail; fi;
      fb:=x^-1*x^ft;
      if Order(fb)<>2 or fb*fb^ft<>fb^(ft^2) or ForAll(fder(fb),y->y in fn) then continue; fi;
      fm:=Subgroup(F,Concatenation(fder(fb*fa^2),fder(fb^ft)));
      if Size(fm)=2*Size(fn) or (Size(fm)=Size(fn) and ForAny(fder(fa^2),y->not y in fm)) then return true; fi;
    od;
    return false;
  end;
  ab:=function(K,d,z)
    local r,k,sz;
    r:=[];
    for k in [2,4,8,16,32,64,128,256] do
      sz:=Minimum(k,z)^(4/z)*256/Size(ClosureGroup(K,Concatenation(List(g,x->x^k),[d^Maximum(1,k/z)])));
      Add(r,sz);
      if sz=1024/Size(K) then break; fi;
    od;
    return r;
  end;
  ct:=function(u,d) return Number(ii,i->e[i^u]*e[i]*d=One(D)); end;
  low:=function(K,ops)
    local r,kg;
    r:=[];
    while Size(K)>1 do
      Add(r,Size(K)); kg:=List(GeneratorsOfGroup(K),ix);
      K:=ClosureGroup(CommutatorSubgroup(K,D),Concatenation(List(ops,u->List(kg,i->e[i]^-1*e[i^u]))));
    od;
    return r;
  end;
  cen:=function(ops,cosets)
    local fix;
    fix:=Filtered(ii,l->ForAll(ops,u->l^u=l));
    return Sum(cosets,u->Number(fix,l->ForAll(gi,i->e[i^u]^e[l]=e[i])));
  end;
  counts:=List([1..9],j->0); st:=[0,0,0,0,0,0]; steps:=0;
  for h in ConjugacyClasses(SylowSubgroup(A,3)) do
    t:=Representative(h); if Order(t)<>3 then continue; fi;
    ft:=pp(t); T:=Centralizer(A,t); st[1]:=st[1]+1;
    shapes:=[]; eligible:=[];
    for cl in ConjugacyClasses(T) do
      if Runtime()-start9>cap9 then return false; fi;
      a:=Representative(cl);
      if 256 mod Order(a)<>0 then continue; fi;
      fa:=pp(a);
      if not fa in shapes then
        legalT:=legal(fa,ft);
        if legalT=fail then return false; fi;
        Add(shapes,fa); if legalT then Add(eligible,fa); fi;
      fi;
      if not fa in eligible then continue; fi;
      nd:=ClosureGroup(dp,der(a));
      if not Size(nd) in [16,32] or (Size(nd)=32 and not IsSubset(nd,fr)) then continue; fi;
      if RankPGroup(nd)<=2 or ForAll(der(t),v->v in nd) then continue; fi;
      st[2]:=st[2]+1;
      dl:=Filtered(ii,i->i^a=i and i^t=i and ForAll(gi,l->e[l^(a^4)]=e[l]^e[i]) and ct(a^2,e[i])>0);
      if dl=[] then continue; fi;
      st[3]:=st[3]+1;
      C:=Centralizer(A,a); L:=Centralizer(T,a);
      R:=RightTransversal(C,L); seen:=[];
      st[4]:=st[4]+Size(R);
      for x in R do
        steps:=steps+1;
        if steps mod 512=0 and Runtime()-start9>cap9 then return false; fi;
        b:=x^-1*x^t;
        if Order(b)<>2 or b*b^t<>b^(t^2) or b in seen then continue; fi;
        if ForAll(der(b),v->v in nd) then continue; fi;
        Append(seen,Orbit(L,b)); st[5]:=st[5]+1;
        c:=b^t; md:=ClosureGroup(dp,Concatenation(der(b*a^2),der(c)));
        for di in dl do
          if di^b<>di then continue; fi;
          d:=e[di]; st[6]:=st[6]+1;
          if Size(nd)<>Size(md) then k:=1;
          elif ab(nd,d,4)<>ab(md,d,2) then k:=2;
          elif IdGroup(nd)<>IdGroup(md) then k:=3;
          else
            fn:=ClosureGroup(fr,nd); fm:=ClosureGroup(ClosureGroup(fr,md),d);
            kn:=ClosureGroup(DerivedSubgroup(fn),List(GeneratorsOfGroup(fn),y->y^-1*e[ix(y)^(a^2)]));
            km:=DerivedSubgroup(fm);
            an:=[]; am:=[]; cenn:=0; cenm:=0; ordn:=[]; ordm:=[];
            if Size(kn)<>Size(km) then k:=4;
            else
              an:=low(nd,[a]); am:=low(md,[b*a^2,c]);
              if an<>am then k:=5;
              else
                cenn:=cen([a],[(),a,a^2,a^3]); cenm:=cen([b*a^2,c],[(),b*a^2,c,b*c*a^2]);
                if cenn<>cenm then k:=6;
                elif ct(a^2,d)<>ct(c,One(D))+2*ct(b*a^2,d) then k:=7;
                else
                  ordn:=List(ii,i->4*Order(d*e[i^(a^3)]*e[i^(a^2)]*e[i^a]*e[i]));
                  ordn:=Collected(Concatenation(ordn,ordn,List(ii,i->2*Order(d*e[i^(a^2)]*e[i]))));
                  ordm:=List(ii,i->2*Order(d*e[i^(b*a^2)]*e[i]));
                  ordm:=Collected(Concatenation(ordm,ordm,List(ii,i->2*Order(e[i^c]*e[i]))));
                  if ordn<>ordm then k:=8; else k:=9; fi;
                fi;
              fi;
            fi;
            if k>=7 then
              for ui in us do
                qu:=e[ui];
                if ui^a<>ui or ui^b<>ui or ui^c<>ui or not ForAll([ui,ui^t,ui^(t^2)],l->e[l] in md) then continue; fi;
                # Rotate the unshifted c-coset back to b: c squares to qu^t.
                if ct(a^2,d)<>ct(b,qu)+2*ct(b*a^2,d*qu) then quk:=1;
                else
                  if ordn=[] then
                    ordn:=List(ii,i->4*Order(d*e[i^(a^3)]*e[i^(a^2)]*e[i^a]*e[i]));
                    ordn:=Collected(Concatenation(ordn,ordn,List(ii,i->2*Order(d*e[i^(a^2)]*e[i]))));
                  fi;
                  quord:=List(ii,i->2*Order(qu*d*e[i^(b*a^2)]*e[i]));
                  quord:=Collected(Concatenation(quord,quord,List(ii,i->2*Order(qu*e[i^b]*e[i]))));
                  if ordn<>quord then quk:=2; else quk:=3; fi;
                  Print("TWIST ",id," ",quk," ",ui," ",[quord,ordn]," ",[List(gi,i->i^a),List(gi,i->i^b),List(gi,i->i^t),di],"\n");
                fi;
                if ui^t=ui then qt[quk]:=qt[quk]+1;
                else
                  if rot[quk]=0 then Print("ROTATED ",id," ",quk," ",ui," ",[List(gi,i->i^a),List(gi,i->i^b),List(gi,i->i^t),di],"\n"); fi;
                  rot[quk]:=rot[quk]+1;
                fi;
              od;
            fi;
            if k>=7 or counts[k]=0 then
              Print("ROW ",id," ",k," ",[Size(km),Size(kn),am,an,cenm,cenn,ordm,ordn]," ",[List(gi,i->i^a),List(gi,i->i^b),List(gi,i->i^t),di],"\n");
            fi;
          fi;
          counts[k]:=counts[k]+1;
        od;
      od;
    od;
  od;
  if Sum(qt)>0 then Print("QCOUNT ",id," ",qt,"\n"); fi;
  if Sum(rot)>0 then Print("RCOUNT ",id," ",rot,"\n"); fi;
  Print("DONE ",id," ",counts," ",st," ",Runtime()-start9,"\n");
  return true;
end;;
Batch9:=function(ids)
  local id,n;
  n:=0;
  for id in ids do
    if Runtime()-start9>cap9 or not Screen9(id) then Print("LIMIT ",id," ",n," ",Runtime()-start9,"\n"); return; fi;
    n:=n+1;
  od;
  Print("ALLDONE ",n," ",Runtime()-start9,"\n");
end;;

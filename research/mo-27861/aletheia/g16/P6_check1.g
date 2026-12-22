# P6_check1: new filters (N1),(N2) for m=8 plus P4's raw Schur filter on the open ranges.
# Usage: set M, RANGE, then Read this file (see P6_run1*.g).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/P6_scan.g");
LoadPackage("autpgrp");;
if not IsBound(P6USE_NEW) then P6USE_NEW:=true; fi;
AutZSize:=function(z) local a; a:=AbelianGroup(z); return Size(AutomorphismGroup(a)); end;;
HomInv:=function(w,z) return Filtered(Concatenation(List(w,x->List(z,y->Gcd(x,y)))),x->x>1); end;;
P6Filter:=function(m,range)
  local Zl,i,I,w,zi,u,v,z,n,e,uu,t0,h,hw,ok,cheap,newk,rawk,surv,ZI,ezi,ezf,mul,ar,s,raw,nab;
  Zl:=ZList(6);
  cheap:=0; newk:=0; rawk:=0; surv:=[]; nab:=0;
  for i in range do
    I:=SmallGroup(2^m,i);
    if IsAbelian(I) then continue; fi;
    nab:=nab+1;
    w:=Reversed(SortedList(AbelianInvariants(I)));
    ZI:=Centre(I);
    zi:=AbelianInvariants(ZI);
    u:=LogInt(Product(zi),2); v:=m-u;
    ezi:=Maximum(Concatenation([1],zi));
    ezf:=fail; mul:=fail; ar:=fail;
    for z in Zl do
      n:=LogInt(Product(z),2); e:=z[1];
      if m+n<9 then continue; fi;
      uu:=ShallowCopy(w); uu[1]:=Maximum(uu[1],e);
      t0:=LogInt(HomCount(uu,z),2);
      if v+t0>9 then continue; fi;
      hw:=HomInv(w,z);
      if not Embeds(zi,hw) then continue; fi;
      h:=LogInt(HomCount(w,z),2);
      if h>=n+u then continue; fi;                         # (A1)
      if Length(z)=1 and w[1]<4 then continue; fi;         # (F1)
      cheap:=cheap+1;
      if m=8 and P6USE_NEW then
        # (N1) exp W >= exp Z
        if w[1]<e then newk:=newk+1; continue; fi;
        if h=u+1 then
          # (N2a) exp(Z(I) cap Phi(I)) >= exp Z
          if ezf=fail then
            ezf:=Maximum(Concatenation([1],AbelianInvariants(Intersection(ZI,FrattiniSubgroup(I)))));
          fi;
          if ezf<e then newk:=newk+1; continue; fi;
        elif h=u then
          # (N2b) Z(I) = Hom(W,Z) and exp Z(I) >= exp Z
          if SortedList(zi)<>SortedList(hw) or ezi<e then newk:=newk+1; continue; fi;
        else
          newk:=newk+1; continue;
        fi;
      fi;
      # P4 Step 3 raw filter
      if mul=fail then mul:=AbelianInvariantsMultiplier(I); fi;
      if Maximum(Concatenation([1],mul))<ezi then rawk:=rawk+1; continue; fi;
      if ar=fail then ar:=Size(AutomorphismGroup(I)); fi;
      s:=ar*AutZSize(z);
      raw:=HomCount(mul,z);
      if s>=2^9*raw then rawk:=rawk+1; continue; fi;
      Add(surv,[i,z]);
      Print("RAWSURV ",[m,i,z,w,zi,u,h,mul,ar,raw],"\n");
    od;
  od;
  Print("SUMMARY m=",m," ids ",range[1],"..",range[Length(range)]," nonabelian ",nab,
        " cheap-pairs ",cheap," killed-new ",newk," killed-raw ",rawk," survivors ",Length(surv),"\n");
  return surv;
end;;

# O8_cheap: cheap filters (F0)-(F4),(N1),(N2) only; prints candidate pairs (no multiplier / Aut / cover).
CheapOnly:=function(p,Q,m,range)
  local Zl,i,I,w,zi,u,v,z,n,uu,t0,h,hw,zif,cnt,ng,t;
  Zl:=ZListP(p,Q-2); cnt:=0; ng:=0;
  for i in range do
    t:=Runtime();
    I:=SmallGroup(p^m,i);
    if IsAbelian(I) then continue; fi;
    ng:=ng+1;
    w:=Reversed(SortedList(AbelianInvariants(I)));
    zi:=AbelianInvariants(Centre(I));
    u:=LogInt(Product(zi),p); v:=m-u; zif:=fail;
    for z in Zl do
      n:=LogInt(Product(z),p);
      if m+n<Q then continue; fi;
      uu:=ShallowCopy(w); uu[1]:=Maximum(uu[1],z[1]);
      t0:=LogInt(HomCount(uu,z),p);
      if v+t0>Q then continue; fi;
      hw:=Concatenation(List(w,x->List(z,y->Gcd(x,y))));
      if not Embeds(zi,hw) then continue; fi;
      h:=LogInt(HomCount(w,z),p);
      if h>=n+u then continue; fi;
      if m=Q-1 then
        if w[1]<z[1] then continue; fi;
        if not h in [u,u+1] then continue; fi;
        if h=u and SortedList(zi)<>SortedList(Filtered(hw,x->x>1)) then continue; fi;
        if h=u+1 then
          if zif=fail then zif:=Exponent(Intersection(Centre(I),FrattiniSubgroup(I))); fi;
          if zif<z[1] then continue; fi;
        fi;
      fi;
      cnt:=cnt+1;
      Print("CAND ",[p^m,i,z,w,zi,v,t0,h],"\n");
    od;
    if Runtime()-t>5000 then Print("SLOW ",i," ",Runtime()-t,"\n"); fi;
  od;
  Print("CHEAPSUMMARY m=",m," ids ",range[1],"..",range[Length(range)]," nonabelian ",ng," cand ",cnt,"\n");
end;;

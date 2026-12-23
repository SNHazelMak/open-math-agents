# Actual small 3-group edges; no periodicity assumption.
Read("../screenlib.g");;
ScreenSelfTest();
V2local:=function()
  local n,i,g,a,iso,aut,inn,t,x,z,w,u,hh,f,ft,phi,cap,
        total,power,product,ix,raised,proper,small,src;
  total:=0; power:=0; product:=0; ix:=0; raised:=0; proper:=0; small:=0;
  for n in [27,81,243,729] do
    for i in [1..NrSmallGroups(n)] do
      g:=SmallGroup(n,i);
      if IsAbelian(g) then continue; fi;
      total:=total+1;
      aut:=AutomorphismGroup(g);
      if not IsPGroup(aut) or Size(aut) mod 3<>0 then continue; fi;
      power:=power+1;
      iso:=IsomorphismPcGroup(aut);
      a:=Image(iso);
      z:=Centre(g);
      inn:=Subgroup(a,List(GeneratorsOfGroup(g),
                 b->Image(iso,InnerAutomorphism(g,b))));
      if Size(inn)*Size(z)<>n then Error("inner order"); fi;
      t:=Centralizer(a,inn);
      x:=Filtered(Elements(t),b->ForAll(GeneratorsOfGroup(z),
               y->Image(PreImagesRepresentative(iso,b),y)=y));
      x:=Subgroup(a,x);
      u:=AbelianInvariants(g);
      w:=AbelianInvariants(inn);
      hh:=b->Product(b,y->Product(AbelianInvariants(z),k->Gcd(y,k)));
      if Size(t)<>hh(u) or Size(x)<>hh(w) or not IsAbelian(x)
         or Intersection(inn,x)<>Centre(inn) then Error("central shifts"); fi;
      phi:=FrattiniSubgroup(a);
      cap:=Intersection(Centre(a),phi);
      if Exponent(Centre(a))>Minimum(Maximum(u),Exponent(Intersection(z,FrattiniSubgroup(g))))
         then Error("P3 exponent bound"); fi;
      if Maximum(u)>=Exponent(z) then
        src:=Reversed(SortedList(w));
        src[1]:=Maximum(src[1],Exponent(z));
        if hh(src)>Size(t) then Error("t0"); fi;
        if hh(src)>hh(w) then raised:=raised+1; fi;
        if hh(src)<Size(t) then proper:=proper+1; fi;
      fi;
      if Size(ClosureGroup(inn,t))=Size(a) then
        product:=product+1;
        f:=FrattiniSubgroup(inn); ft:=FrattiniSubgroup(t);
        if ClosureGroup(f,ft)<>phi then Error("Phi(IT)"); fi;
        if Index(t,x)=3 then
          small:=small+1;
          if not IsSubgroup(x,cap) then Error("index 3"); fi;
        elif t=x then
          ix:=ix+1;
          if Centre(a)<>x or cap<>ClosureGroup(Intersection(Centre(inn),f),ft)
             then Error("Phi(IX)"); fi;
        fi;
      fi;
    od;
  od;
  Print("nonabelian=",total," Aut 3-group=",power,
        " A=IT=",product," A=IX=",ix," A=IT [T:X]=3=",small,"\n");
  Print("t0>h=",raised," t0<t=",proper,"\n");
end;;
V2local();
ScreenPass();

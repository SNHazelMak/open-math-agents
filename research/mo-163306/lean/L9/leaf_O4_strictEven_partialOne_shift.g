SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

L9Shift := function()
  local start,n,id,G,ns,X,Y,a,quot,Q,H,b,iso,A,post,pre,front,back,h,d,k,j,
        counts,s,t,F,U,stable,T,K,i,l,x;
  start:=Runtime(); counts:=[0,0,0,0,0,0,0,0];
  for n in [8,16,32,64] do
    for id in [1..NumberSmallGroups(n)] do
      if Runtime()-start>65000 then break; fi;
      G:=SmallGroup(n,id); ns:=NormalSubgroups(G);
      for X in Filtered(ns,x->Size(x)>1 and Index(G,x)>=4 and IsAbelian(x)) do
        a:=NaturalHomomorphismByNormalSubgroup(G,X); Q:=Image(a);
        for Y in Filtered(ns,x->Size(x)=2*Size(X) and IsAbelian(x)) do
          quot:=NaturalHomomorphismByNormalSubgroup(G,Y);
          for H in MaximalSubgroups(Q) do
            iso:=IsomorphismGroups(Image(quot),H);
            if iso=fail then continue; fi;
            b:=quot*iso;
            post:=J->Image(b,PreImage(a,J));
            pre:=J->Image(a,PreImage(b,Intersection(J,H)));
            front:=[TrivialSubgroup(Q)];
            while post(Last(front))<>Last(front) do
              if not IsSubset(post(Last(front)),Last(front)) then Error("forward"); fi;
              Add(front,post(Last(front)));
            od;
            A:=Last(front); K:=PreImage(a,A);
            if Size(Intersection(K,Y))<>Size(X) then Error("terminal overlap"); fi;
            counts[1]:=counts[1]+1;
            if IsTrivial(Intersection(X,Y)) then counts[2]:=counts[2]+1;
            elif not IsSubset(Y,X) then counts[3]:=counts[3]+1; fi;
            if not IsNormal(Q,A) then counts[4]:=counts[4]+1; fi;
            if Length(front)>2 then counts[5]:=counts[5]+1; fi;
            back:=[A];
            while IsSubset(H,Last(back)) do
              T:=Last(back); U:=pre(T);
              if not IsSubset(U,T) or Index(U,T)<>2 or PreImage(a,U)<>PreImage(b,T)
                then Error("reverse"); fi;
              Add(back,U);
            od;
            if pre(Last(back))<>Last(back) or
               PreImage(a,Last(back))<>PreImage(b,Intersection(H,Last(back)))
               then Error("terminal reverse"); fi;
            if Last(back)<>Q then counts[6]:=counts[6]+1; fi;
            if Length(back)>2 then counts[7]:=counts[7]+1; fi;
            if Length(back)>3 then counts[8]:=counts[8]+1; fi;
          od;
        od;
      od;
    od;
  od;
  Print("two quotient shift [all,disjoint,partial,nonnormal,long forward,proper terminal,long reverse,3+ reverse]=",counts,"\n");
end;;

L9RankDrop:=function()
  local n,i,G,I,B,C,y,T,H,F,L,D,Z,z,Q,X,Y,K,S,a,b,sub,cnt,r;
  cnt:=[0,0,0,0];
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      G:=SmallGroup(n,i);
      if IsAbelian(G) then continue; fi;
      for B in Filtered(NormalSubgroups(G),x->IsAbelian(x) and Index(G,x)>=2) do
        I:=Centralizer(B,G);
        for H in Filtered(MaximalSubgroups(G),x->IsSubset(x,B)) do
          F:=Centralizer(B,H);
          if Index(F,I)<>2 then continue; fi;
          z:=CommutatorSubgroup(F,G);
          if Size(z)<>2 or not IsSubset(Centre(G),z) then Error("central line"); fi;
          cnt[1]:=cnt[1]+1;
          if not IsElementaryAbelian(F) then cnt[2]:=cnt[2]+1; fi;
          for y in Difference(Elements(G),Elements(H)) do
            if not IsOne(y^2) then continue; fi;
            for b in Filtered(Elements(F),x->IsOne(x^2)) do
              if not (y*b)^2 in z then Error("adjusted square"); fi;
              cnt[3]:=cnt[3]+1;
              if not IsOne((y*b)^2) then cnt[4]:=cnt[4]+1; fi;
            od;
          od;
        od;
      od;
    od;
  od;
  Print("fixed space jump [one step, mixed, adjusted squares, nontrivial]=",cnt,"\n");
end;;
L9Shift();;
L9RankDrop();;
QUIT;

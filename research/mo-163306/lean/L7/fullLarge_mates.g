SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckMates:=function()
  local started,count,n,i,G,maxs,N,A,W,R,x,F,C,J,H,d,s,Y,Z,l,K,L,r,h,
        fixed,cl,ser,terms,chars,bs,sub,idx;
  started:=Runtime(); count:=[0,0,0,0,0,0,0,0,0];
  for n in [16,32,64,128] do
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-started>135000 then break; fi;
      if n=64 and i mod 3<>0 then continue; fi;
      if n=128 and i mod 41<>0 then continue; fi;
      G:=SmallGroup(n,i); R:=Centre(G);
      if not IsElementaryAbelian(R) then continue; fi;
      maxs:=Filtered(MaximalSubgroups(G),H->IsSubgroup(H,R));
      for N in maxs do
        W:=Centre(N);
        if not IsElementaryAbelian(W) or Index(W,R)<>2 then continue; fi;
        cl:=NilpotencyClassOfGroup(N);
        if cl<2 then continue; fi;
        K:=LowerCentralSeriesOfGroup(N)[cl];
        ser:=UpperCentralSeriesOfGroup(N);
        Z:=ser[2];
        Assert(0,Length(ser)=cl+1 and Z<>N);
        for A in maxs do
          if A=N or NilpotencyClassOfGroup(A)<>cl then continue; fi;
          L:=LowerCentralSeriesOfGroup(A)[cl];
          if Size(L)<>Size(K) or not IsElementaryAbelian(Centre(A))
             or Index(Centre(A),R)<>2 then continue; fi;
          x:=First(AsList(Centre(A)),b->not b in R);
          Assert(0,Centralizer(G,x)=A);
          if not x in N then continue; fi;
          count[1]:=count[1]+1;
          if L=K then continue; fi;
          count[2]:=count[2]+1;
          H:=Intersection(N,A);
          Assert(0,IsSubgroup(H,Z));
          Y:=LowerCentralSeriesOfGroup(H);
          if Length(Y)>cl then
            Assert(0,IsSubgroup(Intersection(K,L),Y[cl]));
          fi;
          if Size(Z)>Size(W) then count[3]:=count[3]+1; fi;
        od;
      od;
      for C in Filtered(NormalSubgroups(G),b->IsAbelian(b) and IsSubgroup(b,R)) do
        J:=Centralizer(G,C);
        if J=G or Size(C)<>2*Index(G,J)*Size(R) then continue; fi;
        chars:=Filtered(AsList(C),b->Order(b)=2 and Index(G,Centralizer(G,b))=2);
        if Length(chars)=0 then continue; fi;
        terms:=List(chars,b->Centralizer(G,b));
        if Length(Set(terms))=1 then count[4]:=count[4]+1; fi;
        if not ForAll(Filtered(NormalSubgroups(G),H->IsSubgroup(H,J) and H<>J),
          H->Index(C,Centralizer(C,H))>Index(H,J)) then continue; fi;
        count[5]:=count[5]+1;
        for h in [1..Minimum(4,Length(chars))] do
          for sub in Combinations([1..Minimum(12,Length(chars))],h) do
            d:=Index(ClosureGroup(R,Subgroup(C,chars{sub})),R);
            s:=Index(G,Intersection(terms{sub}));
            if d=Index(C,R) then
              Assert(0,d=2*s);
              count[8]:=count[8]+1;
            else
              Assert(0,d=s);
            fi;
            count[6]:=count[6]+1;
            if d>=4 then count[7]:=count[7]+1; fi;
          od;
        od;
      od;
    od;
  od;
  Print("Mate tests ",count," CPU ms ",Runtime()-started,"\n");
end;;
CheckMates();
QUIT;

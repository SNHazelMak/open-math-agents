SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
O2L6 := function()
  local start,n,i,G,subs,weights,cd,top,bot,cen,es,E,H,A,Y,U,V,W,S,J,
    T,b,L,a,B,f,r,s,proj,K,X,F,d,lab,La,ms,v,q,p,act,good,labs,
    count,pre,cn,cand,j,ii,u,o,x,h,M,C,cap,cl;
  start:=Runtime();
  for n in [8,16,32,64] do
    count:=[0,0,0,0,0,0,0];
    for i in [1..NumberSmallGroups(n)] do
      if Runtime()-start>390000 then Print("guard ",[n,i,count],"\n"); return; fi;
      G:=SmallGroup(n,i);
      if IsAbelian(G) then continue;fi;
      subs:=AllSubgroups(G);
      weights:=List(subs,A->Size(A)*Size(Centralizer(G,A)));
      cd:=subs{Positions(weights,Maximum(weights))};
      top:=First(cd,A->Size(A)=Maximum(List(cd,Size)));
      bot:=Centre(top);
      if not IsElementaryAbelian(bot) then continue;fi;
      es:=Filtered(subs,IsElementaryAbelian);
      ms:=Filtered(es,E->Size(E)=Maximum(List(es,Size)));
      Assert(0,ForAll(ms,E->IsSubgroup(top,E)));
      count[1]:=count[1]+1;
      # Transposed CD covers have exactly the same commutator subgroup.
      for U in cd do
        for V in cd do
          if IsSubgroup(U,V) or IsSubgroup(V,U) then continue;fi;
          S:=Intersection(U,V);J:=ClosureGroup(U,V);
          if Index(U,S)<>2 then continue;fi;
          Assert(0,CommutatorSubgroup(U,Centralizer(G,S))=
                   CommutatorSubgroup(J,Centralizer(G,V)));
          count[2]:=count[2]+1;
        od;
      od;
      for A in cd do
        T:=Centralizer(G,A);
        if not IsSubgroup(A,T) or not IsElementaryAbelian(T) then continue;fi;
        if not IsNormal(top,A) or not Index(top,A) in [2,4] then continue;fi;
        if not IsElementaryAbelian(top/A) then continue;fi;
        count[3]:=count[3]+1;
        for E in ms do
          F:=ClosureGroup(Intersection(E,A),T);
          Assert(0,F in ms and Intersection(T,E)=Centralizer(T,E));
          Assert(0,Index(E,Intersection(E,A))=Index(T,Intersection(T,E)));
          count[4]:=count[4]+1;
        od;
        act:=CommutatorSubgroup(T,top);
        if Size(act)<>2 then continue;fi;
        count[5]:=count[5]+1;
        # Check a rank-one actor transfer and the enlargement of a maximum.
        for E in ms do
          F:=ClosureGroup(Intersection(E,A),T);
          for u in Elements(A) do
            if Order(u)<>2 then continue;fi;
            p:=CommutatorSubgroup(Group(u),top);
            if Size(p)<>2 or p=act then continue;fi;
            Assert(0,CommutatorSubgroup(Group(u),E)=CommutatorSubgroup(Group(u),F));
            Assert(0,ClosureGroup(Centralizer(E,u),u) in ms);
            count[6]:=count[6]+1;
          od;
          if Index(top,A)<>4 or Index(E,Intersection(E,A))<>2 then continue;fi;
          for x in Elements(top) do
            if Order(x)<>2 or x in ClosureGroup(A,E) then continue;fi;
            if CommutatorSubgroup(Group(x),top)<>act then continue;fi;
            H:=ClosureGroup(Centralizer(E,x),x);
            Assert(0,H in ms and ClosureGroup(A,H)=top);
            count[7]:=count[7]+1;
          od;
        od;
      od;
    od;
    Print("order, top tests, diamonds, sections, retractions, scalar, independent actor, plane: ",[n,count],"\n");
  od;
  Print("done ms ",Runtime()-start,"\n");
end;;
O2L6();
QUIT;

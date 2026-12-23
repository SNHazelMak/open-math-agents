SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckPartialOne := function()
  local now, counts, ord, i, G, ab, B, C, I, c0, w, T, a, s, b, f,
    omega, sq, test, A, D, L, R, H, J, W, E, q, u, K, V, root, x, y, z, nn,
    sub, ep, X, m, n, lines, ends, h, p, S, U, r, t, d, v, Z0, odd, Q,
    theta, chain, j, pair, c, width, beta, nm, ell, chars, big, X0;
  now:=Runtime();
  counts:=rec();
  test:=function(key,ok)
    if not ok then Error(key," failed in ",[ord,i]); fi;
    if not IsBound(counts.(key)) then counts.(key):=0; fi;
    counts.(key):=counts.(key)+1;
  end;
  sq:=H->Subgroup(H,List(GeneratorsOfGroup(H),x->x^2));
  omega:=H->Subgroup(H,Filtered(Elements(H),x->x^2=One(H)));
  for ord in [16,32,64] do
    for i in [1..NumberSmallGroups(ord)] do
      if Runtime()-now>180000 then Print("Screen limit reached at ",[ord,i],"\n"); return counts; fi;
      G:=SmallGroup(ord,i);
      if IsAbelian(G) then continue; fi;
      ab:=Filtered(NormalSubgroups(G),x->IsAbelian(x) and Centralizer(G,x)=x);
      for B in ab do
        for C in ab do
          if B=C or Size(B)<>Size(C) then continue; fi;
          I:=Intersection(B,C);
          if Index(B,I) mod 4<>0 then continue; fi;
          a:=Index(B,I)/4;
          test("exponents",Exponent(B/I)=Exponent(C/I));
          if a=1 and IsElementaryAbelian(B/I) and IsElementaryAbelian(C/I) and
             Size(omega(B))=Size(omega(C)) and not IsSubset(I,omega(C)) then
            test("powers",Index(sq(B),sq(I))=Index(sq(C),sq(I)) and
              Index(sq(C),sq(I))<=2 and not IsSubset(I,omega(B)));
          fi;
          p:=NaturalHomomorphismByNormalSubgroup(C,I);
          for w in Filtered(Elements(C),x->Order(x)=2 and not x in I) do
            T:=Centralizer(B,w);
            if Index(B,T)<>4 then continue; fi;
            for c in Elements(C) do
              root:=Order(Image(p,c));
              if root=1 or not c^(root/2)/w in I then continue; fi;
              test("root",Size(B)>=root^2*Size(I));
            od;
          od;
        od;
      od;
      for C in ab do
        for B in Filtered(ab,H->H<>C) do
          I:=Intersection(B,C);
          if not IsSubset(I,CommutatorSubgroup(B,G)) or not IsElementaryAbelian(B/I) then continue; fi;
          E:=omega(B);
          for S in Filtered(NormalSubgroups(G),H->IsSubset(H,B)) do
            X:=CommutatorSubgroup(E,S);
            if Size(X)=1 then continue; fi;
            U:=ClosureGroup(FrattiniSubgroup(S),B);
            test("augmentation",IsSubset(CommutatorSubgroup(Intersection(I,E),S),CommutatorSubgroup(E,U)));
            if Size(CommutatorSubgroup(E,U))>1 then test("augmentationNonzero",IsSubset(I,X)); fi;
          od;
        od;
        for nn in Filtered(NormalSubgroups(G),H->IsSubset(H,C) and Index(G,H)=2) do
          for b in Filtered(Elements(G),x->not x in nn and x^2 in C) do
            if not IsSubset(C,CommutatorSubgroup(nn,Subgroup(G,[b]))) then continue; fi;
            test("linePhi",ClosureGroup(C,FrattiniSubgroup(G))=ClosureGroup(C,FrattiniSubgroup(nn)));
            test("lineDerived",ClosureGroup(C,DerivedSubgroup(G))=ClosureGroup(C,DerivedSubgroup(nn)));
            test("lineInvolution",IsSubset(ClosureGroup(C,omega(G)),ClosureGroup(C,omega(nn))));
            break;
          od;
        od;
      od;
    od;
    Print("Through order ",ord,": ",counts,"\n");
  od;
  # Kernel-of-order-two endomorphisms. The kernel must lie in the image.
  for ord in [4,8,16,32] do
    for i in [1..NumberSmallGroups(ord)] do
      if Runtime()-now>260000 then Print("Screen limit reached at ",[ord,i],"\n"); return counts; fi;
      G:=SmallGroup(ord,i);
      for K in Filtered(NormalSubgroups(G),x->Size(x)=2) do
        p:=NaturalHomomorphismByNormalSubgroup(G,K);
        for H in Filtered(MaximalSubgroups(G),x->IsSubset(x,K)) do
          h:=IsomorphismGroups(Image(p),H);
          if h=fail then continue; fi;
          theta:=x->Image(h,Image(p,x));
          if IsCyclic(H) and Size(H)>=4 then test("cyclicImage",IsCyclic(G)); fi;
          for S in [DerivedSubgroup(G),FrattiniSubgroup(G),G] do
            if Size(S)=1 then continue; fi;
            U:=Subgroup(G,List(GeneratorsOfGroup(S),theta));
            if not IsSubset(S,K) then test("stable",U=S); fi;
            if IsCyclic(S) and IsSubset(S,K) then test("cyclicDrop",U=FrattiniSubgroup(S)); fi;
          od;
        od;
      od;
    od;
  od;
  return counts;
end;;
Print("Final: ",CheckPartialOne(),"\n");
QUIT;

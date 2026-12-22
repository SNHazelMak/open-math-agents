# Counterexample to the proposed c1 obstruction, not to the main question.
EqualInvolutionsData := function()
  local F,t,a,b,d,c,R,H,h,P0,g,M0,N0,K,C,T,eP,eC,L,p,S,U,eL,eS,M,N,v,sgen,mgen,ngen;
  F := FreeGroup("t","a","b","d","c");
  t := F.1; a := F.2; b := F.3; d := F.4; c := F.5;
  R := [d^2,c^4,t^4*d^-1,a^2*d^-1,b^2*c^-1,
        Comm(a,b),Comm(t,a)*d^-1,Comm(t,b)*c^-2,Comm(d,c)];
  Append(R,List([t,a,b],u -> Comm(d,u)));
  Append(R,List([t,a,b],u -> Comm(c,u)));
  H := F/R; h := EpimorphismPGroup(H,2,4); P0 := Image(h);
  g := List(GeneratorsOfGroup(H),u -> Image(h,u));
  M0 := Subgroup(P0,g{[2,3,4,5]});
  N0 := Subgroup(P0,g{[1,4,5]});
  K := Subgroup(P0,g{[1,3,4,5]});
  C := CyclicGroup(IsPcGroup,4);
  T := DirectProduct(P0,C); eP := Embedding(T,1); eC := Embedding(T,2);
  L := Subgroup(T,Concatenation(List(GeneratorsOfGroup(K),u -> Image(eP,u)),
         [Image(eP,g[2])*Image(eC,C.1),Image(eC,C.1^2)]));
  p := RestrictedMapping(Projection(T,1),L);
  S := DihedralGroup(IsPcGroup,8);
  U := DirectProduct(L,S); eL := Embedding(U,1); eS := Embedding(U,2);
  M := ClosureGroup(Image(eL,PreImage(p,M0)),Image(eS));
  N := ClosureGroup(Image(eL,PreImage(p,N0)),Image(eS));
  v := Image(eL,Image(eC,C.1^2));
  sgen := List(GeneratorsOfGroup(S),u -> Image(eS,u));
  mgen := Concatenation([Image(eL,Image(eP,g[2])*Image(eC,C.1)),Image(eL,Image(eP,g[3])),v],sgen);
  ngen := Concatenation([Image(eL,Image(eP,g[3]^2)),Image(eL,Image(eP,g[1])),v],sgen);
  return [U,M,N,mgen,ngen];
end;

Candidate := function()
  return EqualInvolutionsData()[1];
end;

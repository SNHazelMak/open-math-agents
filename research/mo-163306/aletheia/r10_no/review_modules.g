SizeScreen([4000,24]);;
ReviewTypes:=function(inv)
  local Y,A,pts,B,subs,t,S,U,Z,zi,V,Vs,seq,ranks,images,ds,cs,l,s,tot,
        sub,act,rank,im,invp,V0,exp8;
  Y:=AbelianGroup(IsPcGroup,inv); B:=FrattiniSubgroup(Y); pts:=Elements(Y);
  subs:=Filtered(AllSubgroups(Y),z->Index(Y,z)=4);
  exp8:=Filtered(subs,z->IsElementaryAbelian(Y/z) and Exponent(z)=8);
  if not ForAll(exp8,z->AbelianInvariants(z)=[2,8]) then Error("Lemma 1"); fi;
  A:=Action(AutomorphismGroup(Y),pts,function(y,a) return Image(a,y); end);
  invp:=PermList(List(pts,y->Position(pts,y^-1)));
  sub:=z->Set(Elements(z),y->Position(pts,y));
  act:=function(v,z)
    return Subgroup(Y,List(sub(z),i->pts[i]^(-1)*pts[i^v]));
  end;
  rank:=z->LogInt(Index(ClosureGroup(z,B),B),2);
  Print("Y=",inv," L1 order-8 cases=",Length(exp8),"\n");
  for zi in Orbits(A,List(Filtered(subs,z->IsCyclic(Y/z)),sub),OnSets) do
    Z:=Subgroup(Y,pts{zi[1]});
    S:=Stabilizer(A,zi[1],OnSets);
    t:=First(pts,y->not y^2 in Z);
    U:=Stabilizer(S,Set(Elements(Z),z->Position(pts,t*z)),OnSets);
    if not invp in S or invp in U or not invp in Centre(S) or Index(S,U)<>2 then
      Error("unexpected stabilizer");
    fi;
    Vs:=Filtered(List(ConjugacyClassesSubgroups(U),Representative),
      v->Size(v)=4 and Exponent(v)=2);
    tot:=[Length(Vs),0,0,0]; seq:=[];
    for V in Vs do
      V0:=Filtered(Elements(V),v->Order(v)=2);
      images:=List(V0,v->act(v,Y)); ranks:=Set(images,rank);
      if 0 in ranks then continue; fi;
      tot[2]:=tot[2]+1;
      l:=rank(Group(Concatenation(List(images,Elements))));
      ds:=Group(Concatenation(List(V0,v->Elements(act(v,Z)))));
      s:=rank(ds);
      if Length(ranks)>1 or l<2 or s<1 then continue; fi;
      tot[3]:=tot[3]+1;
      cs:=Set(images,z->AbelianInvariants(Y/z));
      if Length(cs)>1 then continue; fi;
      tot[4]:=tot[4]+1;
      im:=Group(Concatenation(List(images,Elements)));
      Add(seq,[ranks[1],l,s,cs[1],Size(im),AbelianInvariants(ds)]);
      if inv[1]=4 and Length(inv)=5 then
        if Size(Intersection(B,Z))<>1 or Exponent(Z)<>2 then Error("C6 rank5"); fi;
      elif Exponent(Z)>2 then
        if l<>2 or s<>2 or Size(Intersection(B,Z))<>2 or AbelianInvariants(Z)<>[2,2,4] then Error("C6 rank4"); fi;
      fi;
    od;
    Print("Z=",AbelianInvariants(Z)," S=",Size(S)," U=",Size(U)," counts=",tot," rows=",Collected(seq),"\n");
  od;
end;;
for inv in [[4,2,2,2,2],[4,4,2,2],[8,2,2,2]] do ReviewTypes(inv); od;
QUIT;

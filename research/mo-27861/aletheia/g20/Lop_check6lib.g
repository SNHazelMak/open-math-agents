Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
# Theorem (Lop, "liftable inversion"): p odd, P a finite p-group, B with P' <= B <= Z(P), B <> P,
# and P/B has a basis q_1..q_r (P/B = <q_1> x ... x <q_r>) admitting lifts x_i with ord(x_i)=ord(q_i).
# Then tau: x_1^a_1...x_r^a_r b -> x_1^-a_1...x_r^-a_r b is an automorphism of order 2.
IsPPow := function(n,p) return n=1 or (n mod p=0 and Set(Factors(n))=[p]); end;

# Returns a list of lifts [x_1..x_r] (basis of P/B lifted with equal orders) or fail.  Exact:
# searches over all bases, memoising on the subgroup generated so far.
LiftableBasis := function(P,B)
  local nat,Q,inv,good,liftOf,powB,q,e,x0,c,search,seen,res;
  nat:=NaturalHomomorphismByNormalSubgroup(P,B); Q:=Image(nat);
  inv:=Reversed(AbelianInvariants(Q));        # e_1 >= e_2 >= ...
  if Product(inv)<>Size(Q) then Error("inv"); fi;
  powB:=rec();
  liftOf:=function(q)  # a lift of q of order ord(q), or fail
    local e,x0,s,b;
    e:=Order(q); x0:=PreImagesRepresentative(nat,q);
    b:=First(AsList(B),b->IsOne((x0*b)^e));
    if b=fail then return fail; fi;
    return x0*b;
  end;
  good:=Filtered(AsList(Q),q->not IsOne(q) and liftOf(q)<>fail);
  seen:=[];
  search:=function(H,k,acc)
    local q,H2,r;
    if k>Length(inv) then return acc; fi;
    for q in good do
      if Order(q)<>inv[k] then continue; fi;
      H2:=ClosureGroup(H,q);
      if Size(H2)<>Size(H)*inv[k] then continue; fi;
      if ForAny(seen,s->s[1]=k and s[2]=H2) then continue; fi;
      r:=search(H2,k+1,Concatenation(acc,[q]));
      if r<>fail then return r; fi;
      Add(seen,[k,H2]);
    od;
    return fail;
  end;
  res:=search(TrivialSubgroup(Q),1,[]);
  if res=fail then return fail; fi;
  return List(res,liftOf);
end;

# Build tau from lifts; return "OK" if it is an automorphism of order exactly 2.
BuildTau := function(P,B,xs)
  local gens,imgs,hom;
  gens:=Concatenation(xs,GeneratorsOfGroup(B));
  imgs:=Concatenation(List(xs,x->x^-1),GeneratorsOfGroup(B));
  if Size(Group(gens))<>Size(P) then return "NOGEN"; fi;
  hom:=GroupHomomorphismByImages(P,P,gens,imgs);
  if hom=fail then return "NOTHOM"; fi;
  if not IsBijective(hom) then return "NOTBIJ"; fi;
  if Order(hom)<>2 then return Concatenation("ORDER ",String(Order(hom))); fi;
  return "OK";
end;

IntervalSubs := function(P,lim)
  local D,Z,nat,subs;
  D:=DerivedSubgroup(P); Z:=Centre(P);
  nat:=NaturalHomomorphismByNormalSubgroup(Z,D);
  if Size(Image(nat))<=lim then subs:=List(AllSubgroups(Image(nat)),S->PreImage(nat,S));
  else subs:=[D,Z]; fi;
  return Filtered(subs,B->Size(B)<Size(P));
end;

# Part A: theorem verification.  Part B: every class<=2 group with Aut(P) a p-group has NO liftable B
# (full interval [P',Z(P)] enumerated in that case).
RunLop := function(p,n,range,dbl)
  local i,P,subs,B,xs,res,ncl2,npairs,nok,nfail,nnone,naut,nautbad,s,full;
  ncl2:=0; npairs:=0; nok:=0; nfail:=0; nnone:=0; naut:=0; nautbad:=0;
  for i in range do
    P:=SmallGroup(p^n,i);
    if NilpotencyClassOfGroup(P)>2 then continue; fi;
    ncl2:=ncl2+1;
    s:=0;
    for B in IntervalSubs(P,81) do
      xs:=LiftableBasis(P,B);
      if xs<>fail then
        npairs:=npairs+1; s:=s+1;
        res:=BuildTau(P,B,xs);
        if res="OK" then nok:=nok+1; else nfail:=nfail+1; Print("FAIL ",[p^n,i]," ",res,"\n"); fi;
      fi;
    od;
    if s=0 then nnone:=nnone+1; fi;
    if s=0 and not IsAbelian(P) then
      if IsPPow(AutomorphismGroupPGroup(P).size,p) then
        naut:=naut+1;
        full:=IntervalSubs(P,10^9);
        if ForAny(full,B->LiftableBasis(P,B)<>fail) then nautbad:=nautbad+1; Print("CONTRADICTION ",[p^n,i],"\n");
        else Print("AUTPGROUP class<=2 ",[p^n,i]," no liftable B in full interval (",Length(full)," subgroups)\n"); fi;
      fi;
    elif dbl and s>0 and not IsAbelian(P) and IsPPow(AutomorphismGroupPGroup(P).size,p) then
      nautbad:=nautbad+1; Print("CONTRADICTION liftable but Aut p-group ",[p^n,i],"\n");
    fi;
  od;
  Print("RUNLOP ",p^n," ",range[1],"..",range[Length(range)]," class<=2 ",ncl2," liftable pairs ",npairs,
        " tau OK ",nok," tau FAIL ",nfail," groups w/o liftable B (in tested list) ",nnone,
        " Aut p-group class<=2 ",naut," contradictions ",nautbad,"\n");
end;

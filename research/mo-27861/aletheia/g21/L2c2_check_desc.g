Read("../screenlib.g");;
ScreenSelfTest();;
SizeScreen([2000,1000]);;
if LoadPackage("anupq")<>true then Error("missing ANUPQ"); fi;
L2pair:=function(G)
  local p,x,y;
  p:=Pcgs(G);
  x:=p[1]; y:=p[2];
  if Order(x)<8 then return fail; fi;
  if y^2=x^(Order(x)/2) then y:=y*x^(Order(x)/4); fi;
  if Order(y)<>2 or Size(Group(x,y))<>Size(G) then return fail; fi;
  return [x,y];
end;;

# First match the distinguished generators. GAP's solvable-radical
# fallback avoids a separate interactive PQ subprocess for large pairs.
L2iso:=function(G,H)
  local f,g,h,x;
  if AbelianInvariants(G)<>AbelianInvariants(H) or
     AbelianInvariants(Centre(G))<>AbelianInvariants(Centre(H)) or
     AbelianInvariants(DerivedSubgroup(G))<>AbelianInvariants(DerivedSubgroup(H)) or
     NilpotencyClassOfGroup(G)<>NilpotencyClassOfGroup(H) then return false; fi;
  g:=L2pair(G); h:=L2pair(H);
  if g<>fail and h<>fail then
    for x in [h[1],h[1]*h[2]] do
      f:=GroupHomomorphismByImages(G,H,g,[x,h[2]]);
      if f<>fail and IsBijective(f) then return true; fi;
    od;
  fi;
  f:=PatheticIsomorphism(G,H);
  return f<>fail and IsBijective(f);
end;;
L2parent:=function(d,k)
  local V,T,b,x,u,h;
  V:=ElementaryAbelianGroup(IsPcGroup,2^k);
  T:=CyclicGroup(IsPcGroup,2^d);
  b:=MinimalGeneratingSet(V);
  x:=MinimalGeneratingSet(T)[1];
  u:=GroupHomomorphismByImages(V,V,b,
     Concatenation(List([1..k-1],i->b[i]*b[i+1]),[b[k]]));
  h:=GroupHomomorphismByImages(T,Group(u),[x],[u]);
  return Image(IsomorphismPcGroup(SemidirectProduct(T,h,V)));
end;;
L2desc:=function(d,k)
  local H,D,P,A,z,w,g,h,a,pc,c,desc,ki,s,ab,seen,code,lines,models,match,line,prefix;
  H:=L2parent(d,k);
  h:=Size(AutomorphismGroup(H));
  Print("PARENT ",[d,k,Size(H),h,PClassPGroup(H)]," ",CodePcGroup(H),"\n");
  if not IsPGroup(AutomorphismGroup(H)) then Error("parent"); fi;
  if IsBound(GAPInfo.SystemEnvironment.L2SETUP) then
    PqDescendants(H:StepSize:=1,ClassBound:=d+1,PcgsAutomorphisms,
      SetupFile:=Concatenation("L2c2_",String(d),"_",String(k),".in"));
    return;
  fi;
  prefix:=Concatenation("MARKED ",String(d)," ",String(k)," ");
  if IsBound(GAPInfo.SystemEnvironment.L2RAW) then
    D:=PqList(Concatenation("L2c2_",String(d),"_",String(k),".lib"));
    for desc in D do Print(prefix,CodePcGroup(desc),"\n"); od;
    return;
  fi;
  lines:=Filtered(SplitString(StringFile("L2c2_check_raw.out"),"\r\n"),
      l->StartsWith(l,prefix));
  D:=List(lines,l->PcGroupCode(Int(Last(SplitString(l," "))),2*Size(H)));
  if Length(D)<>2^(QuoInt(k,2)+1) then Error("marked count"); fi;
  Print("DESC ",Length(D),"\n");
  lines:=Filtered(SplitString(StringFile("L2c2_check_pc.out"),"\r\n"),
      l->StartsWith(l,Concatenation("PC [ ",String(d),", ",String(k),", ")));
  models:=[];
  for line in lines do
    code:=Int(Last(SplitString(line," ")));
    Add(models,PcGroupCode(code,2*Size(H)));
  od;
  if Length(models)<>Maximum(3,2*k-2) then Error("model count"); fi;
  seen:=[];
  for desc in D do
    pc:=CodePcGroup(desc);
    P:=PcGroupCode(pc,Size(desc));
    s:=PCentralSeries(P,2);
    ki:=s[Length(s)-1];
    if Size(ki)<>2 or Size(P)<>2*Size(H) or not L2iso(P/ki,H) then Error("parent mismatch"); fi;
    match:=PositionProperty(models,Q->L2iso(P,Q));
    if match=fail then Error("unmatched model"); fi;
    if match in seen then continue; fi;
    Add(seen,match);
    z:=AbelianInvariants(Centre(P));
    c:=NilpotencyClassOfGroup(P);
    a:=Size(AutomorphismGroup(P));
    A:=AutSucc(P);
    if not IsPGroup(A) or Size(A)<>a then Error("successor"); fi;
    w:=AbelianInvariants(Centre(A));
    ab:=AbelianInvariants(A);
    g:=LogInt(a,2)-LogInt(Size(P),2);
    Print("ROW ",[d,k,Size(P),c,z,AbelianInvariants(P),a,g,w,ab,Exponent(Intersection(Centre(A),FrattiniSubgroup(A)))]," ",pc,"\n");
    if g<=0 then Print("HIT ",[d,k,pc,a,Size(AutomorphismGroup(A))],"\n"); fi;
  od;
  if Length(seen)<>Length(models) then Error("missing model"); fi;
  Print("MATCHED ",[d,k,Length(seen)],"\n");
end;;
for k in [2,3,4,5] do
  for d in [Maximum(k+1,9-k)..12-k] do L2desc(d,k); od;
od;
Print("DESC DONE\n");
QUIT_GAP(0);

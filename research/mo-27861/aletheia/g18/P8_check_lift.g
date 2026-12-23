src:=StringFile("P8_check_j.g");;
Read(InputTextString(src{[1..PositionSublist(src,"P8JTest:=")-1]}));
Read("P8_check_filter.g");
LoadPackage("polycyclic");;
src:=StringFile("../g17/P7_check.g");;
Read(InputTextString(src{[PositionSublist(src,"P7Rows:=")..PositionSublist(src,"P7Scan:=")-1]}));
CosetTableDefaultMaxLimit:=2^26;;
OnBreak:=function() Print("BREAKERROR\n"); FORCE_QUIT_GAP(1); end;;
P8Rows:=[];
if P8JEnv("P8_PC",0)=1 then Read("P8_check_pc.g"); fi;
f:=InputTextFile("P8_check_j2.out");;
while not IsEndOfStream(f) do
  line:=ReadLine(f);
  if line<>fail and StartsWith(line,"JROW ") then
    Add(P8Rows,EvalString(line{[6..Length(line)]}));
  fi;
od;
CloseStream(f);
P8Ab:=function(c,z,M)
  local k,l,w,relns,j,rr;
  k:=c.k; l:=Length(c.ns); w:=Length(c.d);
  relns:=List([1..k],i->Concatenation(List([1..w],j->0),M[i]));
  for j in [1..w] do
    rr:=Concatenation(List([1..w],i->0),M[k+j]); rr[j]:=c.d[j]; Add(relns,rr);
  od;
  for j in [1..Length(z)] do
    rr:=List([1..w+Length(z)],i->0); rr[w+j]:=z[j]; Add(relns,rr);
  od;
  return Reversed(SortedList(Filtered(DiagonalOfMat(SmithNormalFormIntegerMat(relns)),i->i<>1)));
end;;
P8Next:=function(I,ps,ai,st,id)
  local q,ep,kiso,mi,p,z,s,raw,r,cd,m,c,w,fr;
  m:=ps[1][1]; c:=ps[1][4]; w:=ps[1][3]; fr:=fail;
  if Reversed(SortedList(AbelianInvariants(I)))<>w then Error("Smith"); fi;
  fr:=Exponent(Intersection(Centre(I),FrattiniSubgroup(I)));
  ps:=Filtered(ps,p->(p[7]<>11-p[5] and (Length(p[2])>1 or p[6]<>11-p[5])) or fr>=p[2][1]);
  if Length(ps)=0 then return; fi;
  st[5]:=st[5]+1;
  q:=IsomorphismPcpGroup(I);
  ep:=SchurExtensionEpimorphism(Image(q));
  kiso:=IsomorphismPcGroup(TorsionSubgroup(Kernel(ep)));
  mi:=AbelianInvariants(Image(kiso));
  if Maximum(Concatenation([1],mi))<Maximum(c) then return; fi;
  st[6]:=st[6]+1; cd:=fail;
  for p in ps do
    z:=p[2]; s:=ai*AutZSize(z); raw:=HomCount(mi,z);
    if s>=2048*raw then continue; fi;
    st[7]:=st[7]+1;
    if cd=fail then cd:=P7Rows(q,ep,kiso); fi;
    r:=GoodCount(cd,z);
    if s>2048*r then continue; fi;
    st[8]:=st[8]+1;
    Print("LKEEP ",[id,p,mi,ai,s,raw,r,CodePcGroup(I)],"\n");
  od;
end;;
P8DoRow:=function(id,row,J,c,ps,st)
  local z,t,o,M,w,pp,I,ai;
  z:=AbelianGroup(row[6]);
  t:=P5Orbits(c,z);
  st[1]:=st[1]+1; st[2]:=st[2]+Length(t.good);
  for o in t.orbs do
    st[3]:=st[3]+1;
    M:=t.good[Minimum(o)]; w:=P8Ab(c,t.z,M);
    pp:=Filtered(ps,p->p[3]=w);
    if Length(pp)=0 then continue; fi;
    st[4]:=st[4]+1;
    I:=P5Build(c,z,M); ai:=t.h*t.both/Length(o);
    P8Next(I,pp,ai,st,[id,Minimum(o)]);
  od;
end;;
P8Run:=function()
  local id,row,st,ps,prev,J,c,mx,lo,hi,rank,bound,mn,top,cut,dj;
  st:=[0,0,0,0,0,0,0,0]; prev:=[];
  lo:=P8JEnv("P8_LO",1); hi:=P8JEnv("P8_HI",Length(P8Rows));
  rank:=P8JEnv("P8_DJ",2); bound:=P8JEnv("P8_RAW",8192); mn:=P8JEnv("P8_MIN",1);
  for id in [lo..hi] do
    row:=P8Rows[id];
    if Length(row[3])<>rank or row[7]>bound or row[7]<mn then continue; fi;
    ps:=P8JProfiles{row[8]};
    if P8JEnv("P8_FILTER",0)=1 then ps:=Filtered(ps,p->P8Filter(p,row)); fi;
    if Length(ps)=0 then continue; fi;
    if prev<>row{[1,2]} then
      prev:=row{[1,2]};
      J:=SmallGroup(2^row[1],row[2]);
      mx:=Maximum(List(Filtered(P8Rows,x->x{[1,2]}=prev),x->x[6][1]));
      c:=P5Cover(J,Maximum(mx,Maximum(row[5])));
    fi;
    P8DoRow(id,row,J,c,ps,st);
    Print("LIFT ",id," ",st," ",Runtime(),"\n");
  od;
  Print("LDONE ",[lo,hi,rank,mn,bound,st,Runtime()],"\n");
end;;
P8Run();
QUIT;

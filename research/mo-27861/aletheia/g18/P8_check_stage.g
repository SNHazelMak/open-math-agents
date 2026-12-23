src:=StringFile("P8_check_lift.g");;
Read(InputTextString(src{[1..PositionSublist(src,"P8Run();")-1]}));
Read("P8_check_pattern.g");
P8Only:=P8JEnv("P8_ONLY",0)=1;;
P8Staged:=function(id,row,J,c,ps,st)
  local z,Z,zg,az,l,k,d,a,r,E,mi,idx,jdx,vals,head,tail,hbase,tbase,base,
    reduce,redh,redt,aut,act,f,gg,g,op,p,A,B,C,D,T,hh,raw,stb,stab,perm,perms,
    tlin,tl,tr,trans,num,gen,obj,seen,i,j,v,n,m,x,s,y,o,M,W,pp,ai,I,co,
    done,front,proj,add,sh,tt,orb,H,G,sy,mu,ex,jour,good,work,grp,mark,
    vals2,ks,qn,mat,tailid,matmod,steps,bb,want;
  Z:=AbelianGroup(row[6]); zg:=IndependentGeneratorsOfAbelianGroup(Z);
  z:=List(zg,Order); az:=AutomorphismGroup(Z);
  k:=c.k; l:=Length(c.ns); d:=l-k; idx:=[1..k]; jdx:=[1..Length(z)];
  vals:=List(c.ns,x->List(z,y->Gcd(x,y)));
  hbase:=List(idx,i->Cartesian(List(jdx,j->[0,z[j]/vals[i][j]..z[j]-z[j]/vals[i][j]])));
  vals2:=vals{[k+1..l]};
  tbase:=List(vals2,r->Cartesian(List(r,x->[0..x-1])));
  tail:=Cartesian(tbase); hh:=Length(tail); ks:=Product(hbase,Length);
  if hh*ks<>row[7] then Error("size"); fi;
  redh:=U->List(idx,i->List(jdx,j->U[i][j] mod z[j]));
  redt:=U->List([1..d],i->List(jdx,j->U[i][j] mod vals2[i][j]));
  tailid:=U->PositionSorted(tail,redt(U));
  gen:=[];
  for T in c.acts do
    Add(gen,[T{idx}{idx},T{[k+1..l]}{idx},T{[k+1..l]}{[k+1..l]},IdentityMat(Length(z))]);
  od;
  for g in GeneratorsOfGroup(az) do
    T:=List(zg,x->IndependentGeneratorExponents(Z,Image(g,x)));
    Add(gen,[IdentityMat(k),NullMat(d,k),IdentityMat(d),T]);
  od;
  steps:=List(gen,g->PermList(List(tail,U->tailid(g[3]*U*g[4]))));
  if fail in steps then Error("bad action"); fi;
  trans:=[]; trans[1]:=();
  mu:=List(c.rows,rr->List(rr,v->v{idx}));
  good:=U->ForAll(mu,rr->ForAny(rr*U,v->ForAny(jdx,j->v[j] mod z[j]<>0)));
  st[1]:=st[1]+1;
  if ForAny(mu,r->ForAll(r,x->ForAll(x,y->y=0))) then return; fi;
  head:=Filtered(Cartesian(hbase),good);
  if head=[] then return; fi;
  if not IsSet(head) then Error("order"); fi;
  st[2]:=st[2]+Length(head)*hh;
  done:=[]; work:=0;
  for i in [1..Length(head)] do
    if IsBound(done[i]) then continue; fi;
    M:=head[i]; qn:=Product(QuotInv(z,M));
    want:=Filtered(ps,p->P8Only or Product(p[3])=Product(c.d)*qn);
    if P8JEnv("P8_PATTERN",0)=1 then want:=P8Pattern(want,c,z,M,mu); fi;
    front:=[i]; done[i]:=(); stab:=[];
    for j in front do
      x:=head[j];
      for n in [1..Length(gen)] do
        g:=gen[n]; y:=redh(g[1]*x*g[4]); s:=PositionSorted(head,y);
        if not IsBound(head[s]) or head[s]<>y then Error("not closed"); fi;
        if want=[] then
          if not IsBound(done[s]) then done[s]:=(); Add(front,s); fi;
          continue;
        fi;
        a:=tailid(g[2]*x);
        if not IsBound(trans[a]) then
          trans[a]:=PermList(List(tail,t->tailid(t+tail[a])));
          if trans[a]=fail then Error("translation"); fi;
        fi;
        perm:=done[j]*steps[n]*trans[a];
        if not IsBound(done[s]) then
          done[s]:=perm; Add(front,s);
        elif perm<>done[s] then
          AddSet(stab,perm/done[s]);
        fi;
      od;
    od;
    if want=[] then continue; fi;
    grp:=Group(Concatenation([()],stab));
    for o in Orbits(grp,[1..hh]) do
      work:=work+Length(o)*Length(front);
      st[3]:=st[3]+1;
      if P8Only then
        ai:=hh*c.ai*Size(az)/(Length(o)*Length(front));
        if not IsInt(ai) then Error("nonintegral"); fi;
        if st[4]=0 or ai<st[4] then st[4]:=ai; st[5]:=Concatenation(M,tail[Minimum(o)]); fi;
        continue;
      fi;
      mat:=Concatenation(M,tail[Minimum(o)]); W:=P8Ab(c,z,mat);
      pp:=Filtered(want,p->p[3]=W);
      if pp=[] then continue; fi;
      st[4]:=st[4]+1;
      ai:=hh*c.ai*Size(az)/(Length(o)*Length(front));
      if not IsInt(ai) then Error("nonintegral"); fi;
      I:=P5Build(c,Z,mat);
      P8Next(I,pp,ai,st,[id,i,Minimum(o)]);
    od;
  od;
  if not IsDenseList(done) or Length(done)<>Length(head) then Error("orbit coverage"); fi;
  if P8Only and st[2]<>work then Error("mass"); fi;
end;;
P8DoRow:=P8Staged;;
P8FullEnd:=function(data)
  local id,p,i,c,z,st,r,group,au;
  id:=data[1]; p:=data[2]; z:=AbelianGroup(p[2]); i:=PcGroupCode(data[8],2^p[1]);
  Print("FINAL START ",id," ",p,"\n");
  c:=P5Cover(i,Maximum(Exponent(z),Maximum(data[3])));
  st:=[0,0,0,0,0];
  r:=[0,0,0,0,0,p[2],data[6]*2^p[7]];
  P8Staged(id,r,i,c,[p],st);
  if c.ai<>data[4] or st[2]<>data[7]*2^p[7] then Error("mass or Aut"); fi;
  group:=P5Build(c,z,st[5]); au:=Size(AutomorphismGroup(group));
  if au<>st[4] then Error("direct Aut check"); fi;
  Print("FINAL ",[id,st[2],st[3],data[5]*2^p[7]/au,au],"\n");
  if au<4096 then Print("CHECK ",data,"\n"); fi;
end;;
if P8Only then
  for file in SplitString(GAPInfo.SystemEnvironment.P8_BATCH,",") do
    f:=InputTextFile(Concatenation("P8_check_lift_",file,".out"));
    while not IsEndOfStream(f) do
      line:=ReadLine(f);
      if line<>fail and StartsWith(line,"LKEEP ") then
        P8FullEnd(EvalString(line{[7..Length(line)]}));
      fi;
    od;
    CloseStream(f); Print("FINAL DONE ",file,"\n");
  od;
else P8Run(); fi;
QUIT;

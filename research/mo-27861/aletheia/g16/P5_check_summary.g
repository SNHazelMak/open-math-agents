Read("P5_check.g");
P5Rows:=List(P5Pairs,x->[]);;
P5Parse:=function(line)
  local s,a,i,r;
  s:=SplitString(line," \r\n");
  if Length(s)=0 or not s[1] in ["ROW","A","B"] then return; fi;
  a:=Int(s[2]); i:=Int(s[3]);
  if s[1]="ROW" then
    if IsBound(P5Rows[a][i]) then Error("duplicate input"); fi;
    P5Rows[a][i]:=rec(marked:=Int(s[4]),aut:=Int(s[6]),pure:=s[7]="true",
      expok:=s[8]="true",homok:=s[9]="true",e:=P5Pairs[a][3][1]);
    return;
  fi;
  r:=P5Rows[a][i];
  if s[1]="A" then
    if IsBound(r.ea) or r.aut<>Int(s[5]) or r.e<>Int(s[6]) then Error("A row"); fi;
    r.ea:=Int(s[7]);
  else
    if IsBound(r.eb) then Error("B row"); fi;
    r.b:=Int(s[4]); r.eb:=Int(s[5]);
  fi;
end;;
for f in [1..3] do
  for prefix in ["P5_check_","P5_check_tower_"] do
    stream:=InputTextFile(Concatenation(prefix,String(f),".out"));
    while not IsEndOfStream(stream) do
      line:=ReadLine(stream); if line<>fail then P5Parse(line); fi;
    od;
    CloseStream(stream);
  od;
od;
P5Stat:=function(a)
  local rows,qualified,r,same;
  rows:=Compacted(P5Rows[a]);
  qualified:=r->r.pure and r.expok and r.homok;
  same:=r->r.expok and r.ea=r.e;
  for r in rows do
    if r.aut<1024 or not IsPrimePowerInt(r.aut) or IsOddInt(r.aut) then Error("order"); fi;
    if r.expok<>IsBound(r.ea) or (r.expok and r.ea>r.e) then Error("A coverage"); fi;
    if (same(r) or qualified(r))<>IsBound(r.eb) then Error("B coverage"); fi;
    if same(r) and r.eb>=r.e then Print("RESIDUE ",a," ",r,"\n"); fi;
  od;
  return [Sum(rows,r->r.marked),Length(rows),Number(rows,r->r.pure),Number(rows,r->r.expok),
          Number(rows,qualified),Number(rows,same),Number(rows,r->IsBound(r.eb)),
          Number(rows,r->same(r) and r.eb>=r.e)];
end;;
P5Stats:=List([1..21],P5Stat);;
for a in [1..21] do Print(a," ",P5Stats[a]," min ",Minimum(List(Compacted(P5Rows[a]),r->r.aut)),"\n"); od;
Print("TOTAL ",Sum(P5Stats),"\n");
P5All:=Concatenation(List(P5Rows,Compacted));;
Print("ORDERS ",Collected(List(P5All,r->r.aut)),"\n");
Print("SAME-FIRST ",Collected(List(Filtered(P5All,r->r.expok and r.ea=r.e),r->[r.e,r.eb])),"\n");
if Sum(P5Stats)[8]<>0 then Error("unresolved exponent comparison"); fi;
QUIT;

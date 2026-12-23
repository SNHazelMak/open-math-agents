# Check the join from every initial-survivor row to one exact test.
Read("../screenlib.g");
ScreenSelfTest();
Read("../g15/P4_core.g");
ReadRows:=function(file,func)
  local f,l,sp;
  f:=InputTextFile(Concatenation("Ltc2_check",file,".out"));
  while not IsEndOfStream(f) do
    l:=ReadLine(f);
    if l=fail then break; fi;
    if PositionSublist(l,"Error")<>fail then Error("log error"); fi;
    sp:=Position(l,' ');
    if sp<>fail and Position(l,'[')<>fail then
      func(l{[1..sp-1]},EvalString(l{[Position(l,'[')..Positions(l,']')[Length(Positions(l,']'))]]}));
    fi;
  od;
  CloseStream(f);
end;;
pending:=rec();; keys:=[];; stats:=rec();;
allowed:=r->r[1]<8 or r[2]<12000;;
addRaw:=function(tag,row)
  local k,m,s,b,h;
  if tag<>"KEEP" or not allowed(row) then return; fi;
  k:=String(row{[1..3]}); m:=row[1];
  if IsBound(pending.(k)) then Error("duplicate input"); fi;
  Add(keys,k);
  s:=row[7]*AutZSize(row[3]); b:=1024/2^Length(row[3]); h:=HomCount(row[4],row[3]);
  if s>=b*row[8] then Error("raw bound"); fi;
  pending.(k):=[s,b,h,row[8],Product(row[4])=2^m];
end;;
ReadRows("",addRaw);
allowed:=r->true;;
for suffix in ["_b","_c","_large","_cyclow","_cyca","_cycb","_cycc"] do ReadRows(suffix,addRaw); od;
takeExact:=function(tag,row)
  local k,t,group,d;
  if not tag in ["REJECT","CLASS2","LIFT","ORBITS","FOUND"] then return; fi;
  if tag="FOUND" then Print("HIT ",row,"\n"); return; fi;
  k:=String(row{[1..3]});
  if not IsBound(pending.(k)) then Error("unmatched test"); fi;
  t:=pending.(k);
  if Product(row[3])*2^row[1]=512 then group:=String(row[1]);
  elif Length(row[3])=1 then group:="large1"; else group:="large2"; fi;
  if not IsBound(stats.(group)) then stats.(group):=[0,0,0,0,0,0,infinity]; fi;
  d:=stats.(group);
  if tag="LIFT" then
    if Length(t)<>5 or t[1]>t[2]*row[4] or t[1]<>row[5] or t[3]<>row[6] then Error("lift"); fi;
    Add(t,row[4]); return;
  fi;
  d[1]:=d[1]+1;
  if tag="REJECT" then
    if not t[1]>t[2]*row[4] then Error("bad rejection"); fi;
    d[2]:=d[2]+1;
  elif tag="CLASS2" then
    if not t[5] then Error("not class two"); fi;
    d[3]:=d[3]+1;
  else
    if Length(t)<>6 or row[4]<>t[3]*t[6] then Error("bad mass"); fi;
    d[4]:=d[4]+1; d[5]:=d[5]+row[4]; d[6]:=d[6]+row[5]; d[7]:=Minimum(d[7],row[6]);
    if row[6]<=t[2] then Print("LOW ",row,"\n"); fi;
  fi;
  Unbind(pending.(k));
end;;
for suffix in ["_orbits","_orbits_a","_finish","_ext"] do ReadRows(suffix,takeExact); od;
if RecNames(pending)<>[] then Error("missing tests"); fi;
for k in SortedList(RecNames(stats)) do Print(k," ",stats.(k),"\n"); od;
Print("AUDIT COMPLETE ",Length(keys),"\n");
QUIT;

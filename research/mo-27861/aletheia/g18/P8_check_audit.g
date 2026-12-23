# Reconcile inclusive intervals, marking masses, and the separate lift stages.
src:=StringFile("P8_check_lift.g");;
Read(InputTextString(src{[1..PositionSublist(src,"P8Ab:=")-1]}));
P8Log:=function(file,prefix)
  local text,lines;
  text:=StringFile(Concatenation("P8_check_",file,".out"));
  if PositionSublist(text,"Error,")<>fail then Error(file); fi;
  lines:=Filtered(SplitString(text,"\r\n"),r->StartsWith(r,Concatenation(prefix,"[")));
  return List(lines,r->EvalString(r{[Length(prefix)+1..Length(r)]}));
end;;
P8Audit:=function()
  local file,small,done,tie,direct,orbs,j,k,i,r,ids,ends,seen,stats,final,
    row,ps,res,need,p,keys,ss,nums,m,ex,deep,w,J,run,expected,loglines,counts;
  small:=[]; done:=[]; tie:=[]; direct:=[]; orbs:=[];
  for file in ["small","8a","8b","8c"] do
    Append(small,P8Log(file,"KEEP ")); Append(done,P8Log(file,"DONE "));
    if file in ["small","8a"] then
      Append(tie,P8Log(Concatenation("orbits_",file),"TIE "));
      Append(direct,P8Log(Concatenation("orbits_",file),"DIRECT "));
      Append(orbs,P8Log(Concatenation("orbits_",file),"ORBITS "));
    fi;
  od;
  for m in [3..8] do
    ids:=Concatenation(List(Filtered(done,r->r[1]=m),r->[r[2]..r[3]]));
    if ids<>[1..NrSmallGroups(2^m)] then Error("catalogue gap"); fi;
    Print("SMALL ",m," ",Sum(List(Filtered(done,r->r[1]=m),r->r[4])),"\n");
  od;
  keys:=r->r{[1..3]};
  if SortedList(List(small,keys))<>SortedList(Concatenation(List(orbs,keys),tie))
    or List(direct,keys)<>List(orbs,keys) then Error("uncovered small pair"); fi;
  for r in small do
    if keys(r) in tie then
      if r{[1,3,4,5]}<>[7,[8,2],[4,2,2],[2,2,2,2]] then Error("incorrect tie"); fi;
    else
      i:=Position(List(orbs,keys),keys(r));
      if orbs[i][4]<>HomCount(r[4],r[3])*r[10] or orbs[i][8]<>0
        or direct[i][6]*orbs[i][6]<>HomCount(r[4],r[3])*r[8] then Error("small mass"); fi;
    fi;
  od;
  Print("SMALL MERGE ",[Length(tie),Length(orbs),Sum(orbs,r->r[4]),Sum(orbs,r->r[5]),Minimum(List(direct,r->r[6]))],"\n");
  if P8Rows<>P8Log("j2","JROW ") or P8JProfiles<>P8Log("profiles","PROFILE ")
    or Length(P8Rows)<>1997 or Length(P8JProfiles)<>1313 then Error("inventory"); fi;
  for m in [9,10] do
    ps:=Filtered(P8JProfiles,p->p[1]=m);
    Print("PROFILE LIMITS ",m," ",Length(ps)," ",Maximum(List(ps,p->Length(p[3])))," ",Set(List(ps,p->p[5])),"\n");
  od;
  seen:=[]; stats:=List([1..8],i->0); final:=[];
  for file in "abcdefghijklmno" do
    file:=Concatenation("lift_",[file]);
    ends:=P8Log(file,"LDONE ");
    if Length(ends)<>1 then Error("no LDONE: ",file); fi;
    loglines:=Filtered(SplitString(StringFile(Concatenation("P8_check_",file,".out")),"\n"),r->StartsWith(r,"LIFT "));
    nums:=List(loglines,r->Int(SplitString(r," ")[2]));
    if Length(nums)<>ends[1][6][1] then Error("batch count"); fi;
    run:=ends[1];
    expected:=Filtered([run[1]..run[2]],i->Length(P8Rows[i][3])=run[3] and P8Rows[i][7]>=run[4] and P8Rows[i][7]<=run[5]);
    if not file[6] in "abcdej" then
      expected:=Filtered(expected,i->ForAny(P8Rows[i][8],j->P8Filter(P8JProfiles[j],P8Rows[i])));
    fi;
    if nums<>expected then Error("batch scope: ",file); fi;
    for i in [1..Length(nums)] do
      r:=loglines[i]; counts:=EvalString(r{[Position(r,'[')..Position(r,']')]});
      if counts[1]<>i or (i=Length(nums) and counts<>run[6]) then Error("batch counters"); fi;
    od;
    Append(seen,nums); stats:=stats+ends[1][6]; Append(final,P8Log(file,"LKEEP "));
  od;
  if Length(seen)<>Length(Set(seen)) or Length(final)<>stats[8] then Error("overlap"); fi;
  need:=[]; res:=[]; deep:=[];
  for i in [1..Length(P8Rows)] do
    row:=P8Rows[i]; ps:=Filtered(row[8],j->P8Filter(P8JProfiles[j],row));
    if ps<>[] then
      Add(need,i);
      for p in P8JProfiles{ps} do
        w:=p[3]; k:=Lg(Product(row[6])*Product(row[3])/Product(w));
        if p[1]=10 and p[2]=[4] and p[4]=[4,2,2] and w[2]=2 and w[1]>=8
            and Length(w)=3 and Length(row[3])=3 and k<=3 then
          Add(deep,[w[1],row[3],Length(row[4])]);
        fi;
      od;
      if not i in seen then
        Add(res,i);
        Print("ANALYTIC ",i," ",row{[1..6]}," ",P8JProfiles{ps},"\n");
      fi;
    fi;
  od;
  if res<>[355,359,936,937,938] then Error("missing second quotient"); fi;
  Print("DEEP ",Collected(deep),"\n");
  J:=SmallGroup(64,195);
  if not IsSubgroup(Omega(Centre(J),2,1),FrattiniSubgroup(J)) then Error("Frattini"); fi;
  Print("CHECK 938 ",[AbelianInvariants(FrattiniSubgroup(J)),AbelianInvariants(Centre(J))],"\n");
  Print("LIFTS ",Length(need)," ",stats,"\n");
  ss:=[];
  for file in ["final_a","final_k","final_l"] do Append(ss,P8Log(file,"FINAL ")); od;
  if SortedList(List(final,r->r[1]))<>SortedList(List(ss,r->r[1])) then Error("unresolved extension"); fi;
  if SortedList(ss)<>SortedList(P8Log("final_direct","FINAL ")) then Error("direct replay"); fi;
  for r in final do
    row:=First(ss,t->t[1]=r[1]);
    if row[2]<>2^r[2][7]*r[7] or row[4]*row[5]<>2^r[2][7]*r[5] or row[5]<4096 then Error("mass or minimum"); fi;
  od;
  Print("FINAL MERGE ",[Length(ss),Sum(ss,r->r[2]),Sum(ss,r->r[3]),Minimum(List(ss,r->r[5]))],"\n");
  ex:=PcGroupCode(47915331185474288312920553601780649952099228524220406,2048);
  if IdGroup(ex/Centre(ex))<>[16,3] or AbelianInvariants(Centre(ex))<>[128] or Size(AutSucc(ex))<>4096 then Error("example"); fi;
  Print("AUDIT COMPLETE\n");
end;;
P8Audit();
QUIT;

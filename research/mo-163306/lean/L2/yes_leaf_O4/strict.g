# pc order: t,d,e,x,y,w,v,u,p,q,r,a,b.  K_M=<I,x,y>, K_N=<I,w,v>,
# I=<u,p,q,r,a,b>. Entries in R=<a,b> are low two bits.
O4Strict:=function(row,twist)
 local g,c,word,con,i,j,r,z,t,h,dim;
 if Length(row)=15 then row:=Concatenation(row,[1,2,0,0,2,3]);dim:=2;
 else dim:=3;fi;
 g:=GeneratorsOfGroup(FreeGroup(11+dim));
 c:=SingleCollector(g,2);
 word:=function(n,k,len)
   local v,i;
   v:=One(g[1]);
   for i in [0..len-1] do
     if QuoInt(n,2^i) mod 2=1 then v:=v*g[k+i];fi;
   od;
   return v;
 end;
 r:=n->word(n,12,dim);z:=n->g[6]^QuoInt(n,16)*word(n,8,4);
 t:=n->Product([0..3],i->r(row[16+i])^(QuoInt(n,2^i) mod 2));
 con:=function(i,j,h)
   if not IsOne(h) then SetConjugate(c,i,j,g[i]*h);fi;
 end;
 SetPower(c,1,g[7]);
 if Length(twist)=14 then
   for i in [4,5,7] do
     h:=r(twist[Position([4,5,7],i)+11]);
     if not IsOne(h) then SetPower(c,i,h);fi;
   od;
 fi;
 for i in [2,3] do
   h:=z(row[12+i])*r(twist[i-1]);
   if not IsOne(h) then SetPower(c,i,h);fi;
 od;
 con(2,1,z(row[11])*r(twist[3]));
 con(3,1,z(row[12])*r(twist[4]));
 con(3,2,z(row[13])*r(twist[5]));
 for i in [4,5] do
   con(i,1,g[i+4]*r(twist[i+2]));
   for j in [2,3] do
     con(i,j,z(row[2*j+i-1])*r(twist[2*j+i]));
   od;
   con(6,i,r(row[16+i])); con(7,i,r(row[12+i]));
 od;
 for j in [2,3] do
   con(7,j,t(row[9+j]));
   for i in [9..11] do con(i,j,r(row[3*j+i-14]));od;
 od;
 for i in [8..11] do con(i,1,r(row[i+8]));od;
 return GroupByRws(c);
end;;
O4Mark:=function(P)
 local g;
 g:=Pcgs(P);
 return [P,Subgroup(P,g{Difference([1..Length(g)],[1,7])}),Subgroup(P,g{Difference([1..Length(g)],[4,5])})];
end;;

# Larger core: I/R has coordinates (u,D1,D2,E1,E2). On it T acts as
# (u,mask dot (D1,D2,E1,E2)), while D,E are the indicated projections.
O4Plane:=function(row,twist)
 local g,c,word,con,i,j,r,z,T,h;
 g:=GeneratorsOfGroup(FreeGroup(14)); c:=SingleCollector(g,2);
 word:=function(n,k,len)
   local v,i;
   v:=One(g[1]);
   for i in [0..len-1] do
     if QuoInt(n,2^i) mod 2=1 then v:=v*g[k+i];fi;
   od;
   return v;
 end;
 r:=n->word(n,13,2);z:=n->g[6]^QuoInt(n,32)*word(n,8,5);
 T:=n->n mod 2 + 2*(Sum([0..3],i->(QuoInt(n,2^(i+1)) mod 2)*(QuoInt(row[1],2^i) mod 2)) mod 2);
 con:=function(i,j,h)
   if not IsOne(h) then SetConjugate(c,i,j,g[i]*h);fi;
 end;
 SetPower(c,1,g[7]);
 if Length(twist)=13 then
   for i in [4,5] do
     h:=r(twist[i+8]);
     if not IsOne(h) then SetPower(c,i,h);fi;
   od;
 fi;
 for i in [2,3] do
   h:=z(row[9+i])*r(twist[i-1]);
   if not IsOne(h) then SetPower(c,i,h);fi;
 od;
 con(2,1,z(row[8])*r(twist[3]));
 con(3,1,z(row[9])*r(twist[4]));
 con(3,2,z(row[10])*r(twist[5]));
 for i in [4,5] do
   con(i,1,z(row[i-2])*r(twist[i+2]));
   for j in [2,3] do
     con(i,j,z(row[2*j+i-4])*r(twist[2*j+i]));
   od;
   con(6,i,r(i-2)); con(7,i,r(i-3));
 od;
 for j in [2,3] do
   con(7,j,r(T(row[6+j])));
   con(2*j+5,j,g[13]);con(2*j+6,j,g[14]);
 od;
 for i in [8..12] do con(i,1,r(T(2^(i-8))));od;
 return GroupByRws(c);
end;;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start9:=Runtime();;
Modules9:=function()
 local d,id,all,V,E,x,y,z,L,r,s,b,k,w,a,c,n,g;
 for d in [2..4] do
   id:=IdentityMat(d,GF(2)); E:=id{[2..d]}; n:=[0,0,0,0,0];
   all:=Filtered(Elements(GL(d,2)),v->v<>id and v^2=id and RankMat(Concatenation(E,v-id))=d-1);
   for x in all do
     if Runtime()-start9>60000 then Error("CPU cap in modules"); fi;
     for y in all do
       if x=y or x*y<>y*x then continue; fi;
       V:=[x-id,y-id,x*y-id];
       if Length(Set(V,RankMat))<>1 then continue; fi;
       n[1]:=n[1]+1;
       L:=BaseMat(Concatenation(V)); s:=Length(L); r:=RankMat(V[1]);
       k:=RankMat(Concatenation(List(V,v->E*v)));
       Assert(0,2*r<=d and s<=2*r);
       if s=1 then n[2]:=n[2]+1; continue; fi;
       if k=0 then n[3]:=n[3]+1; continue; fi;
       Assert(0,d=4);
       if s=2 then
         n[4]:=n[4]+1;
         Assert(0,k=2 and ForAll(V,v->IsZero(L*v)));
         if r=1 then
           Assert(0,Length(Set(V,v->TriangulizedMat(NullspaceMat(v))))=1);
         else
           Assert(0,ForAll(V,v->RankMat(E*v)=1));
         fi;
       else
         n[5]:=n[5]+1;
         Assert(0,s=3 and k=1 and r=2);
         w:=id[1]; a:=w*V[1]; b:=w*V[2]; c:=a*V[2];
         Assert(0,RankMat([w,a,b,c])=4 and b*V[1]=c);
       fi;
     od;
   od;
   Print("dimension ",d," uniform ordered pairs / one image line / fixed E / plane / regular: ",n,"\n");
 od;
end;;
Forms9:=function()
 local id,t,d,h,j,form,forms,p,b,B,C,v,w,f,S,U,cnt,x,y,g,a,c;
 id:=IdentityMat(4,GF(2)); t:=id[1]; d:=id[2]; h:=id[3]; j:=id[4];
 form:=function(a,b)
   return TransposedMat([a])*[b]+TransposedMat([b])*[a];
 end;
 forms:=List(Combinations(id,2),p->form(p[1],p[2]));
 forms:=List(Tuples([0,1]*Z(2),6),v->Sum([1..6],i->v[i]*forms[i]));
 cnt:=[0,0,0,0]; p:=form(t,d);
 for b in forms do
   if Runtime()-start9>90000 then Error("CPU cap in forms"); fi;
   if RankMat(b)=2 and RankMat(b+p)=2 then
     cnt[1]:=cnt[1]+1;
     Assert(0,Number([h,j,h+j],v->IsZero(v*b))=1);
   fi;
   # M coordinates d,x,y,f: if the common covector takes d to 1,
   # a form divisible by it cannot see f against x,y but not d.
   for c in [t,t+d,t+h,t+d+h] do
     if ForAny(Tuples([0,1]*Z(2),4),v->form(c,v)=b) and IsZero(j*b*t) then
       cnt[2]:=cnt[2]+1; Assert(0,IsZero(j*b));
     fi;
   od;
 od;
 # Regular action coordinates t,a,b,h.
 x:=[t+d,d,h+j,j]; y:=[t+h,d+j,h,j];
 S:=[form(t,d),form(t,h)]; Add(S,S[1]+S[2]);
 for v in [d,h,d+h] do
   Assert(0,Length(Filtered(forms,b->not IsZero(b) and IsZero(j*b) and IsZero(v*b)))=1);
 od;
 for b in forms do
   if RankMat(b)<>4 then continue; fi;
   U:=Concatenation(S,List(S,p->p+b),[b,0*b]);
   if not ForAll([x,y],g->g*b*TransposedMat(g) in U) then continue; fi;
   cnt[3]:=cnt[3]+1;
   Assert(0,ForAll([x,y],g->ForAll(U,w->g*w*TransposedMat(g)=w)));
   Assert(0,not IsZero(t*b*j) and not IsZero(d*b*h) and IsZero(d*b*j) and IsZero(h*b*j));
   C:=[];
   for v in [d,h,d+h] do
     B:=BaseMat(List(id,w->List([S[1],S[2],b],f->j*f*w)));
     B:=BaseMat(Concatenation(B,List(id,w->List([S[1],S[2],b],f->v*f*w))));
     Assert(0,Length(B)=2); Append(C,B);
   od;
   Assert(0,RankMat(C)=3); cnt[4]:=cnt[4]+1;
 od;
 Print("rank-two pencils / common-factor cases / regular supplements / spanning tests: ",cnt,"\n");
end;;
Modules9();
Forms9();
Print("IDs visited 0 (finite linear models); CPU ms ",Runtime()-start9," modules complete\n");
QUIT;

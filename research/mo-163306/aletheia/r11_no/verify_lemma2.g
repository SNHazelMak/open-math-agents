# Verifier exhaustive check of Lemma 2 (draft_1.md) over GF(2)^5.
SizeScreen([3000,24]);;
F2:=GF(2);; o:=Zero(F2);; e:=One(F2);;
V5:=F2^5;; vecs:=Elements(V5);;
SpX:=function(L) if L=[] then return Subspace(V5,[]); fi; return Subspace(V5,L); end;;
# direct enumeration via centralizer basis
CentBasis:=function(p)
  local eqs,i,j,k,l,mat,ns;
  # unknown r_{ij}, index (i-1)*5+j ; equation (pr - rp)_{ik} = 0
  mat:=[];
  for i in [1..5] do for k in [1..5] do
    l:=List([1..25],x->o);
    for j in [1..5] do
      l[(j-1)*5+k]:=l[(j-1)*5+k]+p[i][j];   # (p r)_{ik} = sum_j p_ij r_jk
      l[(i-1)*5+j]:=l[(i-1)*5+j]+p[j][k];   # (r p)_{ik} = sum_j r_ij p_jk
    od;
    Add(mat,l);
  od; od;
  ns:=NullspaceMat(TransposedMat(mat));
  return List(ns,v->List([1..5],i->v{[(i-1)*5+1..i*5]}));
end;;
Run:=function(p)
  local B,n,coeffs,r,s,q,fs,f,E,Eb,ok,Lsp,Ssp,dimL,dimS,rk,prof,cnt,bad,I,pr,ims,cnt2,fixed;
  B:=CentBasis(p); n:=Length(B); prof:=[]; cnt:=0; bad:=0;
  for coeffs in IteratorOfTuples([o,e],n) do
    r:=Sum([1..n],i->coeffs[i]*B[i]);
    if IsZero(r) or not IsZero(r*r) then continue; fi;
    if RankMat(r)<>RankMat(p) or RankMat(p+r)<>RankMat(p) then continue; fi;
    pr:=p*r;
    Lsp:=SpX(Concatenation(TransposedMat(p),TransposedMat(r)));
    dimL:=Dimension(Lsp);
    for f in Filtered(vecs,x->not IsZero(x) and IsZero(x*p) and IsZero(x*r)) do
      Eb:=NullspaceMat(TransposedMat([f]));   # rows = basis of E (column vectors as rows)
      if ForAny([p,r,p+r],m->IsZero(List(Eb,v->m*v))) then continue; fi; # faithful on E
      Ssp:=SpX(Concatenation(List(Eb,v->p*v),List(Eb,v->r*v)));
      dimS:=Dimension(Ssp);
      cnt:=cnt+1;
      AddSet(prof,[dimL,dimS,RankMat(pr),RankMat(p)]);
      ims:=List([p,r,p+r],m->SpX(List(vecs,v->m*v)));
      if dimL=2 and dimS=2 then
        if not IsZero(pr) or Lsp<>Ssp or ForAny(Basis(Ssp),v->not IsZero(p*v) or not IsZero(r*v)) then bad:=bad+1; Print("bad (2,2)\n"); fi;
      elif dimL=3 and dimS=2 then
        if not IsZero(pr) or ForAny(Basis(Lsp),v->not IsZero(p*v) or not IsZero(r*v)) then bad:=bad+1; Print("bad (3,2) fixed\n"); fi;
        if Number(ims,I->I=Ssp)<>1 then bad:=bad+1; Print("bad (3,2) one\n"); fi;
        I:=Filtered(ims,x->x<>Ssp);
        if Length(I)=2 and (ForAny(I,x->Dimension(Intersection(x,Ssp))<>1) or Intersection(I[1],Ssp)=Intersection(I[2],Ssp)) then bad:=bad+1; Print("bad (3,2) lines\n"); fi;
      elif dimL=3 and dimS=1 then
        fixed:=Filtered(Eb,v->true);
        if IsZero(pr) or Ssp<>SpX(List(vecs,v->pr*v)) then bad:=bad+1; Print("bad (3,1)\n"); fi;
        # fixed vector in E outside L
        if not ForAny(Filtered(vecs,v->IsZero(f*v) and not v in Lsp),v->IsZero(p*v) and IsZero(r*v)) then bad:=bad+1; Print("bad (3,1) fixed c\n"); fi;
      fi;
    od;
  od;
  Print("p rank ",RankMat(p)," configs=",cnt," profiles [dimL,dimS,rk pr,rk p]=",prof," bad=",bad,"\n");
end;;
p1:=NullMat(5,5,F2);; p1[2][1]:=e;;
p2:=NullMat(5,5,F2);; p2[2][1]:=e;; p2[4][3]:=e;;
Run(p1); Run(p2);
Print("DONE verify_lemma2\n");
QUIT;

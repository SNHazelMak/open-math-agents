import sys
Kmax=int(sys.argv[1])
bad=0; badreal=0; ex=[]; exr=[]
for K in range(3,Kmax+1):
    for G0 in range(2,K):
        R=K-1-G0
        for d in range(G0, G0*K+1):
            st = (R*G0)//d if d%G0==0 else 0
            stR= R*G0 if d%G0==0 else 0   # times 1/d
            en=0; enR=0
            for G in range(2,min(G0, d//G0+1)):
                if d%G==0:
                    en+=((R+G0-G)*G)//d; enR+=(R+G0-G)*G
            if st+en>R:
                bad+=1
                if len(ex)<10: ex.append((K,G0,d,R,st,en))
            if stR+enR>R*d:
                badreal+=1
                if len(exr)<10: exr.append((K,G0,d,R))
print('bad floor',bad,'bad real',badreal); print(ex); print(exr)

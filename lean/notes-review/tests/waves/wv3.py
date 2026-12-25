# the order of the places in ALL little sets f^i(K_N), i < P; and the wrong version (no normalization) as control
exec(open('wv.py').read().split("co=[(a,q)")[0])
from itertools import product
from math import floor
co=[(a,q) for q in range(2,13) for a in range(1,q) if gcd(a,q)==1]
Ls=[[t,a,d] for a in co for t in((1,2),(2,3)) for d in((1,2),(1,3))]+[list(T) for T in product([(1,2),(1,3),(2,5)],[(1,2),(2,3)],[(1,2),(1,3),(3,5)],[(1,2),(2,3)])]
def inc(x,a,b): return (x-a)%1<=b-a    # x in the closed arc [a,b], 0<b-a<1
for L in Ls:
    C=chain(L); P=1
    for *_,q in C[:-2]: P*=q
    (t,t_,_),(s,s_,q),(s3,s3_,q3)=C[-3:]; P2=P*q
    a=lambda c,m,x:c+(x-c)/2**m
    for i in range(P):
        E=lambda j:(lambda u,v:(u,v-floor(v-u)))(2**i*a(t,P*(j+1),s_),2**i*a(t_,P*(j+1),s))
        for j in(0,1,2,q-1,q,2*q+1):
            u,v=E(j); u1,v1=E(j+1)
            ck("wrap occurs (count of i with floor > 0 as 'bad')",2**i*(a(t_,P*(j+1),s)-a(t,P*(j+1),s_))<1,None)
            ck("front arcs nested",0<v-u<1 and inc(u,u1,v1) and inc(v,u1,v1) and (u-u1)%1+(v-u)<=v1-u1,L)
            for (x,y) in((s,s_),(s3,s3_)):
                for z in(x,y,(x+y)/2):
                    A=2**i*a(t,P*(j+1),z); B=2**i*a(t_,P*(j+1),z)
                    # cyclic order: u1 <= A <= u < v <= B <= v1
                    ck("cuts between front(j) and behind(j+1)",(A-u1)%1<=(u-u1)%1<(v-u1)%1<=(B-u1)%1<=v1-u1,L)
        u1,v1=E(1); x,y=s,s+(s_-s)/2**P2; x2,y2=s_-(s_-s)/2**P2,s_
        for l in range(q):
            ck("flower in front of place 1",all(inc(z*2**(i+l*P),u1,v1) for z in(x,y,x2,y2)),L)
        # alpha (rays 2^i t, 2^i t') behind
        ck("alpha behind",not inc(2**i*t,u1,v1) and not inc(2**i*t_,u1,v1),L)
print(len(Ls))
for a,b in cnt.items(): print("%-60s %7d bad %d"%(a,*b))

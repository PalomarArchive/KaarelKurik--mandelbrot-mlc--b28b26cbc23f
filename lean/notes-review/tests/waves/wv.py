# W4 on angles, exact arithmetic. Levels: 1..M+2 of a chain; N = M: K = K_N (period P, sector t,t'), K2 = K_{N+1} (s,s'), K3 = K_{N+2} (s3,s3'), one deeper level only for the itineraries
from fractions import Fraction as F
from math import gcd
import random,sys
exec(open('gates.py').read().split("def inn")[0])
random.seed(5)
def itin(x,th,n):
    a=th/2; r=[]
    for _ in range(n):
        assert x!=a and x!=a+F(1,2)
        r.append('0' if a<x<a+F(1,2) else '1'); x=2*x%1
    return ''.join(r)
cnt={}
def ck(name,ok,L=None):
    a=cnt.setdefault(name,[0,0]); a[0]+=1; a[1]+=not ok
    if not ok and a[1]<3: print("FAIL",name,L)
def test(L,full=True):
    C=chain(L); N=len(L)-3; per=[1]
    for *_,q in C: per.append(per[-1]*q)
    P0,P,P2,P3=per[N-1],per[N],per[N+1],per[N+2]
    (t,t_,_),(s,s_,q),(s3,s3_,q3),(th,_,_)=C[N-1],C[N],C[N+1],C[N+2]
    h=lambda e,x,n=1:(t+(x-t)/2**(P*n)) if e==0 else (t_-(t_-x)/2**(P*n))
    k=lambda e,x:(s+(x-s)/2**P2) if e==0 else (s_-(s_-x)/2**P2)
    S0=next(m for m in range(q,99*q,q) if m>=3*q+5)
    n=lambda j:(j+2)*P+3*P2
    # 1 landing
    v={itin(s,th,n(0)),itin(s_,th,n(0)),itin(h(0,s_),th,n(0)),itin(h(1,s),th,n(0))}
    ck("rays s,s',h0 s',h1 s at v",len(v)==1,L)
    J=[0,1,q-1,q,q+1,2*q-1,2*q,2*q+1] if full else [0,q,2*q+1]
    seen=v
    for j in sorted(set(J)):
        w={itin(z%1,th,n(j)) for z in(h(0,s,j+1),h(1,s_,j+1),h(0,s_,j+2),h(1,s,j+2))}
        ck("four rays at w_t",len(w)==1,L)
        ck("w_t differs from w_{t-1}",{x[:n(0)] for x in w}!={x[:n(0)] for x in seen},L); seen=w
        ck("order of the intervals",t<h(0,s_,j+2)<=h(0,s,j+1)<h(0,s_,j+1)<=h(0,s_)<h(1,s)<=h(1,s,j+1)<h(1,s_,j+1)<=h(1,s,j+2)<t_,L)
        # obstacles of level N+1, N+2 : cuts between closure I_{t-1} and complement of I_t
        for a,b,Pk,Mo,cl in((s,s_,P2,P0,0),(s3,s3_,P3,P2,(q-1)*P)):
            kk=lambda e,x:(a+(x-a)/2**Pk) if e==0 else (b-(b-x)/2**Pk)
            m=S0*P; r=m-(j+1)*P; jj,i=divmod(r,Pk)
            for e in(0,1):
                for sd in((a,kk(0,b)),(kk(1,a),b)):
                    # word of jj equal digits, stays in the side
                    d=0 if sd[0]==a else 1
                    x,y=sd
                    if d==0: x,y=a+(x-a)/2**(Pk*jj),a+(y-a)/2**(Pk*jj)
                    else: x,y=b-(b-x)/2**(Pk*jj),b-(b-y)/2**(Pk*jj)
                    x,y=h(e,x,j+1),h(e,y,j+1)
                    ck("2^m maps the subinterval onto the side of the petal i",(y-x)*2**m==(sd[1]-sd[0])*2**i and (x*2**m-sd[0]*2**i).denominator==1,L)
                    if e==0: ck("cut between the ends",h(0,s_,j+2)<=x<y<=h(0,s_,j+1),L)
                    else: ck("cut between the ends",h(1,s,j+1)<=x<y<=h(1,s,j+2),L)
            if Mo==P0: ck("class of the petal, fat",i%P0==0,L)
            else:
                if j%q==0: ck("class of the petal, thin, q | t",i%P2==cl,L)
                else: ck("control: class, thin, not q | t",i%P2!=cl,L)
    # other rays at v: none in the sides of Q_0
    x=s
    for _ in range(q):
        ck("no ray at v inside",not(h(0,s)<x<h(0,s_) or h(1,s)<x<h(1,s_)) and h(0,s_)<=x<=h(1,s),L); x=x*2**P%1
    # (6.3)
    lo=t; 
    for rho in(h(0,s_,2),h(1,s,2),h(0,s),h(1,s_)):
        for i in range(-6,7):
            wd=[(i%2**S0>>(S0-1-u))&1 for u in range(S0)]; x=rho
            for e in reversed(wd): x=h(e,x)
            ck("index in [-6,6] behind w_{2q+1}",x<h(0,s_,2*q+3) or x>h(1,s,2*q+3),L)
        for S,nm in((S0,"index 2^(s-1) in front"),):
            x=rho
            for e in [0]*(S-1)+[1]: x=h(e,x)
            ck(nm,h(0,s_,2*q+3)<x<h(1,s,2*q+3),L)
        S=2*q+1; x=rho
        for i in(3,6):
            wd=[(i>>(S-1-u))&1 for u in range(S)]; x=rho
            for e in reversed(wd): x=h(e,x)
            ck("control: s=2q+1",x<h(0,s_,2*q+3) or x>h(1,s,2*q+3))
    # trees: points of the petals never enter D_i of the class
    def rnd(a,b,Pk,l=3):
        x=random.choice([a,b,a+(b-a)/2**Pk])
        for _ in range(l): x=(a+(x-a)/2**Pk) if random.random()<.5 else (b-(b-x)/2**Pk)
        return x
    def inD(x,a,b,Pk,i):   # x in 2^i D, D = k_e(k0 b, k1 a)
        for e in(0,1):
            c,d=(a+(b-a)/2**Pk),(b-(b-a)/2**Pk)
            if e==0:c,d=a+(c-a)/2**Pk,a+(d-a)/2**Pk
            else:c,d=b-(b-c)/2**Pk,b-(b-d)/2**Pk
            if 0<(x-c*2**i)%1<(d-c)*2**i: return True
        return False
    for _ in range(2 if full else 1):
        for jq in range(q):
            x=rnd(s,s_,P2)*2**(jq*P)%1
            hit2=hit3=False; y=x
            for u in range(0,5*P2+P,P0):
                hit2|=any(inD(y,s,s_,P2,i) for i in range(0,P2,P0)); y=y*2**P0%1
            y=x
            for u in range(0,3*P2+1,P2):
                hit3|=any(inD(y,s3,s3_,P3,i) for i in range((q-1)*P,P3,P2)); y=y*2**P2%1
            ck("petals Q_j in T2",not hit2,L)
            if jq!=q-1: ck("petals Q_j, j != 0, in Upsilon",not hit3,L)
        x=rnd(s3,s3_,P3); i0=random.randrange(0,P3,P); y=x*2**i0%1; hit=False
        for u in range(0,3*P3+1,P2): hit|=any(inD(y,s3,s3_,P3,i) for i in range((q-1)*P,P3,P2)); y=y*2**P2%1
        ck("level N+2 petals in Upsilon",not hit,L)
        # control: a point of D
        y=(s+(s_-s)/2**P2*F(1,2)); ck("control: middle of a side meets D",any(inD(y*2**u%1,s,s_,P2,i) for u in range(0,3*P2,P0) for i in range(0,P2,P0)))
    # -a0 and v on different sides of the thin obstacle; theorem B
    ck("v outer, y2' inner for the level N+2 petal",s<=k(0,s3)<k(0,s3_)<=k(0,s_)<=k(1,s)<=k(1,s3)<k(1,s3_)<=s_ or (k(0,s3_)<=k(0,s_) and k(1,s)<=k(1,s3) and s<k(0,s3)),L)
    for d in(0,1):
        I=(s,k(0,s_)) if d==0 else (k(1,s),s_)
        A=[tuple(k(d,k(e,z)) for z in I) for e in(0,1)]
        ck("two subintervals (2.8)",all(I[0]<=x<y<=I[1] and (y-x)*2**(2*P2)==I[1]-I[0] and ((x-I[0])*2**(2*P2)-(I[0]-I[0]*1)-0+I[0]*(2**(2*P2)-1)).denominator==1 for x,y in A) and (A[0][1]<=A[1][0]),L)
co=[(a,q) for q in range(2,13) for a in range(1,q) if gcd(a,q)==1]
print(len(co))
for a in co:
    for top in((1,2),(2,3)):
        for d in((1,2),(1,3)): test([top,a,d,(1,2)])
B=[(1,2),(1,3),(2,3),(1,4),(2,5)]
from itertools import product
nn=0
for T in product(B[:4],B[:4],B,B[:3]): test(list(T)+[(1,2)],False); nn+=1
for T in product(B,B,B): test([x for x in T]+[(1,2)]); nn+=1
print("chains",nn)
for a,b in cnt.items(): print("%-60s %7d bad %d"%(a,*b))

import sys; sys.path.insert(0,'/tmp/claude-1000/s/464792251143/scratchpad/reviewA')
from inj import *
import random
rh=[.2,.5,.8,1.1,1.5,2,2.5,3,3.5]
t0=time.time()
def centers(n):
    # roots of Q_n via Newton from random starts
    S=[];rng=random.Random(1)
    for _ in range(1500):
        c=complex(rng.uniform(-2,.5),rng.uniform(0,1.2)); 
        try: c=center(n,c)
        except Exception: continue
        if not cmath.isfinite(c) or abs(c)>2.1: continue
        w=0;ok=True
        for i in range(1,n+1):
            w=w*w+c
            if i<n and abs(w)<1e-6: ok=False
        if ok and abs(w)<1e-9 and all(abs(c-s)>1e-9 for s in S): S.append(c)
    return S
def sat(cc,n,a,q):
    xi=cmath.exp(2j*pi*a/q)
    # radial path to 0.0->xi
    s=follow(0j,cc,n,[xi*k/20 for k in range(1,21)],0j,.1)
    if s is None: return None
    z,c=s; F,Fz,Fc,Fzz,Fzc=ev(z,c,n); d=(Fz-1)*Fzc-Fc*Fzz; dp=(Fz-1)/d
    sh=xi*dp/q**2; c2=center(n*q,c+sh)
    return (c2,abs(sh)) if abs(c2-c)<4*abs(sh) else None
res=[]
lev={1:[0j]}
for n in (2,3,4,5,6): lev[n]=centers(n); print(n,len(lev[n]))
worst=[]
for n in (3,4,5,6,2):
    for cc in lev[n]:
        for a,q in ((1,2),(1,3),(1,5),(2,5),(1,9),(4,9),(1,16),(7,16)):
            if n*q>100: continue
            r=sat(cc,n,a,q)
            if r is None: print('skip',n,cc,a,q);continue
            b,why=test(n*q,r[0],rh,96); worst.append((b,why,n,a,q,cc))
            if time.time()-t0>45: break
worst.sort(key=lambda t:t[0]); print(len(worst)); 
for w in worst[:15]: print(w)
# chains from the cardioid
rng=random.Random(5); W=[]
t1=time.time()
while time.time()-t1<35:
    n=1;cc=0j;ch=[]
    while True:
        q=rng.choice([2,2,3,3,4,5,7,11,17]); a=rng.choice([x for x in range(1,q) if gcd(x,q)==1])
        if n*q>200: break
        r=sat(cc,n,a,q)
        if r is None: ch.append('FAIL');break
        cc=r[0];n*=q;ch.append((a,q))
        if len(ch)>1: W.append((*test(n,cc,rh,96),n,list(ch)))
W.sort(key=lambda t:t[0]);print(len(W))
for w in W[:12]:print(w)

# exact test of the arcs of Rnds: start ray t always, end access phi in [t, t + w/2^m]
from fractions import Fraction as Fr
from math import gcd
def char(a,q):                       # characteristic angles of the a/q satellite of the main cardioid
    orb=[]                           # rotation set of rotation number a/q
    for k in range(1,2**q-1):
        x=[(k*2**i)%(2**q-1) for i in range(q)]
        if len(set(x))==q and min(x)==k:
            s=sorted(x); 
            if all(s[(s.index(v)+a)%q]==(2*v)%(2**q-1) for v in x): orb=s
    gaps=[((orb[(i+1)%q]-orb[i])%(2**q-1),orb[i]) for i in range(q)]
    g,u=min(gaps); return bin(u)[2:].zfill(q),bin((u+g)%(2**q-1))[2:].zfill(q)
val=lambda w:Fr(int(w,2),2**len(w)-1)
def tune(w,A,B): return "".join(B if x=="1" else A for x in w)
def run(rots):
    A,B=char(*rots[0]); p=1
    for N,(a,q2) in enumerate(rots[1:]):
        m=len(A); q=m//p; t,t1=val(A),val(B); w=t1-t; u,u1=char(a,q2); A2,B2=tune(u,A,B),tune(u1,A,B); s,s1=val(A2),val(B2)
        dbl=lambda x,k:(x*2**k)%1
        kap=[dbl(s,m*l) for l in range(q2)]; assert dbl(kap[-1],m)==kap[0] and s1 in kap and all(t<x<t1 for x in kap)
        half=lambda x:0 if x<=t+w/2**m else (1 if x>=t1-w/2**m else None); assert None not in map(half,kap)
        L=[l for l in range(q2) if half(kap[l])==0]; assert L           # exists by Lv.halves
        l=L[0]; phi=kap[l]; th=t+2**m*(phi-t); assert t<th<t1 and th==kap[(l+1)%q2]
        # chain: arcs F^j delta, holes, accesses of D j, PStep indices
        D={j:[dbl(x,p*j) for x in kap] for j in range(q)}
        for i in range(q+1):
            n=q-i; j=(-i)%q; end=dbl(phi,p*n); ll=(l+1)%q2 if i==0 else l; assert end==D[j][ll]
        for j in range(q):
            for k in range(q2):
                pre=[e for e in range(q2) if dbl(D[j][e],p)==D[(j+1)%q][k]]; assert pre==[k if j<q-1 else (k-1)%q2]
        # no access of the other holes and no cusp of the other bushes in [t, t1)
        for j in range(1,q): assert not any(t<=x<t1 for x in D[j])
        oth=[dbl(t,k) for k in range(m) if k%p]; assert not any(t<=x<t1 for x in oth)
        a0=t if half(s)==0 else t1; st=2**m*(s-t)
        print(rots[:N+2],"m=%d"%m,"s in half",half(s),"| old arc stretched to %.3f"%float(st),"| new: kappa_%d ="%l,phi,"stretched to %.3f < w = %.3f"%(float(th-t),float(w)),"| other repair: from","t" if a0==t else "t'","to s: %.3f"%float(2**m*abs(s-a0)))
        A,B=A2,B2; p=m
for R in ([(1,2)]*4,[(1,2),(2,3),(2,3)],[(1,2),(1,3),(2,3)],[(1,3),(3,5)],[(2,3),(1,2),(2,3)],[(1,3),(1,3)],[(2,5),(4,5),(1,2)]): run(R)

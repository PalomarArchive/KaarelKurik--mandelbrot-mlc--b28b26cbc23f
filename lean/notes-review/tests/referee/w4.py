# Independent check of the angle statements used by the W4 route (referee). Exact arithmetic.
from fractions import Fraction as F
from itertools import product
from math import floor
import os,sys
# generator of chains, copied from gates.py (T7)
# T7 on angles: chains of satellite levels; gates reached by the lifts, exact arithmetic
from fractions import Fraction as F
from itertools import product
import random
random.seed(3)
def orb(x):
    o=[x]; y=2*x%1
    while y!=x: o.append(y); y=2*y%1
    return o
def sat(a,q):
    for k in range(1,2**q-1):
        o=orb(F(k,2**q-1))
        if len(o)!=q: continue
        s=sorted(o)
        if all(s[(i+a)%q]==2*s[i]%1 for i in range(q)):
            g=min((s[(i+1)%q]-s[i])%1 for i in range(q))
            for i in range(q-1):
                if s[i+1]-s[i]==g: return s[i],s[i+1]
def word(x,p): return format(int(x*(2**p-1)),'0%db'%p)
def val(w): return F(int(w,2),2**len(w)-1)
def chain(L):  # L: list of (a,q); returns characteristic pairs
    W=('0','1'); out=[]
    for a,q in L:
        t,u=sat(a,q); w0,w1=(''.join(W[int(b)] for b in word(z,q)) for z in(t,u))
        W=(w0,w1); out.append((val(w0),val(w1),q))
    return out
cnt={}
def ck(nm,ok,info=None):
    a=cnt.setdefault(nm,[0,0]); a[0]+=1; a[1]+=not ok
    if not ok and a[1]<4: print("FAIL",nm,info)
def go(L):
    C=chain(L); N=len(L)-1; per=[1]
    for *_,q in C: per.append(per[-1]*q)
    P=per[N]; t,u,_=C[N-1]; s,v,q=C[N]     # level N: (t,u); level N+1: (s,v)
    h=lambda e,x,n=1:(t+(x-t)/2**(P*n)) if e==0 else (u-(u-x)/2**(P*n))
    e=lambda j:(h(0,v,j+1),h(1,s,j+1))
    s0=next(m for m in range(q,99*q,q) if m>=3*q+5)
    # Case 2: s=1.  labels are real angles; integer m of the base line = access at x_1, gap (h1(h1 s)-1, h0(h0 v)) + m
    gl,gr=h(1,s,2)-1,h(0,v,2)
    # c_1 = 2k is the gap at x_2 in turn k:
    g2l,g2r=h(1,s,3)-1,h(0,v,3)
    for x4 in range(20,60):            # x = x4/4 >= 5
        x=F(x4,4)
        k=-((-(x+1))//2)
        ck("k+1<=x and x+1<=2k",k+1<=x and x+1<=2*k,x)
    ck("end (c_1<=2k) before X_0, X_0 and X_1 before the start (>= k+1)", g2r<h(0,s) and h(0,s)<h(0,v)<=h(1,s)<h(1,v)<=gl+1+F(0) or False,L)
    # integers of c_s : words of s digits, gaps in the order of the integers and disjoint, s=1..5
    for sg in range(1,6):
        G=[]
        for i in range(2**sg):
            w=[(i>>(sg-1-a))&1 for a in range(sg)]
            r=gr
            for d in reversed(w): r=h(d,r)
            # left end: previous integer, upper partner
            i1=(i-1)%2**sg; w1=[(i1>>(sg-1-a))&1 for a in range(sg)]
            l=gl+1
            for d in reversed(w1): l=h(d,l)
            if i==0: l-=1
            G.append((l,r))
        ck("gaps ordered and disjoint",all(a<b for a,b in G) and all(G[i][1]<G[i+1][0] for i in range(len(G)-1)) and G[-1][1]<G[0][0]+1,(L,sg))
        ck("gap of 0 contains the ray t",G[0][0]<t<G[0][1],L)
    # position with |c_s|<=7 at s0, multiplied by 2^i, normalized second angle; Behind's order a<e<e'<b<a+1
    g=2*q+2; l=s0-3
    for i in range(min(P,40)):
        pw=2**i
        fl=None
        for j in (0,1,q-1,q,q+1,2*q-1,2*q,2*q+1,g):
            a,b=e(j); f=floor(pw*b-pw*a)
            if fl is None: fl=f
            ck("the normalization is the same integer at all places",f==fl,(L,i,j))
        ea,eb=e(g); 
        for rho in (t,u,s,v):
            for rh2 in (t,u,s,v):
                a=pw*h(0,rho,l); b=pw*h(1,rh2,l)-fl
                E,E2=pw*ea,pw*eb-fl
                ck("Behind order",a<E<E2<b<=a+1 and (b<a+1 or (rho==t and rh2==u)),(L,i))
    # level N+2 hit rows: P_{q-1},P_{q+1} fat, P_q thin
    M=per[N+1]
    for j in (q-1,q+1,2*q-1,2*q+1):
        ck("neighbours of a thin petal are fat",((s0-j-1)*P)%M!=((q-1)*P)%M,L)
    ck("islands j=q,2q are not adjacent",q+1<2*q,L)
A=[(1,2),(1,3),(2,3),(1,4),(2,5),(3,7)]
n=0
for d in (2,3):
    for T in product(A,repeat=d):
        if d==3 and len({x[1] for x in T})>2 and T[0][1]>4: continue
        go(list(T)); n+=1
print("chains",n)
for k,(a,b) in cnt.items(): print("%-75s %7d bad %d"%(k,a,b))

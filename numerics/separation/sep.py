from fractions import Fraction as F
import sys
def per(x):
    y=2*x%1;n=1
    while y!=x: y=2*y%1;n+=1
    return n
def lav(P):
    pairs=[]
    def cross(a,b): 
        return any((c<a<d)!=(c<b<d) for c,d in pairs)
    for p in range(2,P+1):
        A=[F(k,2**p-1) for k in range(1,2**p-1)]; A=[x for x in A if per(x)==p]; used=set()
        for i,a in enumerate(A):
            if a in used: continue
            for b in A[i+1:]:
                if b in used: continue
                if not cross(a,b): pairs.append((a,b)); used|={a,b}; break
    return pairs
def itin(x,t,n):
    s=[]
    for _ in range(n):
        s.append(t/2<x<(t+1)/2); x=2*x%1
    return tuple(s)
def classes(t,p,ks):
    # classes (size>=2) of angles with period in ks ; t in the open interval, generic (non periodic low period)
    d={}
    for k in ks:
        for j in range(2**k-1):
            x=F(j,2**k-1)
            if per(x)==k: d.setdefault(itin(x,t,4*p*p),set()).add(x)
    return [frozenset(c) for c in d.values() if len(c)>1]
def sector(x,cl): # index of gap
    s=sorted(cl); return sum(1 for y in s if y<x)%len(s)
def pull(cl,t):
    h=[set(),set()]
    for x in cl:
        for y in (x/2,(x+1)/2): h[t/2<y<(t+1)/2].add(y)
    return [frozenset(c) for c in h if len(c)>1]
res={}
for a,b in lav(int(sys.argv[1])):
    p=per(a); orb=set(); x=a
    for _ in range(p): orb.add(x); x=2*x%1
    sat=b in orb
    t=a+(b-a)*F(1,10**6+3)  # just inside wake near root: same lamination on low periods as at centre
    pts=[2**(j-1)*t%1 if j else None for j in range(p)]
    # o_j represented by angle 2^(j-1)a ; o_0 by 2^(p-1)a
    ang=[pow(2,(j-1)%p)*a%1 for j in range(p)]
    allp={(i,j) for i in range(p) for j in range(i)}
    # Test A.3: point period proper divisor of p, ray period<p, plus preimages
    S=[]
    for c in classes(t,p,range(1,p)):
        im=c;n=1; im=frozenset(2*x%1 for x in c)
        while im!=c: im=frozenset(2*x%1 for x in im);n+=1
        if p%n==0 and n<p: S.append(c)
    sep=set(); seen=set(S); cur=S; depth=0
    while cur and len(sep)<len(allp) and depth<=2*p:
        for c in cur:
            g=[sector(x,c) for x in ang]
            sep|={(i,j) for i,j in allp if g[i]!=g[j]}
        nxt=[d for c in cur for d in pull(c,t) if d not in seen]; seen|=set(nxt); cur=nxt; depth+=1
        if len(seen)>3000: break
    # Test B.6: Z0 = classes with an angle fixed by 2^p; use t generic; class of a,b by hand
    ks=[k for k in range(1,p+1) if p%k==0]
    Z=classes(t,p,ks)
    sep2=set()
    # represent U_i by the angle of generic point: 2^(i-1) t for i>=1 (small gap), U_0 by t/2
    ang2=[t/2]+[pow(2,i-1)*t%1 for i in range(1,p)]
    for c in Z:
        g=[sector(x,c) for x in ang2]; sep2|={(i,j) for i,j in allp if g[i]!=g[j]}
    k=(p,'sat' if sat else 'prim'); r=res.setdefault(k,[0,0,0]); r[0]+=1; r[1]+=sep==allp; r[2]+=sep2==allp
for k,v in sorted(res.items()): print(k,'components',v[0],'A.3 separated',v[1],'B.6 Z0 separates',v[2])

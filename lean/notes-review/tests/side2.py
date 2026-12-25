# Test: invariant systems of side classes (petals as obstacles, junctions only at non-periodic petals), period doubling, p=2^n flowers.
import sys,random
n=int(sys.argv[1]); trials=int(sys.argv[2]); random.seed(int(sys.argv[3])); flips=int(sys.argv[4]); mode=sys.argv[5] if len(sys.argv)>5 else 'petal'
c=-1.401155189092; p=2**n; M=2*p
orb=[0.0]
for _ in range(4*M): orb.append(orb[-1]**2+c)
H={i:tuple(sorted((orb[i],orb[i+M]))) for i in range(1,M)}; H[0]=tuple(sorted((0.0,orb[M])))
order=sorted(range(M),key=lambda i:H[i][0]); pos={h:k for k,h in enumerate(order)}
for k in range(0,M,2): assert (order[k]-order[k+1])%p==0      # petals of one flower are neighbours
inner={k+1 for k in range(0,M,2)}                             # gaps at the cusps a_i
own={h:(pos[h] if pos[h]%2==0 else pos[h]+1) for h in order}  # the outer gap of the petal
K0=(-abs(orb[M]),abs(orb[M]))
ref=[(H[i],('P',i)) for i in range(1,M)]+[((-H[i][1],-H[i][0]),('N',i)) for i in range(1,M)]+[(K0,('P',0))]
ref.sort()
for a,b in zip(ref,ref[1:]): assert a[0][1]<b[0][0],(a,b)
def coarse(x):
    k=0
    for j,h in enumerate(order):
        lo,hi=K0 if h==0 else H[h]
        if x>hi: k=j+1
        elif x>=lo: return None
    return k
rg=[ref[0][0][0]-1]+[(a[0][1]+b[0][0])/2 for a,b in zip(ref,ref[1:])]+[ref[-1][0][1]+1]
cg=[coarse(x) for x in rg]
Ngap={i:coarse(-(H[i][0]+H[i][1])/2) for i in range(1,M)}
assert all(g is not None and g not in inner for g in Ngap.values()),Ngap
def refgap(x): return sum(1 for h in ref if x>h[0][1])
gapmid=[None]+[(H[order[k-1]][1]+H[order[k]][0])/2 for k in range(1,M)]+[H[order[-1]][1]+0.02]
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==x:o.pop()
        else:o.append(x)
    return o
def lifts(arc):
    i,h,w,j=arc; out=[]
    def comp(i0,R):
        k=(i0-1)%M
        if k==0: return ('P',0)
        return ('P',k) if (H[k][0]>0)==R else ('N',k)
    for right in (True,False):
        R=right; U=(h==1)==R; s=comp(i,R); su=U; word=[]
        for g in w:
            if g==0: R=not R
            else:
                r=(gapmid[g]-c)**.5; x=r if R else -r; q=cg[refgap(x)]
                assert q is not None and q not in inner,(g,x,q)
                word.append(q); U=not U
        out.append((s,1 if su else -1,word,comp(j,R),1 if U else -1))
    return out
def canon(arc):
    i,h,w,j=arc; w=red(w)
    if w and w[0]==own[i]: w=w[1:]; h=-h
    if w and w[-1]==own[j]: w=w[:-1]
    if not w: 
        r=(i,h,(),j); return min(r,(j,h,(),i))
    r=(i,h,tuple(w),j); return min(r,(j,h*(-1)**len(w),tuple(reversed(w)),i))
def flower(x):
    i,h,w,j=x; w=list(w); a=pos[i]//2*2; b=pos[j]//2*2
    while w and w[0] in(a,a+2): w=w[1:]
    while w and w[-1] in(b,b+2): w=w[:-1]
    return (a//2,tuple(w),b//2)
def okay(x):
    a,w,b=flower(x); return not w and abs(a-b)<=1
class G:
    def __init__(s): s.par={}; s.adj={}; s.cnt=0
    def f(s,x):
        s.par.setdefault(x,x)
        while s.par[x]!=x: x=s.par[x]
        return x
    def run(s,st):
        while st:
            a,l,b=st.pop(); a=s.f(a); b=s.f(b)
            if l is None:
                if a==b: continue
                s.par[b]=a; db=s.adj.pop(b,{})
                for m,v in db.items(): st.append((a,m,v))
                continue
            for u,v in((a,b),(b,a)):
                u=s.f(u); v=s.f(v); d=s.adj.setdefault(u,{})
                if l in d and s.f(d[l])!=v: st.append((d[l],None,v))
                else: d[l]=v
def build(S):
    g=G(); ends={}
    for k in range(1,M): g.run([(('N',k,1),Ngap[k],('N',k,-1))])
    for y in S:
        for (s,hs,w,t,ht) in lifts(y):
            def node(t,h):
                if t[0]=='N': return (t[0],t[1],h)
                if mode=='literal': 
                    g.run([(('P',t[1],1),own[t[1]],('P',t[1],-1))]); ends.setdefault(t[1],set()).add((('P',t[1],h),h)); return ('P',t[1],h)
                g.cnt+=1; v=('e',g.cnt); ends.setdefault(t[1],set()).add((v,h)); g.run([(v,own[t[1]],('e2',g.cnt))]); return v
            cur=node(s,hs); end=node(t,ht)
            if not w: g.run([(cur,None,end)]); continue
            for q,l in enumerate(w):
                g.cnt+=1; nx=end if q==len(w)-1 else ('c',g.cnt); g.run([(cur,l,nx)]); cur=nx
    return g,ends
def acc(ge,x):
    g,ends=ge; i,h,w,j=x
    def read(u,w):
        u=g.f(u)
        for l in w:
            d=g.adj.get(u,{})
            if l not in d: return None
            u=g.f(d[l])
        return u
    for (u,hu) in ends.get(i,()):
        w1=list(w) if hu==h else [own[i]]+list(w)
        he=h*(-1)**len(w)
        for (v,hv) in ends.get(j,()):
            w2=w1 if hv==he else w1+[own[j]]
            if read(u,red(w2))==g.f(v) : return True
    return False
INF='inf'
class Tri:
    def __init__(s):
        s.E={}; s.T=[]; m=M
        for k in range(m-1): s.E[('s',k)]=(order[k],1,[],order[k+1])
        for k in range(m): s.E[('u',k)]=(order[k],1,[],INF)
        for k in range(1,m-1): s.E[('d',k)]=(order[k],-1,[],INF)
        for k in range(m-1): s.T.append([[(('s',k),1),(('u',k+1),1),(('u',k),-1)],[[],[],[]]])
        def dn(k): return ('u',k) if k in(0,m-1) else ('d',k)
        for k in range(0,m,2): s.E[('b',k)]=(order[k],-1,[],order[k+1])   # hop below the cusp
        for k in range(m-1):
            low=('b',k) if k%2==0 else ('s',k)
            mid=[] if k%2==0 else [k+1]
            c0=mid+([0] if k==0 else []); c2=([m] if k+1==m-1 else [])+mid
            c1=([0] if k==0 else [])+([m] if k+1==m-1 else [])
            s.T.append([[(low,-1),(dn(k),1),(dn(k+1),-1)],[c0,c1,c2]])
    def word(s,e,d): w=s.E[e][2]; return list(w) if d==1 else list(reversed(w))
    def ends(s,e,d):
        i,h,w,j=s.E[e]; e2=h*(-1)**len(w)
        return ((i,h),(j,e2)) if d==1 else ((j,e2),(i,h))
    def check(s):
        for t,cn in s.T:
            w=[]
            for k in range(3):
                w+=s.word(*t[k])+cn[k]; a=s.ends(*t[k])[1]; b=s.ends(*t[(k+1)%3])[0]
                assert a[0]==b[0] and a[1]*(-1)**len(cn[k])==b[1]
            assert not red(w),(t,cn,w)
    def flip(s,e):
        if e[0]=='b' or (e[0]=='s' and e[1]%2==0): return     # hops: boundary edges, stay
        loc=[(ti,k) for ti,(t,_) in enumerate(s.T) for k in range(3) if t[k][0]==e]
        if loc[0][0]==loc[1][0]: return
        def rot(ti,k): t,cn=s.T[ti]; return [t[(k+r)%3] for r in range(3)],[cn[(k+r)%3] for r in range(3)]
        (A,ca),(B,cb)=rot(*loc[0]),rot(*loc[1]); a1,a2=A[1],A[2]; b1,b2=B[1],B[2]
        mid=red(ca[2]+cb[0]); mid2=red(cb[2]+ca[0])
        w=red(s.word(*a2)+mid+s.word(*b1)); st=s.ends(*a2)[0]; en=s.ends(*b1)[1]
        T1=[[a2,b1,(e,-1)],[mid,[],[]]]; T2=[[(e,1),b2,a1],[cb[1],mid2,ca[1]]]
        s.E[e]=(st[0],st[1],w,en[0])
        for ti in sorted({loc[0][0],loc[1][0]},reverse=True): s.T.pop(ti)
        s.T+=[T1,T2]
    def hor(s):
        r=set()
        for e,a in s.E.items():
            if a[0]==INF or a[3]==INF or e[0]=='b' or (e[0]=='s' and e[1]%2==0): continue
            x=canon(a); r.add(x)
        return r
# hops: up and down, between the two petals of a flower
hops={canon((order[k],h,[],order[k+1])) for k in range(0,M,2) for h in(1,-1)}
def trivial(x): return x[0]==x[3] and not x[2]
def prune(S):
    S=set(S); r=0
    while True:
        g=build(S); S2={x for x in S if acc(g,x)}; 
        if len(S2)==len(S): return S,r
        S=S2; r+=1
if __name__=='__main__':
    st=dict(systems=0,nonaligned_before=0,nonempty_beyond_hops=0,BAD=0,maxrounds=0,maxword=0,encloses=0); seen=set()
    base={canon((order[k],h,[],order[k+1])) for k in range(1,M-1,2) for h in (1,)}|hops
    P,r=prune(base); print('order',order,'standard system invariant:',P==base, 'missing',base-P)
    for t in range(trials):
        T=Tri(); T.check()
        for _ in range(random.randint(0,flips)): T.flip(random.choice(sorted(T.E)))
        T.check(); S=frozenset(x for x in T.hor()|hops if not trivial(x))
        if S in seen: continue
        seen.add(S); st['systems']+=1; st['maxword']=max(st['maxword'],max(len(x[2]) for x in S))
        st['nonaligned_before']+=any(not okay(x) for x in S)
        P,r=prune(S); st['maxrounds']=max(st['maxrounds'],r)
        st['nonempty_beyond_hops']+=bool(P-hops)
        bad=[x for x in P if not okay(x)]; enc=[x for x in P-hops if flower(x)[0]==flower(x)[2] and okay(x)]
        st['encloses']+=bool(enc)
        if bad:
            st['BAD']+=1
            if st['BAD']<=3: print('BAD',bad,'in',sorted(P))
    print(mode,st)

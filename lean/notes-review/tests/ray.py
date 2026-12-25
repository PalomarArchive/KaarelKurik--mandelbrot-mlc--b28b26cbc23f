# Invariant systems of side classes for any satellite nest, coded by external rays.
# usage: ray.py "r1/q1,r2/q2,.." trials seed flips [petal|control]
import sys,random
from fractions import Fraction as Fr
nest=[tuple(map(int,s.split('/'))) for s in sys.argv[1].split(',')]; trials=int(sys.argv[2]); random.seed(int(sys.argv[3])); flips=int(sys.argv[4]); mode=sys.argv[5] if len(sys.argv)>5 else 'petal'
def pair(r,q):                      # characteristic digit words of the r/q satellite of the main cardioid
    N=2**q-1
    for k in range(1,N):
        o=[k*2**i%N for i in range(q)]
        if len(set(o))<q: continue
        s=sorted(o)
        if all(s[(s.index(x)+r)%q]==2*x%N for x in s):
            g=[((s[(i+1)%q]-s[i])%N,s[i],s[(i+1)%q]) for i in range(q)]; d,a,b=min(g)
            return format(a,'0%db'%q),format(b,'0%db'%q)
A,B='0','1'
for r,q in nest:
    a,b=pair(r,q); A,B=''.join(B if d=='1' else A for d in a),''.join(B if d=='1' else A for d in b)
M=len(A); q=nest[-1][1]; p=M//q; D=2**M-1
th1=Fr(int(A,2),D); th=[th1*2**((i-1)%M)%1 for i in range(M)]; assert len(set(th))==M
fl=lambda i:i%p
half=lambda x: 0 if 0<(x-th[0])%1<Fr(1,2) else 1          # sheet: 0 = (th0,th0+1/2)
circ=sorted(range(M),key=lambda i:th[i]); nxt={circ[k]:circ[(k+1)%M] for k in range(M)}
# petals at one cusp in cyclic order of the rays
hopnext={}
for a in range(p):
    s=sorted([i for i in range(M) if fl(i)==a],key=lambda i:th[i])
    for k in range(q): hopnext[s[k]]=s[(k+1)%q]
hopprev={v:k for k,v in hopnext.items()}
# letters: +(i+1) = crossing ray i with increasing angle
def red(w):
    o=[]
    for x in w:
        if o and o[-1]==-x:o.pop()
        else:o.append(x)
    return o
def inv(w): return [-x for x in reversed(w)]
def canon(a): i,w,j=a; w=tuple(red(w)); return min((i,w,j),(j,tuple(inv(w)),i))
def trivial(a): return a[0]==a[2] and not a[1]
def okay(a):
    i,w,j=a; w=list(w)
    while w and fl(abs(w[0])-1)==fl(i): w.pop(0)
    while w and fl(abs(w[-1])-1)==fl(j): w.pop()
    return not w
def lifts(a):
    i,w,j=a; out=[]
    def comp(i,s): k=(i-1)%M; return ('P',0) if k==0 else (('P',k) if half(th[k])==s else ('N',k))
    for s0 in(0,1):
        s=s0; u=[]
        for x in w:
            k=(abs(x)-2)%M; e=1 if x>0 else -1
            if k==0:
                # increasing: from sheet 0 over th0+1/2 (no letter), from sheet 1 over th0
                if (s==1)==(e==1): u.append(e)
                s=1-s
            elif half(th[k])==s: u.append(e*(k+1))
        out.append((comp(i,s0),u,comp(j,s)))
    return out
class G:
    def __init__(s): s.par={}; s.adj={}; s.cnt=0; s.ends={}
    def f(s,x):
        s.par.setdefault(x,x)
        while s.par[x]!=x: x=s.par[x]
        return x
    def run(s,st):
        while st:
            a,l,b=st.pop(); a=s.f(a); b=s.f(b)
            if l is None:
                if a==b: continue
                s.par[b]=a
                for m,v in s.adj.pop(b,{}).items(): st.append((a,m,v))
                continue
            for u,m,v in((a,l,b),(b,-l,a)):
                u=s.f(u); v=s.f(v); d=s.adj.setdefault(u,{})
                if m in d and s.f(d[m])!=v: st.append((d[m],None,v))
                else: d[m]=v
def build(S):
    g=G()
    def node(t):
        if t[0]=='N' or mode=='control': 
            if t[0]=='P': g.ends.setdefault(t[1],set()).add(t)
            return t
        g.cnt+=1; v=('e',g.cnt); g.ends.setdefault(t[1],set()).add(v); return v
    for y in S:
        for s,u,t in lifts(y):
            cur=node(s); end=node(t); u=red(u)
            if not u: g.run([(cur,None,end)]); continue
            for k,l in enumerate(u):
                g.cnt+=1; nx=end if k==len(u)-1 else ('c',g.cnt); g.run([(cur,l,nx)]); cur=nx
    return g
def acc(g,x):
    i,w,j=x; E={g.f(v) for v in g.ends.get(j,())}
    for u in g.ends.get(i,()):
        u=g.f(u)
        for l in w:
            u=g.adj.get(u,{}).get(l)
            if u is None: break
            u=g.f(u)
        if u in E: return True
    return False
INF='inf'
hopset={(i,hopnext[i]) for i in range(M)}
hops={canon((i,[hopnext[i]+1],hopnext[i])) for i in range(M)}
class Tri:
    def __init__(s):
        s.E={}; s.T=[]; s.fix=set()
        for i in range(M): s.E[('u',i)]=(i,[],INF); s.E[('e',i)]=(i,[nxt[i]+1],nxt[i]); s.E[('h',i)]=(i,[hopnext[i]+1],hopnext[i]); s.fix.add(('h',i))
        name=lambda i:('h',i) if nxt[i]==hopnext[i] else ('e',i)
        for i in range(M):
            j=nxt[i]; s.T.append([[(('u',i),1),(('u',j),-1),(name(i),-1)],[[j+1],[],[]]])
            if name(i)[0]=='h': del s.E[('e',i)]
        seen=set(); c=0
        for i in range(M):
            if name(i)[0]=='h' or i in seen: continue
            poly=[]; k=i
            while k not in seen:
                seen.add(k); poly.append((('e',k),1)); j=nxt[k]; poly.append((('h',hopprev[j]),-1)); k=hopprev[j]
                if nxt[k]==hopnext[k]: raise Exception('face walk')
            # fan from the first vertex
            v0=i; cur=poly[0]
            assert not red(sum((s.word(*t) for t in poly),[])),'polygon not a disk'
            for m in range(1,len(poly)-1):
                if m==len(poly)-2: s.T.append([[cur,poly[m],poly[m+1]],[[],[],[]]]); break
                e=('x',c); c+=1; w=red(s.word(*cur)+s.word(*poly[m])); s.E[e]=(v0,w,s.ends(*poly[m])[1])
                s.T.append([[cur,poly[m],(e,-1)],[[],[],[]]]); cur=(e,1)
    def word(s,e,d): w=s.E[e][1]; return list(w) if d==1 else inv(w)
    def ends(s,e,d): i,w,j=s.E[e]; return (i,j) if d==1 else (j,i)
    def check(s):
        for t,cn in s.T:
            w=[]
            for k in range(3): w+=s.word(*t[k])+cn[k]; assert s.ends(*t[k])[1]==s.ends(*t[(k+1)%3])[0]
            assert not red(w)
        assert len(s.T)*3==2*(len(s.E)-M)+M,(len(s.T),len(s.E))
    def flip(s,e):
        if e in s.fix: return
        loc=[(ti,k) for ti,(t,_) in enumerate(s.T) for k in range(3) if t[k][0]==e]
        if loc[0][0]==loc[1][0]: return
        def rot(ti,k): t,cn=s.T[ti]; return [t[(k+r)%3] for r in range(3)],[cn[(k+r)%3] for r in range(3)]
        (A,ca),(B,cb)=rot(*loc[0]),rot(*loc[1]); a1,a2=A[1],A[2]; b1,b2=B[1],B[2]
        mid=red(ca[2]+cb[0]); mid2=red(cb[2]+ca[0]); w=red(s.word(*a2)+mid+s.word(*b1))
        st=s.ends(*a2)[0]; en=s.ends(*b1)[1]
        T1=[[a2,b1,(e,-1)],[mid,[],[]]]; T2=[[(e,1),b2,a1],[cb[1],mid2,ca[1]]]
        s.E[e]=(st,w,en)
        for ti in sorted({loc[0][0],loc[1][0]},reverse=True): s.T.pop(ti)
        s.T+=[T1,T2]
    def hor(s): return {canon(a) for e,a in s.E.items() if a[0]!=INF and a[2]!=INF and e not in s.fix}
def prune(S):
    S=set(S); r=0
    while True:
        g=build(S); S2={x for x in S if acc(g,x)}
        if len(S2)==len(S): return S,r
        S=S2; r+=1
if __name__=='__main__':
    T=Tri(); T.check(); base={x for x in T.hor()|hops if not trivial(x)}
    std={x for x in base if okay(x)}|hops; P,r=prune(std)
    print('nest',nest,'M',M,'p',p,'theta1',th1,'arcs',len(base),'hops invariant',prune(hops)[0]==hops,'| pruned standard triangulation: beyond hops',len(P-hops),'aligned',all(map(okay,P)))
    st=dict(systems=0,nonaligned_before=0,beyond_hops=0,BAD=0,encloses=0,maxrounds=0,maxword=0); seen=set()
    for t in range(trials):
        T=Tri()
        for _ in range(random.randint(0,flips)): T.flip(random.choice(sorted(T.E)))
        T.check(); S=frozenset(x for x in T.hor()|hops if not trivial(x))
        if S in seen: continue
        seen.add(S); st['systems']+=1; st['maxword']=max(st['maxword'],max(len(x[1]) for x in S)); st['nonaligned_before']+=any(not okay(x) for x in S)
        P,r=prune(S); st['maxrounds']=max(st['maxrounds'],r); st['beyond_hops']+=bool(P-hops)
        bad=[x for x in P if not okay(x)]
        st['encloses']+=any(fl(x[0])==fl(x[2]) and okay(x) for x in P-hops)
        if bad:
            st['BAD']+=1
            if st['BAD']<=2: print('BAD',bad[:4])
    print(mode,st)

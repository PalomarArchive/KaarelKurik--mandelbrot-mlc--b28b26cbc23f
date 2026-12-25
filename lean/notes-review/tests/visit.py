# Test of `Visit`, `Inner`, `Pair` (AL-blueprint-B, T12, T14) in angles.  usage: visit.py nest t paths seed
# A leaf at time t = chain of pieces between petals of f^{-t}(C); each piece is a lift of an aligned class e^a f^b between two flowers (or e^a at one flower).
import sys,random
argv=sys.argv[:]; sys.argv=['x',argv[1],'1',argv[4],'0']
exec(open('ray.py').read().split("if __name__")[0])
import comb
T=int(argv[2]); NP=int(argv[3]); H=Fr(1,2)
_,F,Z,p1,_=comb.build(nest); assert p1==p and set(F[0])=={th[i] for i in range(M) if fl(i)==0}
Z=[frozenset(z) for z in Z]
def arc(B,x): s=sorted(B); return sum(y<x for y in s)%len(s)          # arc of the circle minus B that contains x
def sep(B,S,U): return arc(B,next(iter(S)))!=arc(B,next(iter(U)))
eps=Fr(1,10**9)
gap={i:th[i]+eps for i in range(M)}                                    # the gap behind the ray i; the petal i is seen from it
def region(x): return tuple(arc(B,x%1) for B in F)
reg={i:region(gap[i]) for i in range(M)}                               # region of the plane minus C and its rays, next to the petal i
Zreg=[region(min(z)) for z in Z]; assert all(region(x)==Zreg[k] for k,z in enumerate(Z) for x in z)
allth=sorted([(x,('F',i)) for i,B in enumerate(F) for x in B]+[(x,('Z',i)) for i,B in enumerate(Z) for x in B])
adj=set()
for k in range(len(allth)):
    u,v=allth[k][1],allth[(k+1)%len(allth)][1]; adj|={(u,v),(v,u)}
faces=lambda z,j: (('Z',z),('F',j)) in adj
def turn(i,a):                                                         # a steps around the cusp, from the petal i
    w=[]
    for _ in range(abs(a)):
        if a>0: i=hopnext[i]; w.append(i+1)
        else: w.append(-(i+1)); i=hopprev[i]
    return w,i
R=2*q
classes=[]                                                             # (petal, word to the star, star or None, rest, petal)
for i in range(M):
    for a in range(-R,R+1):
        w,l=turn(i,a); classes.append((i,w,None,[],l))
        for l2 in range(M):
            if fl(l2)!=fl(i) and reg[l2]==reg[l]:
                z=[k for k in range(len(Z)) if faces(k,fl(i)) and faces(k,fl(l2))]
                assert len(z)==1 and Zreg[z[0]]==reg[l],'CoStar'
                for b in range(-R,R+1): w2,l3=turn(l2,b); classes.append((i,w,z[0],w2,l3))
def step(w,s):
    u=[]
    for x in w:
        k=(abs(x)-2)%M; e=1 if x>0 else -1
        if k==0:
            if (s==1)==(e==1): u.append(e)
            s=1-s
        elif half(th[k])==s: u.append(e*(k+1))
    return u,s
def pre(al,s): return th[0] if al==th[1%M] else next(y for y in (al/2,al/2+H) if half(y)==s)
def lift(al,w,X,w2,be,ss):
    for s0 in ss:
        u,s=step(w,s0); u2,s2=step(w2,s)
        al,be=pre(al,s0),pre(be,s2)
        if X is not None: X=frozenset(y for x in X for y in (x/2,x/2+H) if half(y)==s)
        w,w2=red(u),red(u2)
    return al,X,be
def sheets(t): return [[(n>>k)&1 for k in range(t)] for n in range(2**t)]
ZT=set(Z)
for _ in range(T): ZT={frozenset(y for x in X for y in (x/2,x/2+H) if half(y)==s) for X in ZT for s in (0,1)}
assert set(Z)<=ZT
edges={}
for i,w,z,w2,l in classes:
    for ss in sheets(T):
        al,X,be=lift(th[i],w,None if z is None else Z[z],w2,th[l],ss); assert X is None or X in ZT
        edges.setdefault(al,set()).add((be,X,fl(i),fl(l)))
bade=sum(sep(w,{al},{e[0]}) and e[1]!=w for al in edges for e in edges[al] for w in ZT)
print('nest',nest,'p',p,'q',q,'t',T,'stars of time t',len(ZT),'petals',len(edges),'pieces',sum(map(len,edges.values())),'| a star that is not the star of the piece separates its ends:',bade)
# non-aligned pieces, for the control
def rnd(i):
    r=reg[i]; w=[]
    for _ in range(random.randint(1,5)):
        opts=[(l+1,reg[l]) for l in range(M) if region(th[l]-eps)==r]+[(-(l+1),region(th[l]-eps)) for l in range(M) if reg[l]==r]
        x,r=random.choice(opts); w.append(x)
    return red(w),random.choice([l for l in range(M) if reg[l]==r] or [None])
ctl={}
for _ in range(4000 if M<20 else 2000):
    i=random.randrange(M); w,l=rnd(i)
    if l is None or okay((i,w,l)): continue
    al,_,be=lift(th[i],w,None,[],th[l],random.choice(sheets(T))); ctl.setdefault(al,set()).add((be,None,fl(i),fl(l)))
C=set(th); num={th[i]:fl(i) for i in range(M)}
def paths(E,n):
    E={a:list(v) for a,v in E.items()}; out=[]
    for _ in range(50*n):
        a=random.choice(th); st=a; P=[]
        for _ in range(12):
            if a not in E: break
            g=[e for e in E[a] if e[0] in C and num[e[0]]!=num[st]]
            e=random.choice(g) if g and random.random()<.4 else random.choice(E[a]); P.append(e); a=e[0]
            if a in C: break
        if P and a in C and num[a]!=num[st]: out.append((num[st],num[a],P))
        if len(out)>=n: break
    return out
def visit(L):
    n=b=0
    for j,k,P in L:
        for w in ZT:
            if sep(w,F[j],F[k]): n+=1; b+= all(e[1]!=w for e in P)
    return n,b
L=paths(edges,NP); print('  Visit: leaves %d, longest %d, (leaf, star) %d, FAILURES %d'%((len(L),max(len(x[2]) for x in L))+visit(L)))
mix={a:edges.get(a,set())|ctl.get(a,set()) for a in edges}
mix={a:set(random.sample(sorted(v,key=str),min(len(v),12)))|ctl.get(a,set()) for a,v in mix.items()}
L2=paths(mix,NP); print('  control, some pieces not aligned: leaves %d, (leaf, star) %d, failures %d'%((len(L2),)+visit(L2)))
def outer(z): # the return map fixes the rays before the time p
    return any(p%n==0 and all((2**n*x-x)%1==0 for x in z) for n in range(1,p))
res={False:[0,0,0],True:[0,0,0]}; ex=None
for k,z in enumerate(Z):
    if frozenset(2**T*x%1 for x in z)!=z: continue
    for j,l,P in L:
        if faces(k,j) and faces(k,l):
            v=[e for e in P if e[1]==z]; r=res[outer(z)]; r[0]+= not v
            if len(v)==1: r[1]+=1; r[2]+= (v[0][2],v[0][3])!=((j+T)%p,(l+T)%p)
print('  Inner: no piece in the star %d, exactly one %d, wrong arc: FAILURES %d'%tuple(res[False]),'| control, outer centers: %d %d, wrong arc %d'%tuple(res[True]))
# Pair in the exterior: Theta(x,s)=(x+tau(s),phi(s)), Theta'(x,s)=(x+tau(2s)/2,phi(2s)/2), tau=0 near the filled set
tau=lambda s: 0 if s<.1 else A*(s-.1)**2*(1+.3*__import__('math').sin(9*s))
def word(c):
    w=[]
    for x,y in zip(c,c[1:]):
        k=[]
        for i in range(M):
            t=float(th[i]); a,b=__import__('math').floor(x-t),__import__('math').floor(y-t)
            k+=[(t+m,(i+1)) for m in range(min(a,b)+1,max(a,b)+1)]
        k.sort(); w+=[u for _,u in k] if y>x else [-u for _,u in reversed(k)]
    return red(w)
n=bad=cb=0
for _ in range(2000):
    A=random.uniform(-30,30); m=random.randint(3,9)
    c=[(random.random(),.01)]+[(random.uniform(-2,2),random.uniform(.01,.5)) for _ in range(m)]+[(random.uniform(-2,2),.01)]
    c=[(a[0]+(b[0]-a[0])*k/40,a[1]+(b[1]-a[1])*k/40) for a,b in zip(c,c[1:]) for k in range(41)]
    w1=word([x+tau(s) for x,s in c]); w2=word([x+tau(2*s)/2 for x,s in c]); w3=word([x+tau(2*s)/2+min(1,s/.4)*0+(.5 if k>len(c)//2 else 0) for k,(x,s) in enumerate(c)])
    n+=1; bad+=w1!=w2; cb+=w1!=w3
print('  Pair (exterior model): curves %d, words differ: FAILURES %d | control, other branch of the lift at one end: %d'%(n,bad,cb))

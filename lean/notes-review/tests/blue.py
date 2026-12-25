# tests of the statements of AL-blueprint-B: usage blue.py nest trials seed flips
import sys
argv=sys.argv[:]
sys.argv=['x']+argv[1:5]
src=open('ray.py').read().split("if __name__")[0]; exec(src)
import itertools
sg=lambda i: half(th[i])==0                 # half `true` = (th0, th0+1/2) = plus side of the ray 0
def run(w,s):                               # `run` of the Lean file; letters +-(l+1)
    u=[]
    for x in w:
        l=abs(x)-1; e=1 if x>0 else -1; lm=(l-1)%M
        if l==1%M:
            if e==1:
                if not s: u.append(1)
            else:
                if s: u.append(-1)
            s=not s
        elif s==sg(lm): u.append(e*(lm+1))
    return red(u),s
bad=0
for _ in range(20000):
    w=red([random.choice([1,-1])*random.randint(1,M) for _ in range(random.randint(0,9))]); i,j=random.randrange(M),random.randrange(M)
    L=lifts((i,w,j))
    for s0 in (0,1):
        u,s=run(w,s0==0); bad+= u!=red(L[s0][1])
print('run = lifts: failures',bad)
S_all=list(itertools.product(*[[i for i in range(M) if fl(i)==j] for j in range(p)])) if q**p<=600 else [tuple(random.choice([i for i in range(M) if fl(i)==j]) for j in range(p)) for _ in range(600)]
def pr(w,s): return red([ (1 if x>0 else -1)*(fl(abs(x)-1)+1) for x in w if s[fl(abs(x)-1)]==abs(x)-1])
def Okay(a):
    i,w,j=a; A,B=fl(i)+1,fl(j)+1
    for s in S_all:
        u=pr(w,s)
        while u and abs(u[0])==A: u=u[1:]
        while u and abs(u[-1])==B: u=u[:-1]
        if u: return False
    return True
n=miss=0; fp=0; seen=set(); control=0; nb=0; ex=None
for t in range(trials):
    T=Tri()
    for _ in range(random.randint(0,flips)): T.flip(random.choice(sorted(T.E)))
    S=frozenset(x for x in T.hor()|hops if not trivial(x))
    if S in seen: continue
    seen.add(S)
    for x in S:
        n+=1; o,O=okay(x),Okay(x); miss+= o and not O
        if O and not o: fp+=1; ex=ex or x
    P,_=prune(S); nb+=any(not Okay(x) for x in P)
    mode='control'; P,_=prune(S); control+=any(not Okay(x) for x in P); mode='petal'
print(argv[1],'systems',len(seen),'classes',n,'okay but not Okay',miss,'Okay but not okay',fp,ex,'| invariant systems with a class not Okay:',nb,'control:',control)

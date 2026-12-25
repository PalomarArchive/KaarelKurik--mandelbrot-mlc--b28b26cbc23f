# Test of the statement on inner stars used in AL-blueprint-C (`InnerStars`), in angles, exact.  usage: python3 stars.py
# z_i = f^i(y_{N-1}) (inner center), flowers numbered as in `Nest`: a_j = f^(j-1)(y_N).
import itertools
from fractions import Fraction as Fr
import comb
def run(nest):
    t,F,Z,p,_=comb.build(nest)                     # F[j] = angles at a_j ; Z = blocks, level by level
    m=comb.build(nest[:-1])[3] if len(nest)>1 else None
    if m is None: return None
    Pin=1                                           # number of inner centers = period of the last center level
    sizes=[]; P=1
    for r,q in nest[:-1]: sizes.append(P); P*=q
    inn=Z[-sizes[-1]:]; out=Z[:-sizes[-1]]; m=sizes[-1]; q1=p//m
    th=sorted(set(t).union(*Z)); own={x:('F',i) for i,B in enumerate(F) for x in B}; own.update({x:('Z',i) for i,B in enumerate(Z) for x in B})
    n=len(th); adj={}
    for i in range(n):
        u,v=own[th[i]],own[th[(i+1)%n]]
        for a,b in ((u,v),(v,u)):
            if a[0]=='Z' and b[0]=='F': adj.setdefault(a[1],set()).add(b[1])
    base=len(out); r={}
    r['m=p/q1 inner']=len(inn)==m
    # blocks are numbered like the flowers: block i is f^(i-1)(y), so shift 0 means: Adj (f^i(y_{N-1})) j <-> j = i+1 (mod m)
    r['shift']=[s for s in range(m) if all(adj[base+i]=={j for j in range(p) if (j-i-s)%m==0} for i in range(m))]
    r['outer deg <= rays']=all(len(adj.get(k,()))<=len(Z[k]) for k in range(len(Z)))
    # rotation: a multiple t0<p of m such that j, j+t0 are in neighbour sectors, for all inner centers and all j next to them, always in the same direction
    def sec(z,j): return comb.sector(z,F[j])
    rot=[t0 for t0 in range(m,p,m) if all((sec(inn[i],(j+t0)%p)-sec(inn[i],j))%q1==1%q1 for i in range(m) for j in adj[base+i])] if q1>1 else []
    r['rotation']=rot
    return r
R=[(1,2),(1,3),(2,3),(1,4),(3,4),(1,5),(2,5)]
tot=bad=0; shifts=set()
for d in (2,3,4):
    for nest in itertools.product(R,repeat=d):
        N=1
        for _,q in nest: N*=q
        if N>130: continue
        r=run(list(nest)); tot+=1
        m=N//nest[-1][1]//nest[-2][1]
        ok=r['m=p/q1 inner'] and r['shift']==[0] and r['outer deg <= rays'] and len(r['rotation'])==1
        if not ok: bad+=1; print(nest,r)
print('nests',tot,'failures',bad)

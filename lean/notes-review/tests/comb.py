# combinatorial inputs of the blueprint, exact rational angles, many nests
import itertools,sys
from fractions import Fraction as Fr
def pair(r,q):
    N=2**q-1
    for k in range(1,N):
        o=[k*2**i%N for i in range(q)]
        if len(set(o))<q: continue
        s=sorted(o)
        if all(s[(s.index(x)+r)%q]==2*x%N for x in s):
            d,a,b=min(((s[(i+1)%q]-s[i])%N,s[i],s[(i+1)%q]) for i in range(q)); return format(a,'0%db'%q),format(b,'0%db'%q)
def build(nest):
    A,B='0','1'; Cen=[]; P=1
    for lev,(r,q) in enumerate(nest):
        a,b=pair(r,q); A,B=''.join(B if d=='1' else A for d in a),''.join(B if d=='1' else A for d in b)
        M=len(A); t=[Fr(int(A,2),2**M-1)*2**((i-1)%M)%1 for i in range(M)]
        bl=[frozenset(t[i] for i in range(M) if i%P==j) for j in range(P)]
        if lev==len(nest)-1: return t,bl,Cen,P,(Fr(int(A,2),2**M-1),Fr(int(B,2),2**M-1))
        Cen+=bl; P=M
def arcs(B): s=sorted(B); return [(s[i],s[(i+1)%len(s)]) for i in range(len(s))]
def inn(x,A): a,b=A; return 0<(x-a)%1<((b-a)%1 or 1)
def sector(B,S):      # index of the arc of B that contains all of S, None if it is cut
    for i,A in enumerate(arcs(B)):
        k=sum(inn(x,A) for x in S)
        if k==len(S): return i
        if k: return None
def separated(B,S,T): return sector(B,S)!=sector(B,T)
def check(nest):
    t,F,Z,p,_=build(nest); M=len(t); th=sorted(set(t).union(*Z)) if Z else sorted(t); own={x:('F',i) for i,B in enumerate(F) for x in B}; own.update({x:('Z',i) for i,B in enumerate(Z) for x in B})
    res={}
    G=set().union(*Z) if Z else set()
    res['noncrossing']=all(sector(B,C) is not None for B in F+Z for C in F+Z if B is not C)
    res['F1 flowers separated by a center']=all(any(separated(z,F[a],F[b]) for z in Z) for a in range(p) for b in range(a))
    res["F1' centers separated by a flower"]=all(any(separated(f,Z[a],Z[b]) for f in F) for a in range(len(Z)) for b in range(a))
    res['one preimage of each center ray']=all(sum(y in G for y in (x/2,x/2+Fr(1,2)))==1 for x in G)
    gaps=[(own[th[i]],own[th[(i+1)%len(th)]]) for i in range(len(th))]
    res['gap: same flower or flower/center']=all((u==v and u[0]=='F') or u[0]!=v[0] for u,v in gaps)
    # F3: some center z and arc of z with no center angle inside, which contains flower 1
    res['F3']= all(any(inn(x,A) for x in F[1%p]) and not any(inn(x,A) for x in G) for A in [min((A for z in Z for A in arcs(z) if inn(t[1],A)),key=lambda A:(A[1]-A[0])%1)]) if Z else True
    adj={(u,v) for u,v in gaps if u!=v}|{(v,u) for u,v in gaps if u!=v}
    def NS(a,b): return all(not separated(F[m],F[a],F[b]) for m in range(p) if m not in(a,b))
    res['costar']=all(any((('F',a),('Z',x)) in adj and (('F',b),('Z',x)) in adj for x in range(len(Z))) for a in range(p) for b in range(a) if NS(a,b))
    res['costar unique']=all(sum((('F',a),('Z',x)) in adj and (('F',b),('Z',x)) in adj for x in range(len(Z)))<=1 for a in range(p) for b in range(a))
    res['each sector of a center has one adjacent flower']=all(len({v for u,v in gaps if u==('Z',x) and own_in(th,own,v,A)}|{u for u,v in gaps if v==('Z',x) and own_in(th,own,u,A)})==1 for x,z in enumerate(Z) for A in arcs(z)) if Z else True
    # V4: outer center, adjacent flower: the first separator at time p and its pull-backs
    ok=True; cnt=0
    nout=len(Z)-(build(nest[:-1])[3] if len(nest)>1 else 0)
    for x in range(max(nout,0)):
        for a in range(p):
            for i in range(len(th)):
                u,v=gaps[i]
                if (u,v)==(('Z',x),('F',a)):
                    rho,l=th[i],th[(i+1)%len(th)]; d=(l-rho)%1
                    # preimages at time jp of center blocks: angle rho+s/2^(jp); separators have both an angle in (rho,l) and one beyond flower a
                    for j in (1,2):
                        n=0; T=p*j
                        for z in range(len(Z)):
                            pts=[]
                            for y in Z[z]:
                                s=((y-rho*2**T)%1)/2**T            # smallest positive offset
                                if 0<s<d: pts.append(s)
                            n+=len(pts)>0
                        cnt+=1; ok&= n>=1
    res['V4 base (%d cases)'%cnt]=ok
    return res
def own_in(th,own,v,A): return all(inn(x,A) for x in own if own[x]==v)
if __name__=='__main__':
    rot={2:[1],3:[1,2],4:[1,3],5:[1,2]}
    bad={}; n=0
    R=[(r,q) for q in rot for r in rot[q]]
    for L in (1,2,3,4):
        for nest in itertools.product(R,repeat=L):
            P=1
            for _,q in nest: P*=q
            if P>(64 if L<4 else 32): continue
            n+=1
            for k,v in check(list(nest)).items():
                k=k.split(' (')[0]; bad.setdefault(k,[0,None]); 
                if not v: bad[k][0]+=1; bad[k][1]=bad[k][1] or nest
    print('nests',n)
    for k,v in bad.items(): print('%-55s failures %d %s'%(k,v[0],v[1] or ''))

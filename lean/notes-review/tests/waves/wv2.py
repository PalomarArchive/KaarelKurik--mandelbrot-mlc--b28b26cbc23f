# Pos: g+q<l ; all r/q, q<=12, tops, plus chains; and s0 = 6q; all places x_0..x_{2q+2} pairwise different
exec(open('wv.py').read().split("co=[(a,q)")[0])
from itertools import product
co=[(a,q) for q in range(2,13) for a in range(1,q) if gcd(a,q)==1]
Ls=[[t,a] for a in co for t in((1,2),(1,3),(2,3),(1,4),(2,5))]+[list(T) for T in product([(1,2),(1,3),(2,5)],[(1,2),(2,3)],[(1,2),(1,3),(3,5),(1,7)])]
for L in Ls:
    C=chain(L); P=1
    for *_,q in C[:-1]: P*=q
    t,t_,_=C[-2]; s,s_,q=C[-1]
    a=lambda c,m,x:c+(x-c)/2**m
    for g in(0,1,q,2*q+2):
        for l in(g+q,g+q+1):
            ck("Pos",a(t,P*l,t_)<a(t,P*(g+1),s_) and a(t_,P*(g+1),s)<a(t_,P*l,t),L)
        ck("control Pos with l=g+q-1",a(t,P*(g+q-1),t_)<a(t,P*(g+1),s_) and a(t_,P*(g+1),s)<a(t_,P*(g+q-1),t),None)
for a,b in cnt.items(): print("%-50s %6d bad %d"%(a,*b))

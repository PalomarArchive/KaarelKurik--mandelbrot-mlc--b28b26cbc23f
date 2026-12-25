import sys; sys.path.insert(0,'/tmp/claude-1000/s/464792251143/scratchpad/reviewA')
from inj import *
rh=[.1,.2,.3,.5,.7,.9,1.1,1.3,1.6,2,2.5,3,3.5,4,5]
t0=time.time()
for q in [2,3,4,5,6,7,8,10,12,15,20,25,30,40,55]:
    for a in sorted(set([1]+[x for x in (2,3,q//3,q//2-1,q//2) if 0<x<=q/2 and gcd(x,q)==1])):
        xi=cmath.exp(2j*pi*a/q); root=xi/2-xi*xi/4; dpsi=(1-xi)/2
        s=xi*dpsi/q**2      # H' psi'(1) = -s ; center approx root + s*(~1)
        cc=center(q,root+s*1.0)
        ok=abs(cc-root)<3*abs(s)
        print(q,a,'center ok' if ok else 'BAD', *test(q,cc,rh), '%.1fs'%(time.time()-t0),flush=True)
        if time.time()-t0>55: sys.exit()

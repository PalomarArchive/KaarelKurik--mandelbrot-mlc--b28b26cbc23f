# all cycles of exact period p at satellite centers: min log|m|
import sys; sys.path.insert(0,'/tmp/claude-1000/s/464792251143/scratchpad/reviewA')
from inj import *
from run2lib import sat
def cyc(c,p):
    # periodic points through inverse branches: iterate Newton on F(z)-z from Aberth
    N=2**p; z=1.6*np.exp(2j*np.pi*(np.arange(N)+.3)/N)*(1+.05*np.cos(np.arange(N)))
    for it in range(600):
        w=z.copy();d=np.ones_like(z);big=np.zeros(N,bool)
        r=np.zeros_like(z)
        # evaluate Newton ratio stably: stop if large
        done=np.zeros(N,bool)
        with np.errstate(all='ignore'):
            for i in range(p):
                d=2*w*d;w=w*w+c
            r=(w-z)/(d-1)
        r=np.where(np.isfinite(r),r,z/N)
        D=z[:,None]-z[None,:];np.fill_diagonal(D,1);s=(1/D).sum(1)-1
        st=r/(1-r*s);z=z-st
        if np.abs(st).max()<1e-13:break
    w=z.copy();d=np.ones_like(z);low=np.zeros(N,bool)
    for i in range(1,p+1):
        d=2*w*d;w=w*w+c
        if i<p and p%i==0: low|=abs(w-z)<1e-8
    m=np.abs(d[~low]); m=m[m>1e-3]
    return it,np.log(m).min(),(~low).sum()
t0=time.time()
for ch in ([(1,3)],[(1,4)],[(1,5)],[(2,5)],[(1,6)],[(1,7)],[(3,7)],[(1,8)],[(3,8)],[(1,9)],[(1,10)],[(3,10)],[(1,2),(1,2)],[(1,2),(1,3)],[(1,2),(1,4)],[(1,2),(2,5)],[(1,3),(1,3)],[(1,2),(1,2),(1,2)],[(1,5),(1,2)],[(1,3),(1,2)]):
    n=1;c=0j
    for a,q in ch: c=sat(c,n,a,q)[0];n*=q
    print(ch,n,cyc(c,n),flush=True)
    if time.time()-t0>50:break

# Falsification test for [primitive copies, Thm 1.1]: N in D(a, C r), C absolute.
# For every primitive component up to period P: center a, r from (1.1), then tip tau(-2) and other
# points of N by continuation in B(c)=Lambda(c) f_c^p(0) (critical value of the normalized return).
import numpy as np, sys, time
t0=time.time()
P=int(sys.argv[1]) if __name__=="__main__" and len(sys.argv)>1 else 0
def orb(c,p):
    z=np.zeros_like(c); d=np.zeros_like(c); L=np.ones_like(c); dL=np.zeros_like(c)
    for k in range(p):
        d=2*z*d+1; z=z*z+c           # z_{k+1}, dz/dc
        if k<p-1: dL=dL*2*z+L*2*d; L=L*2*z
    return z,d,L,dL
def centers(p):
    n=max(60,int(9*2**(p/2)))
    x=np.linspace(-2.05,0.6,n); y=np.linspace(0,1.25,n//2)
    c=(x[None,:]+1j*y[:,None]).ravel()
    # seed also near the boundary of M, where centers accumulate
    rng=np.random.default_rng(p); s=c.copy(); 
    for rep in range(3): s=np.concatenate([s,c+ (rng.normal(size=c.size)+1j*rng.normal(size=c.size))*2.6/n])
    c=s
    with np.errstate(all='ignore'):
        for _ in range(60):
            z,d,_,_=orb(c,p); st=z/d; st=np.where(np.abs(st)>.1,.1*st/np.abs(st),st); c=c-st
        z,d,_,_=orb(c,p); ok=np.isfinite(c)&(np.abs(z/d)<1e-13); c=c[ok]
        for q in range(1,p):
            if p%q==0: z,d,_,_=orb(c,q); c=c[np.abs(z/d)>1e-9]
    c=np.where(c.imag<0,c.conj(),c)
    key=np.round(c.real,9)+1j*np.round(c.imag,9); _,i=np.unique(key,return_index=True); return c[i]
def is_primitive(a,p,r):
    # follow multiplier rho 0->0.9998; satellite iff cycle points collide in groups
    c=a.copy(); z=np.zeros_like(a)
    for rho in np.concatenate([np.linspace(0,.95,40)[1:],1-np.geomspace(.05,1e-5,40)]):
        for _ in range(12):
            w=z; dz=np.ones_like(z); dc=np.zeros_like(z); m=np.ones_like(z); mz=np.zeros_like(z); mc=np.zeros_like(z)
            for k in range(p):
                mz=mz*2*w+m*2*dz; mc=mc*2*w+m*2*dc; m=m*2*w
                dc=2*w*dc+1; dz=2*w*dz; w=w*w+c
            F=w-z; G=m-rho; a11=dz-1; a12=dc; D=a11*mc-a12*mz
            z=z-(F*mc-G*a12)/D; c=c-(a11*G-mz*F)/D
    pts=[z]; 
    for k in range(p-1): pts.append(pts[-1]**2+c)
    pts=np.array(pts); sep=np.min(np.abs(pts[1:]-pts[0]),axis=0) if p>1 else None
    lam=np.ones_like(z)  # scale of small Julia set near 0: 1/|Lambda|
    for k in range(1,p): lam=lam*2*pts[k]
    return sep*np.abs(lam), np.abs(c-a)/r
tot=[]
for p in range(3,P+1):
    a=centers(p); z,d,L,dL=orb(a,p); Bp=L*d; r=1/(2*np.abs(Bp))
    with np.errstate(all='ignore'): sep,rootd=is_primitive(a,p,r)
    prim=sep>.3; a=a[prim]; r=r[prim]; Bp=Bp[prim]; rd=rootd[prim]
    c=a.copy(); minder=np.full(len(a),np.inf)
    for t in np.linspace(0,-2,81)[1:]:
        for _ in range(8):
            z,d,L,dL=orb(c,p); c=c-(L*z-t)/(dL*z+L*d)
        z,d,L,dL=orb(c,p); minder=np.minimum(minder,np.abs(dL*z+L*d)*r)
    for _ in range(40):  # tip: f^{2p}(0)=f^{3p}(0)
        z2,d2,_,_=orb(c,2*p); z3,d3,_,_=orb(c,3*p); c=c-(z3-z2)/(d3-d2)
    z1,_,_,_=orb(c,p); z2,_,_,_=orb(c,2*p); z3,_,_,_=orb(c,3*p)
    good=(np.abs(z3-z2)<1e-6)&(np.abs(z2-z1)>1e-12)&np.isfinite(c)
    R=np.abs(c-a)/r
    full=int(sum((1 if k==1 else 0) for k in [1])) 
    print(f"p={p:2d} centers(Im>=0)={len(sep):5d} primitive={prim.sum():5d} tip ok={good.sum():5d}  tip/r: min {R[good].min():.3f} max {R[good].max():.3f} at {a[good][R[good].argmax()]:.6f} | root/r max {np.nanmax(rd):.3f} | min 2r|B'| {np.nanmin(2*minder):.3f}  [{time.time()-t0:.0f}s]",flush=True)

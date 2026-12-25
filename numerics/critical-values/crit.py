import numpy as np,time
np.seterr(all='ignore')
rng=np.random.default_rng(1)
def ev(z,c,p):
    w=z.copy(); wz=np.ones_like(z); wzz=np.zeros_like(z); wc=np.zeros_like(z); wzc=np.zeros_like(z)
    for _ in range(p):
        wzz=2*(wz*wz+w*wzz); wzc=2*(wc*wz+w*wzc); wz=2*w*wz; wc=2*w*wc+1; w=w*w+c
    return w,wz,wzz,wc,wzc
def G(z,c,p):
    w,wz,wzz,wc,wzc=ev(z,c,p)
    return w-z, (wzc*(1-wz)+wzz*wc), wz   # mu' *(1-mu)
for p in range(3,11):
    t=time.time(); N=60000 if p<8 else 400000
    c=rng.uniform(-2.2,.8,N)+1j*rng.uniform(-1.4,1.4,N); z=rng.uniform(-2,2,N)+1j*rng.uniform(-1.5,1.5,N)
    # start on cycle-ish: random backward orbit
    for _ in range(25): z=np.sqrt(z-c)*rng.choice([-1,1],N)
    h=1e-7
    for k in range(60):
        e,g,m=G(z,c,p); ez,gz,_=G(z+h,c,p); ec,gc,_=G(z,c+h,p)
        a=(ez-e)/h;b=(ec-e)/h;d=(gz-g)/h;f=(gc-g)/h;det=a*f-b*d
        dz=(e*f-b*g)/det; dc=(a*g-d*e)/det
        q=np.minimum(1,.3/np.maximum(np.abs(dz),np.abs(dc))); z=z-q*dz;c=c-q*dc
    e,g,m=G(z,c,p); ok=(np.abs(dz)+np.abs(dc)<1e-8)&(np.abs(e)<1e-7)&np.isfinite(m)&(np.abs(m-1)>1e-3)
    w=z.copy(); 
    for q in range(1,p):
        w=w*w+c
        if p%q==0: ok&=np.abs(w-z)>1e-5
    pts=np.unique(np.round(np.c_[c[ok].real,c[ok].imag,m[ok].real,m[ok].imag],4),axis=0)
    mm=np.sort(np.hypot(pts[:,2],pts[:,3]))
    print(p,'found',len(pts),'smallest |crit value|',mm[:4],'%.1fs'%(time.time()-t),flush=True)

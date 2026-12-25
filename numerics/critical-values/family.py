import numpy as np,time
np.seterr(all='ignore')
rng=np.random.default_rng(3)
def ev(z,c,p):
    w=z.copy(); wz=np.ones_like(z); wzz=np.zeros_like(z); wc=np.zeros_like(z); wzc=np.zeros_like(z)
    for _ in range(p):
        wzz=2*(wz*wz+w*wzz); wzc=2*(wc*wz+w*wzc); wz=2*w*wz; wc=2*w*wc+1; w=w*w+c
    return w,wz,wzz,wc,wzc
def newt(z,c,mu,p,k=8):
    for _ in range(k):
        w,wz,wzz,wc,wzc=ev(z,c,p); a=wz-1;e=w-z;g=wz-mu;det=a*wzc-wc*wzz
        z=z-(e*wzc-wc*g)/det; c=c-(a*g-wzz*e)/det
    return z,c
def chart(c0,p,xi):
    c=np.repeat(np.atleast_1d(c0)[:,None],len(xi),1).astype(complex); z=np.zeros_like(c)
    for r in np.linspace(.04,1,30): z,c=newt(z,c,r*xi,p,5)
    w,wz,wzz,wc,wzc=ev(z,c,p); return c,1/(wzc-wzz*wc/(wz-1)),np.abs(wz-xi)
def centre(x,p,k=50):
    for _ in range(k):
        w=x.copy(); d=np.ones_like(x)
        for _ in range(p-1): d=2*w*d+1; w=w*w+x
        st=w/d; x=x-st
    return x,np.abs(st)
def exact(x,p):
    ok=np.isfinite(x); w=np.zeros_like(x); s=[]
    for q in range(1,p):
        w=w*w+x
        if p%q==0: ok&=np.abs(w)>1e-9
    return ok
n=64; th=(np.arange(n)+.5)*2*np.pi/n; xi=np.exp(1j*th); 
def stat(c0,p,tag):
    C,dC,er=chart(c0,p,xi); C=C[0];dC=dC[0]
    s=np.abs(xi-1)>=.5
    R=np.abs(dC).max(); seeds=(C[None,:]+dC[None,:]*rng.uniform(0,25,(60,n))*np.exp(2j*np.pi*rng.random((60,n)))).ravel()
    x,st=centre(seeds,p); ok=(st<1e-11*1)&exact(x,p)&(np.abs(x-c0)<200*R)&(np.abs(x-c0)>1e-3*R); x=x[ok]
    if len(x)==0: print(tag,p,'no neighbours');return
    key=np.round(x/(R*1e-3)); _,ii=np.unique(key,return_index=True); x=x[ii][:1500]
    D,dD,er2=chart(x,p,xi); good=np.isfinite(D).all(1)&(er2.max(1)<1e-6)
    O=D[good][:,s].ravel(); 
    # near neighbours could be H itself reached twice
    o=D[good]; o=o[np.abs(o-C[None,:]).max(1)>1e-3*R]; O=o[:,s].ravel()
    m=(np.abs(C[s][:,None]-O[None,:]).min(1)/np.abs(dC[s])).min()
    sd=np.abs((np.roll(dC,-1)-np.roll(dC,1))/(4*np.pi/n)/dC)[s].max()
    print(f'{tag:12s} period {p:4d} |psi\'|~{np.median(np.abs(dC)):.2e} chart err {er.max():.0e} neighbours {len(o):4d} min sep/|psi\'| {m:.3f}  max|psi\'\'/psi\'| {sd:.3f}',flush=True)
def sat(c0,p,k,q):
    # centre of k/q satellite of H(c0,p)
    x=np.exp(2j*np.pi*k/q); C,dC,_=chart(c0,p,np.array([x])); 
    g=C[0,0]+dC[0,0]*x*np.linspace(.3,1.6,27)/q**2
    y,st=centre(g,p*q); ok=(st<1e-11)&exact(y,p*q); y=y[ok]; i=np.abs(y-C[0,0]).argmin(); return y[i]
t0=time.time()
for k,q in [(1,3),(1,4),(1,6),(1,10),(1,16),(1,25),(1,40),(2,5),(3,8),(5,13),(8,21),(13,34),(21,55),(34,89),(55,144)]:
    a=sat(0j,1,k,q); 
    if q>3: stat(a,q,f'{k}/{q}')
    if q<=60: b=sat(a,q,1,2); stat(b,2*q,f'{k}/{q}*1/2')
    if q<=34: b=sat(a,q,1,3); stat(b,3*q,f'{k}/{q}*1/3')
    if time.time()-t0>400: break
c=0j;p=1
for j in range(7):
    c=sat(c,p,1,2);p*=2
    if j>0: stat(c,p,'doubling')

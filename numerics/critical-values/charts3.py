import numpy as np, sys, time
np.seterr(all='ignore')
def ev(z,c,p):
    w=z.copy(); wz=np.ones_like(z); wzz=np.zeros_like(z); wc=np.zeros_like(z); wzc=np.zeros_like(z)
    for _ in range(p):
        wzz=2*(wz*wz+w*wzz); wzc=2*(wc*wz+w*wzc); wz=2*w*wz; wc=2*w*wc+1; w=w*w+c
    return w,wz,wzz,wc,wzc
def centers(p):
    from math import gcd
    rng=np.random.default_rng(0); want={10:495,11:1023,12:2010}
    found=np.array([],complex); 
    for rnd in range(60):
        n=200000; x=np.exp(2j*np.pi*rng.random(n))
        # sample near dM: random c in box, keep escape time moderately large
        x=rng.uniform(-2.05,.5,n)+1j*rng.uniform(-1.2,1.2,n); w=x.copy()
        for _ in range(5): w=w*w+x
        x=x[np.abs(w)<4]
        for k in range(60):
            w=x.copy(); d=np.ones_like(x)
            for _ in range(p-1): d=2*w*d+1; w=w*w+x
            st=w/d; x=x-st
        w=x.copy()
        ok=np.abs(st)<1e-12
        for q in range(1,p):
            if p%q==0: ok&=np.abs(w)>1e-7
            w=w*w+x
        x=x[ok]; allx=np.r_[found,x]; key=np.round(allx*1e8); _,ii=np.unique(key.real+1e10*key.imag,return_index=True); a=allx[ii]
        a=a[np.lexsort((a.imag,a.real))]
        keep=np.ones(len(a),bool)
        for g in range(1,6):
            keep[g:]&=~(np.abs(a[g:]-a[:-g])<1e-7)
        found=a[keep]
        if len(found)>=want.get(p,0) and p in want: break
        if p not in want and rnd>1: break
    return found,rnd
nth=96
for p in map(int,sys.argv[1:]):
    t0=time.time(); c0,it=centers(p); H=len(c0)
    best=1e9; th=np.linspace(0,2*np.pi,nth,endpoint=False)+np.pi/nth
    xi=np.exp(1j*th); C=np.empty((H,nth),complex); dC=C.copy(); res=0
    MU=np.broadcast_to(xi,(H,nth))
    z=np.zeros((H,nth),complex); c=np.repeat(c0[:,None],nth,1)
    for r in np.concatenate([np.linspace(.02,.9,45),np.linspace(.91,1,12)]):
        for k in range(6):
            w,wz,wzz,wc,wzc=ev(z,c,p)
            a=wz-1;b=wc;e=w-z;d2=wzz;f=wzc;g=wz-r*MU
            det=a*f-b*d2
            z=z-(e*f-b*g)/det; c=c-(a*g-d2*e)/det
    w,wz,wzz,wc,wzc=ev(z,c,p); res=max(np.nanmax(abs(w-z)),np.nanmax(abs(wz-MU)))
    bad=~np.isfinite(c).all(1)|(np.nanmax(np.abs(wz-MU),1)>1e-6)|(np.nanmax(np.abs(c-c0[:,None]),1)>.8); print(p,"centres",H,"failed continuation",bad.sum(),c0[bad][:3]); g=~bad; c=c[g];z=z[g];wz=wz[g];wzz=wzz[g];wc=wc[g];wzc=wzc[g];c0=c0[g];H=len(c0)
    # c'(mu): from dF: a dz+ b dc=0 ; d2 dz + f dc = dmu
    a=wz-1; dc=1/(wzc-wzz*wc/a)
    # log-derivative of psi' along circle -> |psi''/psi'|
    out=[]
    for delta in (1.0,0.5,0.25):
        s=np.abs(xi-1)>=delta
        r2=np.abs((np.roll(dc,-1,1)-np.roll(dc,1,1))/(2*(2*np.pi/nth))/dc)[:,s].max()
        A=c[:,s]; dA=np.abs(dc[:,s]); m=1e9
        fl=A.ravel(); idx=np.repeat(np.arange(H),s.sum())
        for h in range(H):
            if H==1: break
            o=fl[idx!=h]; D=np.abs(A[h][:,None]-o[None,:])
            v=(D.min(1)/dA[h]); k=v.argmin(); u=o[D[k].argmin()]; u0=idx[idx!=h][D[k].argmin()]
            if v[k]<m: m=v[k]; info=(c0[h].round(6),c0[u0].round(6),th[s][k].round(2))
        out.append((delta,round(float(r2),3),round(float(m),3),info))
    print(p,H,'res %.1e'%res,'min|c\'|/.. ',out,'%.1fs'%(time.time()-t0),flush=True)

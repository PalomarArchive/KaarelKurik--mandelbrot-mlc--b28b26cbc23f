import numpy as np, sys, time
src=open("primitive.py").read().split("tot=[]")[0]; exec(src)
np.seterr(all='ignore')
def bulb(t): m=np.exp(2j*np.pi*t); return m/2-m*m/4
T=[('cusp 1/4',.25+0j,.12,40),('root 1/2',-.75+0j,.12,30),('root 1/3',bulb(1/3),.1,30),('root 1/5',bulb(1/5),.05,36),('root 1/8',bulb(1/8),.03,40),
 ('root 1/12',bulb(1/12),.012,44),('root 1/16',bulb(1/16),.008,50),('root 2/5',bulb(2/5),.05,36),('Feigenbaum',-1.401155189+0j,.02,40),('golden Siegel',bulb((5**.5-1)/2),.02,40),('root 1/2 of 2',-1.25+0j,.05,36)]
name,c0,delta,P=T[int(sys.argv[1])]; rng=np.random.default_rng(7); t0=time.time()
allR=[];alla=[];allp=[];bad=0;amb=0
for p in range(3,P+1):
    if time.time()-t0>50: P=p-1; break
    rad=delta*rng.random(12000); c=c0+rad*np.exp(2j*np.pi*rng.random(12000))
    for _ in range(60):
        z,d,_,_=orb(c,p); st=z/d; m=np.abs(st); st=np.where(m>.03*delta,.03*delta*st/m,st); c=c-st
    z,d,_,_=orb(c,p); c=c[np.isfinite(c)&(np.abs(z/d)<1e-14)&(np.abs(c-c0)<delta)]
    for q in range(1,p):
        if p%q==0 and c.size: z,d,_,_=orb(c,q); c=c[np.abs(z/d)>1e-10]
    if not c.size: continue
    _,i=np.unique(np.round(c.real,11)+1j*np.round(np.abs(c.imag),11),return_index=True); a=c[i]
    z,d,L,dL=orb(a,p); r=1/(2*np.abs(L*d)); k=np.isfinite(r)&(r>1e-10); a=a[k]; r=r[k]
    if not a.size: continue
    sep,_=is_primitive(a,p,r); amb+=((sep>.05)&(sep<.6)).sum()+(~np.isfinite(sep)).sum(); k=sep>.3; a=a[k]; r=r[k]
    if not a.size: continue
    c=a.copy()
    for t in np.linspace(0,-2,121)[1:]:
        for _ in range(6): z,d,L,dL=orb(c,p); c=c-(L*z-t)/(dL*z+L*d)
    b=c.copy()
    for _ in range(300):   # damped Newton to the tip
        z2,d2,_,_=orb(c,2*p); z3,d3,_,_=orb(c,3*p); s=(z3-z2)/(d3-d2); m=np.abs(s); s=np.where(m>r/50,s/m*r/50,s); c=c-s
    z1,_,L,_=orb(c,p); g=np.isfinite(c)&(m<1e-3*r)&(np.abs(orb(c,2*p)[0]-z1)*np.abs(L)>.1); bad+=(~g).sum()
    R=np.abs(c-a)/r; allR+=list(R[g]); alla+=list(a[g]); allp+=[p]*g.sum()
R=np.array(allR); 
if R.size:
    j=R.argmax(); near=np.abs(np.array(alla)-c0)
    print(f"{name:14s} copies={R.size:5d} (within delta/4: {(near<delta/4).sum():4d}) periods<= {P} unresolved={bad} ambiguous={amb} | tip/r median {np.median(R):.3f} max {R[j]:.3f} at p={allp[j]} a={alla[j]:.6f} | [{time.time()-t0:.0f}s]")
else: print(name,"none")

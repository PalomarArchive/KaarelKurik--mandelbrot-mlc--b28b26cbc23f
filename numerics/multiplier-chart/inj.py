import numpy as np, cmath, math, sys, time
from math import gcd,pi
def ev(z,c,p):
    # returns F,Fz,Fc,Fzz,Fzc
    w=z;wz=1;wc=0;wzz=0;wzc=0
    for _ in range(p):
        wzz=2*(wz*wz+w*wzz); wzc=2*(wc*wz+w*wzc); wz=2*w*wz; wc=2*w*wc+1; w=w*w+c
    return w,wz,wc,wzz,wzc
def newt(z,c,p,mu,it=30):
    for _ in range(it):
        F,Fz,Fc,Fzz,Fzc=ev(z,c,p)
        a,b=F-z,Fz-mu
        A,B,C,D=Fz-1,Fc,Fzz,Fzc
        d=A*D-B*C
        if d==0 or not cmath.isfinite(d): return None
        dz=(a*D-B*b)/d; dc=(A*b-C*a)/d
        z-=dz;c-=dc
        if abs(dz)<1e-13*(1+abs(z)) and abs(dc)<1e-15*(1+abs(c)): return z,c
        if abs(z)>10 or abs(c)>5: return None
    return (z,c) if abs(dc)<1e-12 else None
def follow(z,c,p,path,mu0,h0):
    # path: list of mus; adaptive subdivision with tangent-free predictor
    mu=mu0
    for t in path:
        stack=[t]
        while stack:
            t1=stack[-1]
            # tangent predictor
            F,Fz,Fc,Fzz,Fzc=ev(z,c,p); A,B,C,D=Fz-1,Fc,Fzz,Fzc; d=A*D-B*C
            dm=t1-mu; dz=-B*dm/d; dc=A*dm/d
            r=newt(z+dz,c+dc,p,t1,8)
            ok=r is not None and abs(r[1]-c-dc)<0.15*abs(dc)+1e-15 and abs(r[0]-z-dz)<0.3*abs(dz)+1e-13
            if ok: z,c=r;mu=t1;stack.pop()
            else:
                if abs(dm)<1e-7: return None
                stack.append((mu+t1)/2)
    return z,c
def center(p,c):
    for _ in range(80):
        w=0;d=0
        for _ in range(p): d=2*w*d+1; w=w*w+c
        s=w/d; c-=s
        if abs(s)<1e-16: break
    return c
def simple(c):
    n=len(c); a=c; b=np.roll(c,-1)
    x=lambda u,v:(np.conj(u)*v).imag
    A=a[:,None];B=b[:,None];C=a[None,:];D=b[None,:]
    s=(x(B-A,C-A)*x(B-A,D-A)<0)&(x(D-C,A-C)*x(D-C,B-C)<0)
    return not s.any()
def turning(c):
    e=np.roll(c,-1)-c; return round(np.angle(np.roll(e,-1)/e).sum()/(2*pi))
def test(p,cc,rhos,n=160):
    z,c=0j,cc; best=0;mu=0j
    out=None
    rs=[r for r in rhos]
    # go to 1-rho (from 0 along real axis) ; for rho>1 go to negative reals
    for r in rs:
        s=follow(z,c,p,[1-r+0j],mu,.1)
        if s is None: return best,'lost'
        z,c=s;mu=1-r+0j
        pts=[];zz,c1=z,c;m=mu;fail=False
        for k in range(n):
            pts.append(c1)
            m2=1-r*cmath.exp(2j*pi*(k+1)/n)
            s=follow(zz,c1,p,[m2],m,.1)
            if s is None: fail=True;break
            zz,c1=s;m=m2
        if fail: return best,'loopfail'
        if abs(c1-c)>1e-6*abs(pts[n//2]-c): return best,'monodromy'
        P=np.array(pts); 
        if turning(P)!=1: return best,'turn%d'%turning(P)
        if not simple(P): return best,'cross'
        best=r
    return best,'end'

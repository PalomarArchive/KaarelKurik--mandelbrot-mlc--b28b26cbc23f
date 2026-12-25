# test: is b_l(u_{q-l}) - tau really O(1/l), while chart positions converge slowly?
import sys, gmpy2, math
from gmpy2 import mpc, mpfr
gmpy2.get_context().precision=260
k=int(sys.argv[1]); n=k; pi=gmpy2.const_pi()
def e(x): return gmpy2.exp(mpc(0,2*pi*x))
def ev(z,c):
    dz,dc,dzz,dzc=mpc(1),mpc(0),mpc(0),mpc(0)
    for _ in range(n):
        dzz=2*(dz*dz+z*dzz); dzc=2*(dc*dz+z*dzc); dc=2*z*dc+1; dz=2*z*dz; z=z*z+c
    return z,dz,dc,dzz,dzc
def nw(z,c,m):
    for it in range(40):
        w,dz,dc,dzz,dzc=ev(z,c); F1=w-z;F2=dz-m; a,b,cc,d=dz-1,dc,dzz,dzc; D=a*d-b*cc
        z1=(F1*d-b*F2)/D; c1=(a*F2-cc*F1)/D; z-=z1;c-=c1
        if abs(z1)+abs(c1)<1e-60: return z,c
    raise SystemExit("newton fail")
xi=e(mpfr(1)/k); c=xi/2-xi*xi/4+xi*(1-xi)/2/(k*k)
for _ in range(200):
    z=mpc(0);d=mpc(0)
    for _ in range(n): d=2*z*d+1; z=z*z+c
    c-=z/d
    if abs(z/d)<1e-60: break
z=mpc(0); mu=mpc(0)
def go(z,c,mu,target):
    # move mu to target in steps small against |mu-1|
    while abs(mu-target)>0:
        st=abs(mu-1)*mpfr('0.03'); D=target-mu
        mu=target if abs(D)<=st else mu+D*st/abs(D)
        z,c=nw(z,c,mu)
    return z,c,mu
# Gauss-Legendre
import numpy as np
X,Wt=np.polynomial.legendre.leggauss(40)
def Fd(z,c):
    d=mpc(1)
    for _ in range(n): d=2*z*d; z=z*z+c
    return z,d
print("k q tau | l: |x+1/2| , |b_l(u_{q-l})-tau| , l*err")
for q in [40,80,160,320,640]:
    for tau in [mpc(0),mpc(1,1)]:
        T=q+tau; z,c,mu=go(z,c,mu,gmpy2.exp(2*pi*mpc(0,1)/T))
        w=mpc(0); orb={}
        for j in range(q+1):
            orb[j]=(w,w*w+c)   # u_j, and next phase
            # u_{j,h}, h=1: z_{jn+1}=f(u_j)
            for _ in range(n): w=w*w+c
        out=[]
        for l in [5,10,20,40]:
            if l*4>q: continue
            a=orb[l][0]; b=orb[q-l][0]; el=orb[l][1]-orb[l][0]
            s=mpc(0)
            for x,wt in zip(X,Wt):
                zz=a+(b-a)*(1+mpfr(float(x)))/2; Fz,d=Fd(zz,c)
                s+=mpfr(float(wt))/2*(b-a)*(d+1)/(2*(Fz-zz))
            err=abs(-s-2*l-tau); out.append(f"{l}: {float(abs((b-a)/el+mpfr(1)/2)):.3f}, {float(err):.2e}, {float(err*l):.3f}")
        print(k,q,complex(tau),"|","  ; ".join(out),flush=True)

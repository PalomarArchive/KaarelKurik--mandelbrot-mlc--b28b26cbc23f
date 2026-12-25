import sys, gmpy2, time
from gmpy2 import mpc, mpfr
from fractions import Fraction
nu,k,q,dmax=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
which=sys.argv[5] if len(sys.argv)>5 else 'gamma'
import os
n1,k1=map(int,os.environ['PAR'].split('/'))
n=k*k1
bits=int(n*q*dmax)+120
gmpy2.get_context().precision=bits
pi=gmpy2.const_pi()
def e(x): return gmpy2.exp(mpc(0,2*pi*x))
# characteristic angles of nu/k bulb of main cardioid
def rot(nu,k):
    # angles of rotation set with rot number nu/k: th = sum over digits
    M=2**k-1
    best=None
    for a in range(1,M):
        orb=[a*2**i%M for i in range(k)]
        if len(set(orb))<k: continue
        s=sorted(orb); idx=s.index(a)
        if all(s[(s.index(x)+nu)%k]==2*x%M for x in s):
            gaps=[((s[(i+1)%k]-s[i])%M,s[i],s[(i+1)%k]) for i in range(k)]
            return min(gaps)[1:]
A1,B1=rot(n1,k1); a0,b0=rot(nu,k)
def tun(x):
    v=0
    for ch in format(x,'0%db'%k): v=(v<<k1)|(B1 if ch=='1' else A1)
    return v
A,B=tun(a0),tun(b0)
def word(ws):
    v=0
    for w in ws: v=(v<<n)|w
    return v
if which=='gamma': num=word([A]*(q-1)+[B]); den=2**(n*q)-1
elif which=='gamma2': num=word([A]*(q-2)+[B,A]); den=2**(n*q)-1
else: num=A; den=2**n-1
# root of S: solve f^n(z)=z, mult = m by continuation from center
def ev(z,c):
    # returns f^n(z), d/dz, d/dc, d2/dz2, d2/dzdc
    dz,dc,dzz,dzc=mpc(1),mpc(0),mpc(0),mpc(0)
    for _ in range(n):
        dzz=2*(dz*dz+z*dzz); dzc=2*(dc*dz+z*dzc)
        dc=2*z*dc+1; dz=2*z*dz; z=z*z+c
    return z,dz,dc,dzz,dzc
def newton2(z,c,m):
    for _ in range(60):
        w,dz,dc,dzz,dzc=ev(z,c)
        F1=w-z; F2=dz-m
        a,b,cc,d=dz-1,dc,dzz,dzc
        D=a*d-b*cc
        z1=(F1*d-b*F2)/D; c1=(a*F2-cc*F1)/D
        z-=z1; c-=c1
        if abs(z1)+abs(c1)<mpfr(2)**(-bits//2): break
    return z,c
save=bits
gmpy2.get_context().precision=200; bits=200
N0=n
def center(c,per):
    for _ in range(300):
        z=mpc(0);d=mpc(0)
        for _ in range(per): d=2*z*d+1; z=z*z+c
        st=z/d; c-=st
        if abs(st)<1e-50: break
    return c
x1=e(mpfr(n1)/k1); c=center(x1/2-x1*x1/4+x1*(1-x1)/2/(k1*k1),k1)
n=k1; z=mpc(0); cp=c
for i in range(1,401): z,c=newton2(z,c,mpfr(i)/400*e(mpfr(nu)/k))
croot=c
# outward: derivative of psi_{H1} at root
z2,c2=newton2(z,c,mpfr('0.999')*e(mpfr(nu)/k)); dpsi=(c-c2)/mpfr('0.001')
n=N0; c=center(croot+dpsi/(k*k),n)
print('centers',complex(cp),complex(c),'offset*k^2/|dpsi|',float(abs(c-croot)*k*k/abs(dpsi)))
z=mpc(0); cc=c
S=200
for i in range(1,S+1): z,c=newton2(z,c,mpfr(i)/S*e(mpfr(1)/q))
cS,zS=c,z
print("center",complex(cc),"dist to 1/k root*k^2",float(abs(cc-croot))*k*k,"root S",complex(cS))
bits=save; gmpy2.get_context().precision=bits
# trace ray
sub=4
pts=[]
c=None
x=0.0
c=gmpy2.exp(mpfr(2)**(1-mpfr(x)))*e(mpfr(num)/den)
i=0
two=mpfr(2)
tot=int((n*q*dmax)*sub)
if which=='th0': tot=int((n*q*1.5)*sub)
t0=time.time()
for i in range(tot+1):
    x=mpfr(i)/sub
    N=max(0,int(gmpy2.ceil(x))+5)
    # working precision grows with depth
    gmpy2.get_context().precision=min(bits,int(x)+110) if x>0 else 110
    ang=(num*pow(2,N,den))%den
    tgt=gmpy2.exp(two**(N+1-x))*e(mpfr(ang)/den)
    for it in range(12):
        z=c; d=mpc(1)
        for _ in range(N): d=2*z*d+1; z=z*z+c
        s=gmpy2.log(z/tgt)*z/d; c-=s
        if abs(s)<1e-25: break
    else: bad=globals().get("bad",0)+1
    if i%(sub*n//2 or 1)==0 or i==tot: pts.append((float(x)/n,c))
gmpy2.get_context().precision=160
# T by continuation of cycle from root of S
pts=[(d,mpc(c)) for d,c in pts]
def cyc(z,c):
    for _ in range(60):
        w=z;dz=mpc(1)
        for _ in range(n): dz=2*w*dz; w=w*w+c
        s=(w-z)/(dz-1); z-=s
        if abs(s)<1e-40: break
    return z,dz
z=zS; c=cS; res=[]
lo=mpfr(1)/q
for j,(d,ct) in enumerate(reversed(pts)):
    if d<max(1.0,q-6): break
    st=400 if j==0 else 20
    c0=c
    for r in range(1,st+1):
        c=c0+(ct-c0)*r/st; z,m=cyc(z,c)
    T=mpc(0,2*pi)/gmpy2.log(m)
    res.append((d,complex(T)))
res.reverse()
sel=[(d,T) for d,T in res if d>=q-4-1e-9]
if which!='th0':
    mx=max(sel,key=lambda t:abs(t[1]-q))
    print(f"nu/k={nu}/{k} q={q} {which}: T(q-4)={sel[0][1]:.3f}  max|T-q|={abs(mx[1]-q):.3f} at d={mx[0]:.1f} (d/q={mx[0]/q:.2f}); ImT in [{min(t.imag for _,t in sel):.3f},{max(t.imag for _,t in sel):.3f}]; q^1/4={q**.25:.2f}; last T={sel[-1][1]:.3f}  time {time.time()-t0:.0f}s")
else:
    print(f"th0 nu/k={nu}/{k}: "+", ".join(f"d={d:.1f}:T-d={T-d:.2f}" for d,T in res[::max(1,len(res)//8)]))
if len(sys.argv)>6: print([(round(d/q,2),f"{T-q:.2f}") for d,T in sel])
if which!="th0": s2=[t for t in sel if t[0]>=q]; m2=max(s2,key=lambda t:abs(t[1]-q)); print(f"   for d>=q: max|T-q|={abs(m2[1]-q):.3f} at d/q={m2[0]/q:.2f}")
print("nonconverged steps:",globals().get("bad",0))

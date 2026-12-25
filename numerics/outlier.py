import mpmath as mp
mp.mp.dps=60
def orb(c,p):
    z=mp.mpc(0);d=mp.mpc(0);L=mp.mpc(1);dL=mp.mpc(0)
    for k in range(p):
        d=2*z*d+1; z=z*z+c
        if k<p-1: dL=dL*2*z+L*2*d; L=L*2*z
    return z,d,L,dL
p=20; a=mp.mpc('0.2769361789604956','-0.007307344186593264')
for _ in range(60): z,d,_,_=orb(a,p); a-=z/d
z,d,L,dL=orb(a,p); r=1/(2*abs(L*d)); print("center",mp.nstr(a,20),"|f^p(0)|",mp.nstr(abs(z),3),"r",mp.nstr(r,8))
for n in (200,800):      # two step sizes: the path must agree
    c=a
    for k in range(1,n+1):
        t=mp.mpf(-2)*k/n
        for _ in range(8): z,d,L,dL=orb(c,p); c-=(L*z-t)/(dL*z+L*d)
    print("steps",n,"B=-2 at |c-a|/r =",mp.nstr(abs(c-a)/r,10))
b=c
def tipres(c): 
    z2,d2,_,_=orb(c,2*p); z3,d3,_,_=orb(c,3*p); return z3-z2,d3-d2
c=b; print("plain Newton from B=-2:")
for k in range(12):
    F,dF=tipres(c); c-=F/dF; print("  ",k,mp.nstr(abs(c-a)/r,10),mp.nstr(abs(F),3))
# damped: only accept steps <= 0.05 r
c=b
for k in range(4000):
    F,dF=tipres(c); s=F/dF
    if abs(s)>r/50: s*=r/50/abs(s)
    c-=s
    if abs(s)<mp.mpf(10)**-45: break
z1=orb(c,p)[0]; F,_=tipres(c); L=orb(c,p)[2]
print("damped Newton: |c-a|/r",mp.nstr(abs(c-a)/r,10),"residual",mp.nstr(abs(F),3),"B at tip",mp.nstr(L*z1,10),"iters",k)

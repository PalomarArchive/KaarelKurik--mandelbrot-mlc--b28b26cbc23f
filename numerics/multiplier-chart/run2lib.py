from inj import *
def sat(cc,n,a,q):
    xi=cmath.exp(2j*pi*a/q)
    # radial path to 0.0->xi
    s=follow(0j,cc,n,[xi*k/20 for k in range(1,21)],0j,.1)
    if s is None: return None
    z,c=s; F,Fz,Fc,Fzz,Fzc=ev(z,c,n); d=(Fz-1)*Fzc-Fc*Fzz; dp=(Fz-1)/d
    sh=xi*dp/q**2; c2=center(n*q,c+sh)
    return (c2,abs(sh)) if abs(c2-c)<4*abs(sh) else None

# PieceQc (PartB-blueprint.md, section 6) as stated: counterexample, k = 1, r = 2, O = O' = ball(0,2).
# phi_0(w)=phi'_0(w)=1/w ; phi_1(w)=lam(w+t/w), t<1/4 ; phi'_1(w)=w/4.
import numpy as np
r=2.; lam=.21; th=np.linspace(0,2*np.pi,4001); e=np.exp(1j*th)
def diam(z): z=z[::20]; return abs(z[:,None]-z[None,:]).max()
for t in (.2,.24,.249,.2499,.24999):
    f=lambda w: lam*(w+t/w)
    big=diam(f(e)); outer=max(abs(f(s*e)).max() for s in np.linspace(.5001,2,60))
    inj=t<1/r**2                       # f(w)=f(w') iff w=w' or ww'=t ; |ww'|>1/4>t
    a,b=lam*(1/r+t*r),lam*(1/r-t*r)    # semi-axes of the filled hole f(|w|=1/2)
    # some H exists: on the hole the inverse of w -> lam(w + t r^2 conj w), dilatation (a/b); f on |w|=1/2 agrees:
    err=abs(f(.5*e)-lam*(.5*e+t*r*r*np.conj(.5*e))).max()
    # any H: quadrilateral |arg w|<pi/4 and opposite arc: modulus 1 in the disc, width <= pi a b/(sqrt2 a)^2 in the ellipse
    print(f"t={t}: big {big:.3f}>=.5  sup|phi_1| {outer:.3f}<=.5  inj {inj}  bdry err {err:.1e}  K_of_H {a/b:.1f}  every K >= {2*a/(np.pi*b):.1f}")

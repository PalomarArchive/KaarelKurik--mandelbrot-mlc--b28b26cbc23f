from run2lib import *
for n,c in ((3,-1.7548776662466927+0j),(3,-0.12256116687665361+0.7448617666197442j),(1,0j)): print('primitive control',n,test(n,c,[.05,.2,.5],96))
def psi1(cc,p): # mean of psi' at 1 by Cauchy on circle r=.5
    r=.5;s=follow(0j,cc,p,[1-r+0j],0j,.1);z,c=s;m=1-r+0j;S=0;N=128
    for k in range(N):
        S+=c*cmath.exp(-2j*pi*k/N)*(-1); m2=1-r*cmath.exp(2j*pi*(k+1)/N); z,c=follow(z,c,p,[m2],m,.1);m=m2
    return S/(N*r)
for ch in ([(1,3)],[(3,40)],[(1,2),(1,3),(2,7)]):
    n=1;c=0j
    for a,q in ch:
        xi=cmath.exp(2j*pi*a/q);z,cr=follow(0j,c,n,[xi*k/20 for k in range(1,21)],0j,.1)
        F,Fz,Fc,Fzz,Fzc=ev(z,cr,n);d=(Fz-1)*Fzc-Fc*Fzz;dp=(Fz-1)/d
        c=sat(c,n,a,q)[0];n*=q
    print(ch,psi1(c,n),-xi*dp/q**2)

# checks of numbers in DL-waves.md, DL-bridge.md, DL-depth.md (exact unless marked float)
from fractions import Fraction as F
from math import gcd, sqrt, pi
def star(r,q):  # angles of the alpha-fixed point of rotation number r/q
    w=[1 if (k*r)%q>=q-r else 0 for k in range(q)]
    return sorted(F(int(''.join(map(str,w[k:]+w[:k])),2),2**q-1) for k in range(q))
def ins(x,a,b): return 0<(x-a)%1<(b-a)%1
def sec(st,x):
    for i in range(len(st)):
        if ins(x,st[i],st[(i+1)%len(st)]): return st[i],st[(i+1)%len(st)]
n=0
for q in range(2,13):
    for r in range(1,q):
        if gcd(r,q)>1: continue
        st=star(r,q); n+=1
        a,b=sec(st,F(1,2))                 # sector at a_0 with angle 1/2
        lo,hi=(b+F(1,2))%1-1,(a+F(1,2))%1  # minus of its complement side: limb at -a_0 that contains 0
        # -a_0 star = st+1/2; the sector containing 0 is (a+1/2, b+1/2)
        lo,hi=(a+F(1,2))-1,(b+F(1,2))-1
        assert lo<0<hi and not any(lo<((x+F(1,2)+F(1,2))%1-F(1,2))<hi for x in st)
        for t in range(0,2*q+2):
            assert min(-lo,hi)/2**t>=F(1,2**(t+q+1))        # (2.3)
        s0=q
        while s0<3*q+5: s0+=q
        assert s0<=4*q+4 and s0<=10*q
        assert F(6,2**s0)<F(1,2**(2*q+1+q+1)) and F(6,2**s0)<min(-lo,hi)/2**(2*q+1)
        # (2.1): sector with 0 at a_0 is the critical one (length > 1/2)
        c=sec(st,F(0)); assert (c[1]-c[0])%1>F(1,2)
        # (2.6): the sector with 1/2 is mapped onto the critical one, and is not critical
        d=sec(st,F(1,2)); assert d!=c and ((2*d[0])%1,(2*d[1])%1)==c
print('(2.1),(2.3),(2.6), s0, position in 6.3: ok for',n,'rotation numbers, q<=12')
for I in [(F(0),F(1)),(F(0),F(1,2)),(F(1,2),F(1))]:
    att={F(0),F(1)} if I==(F(0),F(1)) else {F(0),F(1,2),F(1)}
    X={(0,1):[(F(0),F(1,4)),(F(1,4),F(1,2))],(0,F(1,2)):[(F(0),F(1,8)),(F(1,4),F(3,8))],(F(1,2),1):[(F(5,8),F(3,4)),(F(7,8),F(1))]}[I]
    for a,b in X:
        k=int(4*a-I[0]); assert (4*a-I[0]).denominator==1 and (4*a-k,4*b-k)==I and I[0]<=a<b<=I[1]
        assert not any(a<F(j)/4+x/4<b for j in range(4) for x in att)
print('(2.8): ok')
# Lemma 4 of DL-waves: least C allowed by the inequality for all h in (0,1/2]  (float)
def okC(C,d): return all((1-d)*(1+h)**2<=1+4*h**1.5*sqrt(C)+h*h*C for h in [k/4000 for k in range(1,2001)])
worst=9
for d in [.2499,.2,.1,.05,.01,.003]:
    lo,hi=0,1e4
    for _ in range(60):
        m=(lo+hi)/2
        if okC(m,d): hi=m
        else: lo=m
    worst=min(worst,hi*100*d); print('  delta',d,'least C * 100 delta = %.3f'%(hi*100*d))
assert worst>=1
for b in range(2,40):
    m=4*b*b+4*b
    S=8*2**(2*b*b+1)+4*2**(2*b**3+1)+2**(m+1); S1=S+2**m
    add=8*(48*b*b+52+6*m)+4*(48*b**3+52+6*m)
    assert S1<=2**(5*b**3) and add<S and 100<=2**b**3 and 100*S1<=2**(6*b**3)
print('S, additive terms, 100 S <= 2^(6b^3): ok, b<40; b=2 additive', 8*(48*4+52+6*24)+4*(48*8+52+6*24))
print('Lemma 1: 1+pi/2 =',1+pi/2)
# KL step: p>=12*4^(T+1)/d1^2 => p d1^2/(4*4^(T+1))>=3
for b in (2,3):
    T=4*b*b+157*b+3; 
    d=F(1,10); d1=d*d/(1600*b*b*2**(4*b+4)); p=12*4**(T+1)/d1**2
    assert p*d1**2/(4*4**(T+1))==3
# turn counting of Case 2
for x4 in range(20,4000):
    x=F(x4,4); k=-((-(x+1)/2).__floor__()); assert x+1<=2*k and x>=k+1
print('Case 2 turn count: ok')
# Lemma 3, float, in the half plane: width of ([v-1,x],[x+1,u+1]) at the leaf y-x=1 ; and w(I)
def ellK(k2):
    a,g=1.0,sqrt(1-k2)
    while abs(a-g)>1e-15*a: a,g=(a+g)/2,sqrt(a*g)
    return pi/2/a
def width(a,b,c,d): # paths in H from [a,b] to [c,d]
    l=(b-a)*(d-c)/((c-a)*(d-b))   # cross ratio, in (0,1)
    if l>=1: return 9e9
    return ellK(l)/ellK(1-l)
mx=0
for i in range(1,200):
    L=i/200*0.999; u,v=0.0,L
    om=width(v-1,u,v,u+1)
    # leaf with y=x+1: extremal strip of the family [v-1,x]->[x+1,u+1]; monotone in x: its width bounds s*
    for j in range(1,200):
        x=(v-1)+(u-v+1)*j/200
        mx=max(mx,width(v-1,x,x+1,u+1))
print('largest width of a family [v-1,x] -> [x+1,u+1] in H:',round(mx,4),'(bound for s*: 3)')

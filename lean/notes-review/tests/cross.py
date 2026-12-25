# is "pairwise non-crossing" needed? prune ALL classes with words of length <= L
import sys; L=int(sys.argv[2]); sys.argv=['x',sys.argv[1],'0','1','0']
exec(open('ray.py').read().split("if __name__")[0])
import itertools
S=set(hops)
def ext(w,n):
    yield tuple(w)
    if n:
        for x in [k for k in range(-M,M+1) if k]:
            if not w or w[-1]!=-x: yield from ext(w+[x],n-1)
W=list(ext([],L))
for i in range(M):
    for j in range(M):
        for w in W:
            a=canon((i,w,j))
            if not trivial(a): S.add(a)
P,r=prune(S); bad=sorted((x for x in P if not okay(x)),key=lambda x:len(x[1]))
print(nest,'L',L,'all',len(S),'invariant part',len(P),'rounds',r,'non-aligned',len(bad),bad[:4])

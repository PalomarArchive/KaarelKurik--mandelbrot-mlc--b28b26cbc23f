# Rz.Arms for satellite towers with any number of petals: L, T, P1, P2, e_zero, tested with true external rays.
# Parameter: the centre of the last component of the tower (all rays of the levels <= K land as in the limit).
# Homotopy classes: cuts = vertical half lines upwards from the points pt c k, 1 <= k <= n(K); a path = reduced word in the free group.
import numpy as np, cmath, sys, time
from fractions import Fraction as Fr
PR = 24                                           # a ring starts PR periods deep on the ray
SS = 12                                           # steps on a ray for one doubling of the potential
def rot(p, q):                                    # characteristic angles of the p/q limb, as words
    best = None
    for a in range(1, 2**q-1):
        o = [a*2**i % (2**q-1) for i in range(q)]
        if len(set(o)) < q: continue
        s = sorted(o)
        if all(s[(s.index(x)+p) % q] == 2*x % (2**q-1) for x in o):
            g = [((s[(i+1) % q]-s[i]) % (2**q-1), s[i], s[(i+1) % q]) for i in range(q)]; best = min(g)
    return tuple(format(x, '0%db' % q) for x in best[1:])
def words(T):
    a, b = rot(*T[0])
    if len(T) == 1: return a, b
    return tuple(''.join(b if x == '1' else a for x in w) for w in words(T[1:]))
val = lambda w: Fr(int(w, 2), 2**len(w)-1)
fr = lambda x: x-(x.numerator//x.denominator)
def centre(T):
    c, n = 0j, 1
    for p, q in T:
        mu0 = cmath.exp(2j*cmath.pi*p/q); z = 0j
        for s in np.linspace(0, 1+1/q**2, 400)[1:]:
            mu = mu0*s
            for _ in range(8):                    # Newton: f^n(z) = z, (f^n)'(z) = mu
                x, X, Y, D, Dz, Dc = z, 1, 0, 1, 0, 0
                for _ in range(n): D, Dz, Dc = 2*x*D, 2*(X*D+x*Dz), 2*(Y*D+x*Dc); x, X, Y = x*x+c, 2*x*X, 2*x*Y+1
                M = np.array([[X-1, Y], [Dz, Dc]]); d = np.linalg.solve(M, [x-z, D-mu]); z -= d[0]; c -= d[1]
        n *= q
        for _ in range(60):
            x, Y = 0j, 0
            for _ in range(n): x, Y = x*x+c, 2*x*Y+1
            c -= x/Y
    return c, n
def red(w):
    o = []
    for g in w:
        if o and o[-1] == -g: o.pop()
        else: o.append(g)
    return o
inv = lambda w: [-g for g in reversed(w)]
class Tower:
    def __init__(s, T, per=40):
        s.T = T; s.K = len(T); s.c, _ = centre(T); c = s.c
        s.n = [1]
        for p, q in T: s.n.append(s.n[-1]*q)
        s.w = [None]+[words(T[:k]) for k in range(1, s.K+1)]
        s.t = [None]+[val(w[0]) for w in s.w[1:]]; s.t1 = [None]+[val(w[1]) for w in s.w[1:]]
        s.sh = [None]+[next(i for i in range(s.n[k]) if fr(2**i*s.t[k]) == s.t1[k]) for k in range(1, s.K+1)]
        z = 0j; P = []
        for _ in range(s.n[-1]): z = z*z+c; P.append(z)
        s.P = np.array(P); s.per = abs(P[-1]); o = np.argsort(s.P.real); s.px = s.P.real[o]; s.py = s.P.imag[o]; s.pid = o+1
        s.Z = [None]+[s.rays(k, per) for k in range(1, s.K+1)]
        s.memo = {}
    def far(s, th, u=4.0): w = np.exp(u+2j*np.pi*th); return w-s.c/(2*w)
    def rays(s, k, per):                          # Z[i, m] = ray 2^i t(k) at the potential 4 * 2^(-m/SS)
        n = s.n[k]; th = np.array([float(fr(2**i*s.t[k])) for i in range(n)]); M = SS*(n*per+8); Z = np.empty((n, M), complex)
        for m in range(SS): Z[:, m] = s.far(th, 4*2**(-m/SS))
        for m in range(SS, M):
            v = np.sqrt(np.roll(Z[:, m-SS], -1)-s.c); Z[:, m] = np.where(np.abs(v-Z[:, m-1]) < np.abs(v+Z[:, m-1]), v, -v)
        return Z
    def word(s, V):                               # word of a polygonal path
        x, y = V.real, V.imag; a = np.searchsorted(s.px, x); r = []
        for i in np.nonzero(a[1:] != a[:-1])[0]:
            lo, hi, d = (a[i], a[i+1], 1) if a[i] < a[i+1] else (a[i+1], a[i], -1)
            for k in (range(lo, hi) if d > 0 else range(hi-1, lo-1, -1)):
                if y[i]+(y[i+1]-y[i])*(s.px[k]-x[i])/(x[i+1]-x[i]) > s.py[k]: r.append(d*int(s.pid[k]))
        return r
    def W(s, *V):                                 # word of a chain of pieces, joined by segments
        r = []
        for i, v in enumerate(V):
            if i: r += s.word(np.array([V[i-1][-1], v[0]]))
            r += s.word(v)
        return red(r)
    # --- the names of RzB, RzC: level N, access k in [1, n(N+1)]
    def ray(s, N, k, lev=0): return s.Z[N+1][k-1, SS*lev:]                    # access k, downwards from the potential 4 * 2^-lev
    def acc(s, N, lam):                           # (k, p = pr N lam, e, x) for the access lam of the level N+1
        n = s.n[N+1]; k = (lam-1) % n+1; th = fr(2**(lam-k)*s.t[N+2]); t, t1 = s.t[N+1], s.t1[N+1]; w = (t1-t)/2**n
        if t < th < t+w: return k, k, 1, th-t
        assert t1-w < th < t1; p = (k-1+s.sh[N+1]) % n+1; return k, p, -1, t1-th
    def dd(s, N, lam):                            # the pieces of dd' N lam: up, across, down
        if (N, lam) in s.memo: return s.memo[N, lam]
        n = s.n[N+1]; k, p, e, x = s.acc(N, lam); r = n-k+4; ex = e*x*2**(n+3)
        V = s.far(float(fr(2**r*fr(2**(p-1)*s.t[N+1])))+float(ex)*np.linspace(0, 1, 60+int(200*abs(float(ex)))))
        V = s.pull(V, [s.Z[N+1][(p-1+r-q) % n, SS*q] for q in range(1, r+1)])
        dn = s.ray(N+1, lam, r); s.err = max(getattr(s, 'err', 0), abs(V[-1]-dn[0])/np.abs(s.P-dn[0]).min())
        s.memo[N, lam] = [s.ray(N, p, r)[::-1], V, dn]; return s.memo[N, lam]
    def pull(s, V, st):                           # lift of a path under f^r; st = the starting points after 1, 2, ..., r steps
        for z in st:
            v = np.sqrt(V-s.c); f = np.where(np.abs(v[1:]-v[:-1]) > np.abs(v[1:]+v[:-1]), -1, 1); v[1:] *= np.cumprod(f)
            V = v if abs(v[0]-z) < abs(v[0]+z) else -v
        return V
    def ring(s, N, k):                            # the boundary of the strip of the petal k of the level N-1 (= f^(k-1) of Sec'), from the base point round to it; first and second arc (index ranges)
        if ('r', N, k) in s.memo: return s.memo['r', N, k]
        n = s.n[N]; r = n-k+1; m0 = SS*(n*PR+4); d = s.t1[N]-s.t[N]; ar = s.far(float(s.t[N])+float(d)*np.linspace(0, 1, 401))
        o = np.concatenate([s.Z[N][0, :m0+1][::-1], ar, s.Z[N][s.sh[N], :m0+1]]); L = len(o)
        V = s.pull(np.concatenate([o, o]), [s.Z[N][(-q) % n, m0+SS*q] for q in range(1, r+1)])
        s.memo['r', N, k] = V, (m0+1, m0+401), (L+m0+1, L+m0+401), r; return s.memo['r', N, k]
    def arc12(s, N, k):                           # angles of the two arcs: (first angle, width)
        A0 = fr(2**(k-1)*s.t[N]); d = 2**(k-1)*(s.t1[N]-s.t[N]); W = d/2**s.n[N]; return (A0, W), (fr(A0+d-W), W)
    def fs(s, N):
        n = s.n[N+1]; t = s.t[N+1]; w = (s.t1[N+1]-t)/2**n
        return next(i for i in range(s.n[N+2]//n) if t < fr(2**(n*i)*s.t[N+2]) < t+w)
def test(T, name, lmax=2):
    s = Tower(T); n = s.n; K = s.K; bad = []; cnt = {}
    def ck(k, ok, *info):
        a = cnt.setdefault(k, [0, 0]); a[0] += 1
        if not ok: a[1] += 1; bad.append((k,)+info)
    print('== tower %s  n = %s  c = %.12f%+.12fi  |f^n(0)| = %.1e' % (name, n[1:], s.c.real, s.c.imag, s.per))
    dist = lambda z: np.abs(s.P-z).min()
    for N in range(K):                            # level N: rays land together exactly as they should
        E = s.Z[N+1][:, -1]
        for i in range(n[N+1]):
            for j in range(max(0, i-60), i):
                same = (i-j) % n[N] == 0; d = abs(E[i]-E[j]) < .05*dist(E[i])
                ck('rays of one bush, and only these, land together', d == same, N, i, j)
    ins = lambda th, N, k: next((i+1 for i, (a, w) in enumerate(s.arc12(N, k)) if fr(th-a) <= w), 0)      # angle in the closed strip: arc 1, arc 2, or not
    arc = lambda a, d: s.far(float(a)+float(d)*np.linspace(0, 1, 40+int(200*abs(float(d)))))
    side = {}; wind = {}; ctl = [0, 0]
    for N in [N for N in range(1, K) if n[N] <= 40]:                         # (rings only up to 40 bushes) bush i of the level N; b = base point of the level above
        for k0 in range(1, n[N]+1):
            q = [k for k in range(1, n[N+1]+1) if (k-k0) % n[N] == 0]; R, a1, a2, lev = s.ring(N, k0); G = s.W(R)
            ck('ring: goes once around the points of the bush, and no others', (lambda ex: sorted(ex) == list(range(k0, n[-1]+1, n[N])) and set(ex.values()) in ({1}, {-1}))({x: v for x in range(1, n[-1]+1) if (v := G.count(x)-G.count(-x))}), N, k0)
            for nm, im in (('b+', a1[0]+4), ('mid1', (a1[0]+a1[1])//2), ('far', (a1[1]+a2[0])//2), ('b-', a2[1]-4)):       # place of the mark: beside b, on the first arc, opposite to b, beside b on the other side
                M = s.W(R[:im+1]); ks = []; bs = []; cs = []
                for k in q:
                    th = fr(2**(k-1)*s.t[N+1]); w = ins(th, N, k0); ck('accesses are in the strip', w > 0, N, k)
                    ar, (A, wd) = (a1, a2)[w-1], s.arc12(N, k0)[w-1]; ia = ar[0]+int(round(float(fr(th-A)/wd)*400))
                    _, p, e, _ = s.acc(N-1, k); ck('L: the side of pr = the arc of the access', w == (1 if e == 1 else 2), N, k)
                    b = s.W(*s.dd(N-1, k), s.ray(N, k, lev)[::-1], R[ia:im+1] if ia <= im else R[im:ia+1][::-1]); bs.append(tuple(b)); lo = red(b+inv(M))   # arm in the ring to the mark, not through b
                    h = next((h for h in (0, 1, -1, 2, -2) if lo == red((G if h > 0 else inv(G))*abs(h))), None)
                    ck('L: the arm is right after a whole number of turns', h is not None, N, k, nm); ks.append(h); cs.append(tuple(red((inv(G) if h == 1 else G if h == -1 else [])+b)))
                    side.setdefault((nm, w, h), 0); side[nm, w, h] += 1
                ck('L: with these turns all classes in the bush are equal', len(set(cs)) == 1, N, k0, nm)
                if len({ins(fr(2**(k-1)*s.t[N+1]), N, k0) for k in q}) == 2: ctl[0] += 1; ctl[1] += len(set(bs)) == 1
                wind[N] = max(wind.get(N, 0), max(abs(h) if h is not None else 99 for h in ks))
    # chain of accesses to c inside the sector: y1
    def y1(N):
        V = []
        for m in range(N+1, K-1): V += s.dd(m, 1)
        e = V[-1][-1] if V else s.Z[N+2][0, -1]
        return V+[e+(s.P[0]-e)*np.linspace(0, 1, 400)]
    def itr(V, k):
        for _ in range(k): V = V*V+s.c
        return V
    def poly(z, N, k):                            # winding number of the ring around z
        g = s.ring(N, k)[0]; d = np.append(g, g[0])-z; return round(np.angle(d[1:]/d[:-1]).sum()/(2*np.pi))
    tl = {}; sl = {}
    for l in range(1, lmax+1):
        for j in range(K):
            N = l*j
            if N+2 > K: continue
            f0 = s.fs(N); Y = y1(N)
            for z in Y[-1][::20]: ck('y1: last segment in the strip of c', abs(poly(z, N+1, 1)) == 1, N)
            Pt = lambda m: np.array(s.P[:m])
            for k in range(1, n[N+1]+1):          # P1 (all k), P2 (k <= n(N))
                lam = k+n[N+1]*f0; kk, p, e, x = s.acc(N, lam); D = s.dd(N, lam)
                ck('fs: the access is at the first ray of its own petal', kk == k and p == k and e == 1 and 1 <= lam <= n[N+2], N, k)
                I = [itr(v, k-1) for v in Y]; end = abs(I[-1][-1]-s.P[k-1])
                ck('P1: the path ends at pt k', end < 1e-6*dist(I[0][0]), N, k)
                a = fr(2**(k-1)*s.t[N+1])
                ck('P1: path in the closed strip of the petal k', ins(a, N+1, k) and ins(fr(2**(lam-1)*s.t[N+2]), N+1, k), N, k)
                oth = np.delete(Pt(n[N+1]), k-1); mn = min(min(np.abs(v-o).min() for o in oth)/dist(I[0][0]) for v in I[-1:]) if len(oth) else 1
                ck('P1: the last piece stays away from the other points', mn > .2, N, k, mn)
                # sigma = back from the mark (at b, first ray) by the arm, then the right side; representatives: the points k' of the bush, k' <= n(N+1)
                rep = {x for x in range(1, n[N+1]+1) if (x-k) % n[N] == 0}
                if N: w = s.W(*s.dd(N-1, k), *D, *I)
                else: w = s.W(arc(s.t[1], 2**(k-1)*s.t[1]-s.t[1]), s.ray(0, k), *D, *I)
                w = red([g for g in w if abs(g) in rep])
                while w and abs(w[-1]) == k: w.pop()                          # turns around the end point are free
                sl[l, j] = max(sl.get((l, j), 0), len(w))
                if k <= n[N] and N:
                    ck('P2: path in the closed strip of the bush', ins(a, N, k) > 0, N, k)
            if N+l+1 > K: continue
            for k in range(1, n[N+l+1]+1):        # T
                pr = k; L = []
                for m in range(N+l-1, N-1, -1): L = s.dd(m, pr)+L; pr = s.acc(m, pr)[1]
                ck('T: par in range and in the same bush', 1 <= pr <= n[N+1] and (pr-k) % n[N] == 0, l, j, k)
                if N:
                    B = N, (k-1) % n[N]+1; q = k; oks = []
                    for m in range(N+l-1, N-1, -1): oks.append(ins(fr(2**(q-1)*s.t[m+2]), *B) > 0); q = s.acc(m, q)[1]; oks.append(ins(fr(2**(q-1)*s.t[m+1]), *B) > 0)
                    ck('T: all rays in the closed strip of the bush', all(oks), l, j, k)
                # tau from the mark at b_X to the mark at b_Y: arm back, DD, arm (= DD without its last step)
                rep = {x for x in range(1, n[N+l]+1) if (x-k) % n[N] == 0}
                L1 = L[:-3]; q = pr
                if N: w = s.W(*s.dd(N-1, pr), *L1)
                else: w = s.W(arc(s.t[1], 2**(pr-1)*s.t[1]-s.t[1]), s.ray(0, pr), *L1)
                if N == 0 and l == 1 or not N: w1 = s.W(arc(s.t[1], -1), arc(s.t[1], 2**(pr-1)*s.t[1]-s.t[1]), s.ray(0, pr), *L1); G0 = s.W(arc(s.t[1], -1)); ck('e_zero: omega_1 with one more turn: tau gets one turn of the outer curve', w1 == red(G0+w) and len(G0) == n[-1], l, k)
                w = red([g for g in w if abs(g) in rep]); tl[l, j] = max(tl.get((l, j), 0), len(w))
    for k, v in cnt.items(): print('  %-78s %6d checks, %d fail' % (k, v[0], v[1]))
    print('  control: without turns L would hold in %d of %d cases with accesses on both arcs' % (ctl[1], ctl[0]))
    print('  arm straight in the ring (mark, arc of the access, turns to add): number', side)
    print('  length of tau (cuts from one point in each bush Y), by (l, j):', tl); print('  length of sigma, by (l, j):', sl)
    print('  largest mismatch of the ends of dd\' (relative): %.1e;  first failures: %s' % (s.err, bad[:3]), flush=True)
if __name__ == '__main__':
    import resource, atexit; atexit.register(lambda: print('peak memory %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1024)))
    A = {'22222': [(1, 2)]*5, '3333': [(1, 3)]*4, '2323': [(1, 2), (1, 3), (1, 2), (1, 3)], '3232': [(1, 3), (1, 2), (1, 3), (1, 2)], '2/5,1/3,1/2': [(2, 5), (1, 3), (1, 2)], '3 2/3 3': [(1, 3), (2, 3), (1, 3)], '33333': [(1, 3)]*5}
    for k in (sys.argv[1:] or A): t0 = time.time(); test(A[k], k); print('  %.1f s' % (time.time()-t0))

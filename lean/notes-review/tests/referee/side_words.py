# NOTE: the rule 'omega = ray, then straight in the ring to the mark' below is a choice of this script. A failure of `loop` for the marks 'left', 'right' only means that this rule needs an extra turn, not that the fields fail (see arms_words.py).
# The path fields of Re.Side / Rz.Pths for the period doubling limit (n k = 2^k): exact test with words.
# All orbit points and all base points are real. A path = a word in the gaps of the real axis (gap g lies between the points number g-1 and g; 0 = far left, m = far right). Homotopy rel. the points = equality of reduced words.
# Points used: pt c k, 1 <= k <= 2^TOP. This is a necessary condition for the statements rel. Orb c.
import cmath
from collections import Counter
from fractions import Fraction as Fr
c = -1.4011551890920506
TOP = 8
P = [None]; z = 0.0
for k in range(1, 2**TOP+1): z = z*z+c; P.append(z)
S = sorted(range(1, len(P)), key=lambda k: P[k]); pos = {k: i for i, k in enumerate(S)}; m = len(S)
def red(w):
    o = []
    for g in w:
        if o and o[-1] == g: o.pop()
        else: o.append(g)
    return o
def ang(N):                                   # characteristic angle of the level N >= 1 (period 2^N)
    s = '01'
    for _ in range(N-1): s = ''.join({'0': '01', '1': '10'}[x] for x in s)
    return Fr(int(s, 2), 2**len(s)-1)
fr = lambda x: x-(x.numerator//x.denominator)
CYC = 40
def land(th):                                 # landing point, by inverse branches along CYC double periods
    D = th.denominator; x = fr(th).numerator; a = []
    while True:
        a.append(4*x > D and 4*x < 3*D); x = 2*x % D
        if x == fr(th).numerator % D: break
    z = 1.0+0j
    for _ in range(max(CYC, 200//len(a))):
        for t in reversed(a):
            z = cmath.sqrt(z-c)
            if t: z = -z
    return z
up = lambda th: fr(th) < Fr(1, 2)
def far(a, b):                                # large potential, angles from a to b, real numbers
    lo, hi = min(a, b), max(a, b); j = (2*lo).numerator//(2*lo).denominator+1; h = []
    while Fr(j, 2) < hi: h.append(j); j += 1
    if b < a: h.reverse()
    return [m if x % 2 == 0 else 0 for x in h]
gap = lambda x: sum(1 for k in S if P[k] < x)
bush = lambda N, i: [k for k in range(1, len(P)) if k % 2**N == i % 2**N]
def ends(ks): q = [pos[k] for k in ks]; return min(q), max(q)+1
acc = lambda N, k: fr(2**(k-1)*ang(N+1))      # access k in [1, 2^(N+1)] of the bush k % 2^N
def root(N, i): y = land(fr(2**((i-1) % 2**N)*ang(N))); return gap(y.real), abs(y.imag)   # base point of the bush of the level above
def run(l, J, rule):
    def ck(name, ok, *info):
        cnt[name] += 1
        if not ok: bad.append((name, l)+info)
    def mark(N, i):
        L, R = ends(bush(N, i))
        return L if rule == 'left' else R if rule == 'right' or N == 0 else root(N, i)[0]
    om = lambda N, k: [] if up(acc(N, k)) else [mark(N, k % 2**N)]          # ray, ring, mark (mark on the upper side of its gap)
    for j in range(J+1):
        N = l*j
        for i in range(2**N):
            B = bush(N, i); L, R = ends(B); ck('bush = block of points', R-L == len(B), N, i)
            p, q = [k for k in range(1, 2**(N+1)+1) if k % 2**N == i]
            a, a2 = land(acc(N, p)), land(acc(N, q))
            ck('two rays at one base point, one from each side', abs(a-a2) < 1e-6 and abs(a.imag) < 1e-6 and up(acc(N, p)) != up(acc(N, q)), N, i)
            e1, e2 = sorted([ends(bush(N+1, p)), ends(bush(N+1, q))]); ck('base point between the two petals', e1[1] == e2[0] == gap(a.real), N, i)
            cl = red(om(N, p)+om(N, q)[::-1])
            if N:
                g, im = root(N, i); ck('base point of the level above at one end of the bush', g in (L, R) and im < 1e-6, N, i)
                ck('loop: w through the base point of the level above', cl == [g], N, i, cl, g)
            else: ck('loop, depth 0: w at large potential', cl in ([0], [m]), N, i, cl)
            for k in (p, q):
                s = red(om(N, k)[::-1]); ck('last/tail: sigma in the piece', all(x in (L, R) for x in s), N, i, k, s)
        if N+l+1 > TOP-1 or j == J: continue
        for k in range(1, 2**(N+l+1)+1):
            i = k % 2**N; th = acc(N+l, k); Y = [x for x in range(1, 2**(N+1)+1) if x % 2**N == i]
            d = {y: min(fr(th-acc(N, y)), fr(acc(N, y)-th)) for y in Y}; x = min(d, key=d.get)     # nearest boundary ray
            L, R = ends(bush(N, i)); ok = {L, R}
            for h in range(2**(N+l)):
                if h % 2**N == i: ok |= set(ends(bush(N+l, h)))
            good = lambda y, w: all(g in ok for g in red(om(N, y)[::-1]+w+om(N+l, k)))
            ck('par: nearest boundary ray is on the same side', up(acc(N, x)) == up(th), N, k)
            ck('step: tau in the piece, angles in [0,1)', good(x, far(acc(N, x), th)), N, k)
            t = red(om(N, x)[::-1]+far(acc(N, x), th)+om(N+l, k)); ck('step: at most 2 crossings', len(t) <= 2, N, k)
            if k <= 8:
                o = [y for y in Y if y != x][0]
                other.append(good(o, far(acc(N, o), th)))
                unred.append(good(x, far(2**(x-1)*ang(N+1), 2**(k-1)*ang(N+l+1))))
for rule in ('beta', 'left', 'right'):
    cnt = Counter(); bad = []; unred = []; other = []
    for l, J in ((1, 6), (2, 3), (3, 2)): run(l, J, rule)
    print('== mark on the side of:', rule)
    for k, v in cnt.items(): print('  %-70s %5d checks, %d fail' % (k, v, sum(b[0] == k for b in bad)))
    print('  first failures:', bad[:3])
    print('  controls, tau in the piece (k <= 8): other ray as par: %d of %d; unreduced angles 2^(k-1) t: %d of %d' % (sum(other), len(other), sum(unred), len(unred)))
# ---- the conditions of Rz.Ang.Ok and Rz.Rlz, exact in rational angles
print('== Ang.Ok, Rlz')
C2 = Counter(); F2 = []
def c2(name, ok, *info):
    C2[name] += 1
    if not ok: F2.append((name,)+info)
def tp(N):                                    # t'(N): conjugate ray at the root point; real case: 1 - t is the conjugate, same landing point
    return 1-ang(N)
def good(th, lo, hi):                         # Gd lo hi th: 2^i th + m not in (lo, hi) for i > 0
    x = fr(th); seen = set()
    while True:
        x = fr(2*x)
        if x in seen: return True
        seen.add(x)
        if lo < x < hi: return False
for N in range(1, 7):
    t, t1 = ang(N+1), tp(N+1); w = (t1-t)/2**(2**(N+1))
    c2('t(N) < t(N+1) < t\'(N+1) < t\'(N)', ang(N) < t < t1 < tp(N), N)
    c2('W: rays 2^i t(N), 2^i t\'(N) are good for the level N+1', good(ang(N), t, t1) and good(tp(N), t, t1), N)
    c2('control: a ray inside the wake is not good', not good((t+t1)/4, t, t1), N)
    c2('e: entry angle t + w/2 between the boundary rays, same side as t', t < t+w/2 < t+w < Fr(1, 2), N)
    for i in range(2**N):
        k0 = (i-1) % 2**N; r, r1 = fr(2**k0*ang(N)), fr(2**k0*tp(N)); g, _ = root(N, i)
        c2('W: the two rays at the base point above are on different sides', up(r) != up(r1), N, i)
        p, q = [k for k in range(1, 2**(N+1)+1) if k % 2**N == i]
        a, b = acc(N, p), acc(N, q); u, v = (r, r1) if up(r) == up(a) else (r1, r)
        c2('W: large-potential parts do not cross the axis', far(a, u) == [] and far(v, b) == [], N, i)
for l in (1, 2, 3):
    for N in range(0, 7-l):
        for k in range(1, 2**(N+l+1)+1):
            near = lambda M, th, i: min((y for y in range(1, 2**(M+1)+1) if y % 2**M == i % 2**M), key=lambda y: min(fr(th-acc(M, y)), fr(acc(M, y)-th)))
            x = k; tot = Fr(0)
            for M in range(N+l-1, N-1, -1):
                y = near(M, acc(M+1, x), x); d = fr(acc(M+1, x)-acc(M, y)); tot += d if d < Fr(1, 2) else d-1; x = y
            c2('par over l levels = nearest ray in one step; same bush', x == near(N, acc(N+l, k), k) and x % 2**N == k % 2**N, l, N, k)
            c2('g over l levels: total angle = difference of representatives in [0,1)', tot == acc(N+l, k)-acc(N, x), l, N, k)
for k, v in C2.items(): print('  %-75s %5d checks, %d fail' % (k, v, sum(b[0] == k for b in F2)))
print('  first failures:', F2[:4])

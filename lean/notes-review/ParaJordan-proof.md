# ParaJordan: complete proof (replaces steps 1-5 of plan C2)

c with a parabolic cycle A = {f^i(x)}; n > 0 with F = f^n, F(a) = a, F'(a) = 1 for a in A. K = {Gr = 0}. psi_b(w) = Phi(exp(e^w + 2 pi i b)), T = n log 2, so F(psi_b(w)) = psi_{2^n b}(w + T), Gr(psi_b(u)) = e^u.
No Fatou coordinates, no count of passages near the cycle.

## 1. Displacement bounds the derivative (all c, all n > 0)
(1.1) dist(z, K) <= 3 |F(z) - z| for z not in K. Let d = dist(z, K), e = |F(z) - z|. If e >= d, clear. Else Gr is harmonic and positive in ball(z, d), and Harnack gives (d - e) Gr(Fz) <= (d + e) Gr(z).
      Gr(Fz) = 2^n Gr(z) >= 2 Gr(z). So 2(d - e) <= d + e, d <= 3e.
(1.2) With `koebe_ray` (r = 1): |psi_b'(u)| <= 4 dist(psi_b(u), K) <= 12 |F(z) - z|, z = psi_b(u), u <= 0 real.

## 2. The sum
Claim. Let X = {0 < Gr <= 1}. Suppose s : X -> [s0, s1], s0 > 0, k > 0, 0 < p < 1, and for z in X with F(z) in X
   (2.1)   s(Fz) (1 + k |Fz - z|^p) <= s(z) |F'(z)|.
Then Phi extends continuously to |w| >= 1.
Proof. q(b, u) = |psi_b'(u)| / s(psi_b(u)). From psi_b'(u - T) F'(z) = psi_{2^n b}'(u), z = psi_b(u - T), and (2.1): q(b, u - T)(1 + k |Fz - z|^p) <= q(2^n b, u). By (1.2) |Fz - z| >= q(b, u-T) s0/12. So with k' = k (s0/12)^p
   q(b, u - T)(1 + k' q(b, u - T)^p) <= q(2^n b, u).
Let e = 1/p > 1. Then q(b, u) <= B (j + 1)^(-e) for u in [-(j+1)T, -jT], all b, if B is large: j = 0 from the bound of psi' on [-T, 0] (koebe). Step: if y (1 + k' y^p) <= B (j+1)^(-e) and y > B (j+2)^(-e), then
   (1 + 1/(j+1))^e > 1 + k' B^p/(j+2); but (1 + t)^e <= 1 + 2^e t for t in [0,1], and 2^e/(j+1) <= 2^(e+1)/(j+2). Contradiction if k' B^p >= 2^(e+1).
So |psi_b'(u)| <= s1 B (j+1)^(-e), a summable bound that does not depend on b: psi_b(u) converges uniformly in b as u -> -infinity. With the continuity in b, Phi has oscillation 0 at each point of the circle.  QED

## 3. Near a point a of A
F(a + u) = a + u + u^(N+1) g(u), g analytic, g(0) = A0 /= 0. Z(u) = -1/(N A0 u^N) for u /= 0.
(3.1) Z(u(1+h)) - Z(u) = Z(u) ((1+h)^(-N) - 1). With h = u^N g(u): Z(F) - Z = -(1/(N A0)) g(u) [((1+h)^(-N) - 1)/h] -> 1 as u -> 0. So |Z(F) - Z - 1| <= 1/4 for 0 < |u| < r1.
(3.2) W(R) = {u /= 0 : Re Z + |Im Z| >= R}. There |Z| >= R/2, so |u|^N <= 2/(N |A0| R): W(R) is in ball(0, r1) for R >= R1. F maps a + W(R) into a + W(R + 1/2). So the orbits of a + W(R) are bounded, a + W(R) is in K.
(3.3) z = a + u not in K, |u| small (|Z| >= 4 R1): Re Z + |Im Z| < R1 <= |Z|/4, so Re Z <= -|Z|/4 (if |Im Z| >= |Z|/2: Re Z < -|Z|/4; else |Re Z| > 3|Z|/4 and Re Z < |Z|/4). A0 u^N = -1/(N Z), so Re(A0 u^N) >= |A0 u^N|/4.
      F'(z) = 1 + (N+1) g(u) u^N + u^(N+1) g'(u), so |F'(z)| >= Re F'(z) >= 1 + (N+1)|A0||u|^N/8. And |Fz - z| <= 2|A0||u|^(N+1). So with p = N/(N+1):
      (3.4)  |F'(z)| >= 1 + k |Fz - z|^p  for z not in K, |z - a| < r.   (|F'| - 1 has order N, the displacement order N+1. That p < 1 is the whole point.)
(3.5) Gap. eta0 > 0: if v = a + u, |u| < r, F(v) not in a + W(R) u {a} and l in a + W(R) u {a}, then |v - l| >= eta0 |u|^(N+1).
      Else l = a + u(1+h), |h| < eta0 |u|^N, (l = a is h = -1, impossible), and by (3.1) |Z(l) - Z(u)| <= C |Z(u)| |h| <= C' eta0 <= 1/8. So u in W(R - 1/4), F(v) in a + W(R). Contradiction.

## 4. The trap
L = {|z| >= R0} u [a + W(R), a in A] u A u finitely many closed balls. R0 >= 2 + |c| with |z| >= R0 => |f z| >= R0 + 1, and |z| < R0 - 1 on X. G(z) = prod over A of (z - a)^m, m > all N_a. Properties:
(4.1) L closed, F(L) in L, L contains c, f(c), ..., f^(n-1)(c); L n {|z| < R0} is in int K u A; ball(a, r) n L = a + W u {a} is not needed.
(4.2) eta > 0: F(y) not in L, l in L => |y - l| >= eta |G(y)|.
The balls: 0 is attracted to A (Flower: the petal has a critical point kappa of F, f^j(kappa) = 0), never on A (else F^k(kappa) = x for some k, against Dir). So F^k(f^i(c)) -> a in A, /= a, Re Z grows by 3/4 each step: the orbit enters the open set Re Z > R in L.
Adding points backwards: if (4.2) holds for L, F(L) in L, and F(y0) in int L, then L u closedBall(y0, t) has the same properties when F(closedBall(y0, 2t)) in int L: F(y) not in L => |y - y0| > 2t => distance >= t from the ball, and |G| is bounded on |y| < R0.
Consequence: 0 in int K; F' /= 0 on the closure of the complement of K.

## 5. Sizes of disks
S(z) = sup |Q'(0)|, Q : D -> complement of L holomorphic, Q(0) = z. S <= R0 (Schwarz/Cauchy), S(z) >= dist(z, L).
(5.1) F(z) not in L => S(z) >= S(Fz)/|F'(z)| + eta |G(z)|. Lift Q through F, one f at a time (the critical value of each step is omitted because c, ..., f^(n-1)(c) are in L); Q^ omits L since F(L) in L, and Q^(t) + eta e t G(Q^(t)), |e| = 1, omits L by (4.2). Choose e so that the two derivatives add.
      So S(Fz)/|F'(z)| <= S(z)(1 - eta |G(z)|/R0).
(5.2) S(z) -> 0 as z -> a in A: Q - a has no zero and |Q - a| < 2R0, so -log((Q-a)/2R0) maps D to the right half-plane, and `schwarz_half` gives S(z) <= 2 |z-a| log(2R0/|z-a|).

## 6. The function s
B = union of ball(a, r), a in A, r so small that (3.4) holds. On X \ B: S >= d0 > 0 (compactness, (4.1)). On X: |F'| >= m0 > 0. Let 0 < t <= d0 m0/2.   s(z) = max(S(z), t) on B, s = S off B. Bounds: min(d0, t) <= s <= R0 + t.
(2.1) holds: let r' < r with S <= t/2 on ball(a, r') (5.2); k small.
 - z in X, |z - a| >= r' for all a: |G(z)| >= g0 > 0, so S(Fz)/|F'| <= (1 - eta g0/R0) S(z). If s(Fz) = t then Fz in B and: z off B: t/|F'| <= t/m0 <= d0/2 <= s(z)/2. z in B: t/|F'| <= s(z)/(1 + k|Fz-z|^p) by (3.4).
 - |z - a| < r': S(Fz)/|F'| <= S(z) <= t/2 <= s(z)/2, and t/|F'| as before by (3.4).
 A constant factor < 1 is <= 1/(1 + k |Fz - z|^p) for small k, since |Fz - z| is bounded on X. The exponents p_a are replaced by their maximum.
So Phi extends (Section 2). J = frontier K is the image of the circle: locally connected.

## 7. Components (general theorem, no dynamics)
Theorem. K compact, complement connected, frontier of K locally connected. Every component U of int K is a Jordan domain: there is a map continuous and injective on the closed disk, holomorphic in the disk, onto U.
 - No holes: a bounded component of U^c would contain a point outside K or be in K ... ; U^c = K^c u (K \ U), and a bounded piece V (open, bounded, frontier in U) that meets U^c: V misses K^c (connected, unbounded, disjoint from the frontier of V), so V in K, V open, V u U connected in int K, V in U.
   So U is simply connected (Tau Ceti), phi : D -> U.
 - Extension. As `TauCeti.exists_isCompact_superset_image_ball_inter_sphere_diam_le`, but the end points of a short crosscut image are joined in frontier K (which contains frontier U) and not in frontier U. The rest of the proof uses only that the joining set misses U.
 - Injective on the circle: `HypJ.circle_inj` uses of the dynamics only: a disk with boundary in cl U is in K. That holds since K^c is connected and unbounded.

## As formalized
MLC/ParaJA.lean (sections 1, 2: `dist_le_disp`, `ext_of_metric`), ParaJB (3: `Par.W_step`, `Par.W_gap`, `Par.absorb`, `Par.expand`), ParaJC (5: `Tr.size_step`, `size_small`), ParaJD (4, 6: `Loc.exists_trap`, `Loc.exists_metr`, `ext_para`), ParaJE (7: `comp_sc`, `comp_chart`, `comp_chart_of_lc`, `riemann`), ParaJF (`boe_ext`, `charts_of_ext`, `paraJordan`), ParaJTop (`mlc₄₉`).
Differences from the text above:
 - Section 4: G(z) = prod (z - a)^m has one exponent m = 1 + sum N_a for all points of A. The gap at infinity comes from |F(z)| >= |z| + 1 for |z| >= |c| + 3.
 - Section 6: near A the size S is at most sigma/2, where sigma = d0 m0/2 replaces t.
 - Section 7, no holes: let V be bounded, open, with frontier in U and a hole point a in V (from Tau Ceti). V is in int K. The component U' of a in int K does not meet the frontier of V, so U' is in V and is closed; it would be the whole plane.
 - n = l q for the given cycle (no minimal period). A is the set of the f^j(x), j <= 2n.

# RaysLand, second half: complete proofs of the two uncertain steps

Setting. f = f_c, K = {Gr = 0} connected (c given with its Boettcher map Phi), F = f^l, N = 2^l, x = F(x) in K, mu = F'(x), T = log N = l log 2. Angles mod 1.
Logarithmic coordinate near the ray b: psi_b(w) = Phi(exp(e^w + 2 pi i b)), |Im w| < pi/2. The ray is the real line, Gr(psi_b(w)) = e^s cos a for w = s + i a, and F(psi_b(w)) = psi_(Nb)(w + T).
Koebe (`koebe_ray`): r |psi_b'(w)| <= 4 dist(psi_b(w), K) if |Im w| + r <= pi/2, r <= 1, Re w <= 0.

First half (done, `RayLC.lean`): `ray_lands`, `snail`. The result is stronger than needed: the multiplier is 1 or the point is repelling.

## Step 5. x repelling, |mu| > 1

**Theorem (PLY).** Let (b^i_k), i = 1..M, k = 0, 1, 2, ... be sequences of angles of rays that land at x, with N b^i_(k+1) = b^i_k mod 1, and let delta > 0 with |b^i_k - b^j_k - m| >= delta for all k, i /= j, m in Z.
Then M log|mu| <= 2 l log 2.

The separation is assumed for all k at once; so no rescaling between levels is needed for disjointness (this corrects the plan).

Order of choices: M, delta are given. Then
1. alpha < pi/2 and La < |mu| < La' arbitrary with La > 1. (They tend to pi/2 and |mu| at the end.)
2. rho > 0 with (i) La |z - x| <= |F(z) - x| <= La'|z - x| for |z - x| <= rho; (ii) g := sup of Gr on B = closed ball(x, rho) has g tan(alpha)/pi < min(delta, 1) and g <= cos(alpha). (Gr is continuous, Gr(x) = 0.)
3. S <= 0 with |psi_(b^i_0)(w) - x| <= rho for Re w <= S, |Im w| <= alpha, all i (landing, and `small_step` for the sector).
4. n -> infinity. All constants C below depend on 1-3 and not on n.

*Lower part.* Claim: |psi_(b_n)(w - nT) - x| <= rho La^(-n) for Re w <= S, |Im w| <= alpha. Induction on n: v(w) = psi_(b_(n+1))(w - (n+1)T) satisfies F(v(w)) = psi_(b_n)(w - nT), so if v(w) is in B then |v(w) - x| <= rho/La^(n+1).
   So v(w) is never at a distance in (rho/La, rho] from x; it tends to x for Re w -> -infinity along a horizontal line, so by continuity it stays in the ball of radius rho/La.
*Top.* s_n = sup of the s such that psi_(b_n)(s' + i a) is in B for all s' <= s, |a| <= alpha. By the claim s_n >= S - nT; by (ii) e^(s_n) cos(alpha) <= g, so s_n <= 0. Some point of the segment Re w = s_n is on the circle |z - x| = rho.
   By Koebe |(log(psi - x))'| <= C on the sector, so on the whole segment |psi - x| >= rho e^(-C).
*Rectangle.* R_i = [S - nT, s_n] x (-alpha, alpha), of length L_i <= nT + C. The map psi_(b^i_n) - x on R_i has values in {c La'^(-n) <= |u| <= rho}: the lower bound since F^n(psi_(b_n)(w)) = psi_(b_0)(w + nT) has potential
   >= e^S cos(alpha), so distance >= c0 to x; and F increases the distance at most by the factor La' while the orbit is in B; if it leaves B before the time n, the distance was >= rho La'^(-n) as well.
*Disjointness.* If psi_(b^i_n)(w) = psi_(b^j_n)(w') = z in B then e^w + 2 pi i b = e^(w') + 2 pi i b' + 2 pi i m. The real parts are Gr(z) <= g, so the imaginary parts of e^w, e^w' are at most g tan(alpha), so |b - b' - m| <= g tan(alpha)/pi.
   For i /= j this is < delta, a contradiction; for i = j it is < 1, so m = 0 and w = w'. So all the maps psi - x on the R_i are injective with disjoint images.
*Length and area* (`RayLB.lean`, only Mathlib). Let G_i = log(psi_i - x) on R_i. Each horizontal line of R_i goes from |u| >= rho e^(-C) to |u| <= rho La^(-n), so its image under G_i has length >= D = n log La - C.
   Cauchy-Schwarz: 2 alpha D^2 / L_i <= integral over R_i of |G_i'|^2. The sum over i of these integrals is the sum of the integrals of |u|^(-2) over disjoint sets in an annulus, so <= 2 pi (n log La' + C).
   So M 2 alpha (n log La - C)^2/(n T + C) <= 2 pi (n log La' + C). Divide by n, n -> infinity: M 2 alpha (log La)^2 <= 2 pi T log La'. Then alpha -> pi/2, La, La' -> |mu|: pi M (log|mu|)^2 <= 2 pi T log|mu|, so M log|mu| <= 2T. QED.

**A ray that lands at a repelling point is periodic.** Let b_0 not be periodic. By the local inverse of F there are b_1, b_2, ... with N b_(k+1) = b_k that land at x (`back`). By the separation lemma (step 4, `separated`) the sequences b^i_k = b_(k+i),
i < M, satisfy the hypothesis for every M. So M log|mu| <= 2T for all M, a contradiction.

**Corollary.** At a repelling point fixed by F at most 2 l log 2 / log|mu| rays land. (All are periodic; take b^i_k = N^((p-1)k) b^i with a common period p; this takes finitely many values, so it is separated.)

## Step 6. x parabolic. The cut

Replace F by an iterate with F'(x) = 1. The proof uses only:
(P) P is a nonempty connected set in K - {x}, x is in the closure of P, F(P) is contained in P. (An attracting petal chi({Re > R}) of `Flower`.)
No petal coordinates are used for the rays, no backward rays, no separation.

For rays b < b' < b + 1 at x say **P in (b, b')** if a connected set C that misses both rays with x meets P and contains a point r(alpha, t) with alpha in (b, b').
(a) *Existence, for a finite set of rays.* Let Q be the union of finitely many rays at x, with x. The component W of the complement of Q that contains P has a point of a ray r(alpha, t). Otherwise W is contained in K, so its frontier is contained in
    Q n K = {x}; W is bounded, open, not empty, so it is open and closed in C - {x}, so it is C - {x}, not bounded.
(b) *Uniqueness.* P in (b, b') and P in (b', b + 1) exclude each other: the union of the two sets C and P is connected and misses the rays, against `Ex.sep`.
(c) *Order.* Write b < b' ("before") if b < b' < b + 1 and P in (b', b + 1). It is transitive: let q0 be before q1 and q1 before q2, with q0 < q1 < q0 + 1, q1 < q2 < q1 + 1. Take W for the three rays (a). If q2 < q0 + 1 the angle of the ray point is
    in one of (q0, q1), (q1, q2), (q2, q0 + 1); the first two are excluded by (b), so P in (q2, q0 + 1). If q2 > q0 + 1, the angles q0 < q2 - 1 < q1 < q0 + 1 have the gaps (q0, q2 - 1), (q2 - 1, q1) in (q0, q1), and (q1, q0 + 1) in
    (q1, q2): all are excluded. (q2 = q0 + 1 needs q2 = q0 mod 1; the three rays are different in the application, or then (q1, q0 + 1) = (q1, q2) is excluded too.)
(d) *Invariance.* One step f at a time, with P_i = f^i(P) at x_i = f^i(x) (x_i is not in P_i since F(P) in P misses x; x_i /= 0). Claim: P in (b, b') implies f(P) in (2b, 2b') as arcs mod 1.
    Rays at x and at -x are disjoint, and no two rays at x differ by 1/2.
    Case b' < b + 1/2. Take C for (b, b'). f(C) is connected, meets f(P), contains r(2 alpha, 2t), 2 alpha in (2b, 2b'). If f(C) meets the ray 2b then C meets the ray b (excluded) or -(ray b), the ray b + 1/2 at -x, which is connected, misses the
    rays b, b' and has its angle in (b', b + 1), against `sep`. Similarly for 2b'.
    Case b' > b + 1/2. By (a), (b) for f(P) it is enough to exclude f(P) in (2b' - 1, 2b + 1), the image of the short arc (b', b + 1). Let W be the component of the complement of the two rays at x that contains the points of angle in (b', b + 1),
    and C' the connected set for f(P) in (2b' - 1, 2b + 1).
    f(W) is open, and closed in the complement of the rays 2b, 2b': if f(z_n) -> w, z_n in W, then a subsequence tends to z in the closure of W, f(z) = w; if z is not in W it is on the rays b, b' and w is on the rays 2b, 2b'.
    C' u f(P) is connected, misses the rays 2b, 2b' and meets f(W), so it is contained in f(W). So each u in P is in W or in -W. P does not meet W, by (b). So P is in -W, and x is in the closure of -W, so -x in the closure of W.
    But -x is on the ray b + 1/2 with its end, a connected set of angle in (b, b') that misses the rays, so it is in another component. Contradiction.
(e) *End.* Let theta land at x, not periodic, theta_j = N^j theta. By (a), (b) theta_0 before theta_1 or theta_1 before theta_0. By (d) and F(P) in P the same holds for theta_j, theta_(j+1); by (c) theta_0 before all theta_j (or after all).
    So the lifts q_j are strictly monotone and in one interval of length 1, with q_(j+1) = N q_j mod 1. This contradicts `HypJ.no_mono`.

(e) holds at any periodic point with a set P as in (P). It gives also: one ray periodic => all rays at x are fixed by the same iterate (`HypJ.fixed`) => finitely many rays land at x.

## As formalized (MLC/RayLA ... RayLG.lean)
- Step 6: (e) needs no assumption "not periodic": if N theta is not theta mod 1, the orbit is strictly monotone from the start, against `not_mono`. So `cut_fixed` says directly that every ray at y is fixed by F^n (parabolic: `fixed_of_parabolic`).
  The boundedness of K in (a) is not needed: W would be all of C - {x}, which contains ray points.
  The arcs are written with `Int.fract (b - a)`; `Cut r y S a b` = "S in the arc from a to b".
- Step 5: `ply` (backward orbits with separated angles), `card_rays` (M log|mu| <= 2 l log 2 for M different rays), `periodic_of_repelling`.

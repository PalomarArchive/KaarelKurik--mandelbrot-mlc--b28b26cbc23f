# Leau-Fatou flower theorem with holomorphic Fatou coordinates (paper proof for MLC/Flow*.lean)

P(u) = u + u^(N+1) g(u) near 0, g(0) = A != 0, N >= 1. Z(u) = -1/(N A u^N). l(Z) = Re Z + |Im Z|. V_R = {l > R}, H_R = {Re > R} in V_R. From MLC/ParaJB.lean: Z(P u) = Z(u) + 1 + o(1), l(Z(P u)) >= l(Z(u)) + 1/2 on V_R, orbits that tend to 0 without meeting it enter V_R.

## 0. The fields of `RootMap.Flow`
None is stronger than [Mil06, 10.1, 10.7, 10.9, 10.15]. `petal`: chi is an inverse of the Fatou coordinate of ONE petal on a right half-plane; injectivity is not asked; the critical point is in the component of the basin that contains chi. `rep`: backward invariance only for points near alpha. phi is only asked to be continuous and injective; we get it holomorphic.

## 1. Branches
v with N A v^N = -1. psi_v(Z) = v Z^(-1/N) (principal branch) on the slit plane, which contains V_R for R >= 0. Z(psi_v(Z)) = Z. Every u != 0 with Z(u) in V_0 is psi_v(Z(u)) for exactly one v. Petal: Om_v = psi_v(V_R): open, disjoint for different v. |arg Z| < 3 pi/4 on V_0, so P(psi_v(Z)) = psi_v(Z(P u)): the branch does not change (P u = u(1+h), N |log(1+h)| < pi/4).

## 2. The error term
b(u) := Z(P u) - Z(u) - 1 = -(1/(N A)) g(u) k(u^N g(u)) - 1 with k(h) = ((1+h)^(-N) - 1)/h: analytic at 0, b(0) = 0. In the coordinate Z: F(Z) = Z + 1 + b(psi_v(Z)), and
|d/dZ b(psi_v(Z))| = |b'(u)| |u|/(N |Z|) <= C |Z|^(-p), p = 1 + 1/N > 1.

## 3. Abel's equation (general: F = Z + 1 + b on V_R, b -> 0, |b'| <= C |Z|^(-p), p > 1)
|F^j(Z)| >= (R + j/2)/2 on V_R. So sum_j |b'(F^j Z)| <= d for R large, and |(F^k)' - 1| = |prod (1 + b'(F^j Z)) - 1| <= e^d - 1. So F^k - id is Lipschitz with constant 1/8 on every convex subset of V_R, for all k.
On H_R (convex, invariant), Z0 = R + 1: |b(F^k Z) - b(F^k Z0)| <= C' (J + k)^(-p) |Z - Z0|, summable. So phi(Z) = lim F^k(Z) - F^k(Z0) exists, locally uniformly: holomorphic. NO logarithm: only differences of orbits occur.
 - phi(F Z) = phi(Z) + 1, since F^(k+1)(Z0) - F^k(Z0) -> 1.
 - On V_R: F^m(Z) in H_R for some m; phi(Z) = phi(F^m Z) - m. Holomorphic.
 - phi - id is Lipschitz 1/8 on convex subsets of V_R (limit). So phi is injective on H_R, and on V_R if F is injective.
 - phi(V_R) contains {Re w > R'}: the ball B(w, |w|/4) is in V_R (this needs the opening > pi of V_R; H_R is not enough), |phi(w) - w| <= 2|Z0| + |w|/8, and Z -> w - (phi(Z) - Z) is a contraction of the ball.
 - F^k(Z)/k -> 1 (Cesaro), so k^(1/N) psi_v(F^k Z) -> v.

## 4. The fields
 - `dir`: ParaJB absorb, 1, 3. `opn`: the basin of v is the union of the preimages of the open petal.
 - `rep`: the local inverse h of P is u + u^(N+1) g1(u) with g1(0) = -A: h(w) = w - u^(N+1) g(u), u = h(w) = w m(w), m(0) = 1. Its petals Q_j, with coordinate -phi. Attracting and repelling petals: max(l(Z), l(-Z)) = |Re Z| + |Im Z| >= |Z|, so they cover a punctured neighbourhood.
 - critical point: let U be the component of int K with chi(w0). If no point of U is critical for f^n, then for each m chi(. + m) on the disk B(w0, m) has a lift T under f^(nm) with T(w0) = chi(w0) (one square root at a time; a point where the root does not exist gives a critical point in U, since f maps components of int K onto components). T is in K, so |T'(w0)| <= C/m. But T'(w0) = chi'(w0) by the chain rule. So chi' = 0, chi is constant, a fixed point; contradiction to the direction v != 0. (No entire extension needed.)

## 5. As formalized (MLC/FlowA-FlowD, FlowTop; 1201 lines)
 - `Flw.Abel.exists_coord` (3), `Flw.Par.err` (2), `Flw.Par.flower`, `Flw.Par.inverse`, `Flw.Par.leau_fatou` (germs), `Flw.crit_basin`, `Flw.flower : RootMap.Flower`.
 - One size R is used for all v (finitely many). To shrink the sector after the coordinate is built, `exists_coord` also gives l(Z) >= |w|/2 for the preimage Z of w.
 - In the critical point step the components of int K_c along the orbit are compared by `CoverFacts.iter_cp`; the final contradiction is chi(w0 + 1) = chi(w0), a fixed point of f^n whose orbit tends to alpha with direction v != 0.

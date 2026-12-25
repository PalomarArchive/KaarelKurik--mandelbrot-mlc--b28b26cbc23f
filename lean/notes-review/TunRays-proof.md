# Rays and angles for the tuning data: packages F, I, N (paper proofs)

## F1. Yoccoz's inequality (in Lean: `MLC/TnFA.lean`, `MLC/TnFB.lean`)

`x` is a repelling fixed point of `F = f_c^l`, `K(f_c)` connected, `mu` the multiplier; `N` rays land at `x`, numbered in their order, and `F` moves them by `nu` places. Then some logarithm `L` of `mu` satisfies `|L - 2 pi i nu/N|^2 <= (2 l log 2/N) Re L` (`yoc`).
`N`, `nu` need not be coprime: for `m` cycles of rays with rotation number `a/q` take `N = mq`, `nu = ma`; the disk has radius `l log 2/(mq)` and is tangent to the imaginary axis at `2 pi i a/q`.

1. In the coordinate `log(z - x)` the rays are disjoint arcs `R_r`, `r` an integer, `R_(r+N) = R_r + 2 pi i`; their order at `Re = -infinity` is that of the angles (`ArcOrder.Below.le_end`). `F` is close to a translation there, so it preserves the order and moves every arc by the same number of places. So
   `R_(r+nu)(s + l log 2) - R_r(s) -> L` with ONE logarithm `L` of `mu` for all `r` (`Lifts.mult`), and `R_r(s + N l log 2) - R_r(s) -> N L - 2 pi i nu =: Lambda` (`Lifts.turn`).
2. Length and area (`spiral`): in `m` periods each of the `N` strips of height `pi` and length `m N l log 2` is moved by about `m Lambda`; the strips are disjoint in an annulus of modulus `m N log|mu|`. So `N |Lambda|^2 <= 2 (N l log 2)(N log|mu|)`.

Tests: 4728 points of the limbs `a/q`, `q <= 7` (one apparent violation, `c = 0.36615 + 0.14052 i`, escapes after 3141 steps, so it is not in `M`); equality at `c = -2` for both fixed points, so the constant is sharp; for the rabbit `a/q = 2/3` in place of `1/3` fails, so the sign of `a` is right.

Source, checked: [Bullett, Lomonaco, Siqueira, Correspondences in complex dynamics, arXiv 1710.03385, Theorem 1.2] quotes the inequality of Yoccoz, Pommerenke, Levin as `Re tau/|tau - 2 pi i theta|^2 >= mq/(2 log d)` "for some branch `tau` of `log P'(z)`", `m` the number of cycles of rays. This is `yoc` with `N = mq`, `nu = mp`, `d = 2^l`. [Hub93] itself was not seen.

## F2. `RootLimit` (in Lean: `MLC/TnFC.lean` to `MLC/TnFI.lean`, theorem `MLC.TnF.rootLimit`)

`c -> r` in the copy, `c != r`; `h` a hybrid conjugacy of `f_c^n` near the little set `K` to `f_y`. `K` contains two fixed points of `f_c^n`: `beta` over the landing point of `t`, `t'`, and `alpha` (`Tn.Zero.fixed`). Let `mu` be the multiplier of `alpha`, and `lambda` that of `h(alpha)` for `f_y`. As `y = lambda/2 - lambda^2/4`, it is enough that `lambda -> 1`.

**The correspondence (for F and I).** (a) *An invariant arc determines a ray.* Let `delta` be an arc outside `K(f_y)` that lands at a point `x'`, with `f_y^q(delta(s)) = delta(s + tau)`. Lift it to the right half-plane by `Phi(exp zeta)`: `zeta(s + tau) = 2^q zeta(s) + 2 pi i k`. With `theta = -k/(2^q - 1)` the function `log(zeta - 2 pi i theta)`
moves by `q log 2` in one period and stays in a smaller strip. So `delta` is in a sector of the ray `theta`, the ray `theta` lands at `x'`, and has the same `Lambda` as `delta`.
(b) *A homeomorphism `h` near `x` that preserves orientation lifts to `log(z - x)`*, commutes with `+ 2 pi i`, and carries the lift of `F` to one of `f_y`, up to a constant. So the image of the arc `R_r` has `Lambda' = N L' - 2 pi i nu` with a logarithm `L'` of `lambda`, and the SAME `nu`, `N`.
So no statement on cyclic orders of components of `K` is used.

**Step 1: `mu -> 1`** (`TnFH`, `mult_one`). If not, a limit `a` of `alpha` is fixed by `f_r^n` with multiplier not 1, so it is repelling (`f_r` has only the parabolic cycle, whose `n`-th multiplier is 1; `rep_or_one`). A ray of `f_r` lands at `a`, and it is stable, so it lands at `alpha` for `c` near `r`.
For `c` in the copy every ray at `alpha` has an angle in `(t, t')` modulo 1 and is not fixed by `2^n` (`rays_α`). So the ray `theta` at `a` is in `(t, t')`, two rays land at `a`, and the orbit of `a` has a critical value sector `(s, s')` at `r`.
The parameters for which the rays `s, s'` land together at a repelling point are an open set (`to_open`) that contains `r`; it meets only parameter rays with angles in `(s, s')` (`to_angle`). The parameter rays `t, t'` land at `r`, so `s < t < theta < t' < s'`. But no ray of the orbit of `a` is in `(s, s')`: contradiction (`no_rep`).

**Step 2: `|mu| < 1` or `|lambda| < 1`** (`TnFI`, `mult_same`). Then `alpha` is an interior point of `K` (small disks are mapped into themselves; for `|lambda| < 1` pull the disk back by `h`). `h` is conformal in the interior of `K` (`hybHol`), so `lambda = mu`.

**Step 3: `|mu| = 1`** (or `|lambda| = 1`; `TnFF`, `TnFG`, `mult_eq`). Then `lambda = mu`. Let `h_t` be the principal solution for `t` times the Beltrami coefficient of `h` near `x`; it is defined and holomorphic in `t` for `|t| < 1/k`, `1/k > 1`. The coefficient is invariant under `F`, so `h_t F h_t^(-1)` is holomorphic; `lambda(t)` its multiplier. For `z != x` near `x` the function
`t -> (h_t(F^m z) - h_t(x))/(h_t(z) - h_t(x))` omits 0 and 1. By Schottky's theorem for it and its inverse, its modulus is between bounds that do not depend on `m` and `z`, as its value at `t = 0` is near `mu^m`. So `|lambda(t)|^m` is bounded above and below for all `m`: `|lambda(t)| = 1` for all `t`. `lambda(t)` is holomorphic (limit of a normal family), so it is constant.
This contains the theorem of Naishul for quasiconformal conjugacies.

**Step 4: `|mu| > 1` and `|lambda| > 1`** (`TnFE`, `rep_transfer`; `TnFI`, `close`). Only ONE ray `theta` at `alpha` is used, of exact period `q` under `2^n`. Step 1 gives `q >= 2`.
Lift the rays `2^(nj) theta` to arcs `A_j` in `log(z - alpha)` with `G(A_j(s)) = A_(j+1)(s + n log 2)`, `G` the lift of `f_c^n`. Then `A_q = A_0 + 2 pi i nu`, and this defines `nu`.
*`nu` is prime to `q`* (`Chain.coprime`): if `q = d p`, `nu = d b`, `d >= 2`, put `B_i = A_(ip) - 2 pi i b i`. `G` preserves the order of disjoint arcs, so `B_0 < B_1` gives `B_i < B_(i+1)` for all `i`, but `B_d = B_0`: contradiction. The same for `>`.
The turn of `A_0` in one period is `q L - 2 pi i nu`, and by (b) that of its image is `q L' - 2 pi i nu`. By (a) a ray `theta'` of `f_y` lands at `h(alpha)` with this turn; as `nu` is prime to `q`, its exact period is `q` (`exact_period`). `spiral` for the `q` images of each ray (`yoc_turn`) gives
`|L - 2 pi i nu/q|^2 <= (2 n log 2/q) Re L` and `|L' - 2 pi i nu/q|^2 <= (2 log 2/q) Re L'`.
So `D = L - 2 pi i nu/q -> 0`, and `|D'| <= 2 log 2/q` for `D' = L' - 2 pi i nu/q`. `w = e(nu/q)` is a `q`-th root of unity other than 1, so `1/q <= |w - 1|` (`root_dist`), and `w = mu exp(-D) -> 1`. So `D' -> 0` and `lambda = w exp D' -> 1`.

## I. `TuneRay` (in Lean: `MLC/TnIA.lean` to `MLC/TnID.lean`, theorem `MLC.TnI.tuneRay`)

`g = f_c^n`, `A = (2^n-1) t`, `B = (2^n-1) t'`. For a word `x` of digits 0, 1, repeated periodically, `T(x)` is the angle with the digits `A`, `B` in base `2^n` in place of 0, 1, and `T_01(x)` the angle with the binary digits `x`. Constant words give the angles 0, 1, whose parameter rays land at `1/4`; they are excluded.
Truth test before the proof: 48 of 48 cases (`n = 2..4`, all nonconstant words of length 2 and 3).

**Digits** (`TnIB`). The order of the `T(x)` does not depend on `n, A, B` (`T_mono`). An angle in `[t, t']` that is periodic and whose images under `2^n` are all in `[t, t+l/2^n]` or `[t'-l/2^n, t']` is a `T(x)` (`digits`).

**The angle formula** (`TnIA`, `TnI.Ctx.angle`). `K` is the little set at the critical value, `psi` the conjugacy of `g` on `K` to `f_y`, `Phi` the coordinate with `psi(Phi(s)) = X_y(s)`. Let the ray `T(x)` land at `z` in `K`. Lift the ray by `Phi` to an arc `zeta` with `zeta(tau + T) = 2^m zeta(tau) - 2 pi i dig(x)`:
the integer is counted by the index of `Pb.Ctx.orient` (`MLC/PbT.lean`), which adds the digit 0 in the interval at `t` and the digit 1 in the interval at `t'`. So the image arc is invariant with the angle `T_01(x)`, and the ray `T_01(x)` of `f_y` lands at `psi(z)`.

**The parameter `c`** (`TnIC`, `mem_co`). The parameter ray `T(x)` lands at a `c` for which the ray `T(x)` lands at a point `w` with `(g^m)'(w) = 1`. `T(x)` is one of the two characteristic angles `s < s'` of the cycle of `w`, and `w` is the base point, to which `c` converges.
`c != r`, as only `t, t'` land at `r`; `c` is in the wake. Let `O` be the component of `int K(f_c)` with `c`. `O + {w}` is connected, avoids the repelling point `y` of `(t, t')` and its preimage `y'`, and so do its images under `g^k`; `g^k(w)` is in `S'`, as its ray is. So `g^k(c)` is in `S'` for all `k`, and `c` is in the copy.

**The parameter `y_1` of the class of `g`** (`TnID`). `w_1 = psi(w)` is fixed by `f_{y_1}^m` with multiplier 1 (`mult_eq`), and `T_01(x)` lands there. So `w_1` is on the parabolic cycle, and it is its base point, as the orbit of the critical value converges to it. Let `u < u'` be the characteristic angles of `y_1`.
`s = T(p)`, `s' = T(q)` by `digits`. `T_01(p) < T_01(q)` land at `w_1`, and no angle between them does: such an angle `T_01(v)` lifts to `T(v)`, which lands in `K` at a point over `w_1`, so at `w`, between `s` and `s'`.
The last digits of `p`, `q` are different: if not, the pair one step back is shorter by the factor `2^n`, but `(s, s')` is the shortest pair of the orbit. The same for `u, u'`.
*Two pairs of neighbours at one point with different last digits are equal* (`same_pair`): the angle `(a + last digit)/2` lands at the point `P` above, the other half at `-P`. For two different pairs this gives four rays with `P, -P, P, -P` in cyclic order, which is impossible (`adj`).
So `T_01(x)` is `u` or `u'`, its parameter ray lands at `y_1`, and `y_1 = y`.

## D. `SibRay.DouadyFact` (in Lean: `MLC/TnIE.lean`, `MLC/TnIF.lean`, theorem `MLC.TnI.douadyFact`)

[Dou86, section 7, Proposition 1], for every center `c` of period `n >= 2` (for `n = 1` the hypotheses `0 < A < B < 2^n - 1` are contradictory). No new idea is needed: it is the angle formula for the class `y_1 = 0`.

1. `phi` of `SibRays.Center` is the inverse Böttcher map (`boett_of`): `1/phi(1/z)` extends holomorphically to 0, is injective, and `a = a^2` for its derivative at 0. So the two definitions of landing agree (`lands_iff`).
2. `c` is in the copy that it defines (`Tn.inCopy`). `g(c) = c` gives `f_{y_1}(y_1) = y_1`, so `y_1 = 0` (`class_zero`).
3. The closed component `beta_1(closed disk)` of the critical value is in `K` (`beta_mem`; connectedness, as in I). `h = psi o beta_1` is holomorphic in the disk (`psi` is so in the interior), injective, `h(0) = 0`, `h(z^2) = h(z)^2`. So `h'(0) = 1` and `h = id` by the lemma of Schwarz (`disk_id`, `psi_beta`).
4. The ray 0 lands at `psi(y)`, so `psi(y) = 1` and `y = beta_1(1)`. The given pair `(A, B)` and `(t, t')` are both pairs of neighbours at `y` whose sectors contain `c`, so they are equal (`gap_eq`).
5. The ray `T(x)` lands at a `z` in `K` with `psi(z) = e(T_01(x))`, so `z = beta_1(e(T_01(x)))`.

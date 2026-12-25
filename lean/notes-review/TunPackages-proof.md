# Packages A, D, J, K, C of `TuningConstruct-plan.md`: paper proofs

Notation: `f = f_c`, `F = f^n`, `Po n t t' r` a portrait, `C = Co n t t' r` its copy, `WP` the wake (`ParamFacts.WP`: the component, in the complement of the parameter rays `t, t'` and `r`, of the rays with angles in `(t, t')`).
Statements: `MLC/Tun.lean`. Files: `MLC/TnA*.lean`, `TnD*`, `TnJ*`, `TnK*`, `TnC*`.

## A. `ResOff`, `NotQuarter`

**A1. The root.** `f_r` has a cycle whose multiplier is a primitive `q`-th root of unity, of period `p`, `pq = n`, and `(t, t')` bounds the critical value sector `Crit` at a point of it.
The ray `t` of `f_r` lands at a point `w` with `F(w) = w`, `F'(w) = 1` (`param_lands`; the landing point of a parameter ray is unique). This gives `p, q`. The angles at `w` have exact period `pq` (`Itf.period`), so `pq = n`. There is a characteristic arc `(s, s')` (`Itf.arc`); by `Itf.only_rat` each of `t, t'` is `s` or `s'` modulo 1, and all four are in `(0,1)`, so `t = s`, `t' = s'`. Then `Itf.crit`.

**A2. The wake.** For `c` in `WP` the rays `t, t'` land together at a repelling point (`WP ⊆ To`). This is `MilS.Rd.sub_To`, which is stated for `q ≥ 2`; the same proof works for `q ≥ 1`.
The complement of the cut is `WP` and the component of `0`: a component that is not `WP` contains exterior points (`exists_ext`), whose angles are not in `(t, t')`, so it contains the rays of angles in `(t', t+1)`; there is only one such component, and `0 ∉ WP` (`zero_not`). So `c ∈ C`, `c ≠ r` gives `c ∈ WP`.

**A3. The sector at `c`.** Let `c ∈ M ∩ WP`, `y` the common landing point. By `sector_orb` some pair `(s, s')` bounds the critical value sector at a point `f^j(y)`. The rays that land on the orbit of `y` are the iterates of `t` and `t'` (`cases_of`), and no iterate of `t, t'` is in `(t, t')` (`Pair.no`); so `s, s' ∉ (t, t')`.
In the same way (`Pair` for `(s, s')`, `pair_of`) `t, t' ∉ (s, s')`. By `wake_of` the parameter rays `s, s'` land together, and `c` is in their wake too. The cut of `(s, s')` does not meet `WP(t, t')`: its rays have angles outside `(t, t')`, and its landing point is a limit of them. So `WP(t, t') ⊆ WP(s, s')`,
hence `(t + t')/2 ∈ (s, s')`, and symmetrically `(s + s')/2 ∈ (t, t')`. As no end point of one interval is inside the other, `(t, t') = (s, s')`, and `f^j(y) = y`. So `Crit` holds at `y` for `(t, t')`.

**A4. The restriction at the critical value.** `pull_of` gives `F : U' → U` with critical point `e`, `F(e) = c`, `K' = Kf F U' = {z ∈ K(f) : F^k(z) ∈ closure S'}`. The point `y` is fixed and in `closure S'`, so `y ∈ K'`. As `F'(y) ≠ 1`, there is a second fixed point `α ≠ y` in `K'` (`QE.fix`).
`piece ⊆ S'`: the piece is connected, contains a point of potential `1/2` and none of potential `1`, so all potentials are `< 1` and it does not meet the four closed rays. So `c ∈ C` gives `F^k(c) ∈ closure S'`, that is `c ∈ K'`.

**A5. The restriction at `0`.** `f^{n-1} : U' → f^{-1}(U)` is a conformal isomorphism: with Riemann maps `F(ψ t) = φ(t²)` and `f(ψ₀ t) = φ(t²)`, `ψ₀` a Riemann map of `f^{-1}(U)` (`PullA.first`; `φ(0) = c`), the function `s = ψ₀^{-1} ∘ f^{n-1} ∘ ψ` has `s(t)² = t²`, so `s = ± t`.
With a Riemann map `χ` of `U'`, `χ(0) = c`, and `ψ₁` of `f^{-1}(U')` with `f(ψ₁ t) = χ(t²)`: `F(ψ₁ t) = f^{n-1}(χ(t²))`. So `F : f^{-1}(U') → f^{-1}(U)` is quadratic-like with critical point `0`, and its filled set is `K = f^{-1}(K')`, which contains `0`; so it is connected.

**A6. `β`.** `β = f^{n-1}(y)`; `f(β) = y`, so `β ∈ K`, `F(β) = β`, with the multiplier of `y`. The ray `2^{n-1} t` lands at `β` and is fixed by `F`. By `Hyps.one_point` there is a point `b ∈ K` with `K ∖ {b}` connected such that every point of `K` where a ray fixed by `F` lands is `b`. So `β = b`.

**A7. Types.** Let `z ∈ f^i(K) ∩ f^k(K)`, `i < k < n`; put `w = f^{n-i+1}(z)`; then `w ∈ K' ∩ f^{k-i}(K')`, since `f(K) = K'` and `F(K') = K'`. The point `α` is not in `f^m(K')`, `0 < m < n`: otherwise `f^{n-m}(α)` is a fixed point of `F` in `K'`, not in the sector (`Dyn.off`), so it is `y`, and then a ray fixed by `F` lands at `α`, against `Dyn.noray`.
So the two sets are different, and by [McM94, 7.3] (`McL.almost`) `z` and `w` are fixed by `F`; `w ≠ α`, so `w = y`, and `z = f^i(β)`. In the same way `f^{n-m}(y) ∈ K'` is `y`, `m = k - i`, so `f^m(y) = y` and `z = f^k(β)`.
If `¬ SameOrb t t'`, then `f^m(y) = y` with `0 < m < n` is impossible: by `cases_of` either `2^p t = t` with `p < n` the period of `y`, or `t'` is on the orbit of `t`. So the sets are disjoint. If `t' = 2^j t + m`, then `f^j(y) = y`, `n ∤ j`, and with `i = j mod n`: `β = f^i(β) ∈ K ∩ f^i(K)`.

**A8. `NotQuarter`.** Let `f_c^n` have also a restriction of class `1/4`. Its filled set is `K` (`mcM71`). `K` contains two fixed points `β ≠ β'` of `F` (`QE.fix`, as `F'(β) ≠ 1`). The conjugacy is injective on `K` and takes fixed points to fixed points of `f_{1/4}`; there is only one, `1/2`.

**A9. For package G.** `f^{n-1} : U' → f^{-1}(U)` is an isomorphism (A5), and `f(f^{n-1}(x)) = F(x)`; so `f^{n-1}(K') = f^{-1}(K') = K`, and `K = Kn` by `mcM71`. Let `ψ` be a conjugacy near `K` from `F` to `f_{y₀}`. The ray `2^{n-1} t` of `f_c` lands at `β` and is fixed by `F`; `ψ` maps its end to an arc outside `K(f_{y₀})` that is invariant under `f_{y₀}` and lands at `ψ(β)`. Such an arc lands where the ray `0` lands (`arc_lands`).

## D. `Persist`

`F_b = f_b^n = F_b^1 ∘ f_b`, `F_b^1 = f_b^{n-1}`. Let `φ, ψ` be Riemann maps of `V, U` with `F(ψ t) = φ(t²)`. For `ρ < 1` near `1` put `V' = φ(|t| < ρ)`, `U' = ψ(|t|² < ρ)`. Then `F : U' → V'` is quadratic-like: `closure U' ⊆ closure U` is a compact subset of `V`, so it is in `V'` for `ρ` near `1`.
`f(U) = D` is a disk and `f_c^{n-1} : D → V` is a conformal isomorphism with inverse `h`: `h(φ(s)) = f(ψ(√s))`. We look for the inverse `h_b` of `f_b^{n-1}` on `V'` for `b` near `c`.
Take `ρ < ρ' < 1` and the compact set `L = f(ψ(|t|² ≤ ρ')) ⊆ D`.
(1) For `b` near `c`, `f_b^{n-1}` is injective on a neighbourhood of `L`; (2) `f_b^{n-1}(L') ⊇ closure V'`, where `L'` is the interior of `L`. Both by Hurwitz/Rouché. Let `D_b = L' ∩ (f_b^{n-1})^{-1}(V')`. `f_b^{n-1} : D_b → V'` is a conformal isomorphism, so `D_b` is a disk; `b ∈ D_b` for `b` near `c`. `W b = f_b^{-1}(D_b)`; as in A5, `f_b^n : W b → V'` is quadratic-like.
Compact subsets `Q` of `U'`: `f_b(Q) ⊆ L'` and `f_b^n(Q) ⊆ V'` for `b` near `c`. If `closure U' ⊆ O`, `O` open: the compact set `{|z| ≤ R} ∖ O` is mapped by `f_b` out of `D_b` for `b` near `c`, as otherwise a limit point `z ∉ O` has `f(z) ∈ L`, `F(z) ∈ closure V'`, so `z ∈ closure U'`.

## C. `CoCompact`, `Semi`, `CoFull`

For `c ∈ M ∩ WP` let `y` be the landing point of `t, t'`, `y'` that of `a = t + ℓ/2^n` and `b = t' - ℓ/2^n`, `E_c` the four closed rays, `S_c` the component of `ℂ ∖ E_c` with the rays of angles in `(t, a)` (this is `Sec'`). By `piece_sub` and `closure_piece`, for `z ∈ K(f_c)`: `z ∈ closure (piece)` iff `z ∈ closure S_c`.

**C1. The rays move continuously.** `{(c, z) : c ∈ M ∩ WP, z ∈ E_c}` is closed in `(M ∩ WP) × ℂ`. This is the stability of rays (`Rays.stab`) at `y` (repelling) and at `y'`; there we need that the orbit of `y'` does not meet `0`: `y'` is in the domain of the quadratic-like map `F` of `pull_of`, it is not its critical point, as `F(y') = y ≠ c`, so `F'(y') ≠ 0`.
The potential on `E_c` near a given point is bounded, so only a compact part of the rays matters.
**C2. Components.** If `x₀` and `p₀` are in one component of `ℂ ∖ E_{c₀}`, then so are `x` and `p` in `ℂ ∖ E_c`, for `(c, x, p)` near `(c₀, x₀, p₀)`, `c ∈ M`: join them by a path, and use C1 on the path and two small disks.
**C3. Both arcs.** The rays of angles in `(b, t')` are in `S_c` too: a ray of `(t, a)` and one of `(b, t')` are not separated by the rays `t, t'` (all angles of `(t, t')` are on one side), nor by the rays `a, b` (all angles of `(b, a + 1)` are on one side); the two pairs are disjoint; Janiszewski, inside a level set of the potential.
**C4.** *Let `x₀ ∉ closure S_{c₀}` and `x₀ ∈ K`. Then `x ∉ closure S_c` for `(c, x)` near `(c₀, x₀)`, `c ∈ M`.* `x₀` is not `y`, `y'`, so `x₀ ∉ E`. Its component in `ℂ ∖ E` contains a point `p₀ = R_{c₀}(θ, u)`: otherwise it is bounded with boundary in `{y, y'}`, impossible. `p₀ ∉ S`, so `θ` is in none of the two arcs (C3). By C2 `x` is in the component of `R_c(θ, u)`, which is not `S_c`.
*Let `x₀ ∈ S_{c₀}`. Then `x ∈ S_c` for `(c, x)` near `(c₀, x₀)`*: C2 with a point of the ray `t + ℓ/2^{n+1}`.

**`CoCompact`.** Let `c ≠ r` be a limit of points of the copy. `c ∈ M`, so `c` is not on the cut, and `c ∈ closure WP`, so `c ∈ WP`. By C4 the conditions `z_{kn+1} ∈ closure S` are closed.
**`Semi`.** `Kn(b) = f_b^{-1}(K'_b)`, `K'_b = {z ∈ K(f_b) : F_b^k(z) ∈ closure S_b for all k}`. If `z₀ ∉ Kn(c)`, then `f_c(z₀)` escapes, or `F_c^k(f_c(z₀)) ∉ closure S_c` for some `k`; both persist for `(b, z)` near `(c, z₀)`. The sets `Kn(b)` are in the disk of radius 2, which is compact.
**`CoFull`.** Let `B` be a component of the complement of the copy `C`. If `B` meets `ℂ ∖ M`, which is connected and disjoint from `C`, it contains it; so it is enough that no `B` is in `M`. Let `B ⊆ M`; `B` is open and bounded, `∂B ⊆ C`. `B` does not meet the cut, so it is in `WP` or in the other component; in the second case `∂B ⊆ {r}`, impossible.
So `B ⊆ WP`. Take `c₀ ∈ B` and `k` with `z_{kn+1}(c₀) ∉ closure S`. Let `Z` be the finite set of parameters with `F(F(z_{kn+1})) = F(z_{kn+1})`; outside `Z`, `z_{kn+1}` is not `y`, `y'`. On the connected set `B ∖ Z` the conditions `z_{kn+1} ∈ S` and `z_{kn+1} ∉ closure S` are both open by C4, so one of them holds everywhere; and it is the second, as it holds near `c₀`.
A point of `∂B ∖ {r}` is in `C ∩ WP`, so `z_{kn+1} ∈ closure S`; if it is not in `Z`, then `z_{kn+1} ∈ S`, and this holds near it, a contradiction. So `∂B` is finite, impossible.

## J. `Borsuk`

**J1.** *A full compact set `A` in an open set `U` has an open neighborhood `W ⊆ U` whose components are simply connected.* Let `A ⊆ {|z| < R}`. The compact set `({|z| ≤ R} ∖ U) ∪ {|z| = R}` is in the connected open set `ℂ ∖ A`, so it is in a compact connected set `C ⊆ ℂ ∖ A` (a finite cover by disks, joined by paths). `W = {|z| < R} ∖ C`.
`ℂ ∖ W = C ∪ {|z| ≥ R}` is connected and unbounded. Let `V` be a component of `W`, `b ∉ V`. The component of `b` in `ℂ ∖ V` contains `ℂ ∖ W`: clear if `b ∉ W`; if `b` is in another component `V'`, then `closure V'` does not meet `V` and contains a point of `ℂ ∖ W`. So `V` has no holes.
**J2.** *A continuous `g : A → ℂ ∖ {0}` has a continuous logarithm.* Extend `g` to `ℂ` (Tietze), let `U = {g ≠ 0}`, take logarithms on the components of `W`.
**J3.** Let `p ∉ h(A)`. J2 for `h(z) - p`, composed with `h^{-1}`, gives a continuous logarithm of `w - p` on `h(A)`; so the component of `p` in the complement is unbounded (`PlaneArcs.unbounded_of_log`). As this is so for all `p`, `h(A)` is full.

## K. `Dense`

Let `c₀ ∈ ∂M`, and no parameter with an attracting cycle in a disk `Δ` around `c₀`. Then `z_n(c) ≠ 0` on `Δ` for `n ≥ 1`; in particular `c = z_1(c) ≠ 0`. Let `s(c)² = -c` on `Δ`. `z_n/s` omits `0`, and `1`, as `z_n = s` gives `z_{n+1} = 0`. Since `c₀ ∈ M`, `|z_n(c₀)| ≤ 2`. By Schottky's theorem `z_n/s` is bounded on a smaller disk by a number that does not depend on `n`. So this disk is in `M`, a contradiction.

## B. `ResRoot`

**Truth test.** `Po n t t' r` and `¬ SameOrb t t'`. In `root_data`, `n = p q`, `y` has exact period `p`, and `λ` is a primitive `q`-th root of unity. If `q ≥ 2` then `p < n`, and by `cases_of` (as in `Zero.same_of`) the rays at `y` are in one orbit, so `SameOrb t t'`. Hence `q = 1`, `p = n`, `(f^n)'(y) = 1`.
The first example is `n = 3`, `r = -7/4`; for `n = 2` the only portrait is a satellite one, and the statement is empty. The class is exactly `1/4`: B6. The statement is true as it stands.

Write `F = f_r^n`, `S = Sec y t t'` (open, contains the critical value `r`).

**B1. The basin at `y`.** `RootMap.exists_dyn` gives the component `D₀` of `0` in the interior of `K`, `F(D₀) ⊆ D₀`, and `F^k(0) → x₀`, `x₀ ∈ ∂D₀`, `F(x₀) = x₀`. Let `D₁` be the component of `r = f(0)`; `F(D₁) ⊆ D₁`. `D₁` does not meet the rays at `y` nor `y`, since `y` is not in the interior of `K`; it contains `r`, so `D₁ ⊆ S`.
`x₁ = f(x₀) = lim F^k(r)` is in `closure D₁`, it is not repelling, so it is on the cycle of `y`. No point of the cycle is in `S`, so `x₁ ∈ ∂S ∩ K = {y}`. So `F^k(r) → y`, and `y ∈ closure D₁`.

**B2. The petal is in `S`.** `F(y+u) = y + u + a u² + O(u³)`, `a ≠ 0` (`LeauFatou.nondeg`, `q = 1`): there is one attraction vector `v`. Let `P` be the petal of `Par.flower`, `P = {y + u : Z(u) ∈ V_R}`, `Z(u) = -1/(a u)`, `V_R = {Re Z + |Im Z| > R}`. `P` is open, connected, bounded with `F(P) ⊆ P`, so it is in the interior of `K`.
The orbit `F^k(r)` tends to `y` and does not meet it, so it enters `P`. So `P` meets `D₁ ⊆ S`, does not meet the rays at `y`, and `P ⊆ S`.

**B3. Weak expansion.** There is `ρ₁ > 0` with `|z - y| < |F(z) - y|` for `0 < |z - y| ≤ ρ₁`, `z ∉ S`. By B2, `Z = Z(z - y)` satisfies `Re Z + |Im Z| ≤ R`, and `|Z|` is large. If `Re Z ≥ 0` then `|Z| ≤ 2R`. So `Re Z < 0` and `|Z| ≤ |Im Z| - Re Z ≤ R - 2 Re Z`. The new coordinate is `Z + 1 + b`, `|b| ≤ 1/8`, and
`|Z+1|² = |Z|² + 2 Re Z + 1 ≤ |Z|² - |Z| + R + 1 < (|Z| - 1/8)²` if `|Z|` is large. So `|Z(F - y)| < |Z(z - y)|`, which is the claim.

**B4. The thickening.** The proof of `Dat.pull` uses `1 < |F'(y)|` at two places only. With B3 the same domain `U` (a round disk of radius `ρ` about `y`, thin sectors about the rays, `S`, all below the potential 1, filled) works:
* *`closure W ⊆ U`* (`Lv.comp`). A component `C ∋ y` of the part of `W` over the disk `B(y, ρ)` is in `closedBall y ρ₁` for small `ρ`. So it is in `closure S ∪ E`, `E = {|z-y| ≤ ρ₁, z ∉ S, |F(z)-y| ≤ ρ}`. `E` is compact, and `E ⊆ B(y, ρ)` by B3. This is the point where `∂U` crosses the repelling petal: the circle crosses it, and in the attracting direction the preimage leaves the disk but stays in `S`.
* *`K(F|W)`* (`Lv.small`). An orbit in `W ∩ K` that leaves `closure S'` stays outside `S`, in `closedBall y ρ₁`, and its distance to `y` increases. By compactness it increases by a fixed amount at each step, a contradiction.

**B5. `0 ∈ K`.** `D₁ ∪ {y}` is connected, `F` maps it into itself, and it is in `closure S ∩ K ⊆ U`. `W` is open and closed in `F⁻¹(U)` and contains `y`. So `D₁ ⊆ W`, and `F^k(r) ∈ W` for all `k`. `pull_zero` gives the restriction at `0` with `0 ∈ K`; connected by `McL.QE.conn`.

**B6. The class.** `β = f^{n-1}(y) ∈ K` is fixed with multiplier 1, so by `QE.fix` it is the only fixed point of the restriction. `StrExists` gives `y₀ ∈ M` and a conjugacy `h` near `K` onto a neighbourhood of `K(f_{y₀})`. The fixed points of `f_{y₀}` are in `K(f_{y₀}) = h(K)`, so each of them is `h` of a fixed point: there is one only. So `1 - 4 y₀ = 0`.

**B7. `Dis`.** If `f^i(K)` and `f^k(K)` meet, `i < k < n`, and are different, then by `McL.almost` they meet in a repelling fixed point `z` of `F`. A cycle that repels and the cycle of `y` are different, but `f^{n-i}(z) ∈ K` is fixed by `F`, so it is `β`, of multiplier 1: contradiction. If they are equal, then `f^{k-i}`, applied after `f^{n-i}`, maps `K` onto `K`; so `f^{k-i}(β) ∈ K` is fixed by `F`, so it is `β`, and `β` has period `< n`: contradiction.

## M. Truth test of `Nest` and `Comp` (on paper). `Nest` is proved in M1 to M5, `InCopy` in M6, `Comp` in M7 to M10

A shared point `c ∈ Co n t t' r ∩ Co m s s' u`, `n ≤ m`.
* `c` is not a root. Then `f_c^n` and `f_c^m` have simple restrictions with connected `K`. Simple renormalizations are ordered by division of the periods [McM94, §7], so `n ∣ m`, and the conclusion holds for the copies.
* `c = u ≠ r`. Then `u = τ(y)`, `y ≠ 1/4`, and `f_y` has a neutral cycle of multiplier a root of unity. If its ray period is `m'`, the ray period of `u` is `n m'`. So `m = n m'`, and the copy at `u` is the image of the copy at `y`: it is in `Co n t t' r`.
* `c = r ≠ u`. In the same way `n = m n'` with `n' ≥ 2`, against `n ≤ m`.
* `c = r = u`. The ray period of a parabolic parameter is unique, and exactly two rays land there: `n = m` and the portraits are equal.

So a satellite copy attached at a point of another copy is inside of that copy, and two copies cannot share one point only. `Nest` holds as stated, also for `n = m`.
`Comp`: `1/4` is in no `Co m s s' u` (only the ray `0` lands there), so `σ y ≠ 1/4` and `cls` of `τ` can be used at `σ y`. At `y = 1/4`, `cls` is asked for only if `(a, a')` is primitive, and then `(s, s')` is primitive. `Comp` holds as stated.

### M1. `Nest`: the proof, without [McM94, §7], `DHT` or connectedness of the copies

`F = f_c^n`; `S`, `S'` are the sector and its first pull-back for `(n, t, t')` at `y`; `S₂`, `v` those for `(m, s, s')`. `c` is the critical value.

**Inner data.** `Inn c n t t' y A`: `(t, t')` bounds the critical value sector at `y`; `A ⊆ K(f)` is connected, `c, y ∈ A`, `F(A) ⊆ A`; and if a ray fixed by `2^n` lands at `x ∈ A`, then `x = y`.
* For `c ∈ Co n t t' r`, `c ≠ r`: `A` is the small filled set at the critical value. It has two fixed points of `F`, and no ray fixed by `2^n` lands at the second one.
* For `c = r`: `A = {y} ∪ D₁`, `D₁` the image of the critical component of the interior (B1, now also for satellite roots). *No* ray lands at a point of `D₁`; so here any ray that lands at `x ∈ A` has `x = y` (`sep`).

So the roots are not special cases below.

**M2. Two sectors at one parameter.** Let `Inn` hold for both. A connected subset of `K(f)` that meets `S₂` and is not in `S₂` contains `v`. Cases:
* `y ∉ S₂`, `v ∉ S`: then `S = S₂`, so `t = s`, so `y = v`, `t' = s'`, `n = m`.
* `v ∈ S`, `y ∉ S₂`: `s, s' ∈ (t, t')`, and `v ∈ A`, since `A ∋ y, c`.
* `y ∈ S₂`, `v ∉ S`: the same with the roles exchanged.
* `y ∈ S₂` and `v ∈ S` give `s < t < s`, impossible.

**M3. The angles.** Second case, `c ≠ r`. `v ∈ A`, so `F^i(v) ∈ closure S'`. `v ∈ S` is not on the cycle of `y`, so `F^i(v)` is not `y`, `y'`: it is in `S'`, and `2^(in) s` is, mod 1, in `(t, t+ε) ∪ (t'-ε, t')` (Lemma E).
`n ∣ m`: let `m = an + b`, `0 < b < n`. `v = f^b(F^a(v)) ∈ A ∩ f^b(A)`, and two different sets of the cycle meet only on the cycle of `y` (`Zero.meet`): contradiction.
Also `m ≠ n`: `s ∈ (t, t+ε)` is not fixed by `2^n`. Call this `Deep n t t' m s s'`: it does not mention `c`.

**M4. `Deep` gives the inclusion of the copies.** `WP(u) ⊆ WP(r)`: `WP(u)` meets it in the middle ray, and does not meet the rays `t`, `t'`, as `t, t' ∉ (s, s')`. `u ∈ WP(r)`: the ray `s` is in `WP(r)` and lands at `u` (`wake_lim`), `u ≠ r`.
Let `c ∈ Co m s s' u`, and `A` its inner data. `c ∈ WP(r)`, so `S'` exists at `c`. `F^k(A)` is connected and contains `F^k(v) ∈ closure S'` by the angles, and `F^k(c)`. If `F^k(c) ∉ closure S'`, then `y` or `y'` is in `F^k(A)`, so `y ∈ F^(k+1)(A)`. With `m = nq`, `F^((q-1)(k+1))` fixes `y` and maps this set into `A`, so `y ∈ A`. The ray `t` is fixed by `2^m`; so `y = v`,
but `s ∈ (t, t')` does not land at `y`. So `F^k(c) ∈ closure S'` for all `k`, that is `c ∈ Co n t t' r` (`co_iff`).

**M5. `Nest`.** Let `x` be in both, `n ≤ m`. `r = u`: M2 at `x = r`; the unequal cases contradict `sep`. `r ≠ u`: `x` is not both roots. In the case `v ∈ S`: if `x ≠ r`, M3 gives `Deep`, and M4 ends; if `x = r`, `v ∈ A` contradicts `sep`. In the case `y ∈ S₂`: if `x ≠ u`, M3 with exchanged roles gives `m ∣ n`, `m ≠ n`, against `n ≤ m`; if `x = u`, `sep`. In the equal case `t = s`, so `r = u`.

### M6. `InCopy`

**Truth test.** `p ≥ 2` excludes `c = 0`. `p = 2`, `c = -1`: the copy of the portrait `(1/3, 2/3)` with root `-3/4`. A center is not a root, as its only cycle that is not repelling has multiplier `0`. True as stated.

*Proof.* No restriction at `0` is needed. The cycle of `0` has multiplier `0`, all others are repelling (`AMap.repellingP`), so `Simple c p`. `c` has exact period `p` and is in the interior of `K`, so no ray lands at `c`.
`Hyps.exists_sector`: `c = f^i(α)`, `α` the second fixed point of a critical value sector of ray period `p`, `F = f^p : U' → U` with critical point `e`, `F(e) = c`. `α` is on the orbit of `0`, so `F'(α) = 0`, so `α = e`, and `α = F(α) = F(e) = c`.
The sector gives the portrait and `c ∈ WP(r)` (`port.wake`); `F^k(c) = c = α ∈ S'` for all `k`; so `c` is in the copy (`co_iff`), and `c ≠ r` as `r ∉ WP(r)`.

### M7. `Comp`: plan

Hypothesis `DHT` (the plan lists it as a tool of M). With it, the image, the root and `cls` at `1/4` need no proof of their own:

> (*) there is a portrait `(a, a', w)` of period `nm` such that for all `y ≠ 1/4`, `ρ(y) := τ(σ(y))` is in its copy, `ρ(y) ≠ w`, and `f_ρ(y)^(nm)` has a restriction of class `y`.

Given (*), let `θ` be the tuning map of `(a, a', w)`. For `y ≠ 1/4`, `ρ(y) = θ(z)`, and `z ≠ 1/4` since `ρ(y) ≠ w`. So `f_ρ(y)^(nm)` has restrictions of the classes `y` and `z`, and `y = z` (`hres_unique`). So `ρ = θ` off `1/4`, and by continuity `ρ = θ`, since `M` is connected and not a point. All fields of `Tuned` for `ρ` are those of `θ`.

### M8. One parameter: hybrid data

`HDat c n y`: the data `Lev.Dat` (restriction with little set `K`, conjugacy `ψ` to `f_y`, `β ∈ K` with `ψ(β)` = landing point `w_y` of the ray `0`, two of the sets `f^i(K)`, `i < n`, meet at most in the images of `β`), with `ψ` quasiconformal, and holomorphic a.e. on `K`.
*From the copy.* Let `c` be in the copy of `(n, t, t', r)`, `c ≠ r`, of class `y`. `ResOff` gives `Dis` or `Bet β₀`; `mcM71`: the class belongs to this restriction. Let `β = ψ⁻¹(w_y)`. In the case `Dis` nothing is left. In the case `Bet β₀`, `β₀ = β`: otherwise, as `β₀` has period `< n`, a ray fixed by `2^n` lands at `β₀` (`Hyps.a_per`);
`ψ` maps its end to an arc on which `f_y` acts as `F` does, so this arc lands at `w_y` (`arc_lands`), and `ψ(β₀) = w_y`.
*The type.* `(t, t')` is a satellite portrait iff `β` has period `< n`.

### M9. Composition

`HDat c n x` with `ψ, β` and `HDat x m y` with `φ, β'`, `m ≥ 2`, give `HDat c (nm) y` with `φ ∘ ψ` and `γ = ψ⁻¹(β')`. The topological part is `Lev.Dat.comp`; quasiconformal: `Str.comp`; the exceptional null sets: `ψ⁻¹` maps null sets to null sets (`Str.exists_inv`, `Str.null_image`).
*The type:* `γ` has period `< nm` iff `β'` has period `< m`. If `f_x^e(β') = β'`, `e < m`, then `f_c^(ne)(γ) = γ`. If `f_c^d(γ) = γ`, `0 < d < nm`: for `d = ne`, `f_x^e(β') = β'`; else `γ ∈ K ∩ f^b(K)`, `0 < b < n`, so `γ = β`, `β' = ψ(β) = w_x` is a fixed point, of period `1 < m`.

### M10. The portrait

`HDat c p y`, `y ≠ 1/4`, `p ≥ 2`. If a cycle has `(f^p)' = 1` at a point fixed by `f^p`, then `c` is the root of a primitive portrait of period `p` (`Hyps.parabolic`), so the class is `1/4` (`ResRoot`): contradiction. So `Simple c p`, and `Hyps.repelling` gives a portrait of period `p` with `c` in its copy, `c` not its root, of the type given by the period of `β`.
*Constancy.* Let `X = ρ(M \ {1/4})`, connected (`mil_limb`). The left angle of a portrait of period `N = nm` is `k/(2^N - 1)`, `0 < k < 2^N - 1`, and `k` determines the portrait, so there are finitely many copies of period `N`. They are compact, and equal or disjoint (`Nest`, `n = m`). They cover `X`, so one of them contains `X`.
*The type of `(a, a')`* is that of `(s, s')` by M8 to M10 at one point, for example `y = 0`. This proves (*).

## O. The assembly (`MLC/TnOA.lean` to `MLC/TnOF.lean`)

`Good T rot 𝒦` for constructed `T`. Only `DHT` and `TuneRay` are assumed. "Portrait" = characteristic portrait `(n, t, t', r)`, `Co` = its copy, `K(c, n)` = little filled Julia set `Kn c n`.

### O1. The letters

A portrait is *maximal* if its copy is contained in no copy of another period. The letters are the maximal portraits, `τ_i` is the map of `DHT`, a letter is a satellite iff `t ~ t'`. (The period has to be named: `Nest` says that equal copies of equal period have equal portraits; that equal copies have equal periods follows only with the center, next line.)
*Every copy is in a maximal one.* If `Co(n) ⊆ Co(m)`, the center `c` of `Co(n)` has `f_c^n(0) = 0`; `c` is not a root, so `0` has a period `≥ m` by the restriction of period `m`, and `m ≤ n`. Induction on `n`.
*Two maximal copies are equal or disjoint:* `Nest`. *A word* `w i` belongs to a portrait of period `wordPeriod (w i)` with tuning map `comp (w i)`, of the type of `i`: `Comp`, by induction.

### O2. The roots of the letters

Let `r` be the root, `y` its parabolic cycle, of period `p`, `pq = n`, multiplier `l` a primitive `q`-th root of unity. It is the only non-repelling cycle (Leau-Fatou flower, `RootMap.oneCycle`).
*Maximal satellite: `p = 1`.* Let `p ≥ 2`; `q ≥ 2` for a satellite. No ray fixed by `2^p` lands at `y`. `Hyps.exists_sector` gives a critical value sector `S` at a repelling point `y₂` with a restriction `F = f^p : U' → U`, `F(α) = α`, `α` on the cycle of `y`. The basin component `B ∋ r` of `y` with `y` is connected and misses `y₂`, so it is in `S`; so `α = y` (the other points of the cycle are not in `S`). The sets `F^k(B) ∪ {y}` are connected, in `U`, and contain `α`, so by induction they are in `U'`. So the critical value `r` does not escape, `r` is in the copy of the sector portrait, of period `p < n`. By `Nest` the letter is not maximal.
So `y` is fixed, `2y = l`, `r = y − y² = cardioid(l)`, `l` a primitive `n`-th root of unity.
*Primitive:* `p = n ≥ 2`, all fixed points repel, so `r` is not on the closed main cardioid. *No copy meets the main cardioid or contains `1/4`:* at the root by the above, off the root all fixed points repel since `f_c^n` is a simple renormalization.

### O3. `CardSat`

`root s ∈ closure Card ⇔ main s = main [j]` for a satellite `j`. "⇒": `s = j s'`. If `s' ≠ []`, `x = comp s' (1/4) ≠ 1/4` by O2, so `root s = τ_j(x)` is off the root of `j` and has only repelling fixed points, but a point of the closed cardioid has a fixed point of multiplier `|μ| ≤ 1`. So `s = [j]`, a satellite by O2. "⇐": `s = j s'` by disjointness; if `s' ≠ []`, the center of `s` is `τ_j(x)` with `x ∈ Card`, `x = comp s' 0`, contradiction to O2; then O2.
With `NoSize.not_attached`, `NoSize.attached`: *`main (w i)` is attached to a component iff `i` is a satellite.*

### O4. The sets `𝒦`

`𝒦 [] y` is the filled Julia set, `𝒦 w y = K(comp w y, wordPeriod w)`. At each `y`, except `y = 1/4` for a satellite, there are hybrid data (M8) at `comp (w i) y` with little set `𝒦`; at a primitive root: the class is `cls` of `Tuned`, `ResRoot` gives `Dis`, and `β = ψ⁻¹(w_y)`. All fields of `SmallP` are read off:
compact, full, connected, `F(𝒦) = 𝒦`; two of the sets meet only in points of the orbit of `β`, and then `β` has period `< n`, is of type `Bet` and repelling; primitive: disjoint; satellite: two of them meet (`SatTouch`).
*Nesting.* Data `(ψ, β)` for `(c, n, x)` and `(φ, β')` for `(x, q, y)` compose (M9). The little set `L` of the composition has `L ⊆ K`, `ψ(L) ⊆ K(x, q)`, `φψ(L) = K(f_y) = φ(K(x, q))`; `φ` is injective, so `ψ(L) = K(x, q)`. These are `nested` and `conj`.

### O5. `SatTuning`

`rot i = arg(l)/2π`, so `|rot i| ≤ 1/2`. *Center:* `τ_i(0)` has `f^n(0) = 0`, no smaller period by simple renormalization. *Root:* for `y ∈ Card` the attracting fixed point of `f_y` gives an attracting cycle of `f_c`, `c = τ_i(y)` (`hyb_cycle`). So `τ_i(Card)` is a connected set of parameters with attracting cycles that contains `τ_i(0)`, and `1/4 ∈ closure Card`. *Restrictions:* O4.

### O6. Copies and centers

`Copies`: O1. *`LetterCover`:* a center `c ≠ 0` of period `p ≥ 2` is in a copy (`InCopy`), so in a maximal one. *Every center is the center of a word:* let `f_c^p(0) = 0`, `c = τ_i(x)`. `c` is not a root. `p = nq + s`, `s < n`. If `s > 0`, `z = f^(nq)(0) ∈ K` and `f^s(z) = 0`, so `0 ∈ K ∩ f^s(K)`, `0 = β`, `f^n(0) = 0`, so `f^s(0) = 0`, which is impossible. So `p = nq` and `f_x^q(0) = ψ(f_c^(nq)(0)) = ψ(0) = 0`, `0 < q < p`. Induction on `p`.

### O7. `AngleTuning`

*`tune`.* The two angles of the satellite parabolic parameter `root (v i)` form a portrait of period `wordPeriod (v i)`, which is the one of the word (`root_same`). For `y ≠ 1/4`, `TuneRay` gives a landing point `c` in the copy, off the root, of class `y`, so `c = comp (v i) y` (`hres_unique`).
For `y = 1/4`: the angle `x/(2^L − 1)` with `0 < x < 2^L − 1` lands at a point other than `1/4` (`Itf.pairs`). So the word is `0…0` or `1…1`, the tuned angle is `A/(2^n − 1)` or `B/(2^n − 1)`, one of the two angles of the portrait.
*`all`.* `cardioid(e(1/q))` is the root of a portrait of period `q`. It is maximal: if its copy is in `Co(m)` with root `u`, then either the root is `u`, and `m = q` (`root_same`), or all fixed points repel. It is a letter, a satellite by O2, and `cardioid` is injective on the closed disk.

### O8. `DiskChoice`

`w = []`: `D' = {|z| < 8}`, `D = {|z − y| < 64}` for all `y`. `w = v i`, `i` a satellite, `y₀ ≠ 1/4`, `c₀ = comp w y₀`: `Persist` gives `F : U'' → V''`, `U'' ⊆ U`, and `W_b → V''` for `b` near `c₀`. By [McM94, 5.11] (`McM.mcm511`, proved) `U''` has the same filled set `K`. Let `K ⊂ int C`, `C ⊂ U''` compact. For `y` near `y₀`, `C ⊆ W_b`, `b = comp w y`, and by `Semi` `K(b, n) ⊆ int C ⊆ W_b`. So `0` does not escape from `W_b`, and by `mcM71` the filled set of `W_b` is `K(b, n) = 𝒦 w y`, connected. At `y₀` itself take `U''`.

### O9. The top theorem

`mlc_tn` (`MLC/TnOTop.lean`): `mlc₇₂` for this `T`. Hypotheses: `DHT`, `TuneRay`, and the ones of `mlc₇₂` that do not mention `T`. `SepFact` is assumed for `a ∈ M` only: [McM94, 6.7] is about connected Julia sets.

## L. `Onto`

Fix a portrait, `A = Co`, `r` its root. Inputs: `ChiCont`, `Uniq`; proved: `ResOff`, `CoCompact`, `CoFull`, `RootLimit`, `NotQuarter`, `Borsuk`, `Dense`, tuning of periodic angles (`TnI.tune_seq`). Not used: `DHT`, `Comp`.
*Truth test.* `y = 1/4` is excluded in `Onto`: at a satellite root there is no restriction. `y = 0`, `y` a root, `y ∈ int M`: no exception. `n = 2`: `A` is the copy at `−3/4`. No case fails.

**L1. Parabolic parameters are dense in `∂M`.** Let `Par` be the set of `c` with `f_c^N(w) = w`, `(f_c^N)'(w) = 1` for some `N ≥ 1`, `w`.
(a) If `f_c` has a cycle with multiplier `l`, `|l| = 1`, then `c ∈ closure Par`: `l = 1` is clear; for `l ≠ 1` there is `Ψ`, continuous at `l`, `Ψ(l) = c`, such that `f_{Ψ(x)}` has a cycle of multiplier `x` (`MilS.exists_sheet`); let `x → l` through roots of unity.
(b) Let `c₀ ∈ ∂M`, `B` a ball about `c₀` with `B ∩ Par = ∅`. By `Dense`, some `a ∈ B` has an attracting cycle, of period `p`. `AttP p ∩ B` is open. It is closed in `B`: a limit `c ∈ B` has a cycle with `|m| ≤ 1`, `|m| ≠ 1` by (a), so `c ∈ AttP q` for some `q`; `AttP q` is open and meets `AttP p`, so `q = p`.
So `B ⊆ AttP p ⊆ M` and `c₀ ∈ int M`, a contradiction.
This replaces the plan's step "roots, then components by multipliers": no component of the copy has to be compared with a component of `M`.

**L2. The map.** For `c ∈ A`, `c ≠ r`, let `h(c)` be the class of `f_c^n` (`ResOff`, `Str.strExists`; unique by `hres_unique`); `h(r) = 1/4`. `h : A → M` is continuous: `M` is compact, so it is enough that `c_k → c`, `h(c_k) → y` imply `y = h(c)`. If `c_k = r` infinitely often, this is clear. If not, use `ChiCont` for `c ≠ r` and `RootLimit` for `c = r`.
It is injective by `Uniq` and `NotQuarter`.

**L3.** `X = h(A)` is compact, `X ⊆ M`. `Par ⊆ X`: `1/4 = h(r)`; any other `y ∈ Par` is the landing point of a periodic parameter ray (`Itf.two_rays`), so it is a class over `A ∖ {r}` by `tune_seq`. So `∂M ⊆ X` by L1. `ℂ ∖ X` is connected (`CoFull`, `Borsuk`).
If `y ∈ M ∖ X`, the connected set `ℂ ∖ X` meets `M` and `ℂ ∖ M`, so it meets `∂M ⊆ X`: a contradiction. So `X = M`.

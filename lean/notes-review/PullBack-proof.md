# `Tun.PullBack`: paper proof

**Statement.** `(n,t,t',r)` a portrait, `c₁, c₂ ∈ copyM ∖ {r}`, both with a quadratic-like restriction of `f^n` of class `y₀`. Then there is a qc homeomorphism `H` of `ℂ` with `H f₁ = f₂ H`, holomorphic outside `K(f₁)`, `H(z)/z → 1`, and complex differentiable at almost every point of `Kn c₁ n`.

**Changes (2026-12-23, after review).** 6.1 was false for `k ≥ 1`; section 6 is new. 6.3 now has a short proof without classification, without Sullivan's theorem and without sectors. 4.1-4.3 are rewritten: the orientation is settled by an index, and the "regions of the half plane" of the first version (which needed a Jordan curve argument) are gone. 1.2 is corrected.

Status (2026-12-23): **`Tun.PullBack` is proved in Lean** (`Pb.pullBack`, `MLC/PbFB.lean`, axioms `propext`, `Classical.choice`, `Quot.sound`). Where the Lean proof differs from the text below, a note *Lean:* says so. *Lean* also marks what was checked first (`MLC/PbA.lean`, or a named theorem of the library).

## 0. The idea for G2

The difficulty was: a qc map that is the hybrid conjugacy `φ` on each little set and the Böttcher conjugacy `B` on the rays that separate them, near the point `y` where little sets touch. It disappears by three observations.

1. **All that is needed outside the little sets is a qc homeomorphism `M` of the plane with `M = B` on finitely many rays.** It comes for free: the rays move holomorphically with `c` over the wake, and Słodkowski's theorem extends the motion. No qc map between sectors is built by hand, and multipliers at `y` play no role.
2. **Near a little set nothing is chosen.** The critical-value sector `S` is `S' ∪ L`, `L` a sector at the point `y'` that meets the little set only at `y'`. Put `M` on `L` and pull back by `f^n : S' → S`. This gives a conjugacy `X` on all of `S∖K¹`, equal to `B` on every boundary ray. Neither `φ` nor `y` is used.
3. **`X` and `φ` fit** as in the proof of `strUnique`: both are conjugacies, so in the coordinate `s` of `ℂ∖K(f_{y₀})`, where the dynamics is `s ↦ 2s`, their displacement is at most `C·Re s`. It is enough to know this at the first time when the orbit enters `L` or reaches a fixed level.

So the little sets are never matched with each other: each is glued inside its own closed sector, and neighbours agree since both are `B` on the common ray. At `y` itself only `φ(y₁) = y₂` is used, and that distances to `y` are comparable. This is suggestion (b) of the task, with (c); (a) is not needed.

## 1. Notation

For `j = 1, 2` and `f = f_{c_j}` (index `j` mostly omitted): `G` Green's function, `B : {G₁>0} → {G₂>0}` the Böttcher conjugacy, `g = f^n`, `ℓ = t' - t`.
* `y` = common landing point of the rays `t, t'`; `g y = y`, repelling (`c ≠ r`). `y'` = common landing point of the rays `t + ℓ/2^n`, `t' - ℓ/2^n`; `g y' = y`, `y' ≠ y` (`pull_of`).
* `S` = the open sector at `y` with angles `(t,t')`; it contains `c`. `S' ⊂ S` = the region between the two pairs, angles `(t,t+ℓ/2^n) ∪ (t'-ℓ/2^n,t')`. `L = S∖S̄'` = the sector at `y'` with the angles between. All are unbounded (no equipotentials).
* `g : S' → S` is proper of degree 2; its critical point is `e`, `f^{n-1}(e) = 0`, its critical value is `c`; `f^i` is injective on `S̄'` for `i < n`.
* `K¹ = {z ∈ K(f) | g^k z ∈ S̄' for all k}`, the little set at the critical value (`pull_of`). It is compact, full, connected; `c, y, y' ∈ K¹`; `K¹∖{y} ⊂ S`; `K¹ ∩ L̄ = {y'}`. The case `c = y'` is allowed; `c ∉ L` always.
* `Z = ⋃_{i<n} f^i(S̄')`.

**1.1. The sectors `f^i(S')`, `0 ≤ i < n`, are pairwise disjoint, and `f^i(S') ∩ S = ∅` for `0 < i < n`.** The angles of `f^i(S')` form two intervals of length `ℓ2^{i-n} ≤ ℓ/2` that start or end at `2^i t`, `2^i t'`. These are not in `(t,t')`, as `f^i(y) ∉ S` (`Crit.orb`) for `f^i y ≠ y`, and for `f^i y = y` no ray in `S` lands at `y` (`Crit.none`). (`2^i t = t'` mod 1 is possible, for satellites; then the interval lies outside `(t,t')`.)
If `f^i(S')` had an angle in `(t,t')`, then `t` or `t'` would be inside such an interval, and, applying `2^{n-i}`, `2^{n-i}t` or `2^{n-i}t'` would be in `(t,t')`: impossible. (Library: `Pull.off₃`, `off₄`.) If `f^i(S')`, `f^j(S')`, `i<j`, had a common angle, so would `f^{i+n-j}(S')` and `f^n(S') = S`. Regions bounded by rays with disjoint angles are disjoint. ∎

The closures meet only in rays and in the points `f^i(y)`. For satellites neighbours can share a ray.

**1.2. Conjugacies near `K¹`.** By package A (`Tn.kn_eq`, `Tn.resOff_beta`): `Kn c n = f^{n-1}(K¹)`, `f^{n-1}` is injective near `K¹`, and `f^{n-1}(y) ∈ Kn c n` is a fixed point of `g`. By `Tn.beta_conj` each hybrid conjugacy of `g` near `Kn c n` to `f_{y₀}` sends `f^{n-1}(y)` to `β`, the landing point of the ray 0. (This is the way to determine `β`; "the fixed point that does not disconnect" is not enough: for `y₀ = 0` the attracting fixed point does not disconnect either.) Compose with `f^{n-1}`: there are hybrid conjugacies `ψ_j` from a neighbourhood of `K¹_j` onto one of `K₀ := K(f_{y₀})`, `ψ_j g_j = f_{y₀} ψ_j`, `ψ_j(y_j) = β`. On `K¹₁` put `φ = ψ₂⁻¹ψ₁`. So `φ(y₁)=y₂`, `φ(y'₁) = y'₂`, `φ(c₁) = c₂`.

## 2. The map `M`

**Lemma 2.** There are `δ > 0` and a qc homeomorphism `M` of `ℂ` with `M = B` on `{G₁ ≥ δ}` and on all rays with angles in `Θ = {2^i t, 2^i t', 2^i(t+ℓ/2^n), 2^i(t'-ℓ/2^n) : i < n}`.

*Proof.* Let `W` be the wake without the finitely many parameters in `Pb`. It is open and connected (an open connected set minus a finite set), contains `c₁, c₂` (`mem_WP`), and lies in `To` (`mem_WP`); parameters outside `M` occur.
(i) For `c ∈ W` all rays with angle in `Θ` are defined down to potential 0. For `c ∈ M` this is `def_conn`. For `c ∉ M` with external angle `τ`, `τ ∈ (t,t') + ℤ` (`to_angle`), and `param_def` asks that `2^{k+1}θ ≠ τ mod 1` for `k ≥ 0`. The numbers `2^i t, 2^i t'` are never in `(t,t') + ℤ`; and `2^i(t+ℓ/2^n)` is not for `1 ≤ i < n` by 1.1, while for `i ≥ n` it is one of the numbers `2^{i-n}t'`; the same for the other. ∎(i)
(ii) Choose a path from `c₁` to `c₂` in `W`; `G_c(0)` is bounded on a neighbourhood `W' ⊂ W` of it, open and connected, by some `δ`. (`δ` need not be small.)
(iii) For `c ∈ W'` let the point with coordinates `(θ,u)`, `θ ∈ Θ`, `u > 0` or `θ` arbitrary, `u ≥ δ'` (`δ' > δ`), be the point of the ray `θ` at potential `u`. It is holomorphic in `c`, and different coordinates (mod 1 in `θ`) give different points.
(iv) `Pb.transfer` (*Lean*): over a connected open set such a family is transferred by a qc homeomorphism. ∎

Landing points need no attention: `M` is continuous, so `M(y₁) = y₂`, `M(y'₁) = y'₂`, `M(f^i y₁) = f^i y₂`, and so on. By (iv) `W'` need not be simply connected. `M` maps `S, S', L, f^i(S')` onto the same sets for `c₂`, as it matches their boundaries and `{G ≥ δ'}`.
It is NOT required that `M(c₁) = c₂`.

## 3. The map `X` on `S̄∖K¹`

Every `z ∈ S̄∖K¹` has a first `m ≥ 0` with `g^i z ∈ S̄'` for `i < m` and `g^m z ∈ L̄` or `G(g^m z) ≥ δ'`: otherwise the orbit stays in `S̄'` and is bounded, so `z ∈ K¹`.
The critical value `c` is in `K¹`, so its orbit never enters `L`, and `c` is in no preimage of `L` (it can be a corner of one). As `L` is simply connected, the set of points of `S'` that enter `L` exactly at time `m` consists of `2^m` sectors `L_a`, `a ∈ {0,1}^m`, each mapped homeomorphically to `L` by `g^m`, and each determined by its two angles. Define
  `X = (g₂^m|L_a)⁻¹ ∘ M ∘ g₁^m` on `L̄_a`, `X = B` at the other points.
`X = B` where `G ≥ δ'/2^{nm}` on sectors of depth `m`, and on all boundary rays. So the definition is consistent, and near each `z ∉ K¹` only finitely many sectors carry something else than `B`. Hence:

**Lemma 3.** `X : S̄₁∖K¹₁ → S̄₂∖K¹₂` is a homeomorphism; `X g₁ = g₂ X` on `S̄'`; `X = M` on `L̄`; `X = B` on the four rays. Locally `X` is `M`, `B`, or `M` between holomorphic injective maps, on each side of finitely many ray arcs. `X⁻¹` is the same construction from `M⁻¹`.

*Lean:* the sectors `L_a` are not used. As `K¹` is connected and contains `c` and `y`, `w - c` has a square root on `S̄∖K¹`, so `g : S̄'∖K¹ → S̄∖K¹` has two inverse branches `h⁰, h¹` (`Hv`), one for each half. `X` is the limit of `X_0 = M`, `X_{k+1} = M` on `L`, `X_{k+1} h₁^i = h₂^i X_k`; each point has a neighbourhood on which the sequence is constant from some index on (`Gl.exists_F`). 3.1 follows from the continuity of the inverse map by compactness (`mt_of`).

**3.1.** `X(z) → K¹₂` as `z → K¹₁`. The compact sets `Q_m = {z ∈ S̄ | g^i z ∈ S̄' (i<m), G ≤ δ'}` decrease to `K¹`. If the time `m(z)` is large, `X(z) ∈ Q_m`. If it stays bounded, `g^m z ∈ L̄` is near `L̄ ∩ K¹ = {y'}`, and `M` is continuous at `y'`. ∎

## 4. `X` and `φ` are close (the main estimate)

Let `E : {Re s > 0} → ℂ∖K₀` be the coordinate of `StrD` (`X c` there): `E(s) = Y(e^s, y₀)`, `f_{y₀}E(s) = E(2s)`, `E(s+2πi) = E(s)`. For `j = 1,2` put `Φ = Φ_j = ψ_j⁻¹E` on the strip `St(ε) = {0 < Re s < ε}`; so `Φ(2s) = g(Φ(s))`, and `Φ` is a homeomorphism of `St(ε)/2πiℤ` onto a deleted neighbourhood of `K¹`. "Small" below means `Re s` small.
`O := ℂ∖S̄`, the outer sector; `Ō ∩ K¹ = {y}`. The rays are `R_θ(u) = X_c(u + 2πiθ)` in the exterior coordinate `X_c` of `K(f)`; `t⁺ = t+ℓ/2^n`, `t'⁻ = t'-ℓ/2^n`.
Lift the ray `t` near `y`: `R_t(u) = Φ(σ(u))`. After adding a multiple of `2πi`, `2σ(u) = σ(2^n u)`. So `σ(u) → 0` and `|σ(u)| ≤ C Re σ(u)`: true on one period, and both sides are homogeneous. In the same way `σ'` for `t'`.

**4.1. Indices.** All logarithms below are continuous branches. `ψ_j` keeps the orientation, so (`wind_of_diff`) there are `Ω, Ω'` on `St(ε)` with `e^Ω = Φ - y`, `e^{Ω'} = Φ - y'`, `Ω(s+2πi) = Ω(s) + 2πi`, the same for `Ω'`.

*(a) The index at `y`.* In a disk `D₀` about `y`, `y' ∉ D₀`, let `l` be a branch of `log(z-y')`. For `Φ(s) ∈ D₀` put `q(s) = (Ω'(s) - l(Φ(s)))/2πi ∈ ℤ`: locally constant, `q(s+2πi) = q(s)+1`. On `σ` it is constant and `q(σ(2^n u)) = q(2σ(u))`.

*(b) Connection.* Let `D ⊂ D₀` be a disk about `y`. Each component of `(Ō∖{y}) ∩ D` contains a point of the ray `t` or `t'`. Otherwise it is open, and closed in `D∖{y}`, so it is `D∖{y}`: a contradiction.

*(c) `q(2s) = 2q(s)` if `Φ(s) ∈ Ō` is near `y`.* The difference `q(2s) - 2q(s)` depends only on `z = Φ(s)` and is locally constant on `Ō∖{y}` near `y`. By (b) it is enough to know it on the rays. Normalize `σ` once more: `q∘σ` is a constant `a`; the lift `σ - 2πia` has `q = 0`; as `2σ(u) = σ(2^n u)` and `σ(u) → 0`, the points `σ(u)` and `2σ(u)` are joined by a segment on which `Φ` stays near `y` (`StrE.X_chain`). So `q(2σ) = q(σ) = a`, and the difference on this ray is `-a`. **`a = 0` is the choice of `Ω'`** (replace `Ω'` by `Ω' - 2πia`). Then for `σ'`: the segment `[σ(u),σ'(u)]` satisfies `|·| ≤ C Re`, so `Φ` is near `y` on it as well, and `q∘σ' = 0`.

*(d) The outer sector is not tangential.* There is `C` with: `Φ(s) ∈ Ō`, `Re s` small ⟹ `|s - 2πi q(s)| ≤ C Re s`. *Proof.* `Φ(s)` is near `K¹` and in `Ō`, so near `y` (compactness). Let `q(s) = 0`. While `g^i Φ(s)` is near `y` it is in `Ō`, and `q(2^i s) = 0` by (c). As `y` repels, there is `i` with `g^iΦ(s)` in a fixed compact annulus about `y`; its part in `Ō` is a compact set in `ℂ∖K¹`, so the points `s*` over it with `q(s*) = 0` form a compact set, and `|s*| ≤ C Re s*` there. Divide by `2^i`. ∎ The proof also gives the sizes: `Re s ≍ 2^{-i}`, `|Φ(s) - y| ≍ |μ|^{-i}`, `μ` the multiplier.

*(e) The index in `S`.* On `S̄∖{y}` there is a continuous branch `L_S` of `log(z-y)`. For `Φ(s) ∈ S̄` put `k(s) = (Ω(s) - L_S(Φ(s)))/2πi ∈ ℤ`: locally constant, `k(s+2πi) = k(s)+1`, and **`s` is determined by `Φ(s)` and `k(s)`**.
By (d), if `s` is small and in none of the cones `|s - 2πiq| ≤ C Re s`, then `Φ(s) ∈ S`. The set `Δ_q` between the cones at `2πiq` and `2πi(q+1)` is convex. So `k` is constant on `Δ_q`; choose `L_S` with `k = q` on `Δ_q`.

*(f) `k(σ) = 0`, `k(σ') = -1`.* First, `k(σ') - k(σ) = -1`. Let `λ` be a branch of `log((z-y')/(z-y))` on `ℂ∖N`, `N` a small neighbourhood of `K¹` (it exists: go from `y` to `y'` in `K¹` by small steps). So `Ω` and `L_S` may be replaced by the logarithms of `z - y'`, as the corrections `λ` cancel: with `L` a branch of `log(X_c(w) - y')` on `Re w > 0` (`L(w+2πi) = L(w)+2πi`),
 `2πi(k(σ')-k(σ)) = [Ω'(σ'(u)) - Ω'(σ(u))] - [L(u+2πit') - L(u+2πit)]`.
The first bracket is `l(R_{t'}(u)) - l(R_t(u)) → 0` for `u → 0`. For the second let `L⁺` be a branch of `log(z-y')` on the plane without the ray `t⁺` and `y'`. The angles `t'` and `t+1` are both in `(t⁺, t⁺+1)`, so the second bracket is `2πi + L⁺(R_{t'}(u)) - L⁺(R_t(u)) → 2πi`, as both rays land at `y`. **This is the only place where the orientation enters; it is the same for `j = 1` and `2`.**
Now start in `Δ_0` and go down on a vertical line. `Δ_{-1}` has another value of `k`, so the line leaves `Φ⁻¹(S̄)`, through `σ` or `σ'`: `0 ∈ {k(σ), k(σ')}`. From `Δ_{-1}` up: `-1 ∈ {k(σ), k(σ')}`. With `k(σ') = k(σ)-1` this gives the claim. In the same way: if `s` is in the cone at `2πiq` and `Φ(s) ∈ S̄`, then `k(s) ∈ {q-1, q}`.

*(g) `k` under doubling.* For `Φ(s) ∈ S̄'` let `p = k(2s) - 2k(s)`. It depends only on `z = Φ(s)` and is locally constant on `S̄'∖K¹` near `K¹`. On the rays: `p = 0` on `t`, `p = 1` on `t'` by (f). The points over the ray `t⁺` are `s = ½σ' + πiq`, `q` odd, in `Δ_{(q-1)/2}`: `p = (q-1) - (q-1) = 0`. Over `t'⁻`: `s = ½σ + πiq`, `p = q - (q-1) = 1`. Each component of `S̄'∖K¹` in the deleted neighbourhood of `K¹` contains a point of these rays (proof as in (b): otherwise it would be the whole deleted neighbourhood, which is connected).

**4.2. The same branch.** For small `s` with `Φ₁(s) ∈ S̄₁` let `τ(s)` be the point with `Φ₂(τ(s)) = X(Φ₁(s))` and `k₂(τ(s)) = k₁(s)` (3.1 and (e)). So `τ(s+2πi) = τ(s)+2πi`, and `ψ₂Xψ₁⁻¹E(s) = E(τ(s))`.
*If `Φ₁(s) ∈ S̄'`, then `τ(2s) = 2τ(s)`.* Both sides lie over `Xg₁ = g₂X`; it remains that `p₁(z) = p₂(X(z))`. Join `z` to a point `z*` of one of the four rays by a connected set as in (g); `X` maps it to a connected set near `K¹₂`, and `X(z*)` is on the same ray. The values on the rays do not depend on `j`. ∎
Hence `τ(s) - s = ½(τ(2s) - 2s)`: **a bound `|τ(2s)-2s| ≤ C Re 2s` gives the same bound at `s`** (`Pb.defect` with `a = 0`, *Lean*).

**4.3. The bound where the orbit stops.** Iterate from `s`, `Φ₁(s) ∈ S̄`, `k₁(s) = 0`, until (A) `Re s ≥ ε₁/2`, or (B) the point is in `L̄`.
(A) By (e), (f), `s` and `τ(s)` are in `Δ_0` or in the cones at `0` and `2πi`, so `|Im s|, |Im τ(s)| ≤ C`, and `|τ(s)-s| ≤ C' ≤ C'' Re s`.
(B) `z = Φ₁(s) ∈ L̄` is near `y'₁`, and `g₁z ∈ Ō` near `y₁`. By (d) `|2s - 2πiq| ≤ C Re 2s` for an integer `q`. If `q` were even, `s` would be in a cone at a point of `2πiℤ`, and `z` near `y₁` (`X_chain`). So `q` is odd, `s ∈ Δ_{(q-1)/2}`, and `k₁(s) = 0` gives `q = 1`. The same for `τ(s)`, as `X(z) = M(z) ∈ L̄₂` is near `y'₂`. So `|s - πi| ≤ C Re s` and `|τ(s) - πi| ≤ C Re τ(s)`; it remains that `Re τ(s) ≤ C Re s`.
By (d) for `2s`: with `Re s ≍ 2^{-i}`, `|g₁z - y₁| ≍ |μ₁|^{-i}`, so `|z - y'₁| ≍ |μ₁|^{-i}`. Let `w` be a point of the ray `t⁺` with `|w - y'₁| ≥ |z - y'₁|/2`, of the same size; its potential is `≍ 2^{-ni}`, for the same reason. `M` is qc on the plane, so weakly quasisymmetric (`wq_of_geometric`): `|M(z) - y'₂| ≤ C|M(w) - y'₂|`. But `M(w)` is the point with the same potential on the ray for `c₂`, so `|M(w) - y'₂| ≍ |μ₂|^{-i}`.
So `|g₂M(z) - y₂| ≤ C|μ₂|^{-i}`, and by (d) for `j = 2`, `Re τ(s) ≤ C 2^{-i} ≤ C' Re s`. ∎

The multipliers `μ₁, μ₂` may differ: the two sizes are compared only with the common scale `2^{-i}`.

**4.4. Conclusion.** `|τ(s) - s| ≤ C Re s` for small `s` with `Φ₁(s) ∈ S̄`, and by symmetry (`X⁻¹`) `|τ(s) - s| ≤ C Re τ(s)`. By `StrE.X_chain`, with `T = ψ₂ X ψ₁⁻¹`:
  `|T(w) - w| ≤ C dist(w, K₀)` and `|T(w) - w| ≤ C dist(T(w), K₀)` for `w ∈ ψ₁(S̄∖K¹)` near `K₀`.
On `K₀` put `T = id`; that is `φ` on `K¹₁`.

## 5. The map `H₀`

`F := X` on `S̄∖K¹`, `F := φ` on `K¹`. Define
  `H₀ = f₂^i ∘ F ∘ (f₁^i|S̄')⁻¹` on `f₁^i(S̄')`, `0 ≤ i < n`; `H₀ = M` elsewhere.

**Lemma 5.** `H₀` is a homeomorphism of `ℂ`; `H₀ = B` on the rays `Θ` and on `{G₁ ≥ δ'}`; `H₀(c₁) = c₂`; `H₀f₁ = f₂H₀` on `Z₁`; and `H₀` is metrically qc on `ℂ` with one constant.

*Proof.* The pieces are closed with disjoint interiors (1.1) and finite in number; on common boundary points both definitions give `B`, or `f^i(y₂)` at `f^i(y₁)`; each piece goes onto the piece for `c₂`. `F` is continuous at `K¹` by 4.4. So `H₀` is a homeomorphism.
Conjugacy: on `f^i(S̄')`, `i < n-1`, by definition. On `f^{n-1}(S̄')`: `f₂H₀ = g₂F(f₁^{n-1})⁻¹ = F g₁ (f₁^{n-1})⁻¹ = F f₁`, and `F = H₀` on `S̄` (on `L̄` both are `M`; no other piece meets `S`, by 1.1).
*The metric condition* `Cond` at each point `x`, for small radii:
(a) `x` not in a little set and not on a ray of the construction: near `x`, `H₀` is `M`, or `M` or `B` between holomorphic injective maps. The constant is at most 4 times that of `M`.
(b) `x` on a ray, at positive potential: on each side `H₀` is the restriction of a map as in (a) that is defined on both sides, and the two maps agree on the ray. `Pb.cond_side` (*Lean*). **No removability theorem is needed.** Landing points of these rays are in the little sets.
(c) `x ∈ K¹∖{y}`: a neighbourhood of `x` is in `S`, so all points near `x` are covered by 4.4. `T(x)=x` and 4.4 give `Cond` for `T` at `x` (`Pb.cond_fix`, *Lean*), and `H₀ = ψ₂⁻¹Tψ₁` near `x`; compose with the qc maps `ψ_j` by `Str.large`. The points of the other little sets by `f^i`, which is holomorphic and injective there.
*Lean:* case (d) is not needed. These are finitely many points, and a homeomorphism of the plane that is metrically qc outside a finite set, and preserves the orientation of one circle, is qc (`geo_of`: factor it as `P ∘ D`, `D` qc; `P` is a homeomorphism, holomorphic outside a finite set, so it is affine). In (a) and (b) the condition is formulated on one side (`SQ`): on each closed piece that contains `x`, for `|a - x| ≤ λ|b - x|`; pieces with a common ray through `x` are put together by `SQ.anchor`.
(d) `x = f^i y` for `0 ≤ i < n`, and `x = f^i y'` for `1 ≤ i < n`: here a part of each neighbourhood is outside the piece, with `H₀ = M`. (For `x = y'` this is the sector `L`, which is in (c). The points `f^i y'`, `i<n`, are not periodic, so they are different from the points `f^k y`.) Take `x = y`; the others go the same way, with `ψ₁f₁^{-i}` as the local coordinate. Show `|ψ₂H₀(a) - β| ≍ |ψ₁(a) - β|` for `a` near `y₁`, on every sector at `y`. On `S̄`: 4.4. On a sector `f^i(S̄')` at `y = f^i(y)`: `H₀ = f₂^i F f₁^{-i}`, where `f^i` is locally injective at `y`: from the case `S̄`. On the rest `H₀ = M`: `M` is weakly quasisymmetric, and for points `w` of the ray `t` the claim is true by the case `S̄`; compare `a` with a `w` at the same distance from `y₁`, for `M` and for `M⁻¹`.
At `f^i y'` there is one piece and one outer sector. So `Cond` holds at all these points. ∎

**This is where satellites could have failed.** In (d) the `q` sectors at `y` with their little sets are treated one at a time; that the maps on neighbouring sectors are not restrictions of one conjugacy near `y` does no harm, because at the single point `y` only distances matter. (In the Lean proof the point `y` does not occur in this step.)

## 6. The pull-back

`P := ⋃_{i<n} f₁^i(K¹₁)`: compact, contains the critical orbit and `0`, `f₁(P) = P`, `ℂ∖P` is connected (`FbrA.un_nonsep`), `P ⊂ Z`.

**6.1.** `H_{k+1}` is the lift: `f₂H_{k+1} = H_kf₁`. It exists as a homeomorphism if `H_k(c₁) = c₂`, unique up to sign; choose the sign with `H_{k+1} = B` near `∞`. By induction `H_{k+1} = B` on `{G ≥ δ'/2^{k+1}}`, and
  **(*) `H_{k+1} = H_k` on `f₁^{-k}(Z)`.**
*Proof of (\*).* First `f₂H_{k+1} = f₂H_k` on this set: for `k = 0` it is `H₀f₁ = f₂H₀` on `Z` (Lemma 5); for `k ≥ 1` and `x ∈ f₁^{-k}(Z)` we have `f₁x ∈ f₁^{-(k-1)}(Z)`, so `f₂H_{k+1}(x) = H_k(f₁x) = H_{k-1}(f₁x) = f₂H_k(x)`. So `H_{k+1}(x) = ±H_k(x)`.
The sign. Let `W` be a component of the open set `f₁^{-k}(⋃_i f₁^i(S'))`. `f₁^k` is proper and open, so it maps `W` onto one of the sectors `f₁^i(S')`; this one contains points of arbitrarily large potential, so `W` contains a point with `G ≥ δ'`, where both maps are `B`. `W∖{0}` is connected, and the sign is locally constant there. So it is `+` on `W`. These sets `W` are dense in `f₁^{-k}(Z)`, as `f₁^k` is open. ∎
As `P ⊂ f₁^{-k}(Z)` for all `k`: `H_k = H₀` on `P`; in particular `H_k(c₁) = c₂`, and the induction goes on. (`H_{k+1} = H₀` on `Z` is false for `k ≥ 1`: points of `f₁^{n-1}(S')` whose image is in `L`.)

*Lean:* the lift is found together with its dilatation bound (`qc_lift`): solve the Beltrami equation for the pulled-back coefficient; `H_k f₁ D⁻¹` is then entire and folds the plane as `z²` does, so it is a quadratic polynomial.

**6.2.** All `H_k` have the same dilatation (composition with holomorphic maps), so by `exists_subseq_tendstoLocallyUniformly_isQCGeometric` a subsequence converges to a qc `H`, and, after passing to a further one, `H_{k_j+1} → H'`, `f₂H' = Hf₁`. `H = H' = B` outside `K(f₁)`. If `f₁^m(x) ∈ P`, then `x ∈ f₁^{-k}(Z)` for all `k ≥ m`, and `H_k(x)` is constant for `k ≥ m`. So `H = H'` on `D := ⋃ f₁^{-m}(P)`.

**6.3. `D` is dense in the interior of `K(f₁)`.** So `D ∪ (ℂ∖K(f₁))` is dense, `H = H'`, and `H` is a conjugacy.
*Proof.* Write `f, g = f^n, K_0 = Kn c₁ n ∋ 0`, `K_i = f^i(K_0)`, so `P = ⋃_{i<n} K_i`; `0 ∉ K_i` for `0 < i < n`. (Here the index starts at the little set at `0`.) `g : U → V` is a quadratic-like restriction with filled set `K_0`. Suppose that `V₀ ⊂ K(f)` is a disk about `z`, and no `f^k(V₀)` meets `P`. Let `x_k = f^k(z)`, `δ_k = dist(x_k, P) > 0`.
**(1)** *Branches.* `P` contains the critical orbit, so on each disk in `ℂ∖P` about `x_k` there is a branch `h_k` of `f^{-k}` with `h_k(x_k) = z` (`Fbr.branch`); all are bounded by one constant, as an orbit that has left `|w| ≤ R` does not return. **If there are points `w_k` with `|w_k - x_k|/δ_k → 0` (for a sequence of `k`) and `f^m(w_k) ∈ P` for some `m = m(k)`, there is a contradiction:** by Schwarz `h_k(w_k) → z`, so `h_k(w_k) ∈ V₀` for one `k`, and `f^{k+m}(h_k(w_k)) ∈ P`.
**(2)** *Case `δ_k → 0`.* Let `K_i` be the set of `P` nearest to `x_k` (`0 ≤ i < n`), `x' = f^{n-i}(x_k)` (`x' = x_k` if `i = 0`). It is near `K_0` and not in `K_0`. Let `U₁ = {w ∈ U : g(w) ∈ U}`. As `x' ∉ K_0`, there is a first `J ≥ 1` with `X := g^J(x') ∉ U₁`; so `X ∈ U`. Let `η > 0` be smaller than `dist(U, ℂ∖V)` and `dist(K_0, ℂ∖U₁)`. So `Q := B(X,η)` is in `V∖K_0`. As `g : U → V` is a double covering branched over a point of `K_0`, there is a branch `h : Q → U∖K_0` of `g^{-J}` with `h(X) = x'`; it is injective. `X` is on the orbit of `z`, so `dist(X, P) ≤ ε_k := sup_{l ≥ k} δ_l → 0`: there is `p ∈ P` with `|p - X| ≤ ε_k`. By Koebe (`h(Q)` omits `K_0`)
  `|h(p) - x'| ≤ C (ε_k/η) dist(x', K_0) ≤ C' ε_k dist(x_k, K_i) = C' ε_k δ_k`.
The points `f^j(x_k)`, `j < n-i`, stay away from `0`, since `0 ∉ K_{i+j}`; so there is `w_k` with `f^{n-i}(w_k) = h(p)` and `|w_k - x_k| ≤ C''ε_kδ_k` (if `v² = a`, each `b` has a root at distance `≤ |b-a|/|v|` from `v`). And `f^{nJ}(h(p)) = p ∈ P`. By (1) this is a contradiction.
**(3)** *Case `x_{k_j} → x ∉ P`.* Let `π` be the universal covering of `ℂ∖P` by the unit disk with `π(0) = x`, and `t_j → 0` with `π(t_j) = x_{k_j}`. Let `G_j` be the holomorphic map on the disk with `f^{k_j}G_j = π`, `G_j(t_j) = z`. The `G_j` are locally bounded; let `G_j → G` for a subsequence. `G` is not constant: `G_j'(t_j)·(f^{k_j})'(z) = π'(t_j)`, and the numbers `(f^{k_j})'(z)` are bounded, as the iterates are bounded on `V₀`.
Take `s` with `π(s) ∉ K(f)`, and a small closed disk `A` about `s` with `π(A) ∩ K(f) = ∅` and `G ≠ G(s)` on `∂A`. By Hurwitz there is `j₀` with: for `i, j ≥ j₀`, `G_i(s) = G_j(a)` for some `a ∈ A`. Fix `j = j₀` and let `i → ∞`: `π(s) = f^{k_i}(G_i(s)) = f^{k_i - k_j}(f^{k_j}G_j(a)) = f^{k_i-k_j}(π(a))`, but the iterates tend to `∞` uniformly on the compact set `π(A)`: a contradiction. ∎
Nothing about sectors, rays, the portrait or the type (primitive, satellite) is used, and no fixed point, no classification, no theorem on wandering domains. In (2) it does not matter to which little set `p` belongs.

**6.4. The remaining properties.** `H = B` outside `K(f₁)`: holomorphic there, `H(z)/z → 1`. On `Kn c₁ n = f^{n-1}(K¹₁) ⊂ P`, `H = H₀ = f₂^{n-1}φf₁^{-(n-1)}`, a restriction of a hybrid conjugacy, which is complex differentiable almost everywhere on the set; two maps that agree on a set have the same derivative at almost every point of it (`Str.ae_fderiv_eq`). ∎

## 7. Lean: files

| file | content |
|---|---|
| `PbA`, `PbB` | tools; section 2, the map `M` |
| `PbO`, `PbP`, `PbR`, `PbS`, `PbT`, `PbQ` | logarithms on the sectors, the strip coordinate, the orientation, the data `Act` for the actual maps |
| `PbU`, `PbV`, `PbW`, `PbX`, `PbY` | section 4, the main estimate `close_w` |
| `PbCA`, `PbCB`, `PbCC`, `PbCD` | 1.1 and section 3: the sectors `f^i(S')`, the inverse branches, the map `X` (there `F`) and its inverse |
| `PbEA`, `PbEB` | qc from a local condition; one-sided distortion |
| `PbEC`, `PbED`, `PbEE`, `PbEF` | section 5, Lemma 5 (`exists_H0`) |
| `PbG` | 6.3 (`dense_co`) |
| `PbFA`, `PbFB` | 6.1, 6.2, 6.4 and the theorem `pullBack` |

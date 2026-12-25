# Dynamic rays for all parameters, and paper proofs of `wake` and `root` [Mil00b, Theorem 1.2]

Part 1 (`MLC/DynRA.lean` to `MLC/DynRF.lean`) and Part 2 (`MLC/WakeDA.lean` to `MLC/WakeDD.lean`, `MLC/WakeDTop.lean`) are in Lean. Part 3 is in Lean too (`MLC/RootPA.lean` to `MLC/RootPE.lean`, `MLC/RootPTop.lean`; see the remark at the start of the part for the differences). Part 4 says which other accepted fields the theory gives.

Notation: `f = f_c`, `G_c` the Green function (`Gr c`), `Y` a Böttcher family with `Boe Y`, `Φ` the exterior map of `M` with `Y z (Φ z) = Φ z`. "The ray `θ` exists" means `Def Y c θ 0`: it continues down to potential `0`. "Exterior parameter of angle `τ`": `c = Φ(exp(g + 2πiτ))`, `g > 0`; then `G_c(0) = g/2` and `c` lies on its own dynamic ray `τ`, at potential `g`.

## 1. The theory of rays (in Lean)

* Definition (A). Above the potential `G_c(0)` the ray is the one of `Y`. Below, it is a continuous curve `r` with `f^k(r t) = top(2^k θ, 2^k t)` as soon as `2^k t > G_c(0)`, and with no precritical point on it. Lifts are unique, so `dyr Y c θ` is well defined.
* Existence (B, `def_iff`). For an exterior parameter of angle `τ`, the ray `θ` exists iff `2^(k+1) θ ≠ τ` in `ℝ/ℤ` for all `k ≥ 0`. If `G_c(0) = 0`, all rays exist.
* Landing (C). A periodic ray that exists lands at a periodic point that is repelling or has multiplier `1` (`lands`); if `G_c(0) ≠ 0` it is repelling (`lands_rep`). Preperiodic rays: `lands_pre`. The proof is the snail lemma in the strip coordinate, with the ray extended holomorphically to a sector (`SRay`).
* Stability (D, E). `near`: rays depend continuously on `c` on compact ranges of potentials. `stab`, `stab_cont`: a landing at a (pre)repelling point persists for all parameters near `c₀`, in `M` or not, the landing point is analytic in `c`, and landing is uniform.
* Parameter rays (F). `par_finite`: finitely many `c` have a fixed point of `f^n` of multiplier `1`. `param_lands`: a parameter ray of an angle `θ` with `2^n θ = θ` lands, at some `r ∈ M` for which the dynamic ray `θ` lands at a point of multiplier `1`. Proof: at an accumulation point `c₀` where the dynamic ray `θ` lands at a repelling point, `stab` makes the ray `θ` exist for all near `c`; but for `c` on the parameter ray `θ` it does not exist (`def_iff` with `k = n-1`). So all accumulation points lie in a finite set.

## 2. `wake`

**Core.** Let `0 < t < t' < 1` be angles fixed by `2^n`, `ℓ = t' - t`, with
 (i) no `2^k t`, `2^k t'` lies in `(t, t')` mod 1;
 (ii) `2^(n-1) ℓ ≢ ℓ/2` mod 1.
Let `E` be the set of `c ∈ ℂ` for which the rays `t, t'` exist and land at one repelling fixed point of `f^n`. If `E` is not empty, the parameter rays `t, t'` land at one point `r`; and if `c₁ ∈ E` then `c₁` is not on the cut `C = (parameter rays t, t') ∪ {r}`, and the component `W` of `c₁` in `ℂ ∖ C` does not contain `0`. Moreover `W ∖ F' ⊂ E`, `F'` finite as below.

Let `r, r'` be the landing points (`param_lands`), `C` the union of the two rays and `{r, r'}`, and `F'` the set of `c ∈ M` for which the ray `t` or `t'` lands at a point of multiplier `1`. It is finite and contains `r, r'`.

(a) `E` is open. By `stab` both rays exist and land at repelling fixed points `v(c), v'(c)` of `f^n`, continuous in `c`, with `v(c₀) = v'(c₀)`. A repelling fixed point is locally unique, so `v = v'` near `c₀`.

(b) If `c ∈ E ∖ M` has angle `τ`, then `τ ∈ (t, t')`. The preimage under `f` of the arc of the ray `τ` from `c` to `∞` is the line `L` formed by `0` and the rays `τ/2`, `τ/2 + 1/2` above `G_c(0)`. Since the rays `t, t'` exist, `2^(k+1) t ≢ τ ≢ 2^(k+1) t'`, so the connected set (ray `2^k t`) ∪ (ray `2^k t'`) ∪ (landing point) does not meet `L` and lies on one side of it. Hence `2^k t` and `2^k t'` lie in the same open half circle bounded by `τ/2, τ/2 + 1/2`. For `k = n-1`: doubling maps the arc between them in that half circle injectively onto an arc between `t` and `t'` that omits `τ`. If `τ ∉ [t, t']` this is `[t, t']`, so `2^(n-1) t' ≡ 2^(n-1) t + ℓ/2`, against (ii). `τ = t, t'` are excluded by existence.
   In Lean the "sides of `L`" come from `StarRot.Ex.sep`: with the potential shifted by `G_c(0)`, the rays `τ/2`, `τ/2 + 1/2` are two external rays that land at `0`, and `sep` (Janiszewski) applies to them.

(c) Let `V` be the component of `c₁` in `ℂ ∖ (C ∪ F')`. Then `V ⊂ E`. `E ∩ V` is open by (a), and it is closed in `V`: let `c_j → c ∈ V`, `c_j ∈ E`.
   If `c ∈ M`: both rays exist and land at repelling points as `c ∉ F'`; these depend continuously on the parameter and agree for `c_j`, so for `c`.
   If `c ∉ M`: by (b) and continuity its angle `τ` is in `[t, t']`; `τ ≠ t, t'` as `c ∉ C`; by (i) no `2^(k+1) t`, `2^(k+1) t'` is `τ`; so both rays exist, `lands_rep` applies, and the landing points agree as before.
   Also `c₁ ∉ C ∪ F'`: it is not on a parameter ray `t, t'` as its rays exist, and its rays land at a repelling point.

(d) `r = r'`. Otherwise `V` contains exterior parameters with angles in `(t', t + 1)`, against (b) (`WakeD.across`): the two rays up to a large potential `T`, joined by the arc of the equipotential `T` over `[t, t']`, form an arc, which does not separate the plane; a path in its complement from `c₁` to a point of angle in `(t', t + 1)` meets the equipotential first over `(t', t + 1)`, or not at all.

(e) `0 ∉ W`. An open connected set minus a finite set is connected, so `W ∖ F' = V`. For `c = 0` the rays `t ≠ t'` land at the different points `e(t), e(t')`, with multiplier `2^n`, so `0 ∉ F'` and `0 ∉ E`; hence `0 ∉ V`.

**`wake` from the core.** Given `Crit (t, t')` at `y` for `c ∈ M`, with `y` repelling: `c ∈ E`. (i): by `Crit.none`, `Crit.orb` and `Dyn.orbit_ry` no ray that lands on the orbit of `y` is in the sector. (ii): `orb_same` (PullF) gives `Orb`: `(t, t')` is a shortest pair of its orbit; `2^(n-1) t, 2^(n-1) t'` land together at `f^(n-1) y`, and by (not ii) their distance would be `ℓ/2 < ℓ`. `r` has a cycle of multiplier `1`, so `¬ AllRep r`. The case `n = 1` does not occur, as `0 < t < 1`.

## 3. `root`

*In Lean.* 3.3: `RootPA` (`back`, `dm_step`: one step backwards maps the region `{ρ ≤ Re W, |Im W| ≤ Re W} ∪ {ρ ≤ |W|, 4 ≤ Re s |W|}` into the one for `ρ + 1/2`). 3.4: `RootPB` (`entry`, `gate`). 3.2 (N): `RootPC`. Families: `RootPD`. Conclusion: `RootPE`.
Differences: (1) the perturbed fixed points are not a sequence but the filter `Lf` of all `(c, z)` near `(c₀, y)` with `f_c^p(z) = z` and `s` in the sector; it is enough that it is not trivial. (2) In 3.2 the ring is that of the functions of `(c, z)` continuous at `(c₀, y)`, modulo those that are `O(s)` along the filter; so (N) has one proof for `q = 1` and `q ≥ 2`. (3) The existence of the parameters is in both cases `HC.hurwitz` for an analytic `H(c, s)`.

Given `Crit (t, t')` at `y` for `c₀ ∈ M`, with `(f^n)'(y) = 1`. To show: `c₀ = r`. Conditions (i), (ii) hold for `t, t'` as before.

**Perturbation lemma.** Let `θ_1..θ_k` be angles whose rays land at `y` for `c₀`. There are `c_k → c₀`, `c_k ≠ c₀`, for which these rays exist and all land at one repelling fixed point `y_k` of `f^n`, `y_k → y`, with `(f_{c_k}^n)'(y_k) → 1`.

Proof in 3.1 to 3.4. (This replaces the first version of these notes, where the sector estimates and the normal form were only named.)

### 3.0 Notation
`p` = period of `y`, `λ₀` its multiplier, a primitive `q`-th root of unity, `q ≥ 1`. `n = pq`: by `RootMap.rays_fixed` the rays at `y` are fixed by `2^(pq)`, so `n | pq` by exactness; and `p | n`, `λ₀^(n/p) = 1` give `pq | n`.
For a parameter `c` and a fixed point `z` of `f_c^n`, put `f_c^n(z + u) = z + u (1 + A(u))`, `A(u) = A(c, z; u)`: a polynomial in `c, z, u`. `A(0) = s` := multiplier - 1. At `(c₀, y)`: `A(u) = a u^q + O(u^(q+1))`, `a ≠ 0` (`SatRoot.LeauFatou.nondeg`, with `Flw.flower`).

What is needed from the parameters `(c, z) → (c₀, y)`:
 (S) `s ≠ 0`, `s → 0`, `|Im s| ≤ Re s / 20`;
 (N) for every `ε > 0` there is `δ > 0` such that, for `(c, z)` near `(c₀, y)` in the family, `|A(u) - s - a u^q| ≤ ε (|s| + |a||u|^q)` for all `|u| < δ`.

### 3.1 The family for `q = 1`
(N) holds for all `(c, z)` near `(c₀, y)`: Taylor in `u` with uniform remainder, `A = s + A'(0) u + O(u²)`, and `A'(0) → a`.
Existence with `s > 0` given: `∂_z ((f_c^n)'(z)) = 2a ≠ 0` at `(c₀, y)`. By the implicit function theorem (`DynR.imp`) there is `Z(c, s)`, analytic, with `(f_c^n)'(Z(c, s)) = 1 + s`, `Z(c₀, 0) = y`. Let `H_s(c) = f_c^n(Z(c, s)) - Z(c, s)`. `H_0(c₀) = 0`, and `H_0 ≢ 0` near `c₀`, since `H_0(c) = 0` makes `c` one of finitely many parameters (`par_finite`). Take a small circle around `c₀` on which `|H_0| ≥ 2m > 0`. For small `s`, `|H_s| ≥ m` on the circle and `|H_s(c₀)| < m`. So `H_s` has a zero `c_s` in the disc (otherwise `1/H_s` violates the maximum principle), and `c_s → c₀` as the circle was arbitrary. `z = Z(c_s, s)`. `c_s ≠ c₀`: for `c₀`, `y` is an isolated fixed point, with multiplier `1`.

### 3.2 The family for `q ≥ 2`: no normal form, only a divisibility
`y` continues to a fixed point `z(c)` of `f_c^p`, analytic, with multiplier `λ(c)`; `s(c) = λ(c)^q - 1` is analytic and `≢ 0` (`par_finite`), so it is open at `c₀`: every small `s > 0` is attained near `c₀`, at `c ≠ c₀`.
(N): write `A(u) = s + sum_{1 ≤ j < q} A_j(c) u^j + u^q R(c, u)`, `R(c₀, 0) = a`. It is enough that `|A_j(c)| ≤ C |s(c)|` near `c₀`, since then `|A_j u^j| ≤ C |s| |u|`.
*Claim: `s` divides `A_j` in the ring of functions analytic at `c₀`, for `1 ≤ j < q`.* Algebra: let `S` be a commutative ring, `F ∈ S[u]`, `F = λu + ...`, `λ^q = 1`, `λ^j - 1` a unit for `0 < j < q`. Then the `q`-fold composition `G` of `F` is `u + O(u^(q+1))`. Proof: suppose `G = u + g u^i + O(u^(i+1))`, `2 ≤ i ≤ q`. In `G∘F = F∘G` compare the coefficients of `u^i`: `λ F_i`-terms cancel, and `g λ^i = λ g`. So `λ(λ^(i-1) - 1) g = 0` and `g = 0`. Apply this to `F(u) = f_c^p(z(c) + u) - z(c)`, with `S` = (functions analytic at `c₀`)/(`s`). `λ^j - 1` is a unit there as `λ₀^j ≠ 1`.
So the condition `λ'(c₀) ≠ 0` (Douady-Hubbard charts) is not used.

### 3.3 The sector estimate
Let `W = 1/(a u^q)`, large for `u` small. If `u' = u(1 + A(u))`, then `W' = W (1 + A)^(-q)` and `W A = 1 + sW + W·(error)`, so by (N) and `|A| → 0`:
 `W = W' + q(1 + sW') + e`,  `|e| ≤ ε'(1 + |s||W'|)`,  with `ε' → 0` as `δ → 0`.   (*)
(First with `W` on the right side; `|s||W - W'| ≤ 2q|s|(1 + |s||W|)` allows to replace it by `W'`.) So (*) describes one step BACKWARDS, `u' ↦ u = h(u')`, `h` the local inverse branch of `f_c^n` that fixes `z`. It exists on a fixed ball, for all `(c, z)` near `(c₀, y)` (as in `DynR.stab_per`).

Let `σ = Re s > 0` and
 `D = { Re W ≥ R₀ and |Im W| ≤ Re W } ∪ { |W| ≥ R₀ and σ|W| ≥ 4 }`,  `R₀` large, fixed.
*Claim: `D` is mapped into itself by `W' ↦ W`, and the backward orbits tend to `∞` in `W`, so to `z` in the plane.* `ε'` is taken small depending on `q` only.
 - *`σ|W'| ≥ 4`.* `|W| ≥ |W'||1 + qs| - q - ε'(1 + 2σ|W'|) ≥ |W'| + qσ|W'| - q - ε'(1 + 2σ|W'|) ≥ |W'| + 2q`. The condition persists and `|W| → ∞`.
 - *`X = Re W' ≥ |Im W'|`, `σ|W'| < 4`.* Here `|s||W'| ≤ 5`, so `|e| ≤ 6ε'`. With `s = σ + iτ`, `|τ| ≤ σ/20`: `Re W ≥ X(1 + qσ) + q - qσX/20 - 6ε'` and `|Im W| ≤ |Im W'|(1 + qσ) + qσX/20 + 6ε'`. Hence `Re W - |Im W| ≥ q - qσX/10 - 12ε' ≥ 0.6q - 12ε' > 0`, using `σX < 4`; and `Re W ≥ X + q/2`. So `W` is in the first set again, and `Re W → ∞` or the orbit reaches the second set.
 In both cases `|u|` stays below the fixed radius given by `R₀`, which is what (*) needs.

The two cases are the two regimes: before the gate (parabolic, a direction is needed) and near `z` (linear, any direction is allowed). This is why one region works for all small `s`.

### 3.4 The rays
For `c₀` (`s = 0`), (*) reads `W = W' + q + e`, `|e| ≤ ε'`. A ray that lands at `y`, followed backwards from a fundamental piece `[T, 2^n T]`, has `W_m = W_0 + qm + O(ε' m)`, uniformly on the piece. So for `m` large the piece `[2^(-nm) T, 2^(-n(m-1)) T]` is in the open cone `|Im W| < Re W / 2`, `Re W > 2R₀`. Fix such an `m`.
For `(c, z)` in the family near `(c₀, y)`: by `DynR.near` the same piece of the ray of `c` exists and is close to that of `c₀`, so it is in `D` (coordinates centred at `z`). By `DynR.extend` with the lift `h`, the ray continues piece by piece: it exists down to potential `0`, stays in `D`, and tends to `z` by 3.3. This holds for finitely many angles at once. `z` is repelling, as `|1 + s| > 1`. ∎

**Conclusion.** By the lemma `c_k ∈ E` (they may be outside `M`; the core allows this). The core gives `r` and the component `W_k ∋ c_k`. Suppose `c₀ ≠ r`. `c₀` is not on a parameter ray, as it is in `M`; so a disc `U` around `c₀` misses `C`, and we take it so small that `U ∖ {c₀}` misses `F'`. For large `k`, `c_k ∈ U`, so `U ∖ {c₀} ⊂ W_k ∖ F' ⊂ E`. The landing point `v(c)` is analytic and bounded on `U ∖ {c₀}` and extends to `U`; so does `m(c) = (f^n)'(v(c))`. There `|m| > 1` off `c₀`, and `m(c₀) = lim m(c_k) = 1`. So `1/m` has a maximum of its modulus at `c₀`, is constant, and `|m| = 1` on `U`: contradiction. ∎

This replaces Theorem 4.1 in full and Haïssinsky's argument in the old estimate.

No step is left open on paper. Both the range of `s` in a sector and any finite set of rays at `y` are covered, for later use (`inside`, `Mil00bOrbit`).

## 4. The fields of `Orbit.Mil00bL` ([Mil00b], satellite portraits)

In Lean: `MLC/MilSA.lean` to `MilSE.lean` (`MilS.Mil00bS.full`) and `MilSF.lean` to `MilSI.lean`. All nine, with `only` for the angles that are periodic or preperiodic under doubling.

* `period`: `f^n` has at most `2^n` fixed points with multiplicity, `n = pq`, and a point of the parabolic cycle has multiplicity `>= q + 1`. So at most `2^n - n` points for `2^n - 1` angles, and if only one ray landed at each point of the cycle, the angles would inject. Hence at least two rays land there (`Itf.two`). No landing theorem at parabolic points is used. The exact period follows from the multiplier.
* `arc`, `land`, `outside`: the critical value sector of `z` (`sector_orb`, `Itf.crit`), then `root_of` and `WakeD`.
* `boundary`: by the family of 3.1 there are parameters `c' -> c` with multiplier `1 - e` and period `p`. Each is in the image of a multiplier chart. There are finitely many images, because the centers are zeros of `f_c^p(0)` and two charts with one center are equal (`chart_eqOn`). So `c` is in the closure of one image.
* `inside`: for the multiplier `1 - e` the germ of the attached chart (`NewCycle.germ`) gives a point of period `p` with multiplier `mu`, `mu^q - 1 = e/q + o(e)`. So the pair is in the sector of 3.3, the two rays land there, and the parameter is in the wake. The image of the chart is connected and misses the two rays and the root. A component of the complement of the two rays contains exterior parameters (`exists_ext`), so the component of `WakeD.core` is the wake (`mem_WP`).
* `limb`: for `c` in `M` outside the closed main cardioid both fixed points are repelling, and one of them is not the landing point of the ray 0. Some periodic ray lands there (`McL.landing_per`), so there is a sector and a root `r`. `M` in the wake, with `r`, is connected. On a connected part of `M` outside the closed cardioid, the ray `t` lands at a fixed point for all parameters or for none. At `r` the landing point has the multiplier 1, so `r` is in the closed cardioid; and `r != 1/4`.

* `rotation` (`Itf.mil_rotation`, `MilSF.lean`): see the head of that file.
* `only`, rational `x` (`Itf.mil_only`). Three steps.
  1. *The root determines the component* (`root_unique`, `MilSH.lean`). Let `r` be a cluster value at `1` of the multiplier chart of a component of period `d`. It has a parabolic cycle with `d = pq` (`root_period`): near `r` a fixed point of `f^(Dm)` near the parabolic point is one of `f^D` (`no_drop`). For `q >= 2` two charts with the same `r` are equal by `exists_attached`. For `q = 1` the parameter is a function of the multiplier near `r` (`prim_local`), because `d/dc f_c^p(z) != 0` (`Trv.transverse`, `MilSG.lean`): otherwise the quadratic differential with simple poles at the cycle and residues `1/(f^k)'(z)` is integrable and invariant under push-forward; equality in the triangle inequality makes `q(-w)/q(w) >= 0`, but this is `0` at a pole and open.
  2. *The count* (`Itf.pairs`). There are `2^(N-1)` centers of period dividing `N`, so at least `2^(N-1) - 1` roots other than `1/4`; at each land at least two of the `2^N - 2` rays with angles in `(0,1)` fixed by `2^N`. So exactly two land at each, and none at `1/4`.
  3. *Strictly preperiodic `x`: parity.* Suppose the ray `x` lands at `c` as well. The periodic angles between `x` and the neighbouring one of `t`, `t'` come in pairs with a common root, and pairs do not cross. So for each `k` the number of angles there that are fixed by `2^k` is even. For `k = l` (the preperiod) and `k = l + P` (`P` a common period) the two numbers differ by `2^l (2^P - 1) t' - 2^l (2^P - 1) x`, an even minus an odd integer.

For irrational `x` nothing is proved; no use needs it. `~/.cache/mlc-scratch/onlypatch/patch.py` restricts the field in the structures and adapts the two callers.

## 5. `ParamFacts.Mil00bOrbit`: the repelling orbit over the wake

In Lean: `MLC/MilSJ.lean` (topology) and `MLC/MilSK.lean` (`Itf.mil_orbit`). Notation: `r` the root, `n = pq`, `W` the wake, `y` the point of the parabolic cycle where `t`, `t'` land, `v(c)` the landing point of the ray `t` at the parameter `c`.

1. *`W` is contained in `To`* (`Rd.sub_To`): for every `c` in `W` the two rays land together at a repelling point. By `mem_WP` the exceptions are in the finite set `Pb`, where the landing point has multiplier 1. At an exception a punctured neighborhood is in `To`, the family of 3.1/3.2 at that point gives parameters where the multiplier tends to 1, and this contradicts the maximum principle (`RootP.iso`).
2. *The orbit.* `v` is holomorphic on `W` (`land_fn`). At some parameters near `r` (`gate_WP`), `v` is the continuation of `y` as a fixed point of `f^p`. So `f^p v = v` on `W` by the identity theorem, and the period is exactly `p` by the same argument (`Rd.period`).
3. *The portrait in `M`* (`rays_at`): by [Mil00b, Lemma 2.7] (`cases_of`) the rays at `f^k v` are the angles `2^(pi + k) t + m`. This description is the same at `r` and at `c` in `M` and in the wake.
4. *Convergence at the root* (`Rd.near_root`). `v` is equal to the continuation of `y` at SOME parameters near `r`; the identity theorem gives all of them if `W` is connected near `r`. That is `near_conn`: for each ball `B` at `r` there is a smaller ball such that two points of `W` in it are joined in `B` without crossing the two rays. It follows from Janiszewski's theorem (`jan_closed`): a path in `W` avoids the two rays and a neighborhood of infinity; the small ball avoids the complement of `B` and the parts of the rays above a potential `g`; the two closed sets meet in the upper parts of the rays with the neighborhood of infinity, which is connected.

An earlier plan used a third ray `u` at a limit of `v(c)` and `WakeD.angle_mem`, with an open condition on the pairs `(t, u)`. It is not needed: no limit points of `v` are considered.

# Part B, second version: a priori bounds give one common point

**Theorem B.** Let `b ≥ 2` and suppose `Bounds b`. Then `Wr.DLFib b`.

Replaces `PartB-proof.md` (first version, by the first author). The plan is his: bouquets, disjoint pieces, the maximum of the dilatations instead of the product. Four things are different here; both authors agreed on them:
* A (2.2): the bouquets are cut out of the little sets, not out of the whole Julia set;
* B (sections 4, 5): homotopies of finitely many arcs replace the isotopy classes of maps. **The arc and index statement is 4.3-4.6**;
* C (section 6): each piece is compared with a standard piece, for `c` and for `c'` separately;
* D (section 3): `int K(f_x) = ∅` is proved for `x ∈ ∂M` without bounds and without Sullivan's theorem.

Status: hand proof. *Lean* marks statements of the library; nothing else is checked in Lean. Not used any more: maps `M` over the set of classes, isotopies, twists, cut-off limbs, extra rays, `Bounds b` for parameters other than `c, c'`.

Notation of `PullBack-proof.md`: `S, S', L, y, y', t⁺ = t+ℓ/2^n, t'⁻ = t'-ℓ/2^n, K¹`. `G` = Green's function, `B : ℂ∖K(f_c) → ℂ∖K(f_{c'})` the Böttcher conjugacy, `R_θ(u)` = the point of the ray `θ` with potential `u`.

## 1. Hypothesis and choice of the parameters

**1.1.** For `c` with all copies satellite let `1 = P_0 < P_1 < …` be `renPeriods c` with `1` added, `P_{n+1} ≤ b P_n`.
> `Bounds b`: for every `c ∈ M` with `SatFrom 0 c`, `renPeriods c` infinite and `FeigType (renPeriods c) b` there are `μ > 0` and `n₀` such that for all `n ≥ n₀` the map `f_c^{P_n}` has a quadratic-like restriction `U → V` with `0 ∈ K(U)`, `K(U)` connected and `mod(V∖U) ≥ μ`.

It follows from [DL, Theorem A] (comparison: first version, section 8), even with `μ, n₀` depending on `b` only, since by [DL, 2.2.5] `n₀` depends on the type and on a lower bound for the modulus of `f`, and all `f_c`, `c ∈ M`, have restrictions with one modulus.

**1.2. Both parameters in `∂M`.** Let `F` be the intersection of all copies around the given parameter: compact, connected. Suppose `F` is not one point.
(a) *`∂F ⊂ ∂M`.* Let `z ∈ F ∩ int M` and `V` the component of `int M` that contains `z`. For each copy `C ∋ z`: `V` does not meet the two parameter rays, nor the root, which is in `∂M`; so `V` is in the wake. For `x ∈ V` the critical value never hits `y_x` or `y'_x` under `f_x^{P}`: otherwise the critical point would be preperiodic to a repelling point, and such `x` are in `∂M`. So each of the conditions "`f_x^{kP}(x) ∈ S̄'_x`" in the definition of `C` (`copyM`) is open and closed on `V`, and `V ⊂ C`. Hence `V ⊂ F`, `z ∈ int F`.
(b) *`∂F` has two points.* If `∂F = {p}`, the connected set `ℂ∖{p}` is the disjoint union of the nonempty open sets `int F` and `ℂ∖F`.
**So let `c ≠ c'` be two points of `∂F ⊂ ∂M`. We derive a contradiction.** Both have the same copies, periods and angles, and are not roots. Let `μ, n₀` serve both.
(c) *The classes.* Let `y_n, y'_n` be the classes at level `n`. They are in `∂M`: if a disk `D ∋ y_n` is in `M`, then `τ_n(D)` is open (invariance of domain, `τ_n` is continuous and injective), so `c ∈ int M`.

**1.3. The compact set `E`.** `E` = the set of `y ∈ ∂M` in infinitely many small copies, all satellite, with relative periods `≤ b`. It is compact (`∂M` intersected with a decreasing sequence of finite unions of copies) and contains no root of a copy of finite depth of this kind, as the root has class `1/4`. `y_n, y'_n ∈ E`. For `y ∈ E` the portrait rays of depth `≤ l+3` land at (preimages of) repelling points and depend continuously on `y`, with their landing points. `K(f_y)` is upper semicontinuous.

**1.4. Straightenings.** One constant `K(μ)`: `K(μ)`-qc maps of the plane conjugate `f^{P_n}` near its little sets to `f_{y_n}` (`TnE.e1`, *Lean*). `K_{n,j}`, `1 ≤ j ≤ P_n`, are the little sets of level `n`, `K_{n,1} = K¹_n ∋ c`, `K_{n,j} = f^{j-1}(K¹_n)`. `h_n` is the straightening near `K¹_n`, normalized by `h_n(y_n^{pt}) = β` (`y_n^{pt}` = the point `y` of the portrait of level `n`). On the ql domain `U¹_n` around `K¹_n` all `f^{j-1}`, `j ≤ P_n`, are univalent. `O` = the closure of the critical orbit, `f(O) = O`.

## 2. Bouquets

**2.1. Definition.** For `n ≥ 0` the little sets of level `n+1` in `K_{n,j}` all contain one point, the touching point `α_{n,j}`. With `S̄'` for the portrait of level `n+1` put
  `B_{n,1} := K¹_n ∩ ⋃_{0≤i<q_n} f^{iP_n}(S̄'_{n+1})`, `B_{n,j} := f^{j-1}(B_{n,1})`.
In the plane of `f_y`, `y ∈ E`: `B^♯(y) = K(f_y) ∩ ⋃_i f_y^i(S̄'_{(1)})`, and for depth `k ≥ 2` the same with the portrait of depth `k` and **the little sets of depth `k-1`** in place of `K(f_y)`.
(*The first version had `K(f_y)` here. Then the limbs of `K(f_y)` that are attached to the little sets would belong to the bouquets, and 2.2(ii) would be false.*)

**2.2.** (i) `B_{n,j}` is a full continuum in `K_{n,j}`. (ii) `h_n` maps `B_{n,1}` onto `B^♯(y_n)` and the bouquets of level `n+k` in `K¹_n` onto those of depth `k+1` for `y_n`. (iii) The bouquets of one level are pairwise disjoint; each bouquet of level `n+1` is in one of level `n`. (iv) `α_{n,j}` is in no bouquet of a level `> n`.
*Proof.* (i) Each `K ∩ S̄'` is connected (cut a full continuum at points where two rays land) and all contain `α`. (ii) The cuts are made by pairs of rays landing at one point `p`. By 4.4 the true and the fake pair are homotopic in `S_n∖K¹_n` with the end `p` fixed, so they have the same winding number about each point of `K¹_n∖{p}`: both pairs cut `K¹_n` into the same parts. (iii), (iv) The regions of depth 2 contain no point of the orbit of the `α` of depth 1, nor its companion, nor `β`: the rays that land there have angles outside (1.1 of `PullBack-proof.md`). Two little sets of level `n` meet at most in a point which is `β` for both, and `β` is in no bouquet. ∎

**2.3. Space.** There is `ε > 0` with `dist(X, O∖X) ≥ ε diam X` for all bouquets `X` of levels `n ≥ n₀`, and `dist(α_X, Y) ≥ ε diam Y` for the bouquets `Y ⊂ X` of deeper levels.
**2.4. Nesting.** `Y ⊂ X`, `Y` of level `n+l`, `X` of level `n ≥ n₀`, `l > 16/(ετ)²` ⟹ `diam Y ≤ τ diam X`.
*Proofs:* first version, 2.3 and 2.4, unchanged (with 2.1 as above; for `α_X`: compactness of `E` and 2.2(iv)). In 2.4 the points are `p_m ∈ X'_m ∩ O`, `X'_m` a sibling of the bouquet `X_m ⊃ Y`; their mutual distances are `≥ ετ diam X`.

## 3. `int K(f_x) = ∅` for boundary parameters

**Lemma 3.** *Let `x ∈ ∂M` be in small copies of arbitrarily large period and not a root. Then `int K(f_x) = ∅`.*
*Proof.* Write `f, K, J = ∂K`. Let `W` be a component of `int K`. `f` maps components onto components.
(1) *`W` wanders.* First: a component `W'` that meets a little set `K_*` lies in it. Otherwise there is `z ∈ W' ∩ ∂K_*`. The iterates of `f` are equicontinuous near `z`, and the orbit of `z` under the return map stays in the compact set `K_*`; so the orbits of nearby points stay in the ql domain, so these points are in `K_*`, a contradiction. Now suppose `f^i(W) = f^{i+p}(W)`, `p ≥ 1`. Take a level with `P_n > p`. By `Pb.dense_co` (*Lean*) some image `W'` of `f^i(W)` meets some `K_{n,j}`, so `W' ⊂ K_{n,j}`, and `W' = f^p(W') ⊂ K_{n,j+p}`. These are two different little sets, and they have at most one common point. Contradiction. So all `W_i = f^i(W)` are different.
(2) *Injectivity.* At most one `W_i` contains `0`; replace `W` by a later image, so that `0 ∉ W_i` for `i ≥ 0`. `f` is injective on `W_i`: if `±w ∈ W_i`, then `-W_i = W_i`; a path `γ` in `W_i` from `w` to `-w` and `-γ` form a loop with odd winding number about `0`; `W_i` is simply connected (`K` is full), so `0 ∈ W_i`, a contradiction.
(3) *A coefficient.* Let `D = B̄(a,ρ) ⊂ W` be a closed disk and `0 < τ < 1`. If `f^k(z) = f^j(d)`, `d ∈ D`, put `μ(z) = τ·θ̄/θ`, `θ = (f^k)'(z)/(f^j)'(d)`; `μ = 0` elsewhere and at the preimages of `0`. By (1), (2) `d` and `j-k` are determined by `z`, so `μ` is well defined; `μ(f z)·conj(2z) = μ(z)·2z`; `|μ| ≤ τ`; `μ = 0` off `K`; and **`μ = τ·1_D` on `W`**.
(4) *Rigidity.* `TnE.disk` (*Lean*) gives `r₀ > 1`, a holomorphic `c(t)`, `|t| < r₀`, and qc maps `k_t` with coefficient `tμ`, `k_t f_x = f_{c(t)} k_t`, holomorphic off `K`, `k_t(z)/z → 1`. `k_0` is affine, so `c(0) = x`. Bounded orbits go to bounded orbits, so `c(t) ∈ M`. As `x ∈ ∂M`, `c` is not open, so it is constant. Hence `k := k_1` commutes with `f_x`. In the Böttcher coordinate it commutes with the squaring map near `∞` and is tangent to the identity, so `k = id` off `K`, and by continuity on `J ⊃ ∂W` (*the same argument in Lean: `Ly.noDef`*).
(5) *`k(W) = W`.* `k` maps components of `int K` onto components. `k = id` on `∂W`, so each point of `W` is a value of `k` on `W` (degree). So `k(W) ⊃ W`, and they are equal.
(6) *Contradiction.* Let `A(z) = z + τ·conj(z-a)` on `D`, `A(z) = z + τρ²/(z-a)` outside. This is a homeomorphism of the plane, qc with coefficient `τ1_D` (the two formulas agree on `|z-a| = ρ`). On `W` the maps `A` and `k` have the same coefficient, so `g = A∘k⁻¹` is holomorphic on `W`; it is continuous on `W̄` and `g = A` on `∂W`. So `(g(z) - z)(z-a)` is holomorphic on `W` with constant boundary value `τρ²`; so it is constant. At `z = a` it is `0 ≠ τρ²`. ∎
(5'), (6') *Shorter ending, without `k(W) = W` and without degree (Lean: `Pc.no_corr`, `MLC/PcA.lean`; the whole lemma is `Pc.no_interior`, `MLC/PcC.lean`).* Take `τ = 1/4`. `g = A∘k⁻¹` is holomorphic and injective on `k(W)`, and `g(w) = J(w) := w + ρ²/(4(w-a))` on `∂k(W) = k(∂W) = ∂W`; the maximum principle for `(g(w)-w)(w-a)` gives `g = J` on `k(W)`.
`A` takes the value `a + ρ` at `a + 4ρ/5 ∈ D`, and `J` takes it only at `a + ρ/2`, where `J' = 0`. So `g'` has a zero in `k(W)`, against injectivity.

It applies to `c`, `c'` and to all `y ∈ E`.

**3.1. The disks.** `R_X : ℂ∖X → {|w|>1}` the Riemann map fixing `∞`; `X⟨s⟩ = X ∪ {|R_X| ≤ 1+s}`. For each `η > 0` there is `s > 0`, the same for all bouquets of levels `≥ n₀`, with `X⟨s⟩ ⊂ {dist(·,X) ≤ η diam X}`. *Proof:* first version, 2.5, with Lemma 3 in place of 6.1. The same proof shows: *every Hausdorff limit of normalized bouquets is a full continuum.*
Choose `s`, then `τ`, then `l` as there, `𝓛 = {n₀, n₀+l, …}`, `Q_X = X⟨s⟩ ⊂ Q⁺_X = X⟨2s⟩`. For the bouquets of levels in `𝓛`: the `Q⁺` of one level are disjoint, `Q⁺_X∖X` has no point of `O`, `Q⁺_Y ⊂ int Q_X` for `Y ⊂ X` of the next level, `α_X ∉ Q⁺_Y`, all with definite distances.

## 4. Arcs

**4.1. Data for `N`.** Let `n ∈ 𝓛` be the last level used, `N = n+2`, `A = A_N = {f^k(c) : 0 ≤ k ≤ P_N-2}`, `A'` the same for `c'`, `a = f^k(c) ↦ a' = f_{c'}^k(c')`. Let `δ₀` be with `Q⁺_X ⊂ {G < δ₀}` for all `X` of level `n₀`, for both parameters. `Θ_N` = the angles `2^i t_m, 2^i t'_m, 2^i t_m^+, 2^i t'_m{}^-`, `m ≤ N`.

**4.2. The comparison map.** There is a homeomorphism `Ψ̂` of the plane with `Ψ̂ = B` on `{G ≥ δ₀}` and on all rays with angles in `Θ_N`, and `Ψ̂(a) = a'` for `a ∈ A`.
*Proof.* `Pb.transfer` (*Lean*) over a connected open part, containing `c, c'`, of (the wake of level `N`) `∩ {G_M < δ₀/2}` (minus finitely many points), as in Lemma 2 of `PullBack-proof.md`: for angles of level `m ≤ N` no `2^iθ`, `i ≥ 1`, is in `(t_m,t'_m) + ℤ ⊃ (t_N,t'_N) + ℤ`. The points: `f^k(c)` is the only point of `A` in the open region `f^k(S'_N)`, these regions are disjoint and bounded by rays with angles in `Θ_N`; change the map inside. ∎ Its dilatation is not controlled and is not used.

**4.3. Index statement.** Fix a level `m` and write `t, t', P, g = f^P, K¹` for `t_m, …`. Let `I_0 = [t,t⁺]`, `I_1 = [t'⁻,t']`. `Φ : {0 < Re s < ε} → U¹∖K¹` is the coordinate of `PullBack-proof.md`, section 4: `Φ = h⁻¹∘E`, `Φ(2s) = g(Φ(s))`, `Φ(s+2πi) = Φ(s)`. The *fake ray* of angle `φ` is `u ↦ Φ(2πiφ+u)`.
Call `θ` *admissible* if for each `j ≥ 0` there is `d_j ∈ {0,1}` with `2^{jP}θ ∈ I_{d_j} + ℤ`. Put `φ(θ) = Σ_{j≥0} d_j 2^{-(j+1)} ∈ [0,1]`.

> **Proposition.** Let `θ` be admissible. For small `u` the point `R_θ(u)` has exactly one lift `s = σ_θ(u)` with index `k(s) = 0`, and
>   `|σ_θ(u) - 2πi φ(θ)| ≤ C Re σ_θ(u)`, `Re σ_θ(u) → 0` for `u → 0`.
> `φ(θ)` depends on the angles only. So it is the same for `c` and `c'`.

*Proof.* Assume that `R_θ` lands at a point of `K¹` (true for the angles used here). `Pb.orient` (*Lean*) gives an integer `k(s)`, for `Φ(s) ∈ S̄`, with
 (1) `k(s+2πim) = k(s)+m`, `k` constant on connected sets;
 (2) `-C Re s ≤ Im s - 2πk(s) ≤ 2π + C Re s` for small `Re s`;
 (3) if `Φ(s)` is on a ray with angle in `I_d`, then `k(2s) = 2k(s) + d`.
By (1) there is exactly one lift with `k = 0`. Let `s_0 = σ_θ(u)`. Since `k(2s_0) = d_0`, the point `s_1 := 2s_0 - 2πi d_0` has index `0` and lies over `g(R_θ(u))`, a point of the ray `2^Pθ`, which is admissible with digits `d_1, d_2, …`. Go on while `Re` is `< ε₁`: `s_{j+1} = 2s_j - 2πi d_j`, so
  `s_0 = 2πi Σ_{j<J} d_j 2^{-(j+1)} + 2^{-J}s_J`, `Re s_0 = 2^{-J} Re s_J`.
Stop at the first `J` with `Re s_J ≥ ε₁/2`. By (2) `|s_J| ≤ C₁ ≤ C₂ Re s_J`. The rest of the series is `≤ 2^{-J}`. So `|s_0 - 2πiφ(θ)| ≤ 2^{-J}(C₁+2π) ≤ C Re s_0`. ∎

*Remarks.* 1. `φ` is the inverse of Douady's tuning of angles. 2. Example (period doubling): the angles of level `m+1` in level `m` are `2/5, 3/5` in `[1/3,2/3]`, `7/17, 10/17` in `[2/5,3/5]`; digits `0101…`, `1010…`, so `φ = 1/3, 2/3`, the angles at the fixed point `α`. 3. No uniformity in `m` is claimed or needed: 4.3-4.6 are qualitative, for one `N` at a time.

**4.4. True and fake rays.** *Let `θ` be admissible and `p ∈ K¹` the landing point of `R_θ`. Then the fake ray `φ(θ)` lands at `p`, and near `p` the two arcs are joined by the images of the segments `[σ_θ(u), 2πiφ(θ) + Re σ_θ(u)]`, which tend to `p`.*
*Proof.* These segments lie in one cone `|s - 2πiφ| ≤ C Re s`, so by `StrE.X_chain` (*Lean*) their images under `E` have a diameter `≤ C' dist(·, K(f_{y_m}))`, which tends to `0`; `h⁻¹` is a homeomorphism. ∎

**4.5. The two halves.** `C_i`, `i = 0,1`, is the component of `S'_m∖K¹_m` that contains the rays with angles in `int I_i`.
(a) `C_i` is simply connected: the complement of `S'_m∖K¹_m` in the sphere is connected.
(b) `C_0 ≠ C_1`. Otherwise a path in `C_0`, closed by two rays through `∞`, separates `y'` from `y`, but the connected set `K¹_m` contains both.
(c) `f^{j-1}(C_i)`, `1 ≤ j ≤ P_m`, contains no point of `A`, if `m ≤ N`: `f^{j-1}` is injective on `S̄'_m`, the regions `f^{j-1}(S'_m)` are disjoint, and the points of `O` in `f^{j-1}(S̄'_m)` are in `K_{m,j}`.
(d) For small `η` the set `{Re s = η, 2πν ≤ Im s ≤ π - 2πν}` is mapped by `Φ` into `C_0`, and `{Re s = η, π + 2πν ≤ Im s ≤ 2π - 2πν}` into `C_1`, `ν > 0` fixed: outside the cones at `0`, `πi`, `2πi` the image is in `S'` (`PullBack-proof.md`, 4.1(d), applied to `s` and `2s`), and by 4.3 it is joined there to rays with first digit `0`, resp. `1`.

> **Arc lemma.** *Let `θ, θ'` be admissible with the same first digit `i`, landing at `p ≠ p'` in `K¹_m∖{y,y'}`. Consider*
>   *`w(θ,θ')`: from `p` up the true ray `θ` to potential `δ₀`, along `G = δ₀` through the angles between `θ` and `θ'` in `I_i`, down the true ray `θ'` to `p'`;*
>   *`w^♭(θ,θ')`: from `p` up the fake ray `φ(θ)` to `Re s = η`, along `Re s = η` to `Im s = 2πφ(θ')`, down the fake ray to `p'`.*
> *They are homotopic with fixed ends in `C_i ∪ {p,p'}`, for small `η`. So `f^{j-1}(w)` and `f^{j-1}(w^♭)` are homotopic with fixed ends in `ℂ∖A` (if `p, p' ∉ f^{1-j}(A)`), `1 ≤ j ≤ P_m`.*

*Proof.* Both paths have their interior in `C_i` (true rays with angles in `int I_i`; (d) for the fake path; its vertical parts are joined to the true rays by the segments of 4.4). Near `p` and `p'` connect them by the segments of 4.4. `C_i` is simply connected, so the parts between the segments are homotopic; let the segments tend to `p`, `p'`. Then (c). ∎

**4.6. The tails.** Let `X` be a bouquet of level `m ∈ 𝓛`, `X ⊂ K_{m,j}`, `α_X` its touching point, and `Y ⊂ X` one of level `m+l`.
*Angles.* `α_X = f^{j-1}(p)`, and the rays at `p` are those of level `m+1` in the orbit of `t_{m+1}` that lie in `[t_m,t'_m]`. They are admissible for level `m`, and `2^{P_m}` permutes them. **Both first digits occur**: if all digits were `0` (or all `1`), then `φ = 0` (or `1`), and by 4.4 the ray would land at `y`; but `p ≠ y`. Choose `ϑ_X^0`, `ϑ_X^1` with first digit `0`, `1`, by a rule that uses the angles only. In the same way choose for `Y` the admissible angle `ϑ_Y` (in the plane of `K¹_m`) that corresponds to `ϑ_Y^0`; let `i(Y)` be its first digit.
*Arcs.* `δ_{X,Y} := f^{j-1}(w^♭(ϑ_X^{i(Y)}, ϑ_Y))`, from `α_X` to `α_Y`. For the last level `n` and `a = f^k(c) ∈ A ∩ X`: `p_a` = the landing point on the boundary of `f^k(S'_N)` with the angle `2^k t_N`; `δ_{X,a}` := the arc from `α_X` to `p_a` as above, then a path `ω_a` from `p_a` to `a` in a thin neighbourhood of the little set of level `N` that contains `a`.
*Tails.* For `X` of level `n₀`: `e_X` = the true ray `2^{j-1}ϑ_X^0` from `{G = δ₀}` to `α_X`. Then `e_Y := e_X·δ_{X,Y}`, `e_a := e_X·δ_{X,a}`.

> **Proposition (tails).** *`Ψ̂(e_a)` is homotopic to `e'_a` with fixed ends in `(ℂ∖A') ∪ {a'}`, for all `a ∈ A`.*

*Proof.* `Ψ̂` maps true rays and `{G = δ₀}` to those of `c'`, so `f^{j-1}(w(θ,θ'))` to the path with the same name for `c'`. By the arc lemma for `c`, then for `c'`, `Ψ̂(δ_{X,Y}) ≃ f_{c'}^{j-1}(w'(ϑ_X^i,ϑ_Y)) ≃ δ'_{X',Y'}`; here the digits, so `i(Y)` and the numbers `φ`, are the same. `Ψ̂(ω_a) ≃ ω'_a`: both run from `p_{a'}` into the simply connected region `f_{c'}^k(S'_N)`, in which `a'` is the only marked point. The points `α_X`, `p_a` are not in `A`, so the homotopies can be composed. ∎

It is not claimed that `e_Y` is homotopic to the true ray at `α_Y`. If `i(Y) = 1` it is not: the true ray comes from the other side of `K_{m,j}`.

**4.7. The tree.** In the plane of `K¹_m` the arcs `δ_{X,Y}`, `Y ⊂ X`, form two combs: in the half `i` the spine is a part of `Re s = η`, with a leg down to each `α_Y` with `i(Y) = i`, and one leg down to `α_X`. The two combs meet only at `α_X`. So the union is an embedded tree. For the levels `N` a fan of the `ω_a` is attached to the leg at `p_a`, in the cyclic order of the regions.
*Its trunk:* from outside down to the top of the leg `φ(ϑ_X^0)`; as an arc to `α_X` it is in the access of the fake ray `φ(ϑ_X^0)`, which is the access of the true ray `ϑ_X^0`.
*Normalization of `R_X`:* this access ends at `w = 1`. `ρ_X = {1+s ≤ R_X ≤ 1+2s}`, `m_X^- = R_X⁻¹(1+s)`, `m_X^+ = R_X⁻¹(1+2s)`.

*Into the piece.* `Π_X := Q_X∖⋃_Y int Q⁺_Y`. *Condition on `s`:* `Q⁺_X ⊂ V` for all `X`, with `V = f^{j-1}(U¹_m)`. It holds for small `s`, the same for all levels: `mod(V∖K_{m,j})` is bounded below by `μ`, so `V` contains the `η diam X`-neighbourhood of `X` for some `η = η(μ)`; take `s` for this `η` in 3.1. (Missing in the earlier text; found by the author of `PartB-widths.md`.) Move the tree by a homeomorphism that is radial in the coordinates `R_X`, `R_Y` near the boundary: `V → Q_X` (`V = f^{j-1}(U¹_m)`), and `ℂ∖Y → ℂ∖Q⁺_Y`. The result is **the tree `T_X ⊂ Π_X`** with root `m_X^-` and one leaf `m_Y^+` for each `Y` (for the last level: `Π_X = Q_X`, leaves `a ∈ A ∩ X`).
*This does not change the classes in `ℂ∖A`.* `V` may contain points of `A` near `β`, so the radial motion itself is not allowed. But let `D` be the component of `V ∩ f^{j-1}(S'_m)` that contains `X`. It is simply connected, contains the arcs `δ_{X,Y}`, and its points of `A` are in `X`. Let `Z ⊂ D ∩ Q_X` be a Jordan neighbourhood of `X`. In the annulus `D∖Z` the arcs can be moved into `Z`; this happens in `ℂ∖A`. In `V∖⋃Y` the new arcs are homotopic to the old and to the radially moved ones, and the two that lie in `Q_X∖⋃Y` are homotopic there, as `V∖⋃Y` retracts to it. `Q_X∖⋃Y` has no point of `A` outside the `Y`. ∎

*The whole tree.* `T := ⋃_{X of level n₀} (e_X moved off Q⁺_X) ∪ ⋃_X (ρ_X ∪ T_X)`. The pieces and rings are disjoint, so `T` is a finite union of disjoint embedded trees, each with one point on `{G = δ₀}`; its leaves are the points of `A`. (The rays `e_X` are disjoint and avoid the other bouquets; move them radially off all `Q⁺_X`.) The path in `T` to `a` is homotopic to `e_a` in `(ℂ∖A)∪{a}`: at each `α_X` the trunk is run through down and up in one access, and this cancels. The same for `c'`: tree `T'`.

**4.8. The type.** The planar type of `T_X` (order of the legs, half, position of trunk and `α_X`, fans) is determined by the numbers `φ(ϑ_X^0), φ(ϑ_X^1), φ(ϑ_Y), φ(p_a)`. So it is the same for `c` and `c'`, and for given `b, l` there are finitely many types.

## 5. From arcs to maps, and the lift

**5.1. Lemma (homotopy).** *Let `Ψ` be an orientation preserving homeomorphism of `ℂ` with `Ψ = B` on `{G ≥ δ₀}`, `Ψ(a) = a'`, and suppose that `Ψ` maps the path in `T` to `a` to a path homotopic, with fixed ends in `(ℂ∖A')∪{a'}`, to the path in `T'` to `a'`. Then there is a continuous `H : [0,1]×ℂ → ℂ`, `H_0 = Ψ`, `H_1 = Ψ̂`, with `H_s = B` on `{G ≥ δ₀}`, `H_s(a) = a'`, and `H_s(z) ∉ A'` for `z ∉ A`.*
*Proof.* `A'` has at least two points. By 4.6 and 4.7 `Ψ` and `Ψ̂` map the path in `T` to `a` to homotopic paths. `{G < δ₀}∖T` is simply connected, since `T ∪ {G ≥ δ₀} ∪ {∞}` is connected. So `π₁(ℂ∖A)`, base point on `{G = δ₀}`, is generated by the loop `{G = δ₀}` and the loops "along `T` to `a`, once around `a`, back"; for a tree with several leaves the paths are pushed to one side in the cyclic order. On these generators `Ψ_* = Ψ̂_*`.
Lift both maps to the universal coverings (disks) of `ℂ∖A` and `ℂ∖A'`, equal over one component of the preimage of `{G ≥ δ₀}`. They are equivariant for the same homomorphism. So they are equal over the whole preimage of `{G ≥ δ₀}`, and the point that divides the hyperbolic segment from `Ψ̃(z̃)` to `Ψ̂̃(z̃)` in the ratio `s : 1-s` descends to `H_s(z)`. Near `a` both lifts are in a small horoball at the same parabolic fixed point; horoballs are convex; so `H_s(z) → a'` for `z → a`, uniformly in `s`. ∎

**5.2. Lemma (lift).** *Let `Ψ` be as in 5.1. For `0 ≤ k ≤ P_N-2` there is a homeomorphism `Ψ^{(k)}` with `f_{c'}^k Ψ^{(k)} = Ψ f_c^k` and `Ψ^{(k)} = B` on `{G ≥ δ₀/2^k}`.*
*Proof.* Write `A_k = {f^i(c) : 0 ≤ i ≤ P_N-2-k}`. By induction there are lifts `Ψ^{(k)}, Ψ̂^{(k)}` and a homotopy `H^{(k)}` between them that is `B` on `{G ≥ δ₀/2^k}` and has `H_s^{(k)}(a) = a'` for `a ∈ A_k`, and `H_s^{(k)}(z) = c'` only for `z = c`; and `Ψ̂^{(k)}` is `B` on the rays `Θ_N`.
Step: `H_s^{(k)}(z²+c) - c'` vanishes only at `z = 0`. So it has a continuous square root `L_s(z)`, unique with `L_s = B` near `∞`; `L_0`, `L_1` are homeomorphisms (lifts of homeomorphisms that send `c` to `c'`). For `a ∈ A_{k+1}`: `L_s(a)² + c'` does not depend on `s`, so neither does `L_s(a)`. For `s = 1`: `L_1 = ±B` on each ray of `Θ_N` (`Θ_N` is closed under doubling), with sign `+` near `∞`. So `L_1` maps the region `f_c^i(S̄'_N)` to `f_{c'}^i(S̄'_N)`, which contains `a' = f_{c'}^i(c')` and not `-a'`, as `f_{c'}` is injective on it (`i ≤ P_N-2`). So `L_1(a) = a'`.
`L_s(z) = c'` only for `z = c`: then `H^{(k)}_s(f_c(z)) = f_{c'}(c')`; going down to `H`, `H_s(f_c^{k+1}(z)) = f_{c'}^{k+1}(c') ∈ A'` (if `k+1 ≤ P_N-2`), so `f_c^{k+1}(z) = f_c^{k+1}(c)`. For the finitely many such `z` the value `L_s(z)` lies over a constant, so it is independent of `s`; `L_0` is injective and `L_0(c) = c'`. ∎

## 6. The map `Ψ_N` with one dilatation bound

**6.1. Standard pieces.** For each type (4.8) fix a standard piece `Π_*`: a closed round disk minus disjoint open round disks, a tree `T_*` in it of this type, and marked points on the boundary circles (for the last level: a disk with a tree whose leaves are interior points).

> **Lemma 6.** *There is `K₁`, independent of the level, such that for each bouquet `X` of a level in `𝓛`, for `c` or `c'`, there is a `K₁`-qc homeomorphism `J_X : Π_X → Π_*` that is `w ↦` (rotation angle of `w`) on each boundary curve, in the coordinates `R_X`, `R_Y`, and maps `T_X` to a tree homotopic to `T_*` in `Π_*` with fixed root and leaves.*

*Proof.* (a) *One piece.* `Π_X` is bounded by analytic Jordan curves, `T_X` is an embedded tree; cut along it (with smooth arcs). The rest is a Jordan disk, the same for `Π_*`, with the same cyclic order of the boundary parts. So a qc `J_X` exists, with some constant.
(b) *Compactness.* Suppose that there are `X_k` whose best constants tend to `∞`. Pass to a subsequence: one type; `diam X_k = 1` after affine normalization; the classes converge to `y ∈ E`; the straightenings `h` and the univalent maps `f^{j-1}` (bounded distortion near `K¹_m`, by Koebe and the bounds) converge to homeomorphisms near the limit set; `X_k → X_∞`, `Y_k → Y_∞` in the Hausdorff metric. By 3.1 the limits are full continua, disjoint by 2.3, not points (each `B^♯` of bounded depth contains two points, a landing point of the portrait and its companion, at a distance bounded below on `E`). So `R_{X_k} → R_{X_∞}`, `R_{Y_k} → R_{Y_∞}`, uniformly on compact sets outside, up to the normalizing rotations, and `Π_{X_k} → Π_∞`, a limit piece of the same kind.
*The combs* are images of fixed combs in the `s`-plane (`η` can be fixed, since only the class in `V∖⋃Y` matters, and it does not depend on `η`) under `h_k⁻¹∘E_{y_k}`, so they converge uniformly; at the ends since the landing points are repelling.
*The normalizing rotations converge to the right one.* The tail of the fake ray `φ(ϑ_X^0)` below a small potential has a diameter `d`, uniformly small in `k`, and its image under `R_{X_k}` ends at `w = 1`. By the length-area estimate the image has diameter `≤ C (log 1/d)^{-1/2}`. So in the limit the access also ends at `w = 1`. The same for the `Y_k`.
So the trees `T_{X_k}`, chosen as moved combs, converge uniformly to a tree `T_∞` in `Π_∞` of the same type. There are homeomorphisms `D_k : Π_{X_k} → Π_∞`, equal to `R_{X_∞}⁻¹R_{X_k}` near the outer and `R_{Y_∞}⁻¹R_{Y_k}` near the inner boundary curves and close to the identity in `C¹`, so 2-qc for large `k`. `D_k(T_{X_k})` is uniformly close to `T_∞` with the same root and leaves, so homotopic to it. By (a) there is a qc `J_∞` for the limit piece; `J_∞∘D_k` has a bounded constant. Contradiction. For the last level the same; the points of `A ∩ X` have definite distances from each other, from the `p_a` and from `∂Q_X` (compactness of `E`, critical orbits of `f_y` up to a bounded time). ∎

Here arcs converge, not classes of maps: that two uniformly close trees with the same ends are homotopic is trivial.

**6.2. The map.** `Ψ_N` is
* on each piece: `J_{X'}⁻¹∘J_X`, constant `K₁²`;
* on each ring `Q⁺_X∖Q_X`: `w ↦ w`, constant `1`; it maps `ρ_X` to `ρ_{X'}`;
* on the outer region `Π_∞ = ℂ∖⋃ int Q⁺_X` (`X` of level `n₀`): one qc map, the same for all `N`, `= B` on `{G ≥ δ₀}`, `w ↦ w` on the curves `∂Q⁺_X`, mapping the (moved) rays `e_X` to those for `c'`. It exists: these are disjoint arcs in the same cyclic order.
The boundary values agree, and the curves are analytic, so `Ψ_N` is qc with `K = max(K₁², K_∞)`, **independent of `N`**. By construction it satisfies the hypothesis of 5.1.

## 7. The end

By 5.2 the maps `Ψ_N^{(P_N-2)}` are `K`-qc and equal `B` on `{G ≥ δ₀2^{-(P_N-2)}}`. A subsequence converges to a `K`-qc homeomorphism `H`, `H = B` off `K(f_c)`. So `H f_c = f_{c'} H` on the closure of `ℂ∖K(f_c)`, which is the plane by Lemma 3. `TnE.disc` (*Lean*) gives a holomorphic `c(t) ∈ M`, `|t| < r₀`, `r₀ > 1`, `c(0) = c`, `c(1) = c'`. As `c ≠ c'` it is open, so `c ∈ int M`. But `c ∈ ∂M`. ∎

## 8. What was wrong, and what is thin

1. First version, 2.2 and 5.2(a): the limbs of `K(f_c)` at the little sets were forgotten. With 2.1 and the arcs nothing about them is needed.
2. My first repair of 5.2(a) was also wrong: I claimed that the wake intervals `(t_N,t'_N)` shrink to a point. For period doubling they decrease to about `(0.41245, 0.58755)` (found by the first author). Here only the angles `Θ_N` occur, and they are stable over the wake of level `N`.
3. *Least detailed now:* Lemma 6 (convergence of the pieces, and `D_k`), then the step "into the piece" in 4.7. 4.3-4.6 are complete at the level of `PullBack-proof.md`.
4. Standard facts used without proof: invariance of domain in the plane (1.2(c)); Misiurewicz parameters are in `∂M` (1.2(a)); the degree argument in Lemma 3(5); generators of `π₁` of a disk minus a finite set (5.1).
5. Bounds are used at all levels `n ≥ n₀` (2.3, 2.4, 6.1), for `c` and `c'` only.

**`sullivan_no_wandering_domains`** (library no-wandering-domains; read, not built): for every rational `f : ℂ̂ → ℂ̂` of degree `≥ 2` and every Fatou component `U`, `¬ IsWandering f U`, where `IsWandering` = the components of the forward orbit are pairwise disjoint. This would replace steps (2)-(6) of Lemma 3 and would hold for all `x`, but it needs a translation to the sphere. A text search finds no `sorry`, `axiom` or `native_decide` in its sources; the README states the three standard axioms, which I did not check by a build. It is written for Lean 4.33. The files of the library that are not ported here have about 54,000 lines together (not all of them may be needed). Lemma 3 makes it unnecessary.

## 9. Lean: sizes (guesses)

| part | lines |
|---|---|
| 1.2, 1.3 | 500 |
| 2 (bouquets, space, nesting) | 1200-1600 |
| 3 (no interior: 600; disks: 500) | 1000-1200 |
| 4.2-4.6 (index, arcs) | 900-1300 |
| 4.7, 4.8 (trees) | 700-1100 |
| 5 (homotopy, lift) | 900-1200 |
| 6 (standard pieces, compactness) | 1500-2500 |
| 7 | 200 |
| together | 7000-9500 |

`Pb.transfer`, `Pb.orient`, `Pb.dense_co`, `StrE.X_chain`, `TnE.disk`, `TnE.disc`, `TnE.e1` are used as they are. No Lean is planned while `Bounds b` is only a citation. Lemma 3 does not depend on `Bounds b` and could be formalized on its own.

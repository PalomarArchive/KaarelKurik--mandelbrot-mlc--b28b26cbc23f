# Package E of `TuningConstruct-plan.md`: continuity of the straightening. Paper proof

**Reviewed by hand 2026-12-23 (main session): every lemma, no gap found. In Lean since 2026-12-23: `MLC/TnEA.lean` to `MLC/TnEJ.lean`, no hypotheses (`TnE.clsLim`, `TnE.lyu413`, `TnE.chiCont`).**

Targets: `HC.Lyu413` and `Tun.ChiCont` (`MLC/HybridCharts.lean`, `MLC/Tun.lean`). Planned files: `MLC/TnE*.lean`.

## 0. The statement, and what changed against the plan

`ClsLim`: let `y_k → y₀` in `M`; `g_k : U'_k → U_k` quadratic-like of class `y_k`; `g₀ : V' → V` quadratic-like, `0 ∈ K(g₀)`; every compact `C ⊆ V'` is in `U'_k` for large `k`, and `g_k → g₀` uniformly on `C`. Then `g₀` has class `y₀`.

* `Lyu413` is `ClsLim` with the superfluous hypotheses `Nrm g_k`, `Nrm g₀`. All of [DH85]'s generality is needed: `limclass`, `compact_cls` use it for the compact set of pairs. There is no reason to weaken it; the proof below is not harder in general.
* `ChiCont` follows from `ClsLim` by `Tn.resOff`, `Tn.persist`, `Tn.semi`, `McL.mcM71`, `McM.mcm511`. Without `Nrm` in `ClsLim` no rescaling of `f_c^n` is needed. (*Lean*: `chiCont_of : ClsLim → ChiCont`, checked, `~/.cache/mlc-scratch/tne/A.lean`.)

**Tests.** (a) `y₀ = 1/4`, `y₀ ∈ ∂M`: Step 1 below. (b) `y₀` a center, `g_k` with `y_k ≠ y₀`: `y_k → y₀` is a hypothesis, no contradiction. (c) The sources `U'_k` may be much larger than `V'`, or bad: `g_k` has also a restriction with source `W_k` near `V'`, `W_k ⊆ U'_k`; both have the same filled set (`mcm511`), so the class is the same and `0` does not escape from `W_k`.
(d) Thin `V'`: only one compact subset of `V'` is used, a neighbourhood of `K(g₀)`. (e) Without `0 ∈ K(g₀)` it would be false. I see no counterexample; the statement is true as it stands.

**Against the sketch in the plan.** E3 by multipliers and E4 (possible non-hyperbolic components) are replaced by ONE argument for all components of the interior of `M`. It uses no classification of components, no Fatou theory, no neutral or parabolic cycles, no J-stability theorem, no measure of the Julia set, not `Qch.charts`:

> If the class `y` of `g₀` is in `int M`, then no map near `g₀` (with a fixed point near a chosen repelling fixed point `β` of `g₀`) has a critical orbit that hits this fixed point; otherwise Misiurewicz parameters would converge to a point of the interior. So in the linear family through `g₀` and `g_k`, on parameter disks of radius `r_k → ∞`, the backward orbit of `β` moves holomorphically.
> Its closure contains `∂K(g₀)`. By Słodkowski and Bers-Royden there are homeomorphisms `H_k` of ℂ with dilatation `→ 1`, `H_k → id`, and `H_k(K(g₀)) ⊆ K(g_k)`. So the hybrid conjugacies `h_k`, which are conformal a.e. on `K(g_k)`, have a limit that is conformal a.e. on `K(g₀)`.

## 1. Coordinates: pairs

**Definition.** `Pair p R ρ`: `R > 1`, `ρ < 1`, `p` holomorphic and injective on `|w| < R` with `|p| ≤ ρ`. Its map is `G_p : p(w) ↦ w²`, `|w| < 1`. `Kp p` = the points `x = p(w_0)` with a sequence `|w_i| < 1`, `w_i² = p(w_{i+1})`. The critical point of `G_p` is `p(0)`, its critical value `0`.

**Lemma Z (from quadratic-like maps to pairs).** Let `g₀(ψ t) = φ(t²)`, `χ = φ⁻¹`, `k = χ ∘ ψ`, `|k| ≤ r₀ < 1`. Choose `a < a₁ < 1` with `r₀ < a²`. For large `k`, `P_k(t) = χ(g_k(ψ t))` is defined on `|t| ≤ a₁`, `P_k → t²` uniformly, and `P_k'(0) = 0`, as `0` is the critical point of `g_k`.
So `P_k(t) = v_k + σ_k(t)²`, `σ_k(t) = t √((P_k(t) - v_k)/t²)`, `v_k → 0`, `σ_k → id`. By a contraction (`ApproximatesLinearOn`) `σ_k` has an inverse `s_k` on `|t| < a₂`, `a < a₂ < a₁`, `s_k → id`. Put `R = a₂/a`,
  `p_k(w) = (k(s_k(a w)) - v_k)/a²`, `p(w) = k(a w)/a²`.
With `ψ_k(w) = ψ(s_k(a w))`, `φ_k(w) = φ(v_k + a² w)`: `g_k(ψ_k w) = φ_k(w²)`. So `g_k : W_k → V''_k`, `W_k = ψ_k(|w| < 1) ⊆ U'_k`, is quadratic-like by definition, with coordinate `χ_k = φ_k⁻¹` and `p_k = χ_k ∘ ψ_k`. `Pair p_k R ρ`, `Pair p R ρ` with one `ρ < 1`, and `p_k → p` uniformly. `χ_k(K(g_k)) = Kp p_k`.
A homeomorphism `h` with the properties `Cj`, `Hl` of 2.1 gives the hybrid conjugacy `h ∘ χ_k`, so the class (as in `Str.exists_hybrid`). ∎

From here all is about pairs; ℂ is the plane of the coordinate `χ`.

## 2. E1: one bound for all pairs with the same `ρ`

**2.1.** `Cj p ρ K h y`: `h` is a `K`-qc homeomorphism of ℂ, `h(p 0) = 0`, `h(w²) = f_y(h(p w))` for `|w|² < (1+ρ)/2`, `h(Kp p) = K(f_y)`. (The set of these `p(w)` is a neighbourhood of `Kp p`, since `|w_i|² ≤ ρ` on `Kp p`.) `Hl p h`: `h` is complex differentiable at a.e. point of `Kp p`.

**Theorem E1.** For every `ρ < 1` there is `K` such that for every pair `(p, R)` with this `ρ` and `p(0) ∈ Kp p` there are `h` and `y ∈ M` with `Cj p ρ K h y`, `Hl p h`.
Proof: that of `Str.exists_model`, `Str.Mod.straighten`, with the constants kept. No compactness argument is needed, as each constant is explicit:
* `mot_ext`: at time `s` the dilatation is `(1+|s|)/(1-|s|)` (`BersR.isQCAnalytic` gives `normInf ≤ |s|`).
* `extend` for `m(t) = p(s t)`, `|m| ≤ ρ < ρ₁ := (1+ρ)/2`, `s² = (ρ₁+1)/2`: in step (A) the time is `1/(1+δ)`, `δ = (ρ₁-ρ)/(4ρ₁)`, and `l = min(1/2, (ρ₁-ρ)/(4(2ρ₁+1)))`, because the difference quotient of `m` at `0` is at most `2ρ₁` on `|t| ≤ 1` (maximum principle). In step (B) the time is `log(1/l)/log(1/(s l))`. All depend on `ρ` only.
* `L = (s/c) Ω⁻¹`: a linear map does not change `K` (`isQCGeometric_affine_comp`).
* `straighten`: the invariant coefficient is bounded by that of `L` (`Mod.bound`), and `normInf ≤ (K-1)/(K+1)` (`isQCAnalytic_of_isQCGeometric`).
`straighten`, `extend` and `exists_model` as registered say only `∃ K` after the map; so they are repeated in the new files with the quantifiers in the other order. ∎

**2.2 (Uniq).** `Cj` and `Hl` for `(h, y)` and `(h', y')`, `y, y' ∈ M` ⇒ `y = y'`: `h' ∘ h⁻¹` is a `Str.Trans`; `Trans.eq`. ∎

## 3. E2: limits

**Hull lemma.** `K` compact, `Z` connected and unbounded, `Z ∩ ∂K = ∅` ⇒ `Z ∩ K = ∅`.

**Lemma 3 (Lim).** Pairs `q_n → p` uniformly on `|w| < R`, all with `R, ρ`; `Cj q_n ρ K h_n y_n`; `Cj p ρ K₀ h₀ x`; `x, y_n ∈ M`, `y_n → y'`. Then for a subsequence `h_n → h'` locally uniformly, and `Cj p ρ K h' y'`.
Proof. *Normalization.* `ĥ_n(z) = h_n(z + q_n(0))/c_n`, `c_n = h_n(1 + q_n(0))`, fixes `0, 1`; by `exists_subseq_tendstoLocallyUniformly_isQCGeometric` `ĥ_n → ĥ`. `c_n` is bounded below: `K(f_{y_n})` contains a fixed point of modulus `≥ 1/2` (their sum is 1), and `ĥ_n` is bounded on `|z| ≤ 2`.
Above: `f_x` has a fixed point `b ≠ 0`; so `G_p` has a fixed point `w₀² = p(w₀)`, `w₀ ≠ 0`; `p(w) - w²` is not identically 0, since `p` is injective; by Hurwitz (`HC.hurwitz`) there are `w_n → w₀` with `q_n(w_n) = w_n²`, a point of `Kp q_n`; so `|h_n(q_n w_n)| ≤ 2`, and `ĥ_n(q_n(w_n) - q_n(0)) → ĥ(p(w₀) - p(0)) ≠ 0`. So `c_n → c ≠ 0` for a subsequence and `h' = c ĥ(· - p(0))`.
*Dynamics*: pass to the limit in `h_n(w²) = h_n(q_n w)² + y_n`.
*Image.* `T = h' ∘ h₀⁻¹` has `T ∘ f_x = f_{y'} ∘ T` near `K(f_x)`, `T(0) = 0`. So `T(K(f_x))` is compact, in `K(f_{y'})`. It contains with a point `T(z)` its preimages: let `f_x(±v) = z`; `T(v)² = T(-v)²`, and `T` is injective, so `T(-v) = -T(v)`. It contains the fixed point `T(b) ≠ 0`, so by `McL.dense_pre` it contains `∂K(f_{y'})`. The complement of `T(K(f_x))` is connected and unbounded (`RootActual.Kf_full`); by the hull lemma `K(f_{y'}) ⊆ T(K(f_x))`. ∎

## 4. E3: the Beltrami disk

**Lemma 4 (Disc).** `Cj p ρ K h x`, `Hl p h`, `Cj p ρ K' h' y'`, `x, y' ∈ M`. Then `x = y'`, or `x` and `y'` are both in `int M`.
Proof. `T = h' ∘ h⁻¹` conjugates `f_x` to `f_{y'}` near `K_x`. Let `μ` be its coefficient on `K_x`, `0` elsewhere. It is `f_x`-invariant (`TnF.coeff_inv`; `K_x` is totally invariant). `E_t`, `|t| < r₀`, `r₀ > 1`: the principal solution for `tμ`, holomorphic in `t` (`mrmt_holomorphic_dependence_principal`).
`E_t ∘ f_x ∘ E_t⁻¹` is holomorphic outside one point, so entire, and it folds the plane as `z²` does: by `quad_of_fold` it is `a(ζ - E_t(0))² + E_t(x)`. Evaluate at `E_t(1)`: `a(t) = (E_t(1+x) - E_t(x))/(E_t(1) - E_t(0))²`, holomorphic. So `k_t = a(t)(E_t - E_t(0))` conjugates `f_x` to `f_{c(t)}`, `c(t) = a(t)(E_t(x) - E_t(0))` holomorphic. `k_t` is a homeomorphism of ℂ and fixes `0`, so `c(t) ∈ M`.
`T ∘ k_1⁻¹` is a hybrid conjugacy of `f_{c(1)}` to `f_{y'}` (`T`, `k_1` have the same coefficient on `K_x`), and `k_0` one of `f_x` to `f_{c(0)}`. By `Trans.eq` `c(1) = y'`, `c(0) = x`. If `x ≠ y'`, `c` is not constant, so open, and its image is in `M`. ∎
No gluing (`Str.glue`) is needed. This is also the tool for package H (`Deform`).

## 5. Misiurewicz parameters

**Lemma 5.1.** `c₀ ∈ M`, `f_{c₀}^j(0) = b`, `f_{c₀}(b) = b`, `|2b| > 1` ⇒ `c₀ ∉ int M`.
Proof. Let `c₀ ∈ int M`. Near `c₀` there is a holomorphic fixed point `b(c)` (a root of `1 - 4c`), `b(c₀) = b`. Put `u_i(c) = f_c^{j+i}(0) - b(c)`. Then `u_{i+1} = u_i (u_i + 2b(c))`, and `|u_i|` is bounded near `c₀`, uniformly in `i`, since `c ∈ M`. `u_0` is not identically 0: otherwise `f_c^{j+1}(0) = f_c^j(0)` for all `c`, false for `c = 1`.
Let `m ≥ 1` be the order of the zero of `u_0` at `c₀`, `u_i = (c - c₀)^m q_i`. The `q_i` are bounded near `c₀` by the maximum principle, uniformly in `i`; but `q_i(c₀) = (2b)^i q_0(c₀) → ∞`. ∎

**Lemma 5.2 (repelling is topological).** `F, G` holomorphic near `x, x'`, `h` a homeomorphism of neighbourhoods, `h(x) = x'`, `h ∘ F = G ∘ h` near `x`, `F(x) = x`, `|F'(x)| > 1` ⇒ `|G'(x')| > 1`.
Proof. The local inverse `s` of `F` maps a small disk `B` into a compact subset of `B`. `t = h ∘ s ∘ h⁻¹` maps the bounded open set `O = h(B)` into a compact subset of `O`, and `G ∘ t = id`; `G` is injective near `x'`, so `G'(x') ≠ 0` and `t` is holomorphic. For small `ε > 0` also `x' + (1+ε)(t - x')` maps `O` into `O`; its iterates are bounded, so by Cauchy `(1+ε)|t'(x')| ≤ 1`. ∎

**Lemma 5.3 (Rep).** `Cj p ρ K h x`, `f_x(b) = b`, `|2b| > 1` ⇒ there is `w₀ ≠ 0`, `|w₀|² ≤ ρ`, `p(w₀) = w₀²`, `h(p w₀) = b`, and `p'(w₀) ≠ 2w₀`. (The multiplier of `G_p` is `2w₀/p'(w₀)`; 5.2 for `h⁻¹`.)

**Lemma 5.4 (NoHit).** In Lemma 3 (with `h_n → h'`) let `w_n → w₀`, `q_n(w_n) = w_n²`, `p(w₀) = w₀²`, `|2h₀(p w₀)| > 1`, and suppose that the critical orbit of `G_{q_n}` hits the fixed point `w_n²` for every `n`. Then `y' ∉ int M`.
Proof. `b_n = h_n(q_n w_n)` is a fixed point of `f_{y_n}`, `b_n → b' = h'(p w₀)`. By 5.2 for `h' ∘ h₀⁻¹`, `|2b'| > 1`, so `|2b_n| > 1` for large `n`. `f_{y_n}^j(0) = b_n` for some `j`; by 5.1 `y_n ∉ int M`; and `y_n → y'`. ∎

## 6. E4: the motion

**Lemma 6.1 (Fam).** `q_n → p`, `w₀` as in 5.3. There are `r_n → ∞` such that for large `n` and `|λ| < r_n`, `p_λ = p + λ(q_n - p)` is a pair with `R' = (1+R)/2`, `ρ' = (1+ρ)/2`, and `G_{p_λ}` has a fixed point `β_n(λ)² = p_λ(β_n(λ))`, holomorphic in `λ`, `β_n(0) = w₀`. If `|λ_n| < r_n`, then `p_{λ_n} → p` uniformly on `|w| < R'`, and `β_n(λ_n) → w₀`.
Proof. `r_n` with `r_n² sup|q_n - p| ≤ 1`, `r_n → ∞`. On `|w| ≤ R'`, `|p(w) - p(w')| ≥ c|w - w'|`, and `λ(q_n - p)` has a small derivative there: injective. The fixed point is that of the contraction `w ↦ w - (p_λ(w) - w²)/(p'(w₀) - 2w₀)` near `w₀`; it is a uniform limit of iterates that are holomorphic in `λ`. ∎
(`R'`, `ρ'` must not depend on `w₀`; otherwise the conjugacy `h₀` used to choose `w₀` is not one for `ρ'`.)

**Lemma 6.2 (Mot).** Let `r > 1` and `p_λ = p + λ(q - p)`, `β(λ)` for `|λ| < r` as in 6.1, and suppose that for no `|λ| < r` the critical orbit of `G_{p_λ}` hits `β(λ)²`. Let `Cj p ρ K h x`, `Cj q ρ K₁ h₁ y₁`. Then there is a homeomorphism `H` of ℂ, quasiconformal with `normInf ≤ 1/r`, `H(z) = z` for `|z| ≥ 1`, and `H(Kp p) ⊆ Kp q`.
Proof. *Lifts.* `𝒮_0 = {β}`; `𝒮_{J+1}` = the holomorphic `ω` on `|λ| < r` with `|ω| < 1` and `ω² = p_λ(ω')`, `ω' ∈ 𝒮_J`. `𝒮_J ⊆ 𝒮_{J+1}`. For `ω' ∈ 𝒮_J`, `p_λ(ω'(λ)) ≠ 0` for all `λ`: otherwise `0, ω'(λ), …, β(λ)` is a hit. So `p_λ(ω')` has exactly two holomorphic roots `±ω` on the disk, of modulus `< 1`.
(i) Each finite chain of `G_p` that ends at `w₀` is the value at `λ = 0` of elements of the `𝒮_J`. (ii) If `ω₁, ω₂ ∈ 𝒮_J` agree at one `λ`, they are equal: by induction `ω₁² = ω₂²`, this has no zero, and the disk is connected.
*Extension.* Let `E` be the backward orbit of `p(w₀)` under `G_p`. By (i), (ii) `s ↦ p_{rs}(ω(rs))` is a holomorphic motion of `E` over the unit disk with values in `|z| ≤ ρ < 1`; let the points with `|z| ≥ 1` rest. Słodkowski (`Slod.slodkowski`) and Bers-Royden (`BersR.isQCAnalytic`) at `s = 1/r` give `H`, with `H(E) ⊆ Kp q`, as `p_1 = q`.
*Hull.* `h(E)` is the set of all preimages of the fixed point `h(p w₀) ≠ 0` of `f_x`; by `dense_pre` `∂Kp p ⊆ closure E`. `Kp q` is closed, so `H(∂Kp p) ⊆ Kp q`. `Z = H⁻¹(ℂ ∖ Kp q)` is connected and unbounded and does not meet `∂Kp p`; so `Z ∩ Kp p = ∅`. ∎

**Lemma 6.3 (Weak).** `S` compact; `h_n → h'` locally uniformly, all `K`-qc; `h_n` complex differentiable a.e. on `T_n`; `H_n` homeomorphisms of ℂ with coefficients of norm `κ_n → 0`, the identity on `|z| ≥ 1`, `H_n(S) ⊆ T_n`. Then `h'` is complex differentiable a.e. on `S`.
Proof. `H_n → id` locally uniformly: every subsequence has a convergent one (`H_n` fixes `1`, `2`), the limit is `(1+ε)`-qc for each `ε`, so conformal, so the identity. So `u_n = h_n ∘ H_n → h'`. `H_n⁻¹` maps null sets to null sets, so a.e. on `S` `|∂̄u_n| ≤ κ_n |∂u_n|`.
By `exists_subseq_weakGradient_package` the partial derivatives of `u_n` converge weakly in `L²_loc` to those of `h'`, and are bounded in `L²` on balls. For a test function `θ`: `∫ θ 1_S ∂̄h' = lim ∫ θ 1_S ∂̄u_n = 0`, as `|∫ θ 1_S ∂̄u_n| ≤ κ_n ‖θ‖₂ ‖Du_n‖_{L²(ball)}`. So `∂̄h' = 0` a.e. on `S`. ∎

## 7. The theorem

**Theorem.** Pairs `q_n → p` (uniformly on `|w| < R`, one `ρ`), critical points not escaping, `q_n` of class `y_n → y₀`. Then `p` has class `y₀`: there is `h'` with `Cj p ρ K h' y₀`, `Hl p h'`.
Proof. By E1, 2.2: `h_n` for `(q_n, y_n)` with one `K`, and `h₀` for `(p, x)`, `x ∈ M` the class of `p`; all with `ρ' = (1+ρ)/2`. Lemma 3: `h_n → h'` (subsequence), `Cj p ρ' K h' y₀`.
**Step 1.** Lemma 4 for `h₀, h'`: `x = y₀`, and we are done with `h₀`; or `x ∈ int M`. (So all cases with `y₀ ∈ ∂M` or `x ∈ ∂M` are done.)
**Step 2.** Let `x ∈ int M`. Then `x ≠ 1/4`, so `f_x` has a fixed point `b` with `|2b| > 1` (the multipliers are `1 ± s`, `s ≠ 0`). Take `w₀` from 5.3 and the family 6.1.
*Claim: for large `n` there is no hit for any `|λ| < r_n`.* Otherwise there are infinitely many `n` and `λ_n` with a hit for `Q_n = p + λ_n(q_n - p)`, and `Q_n → p`. By the hit the critical point of `Q_n` does not escape, so E1 gives classes `z_n ∈ M`; for a subsequence `z_n → z'`, and Lemma 3 gives `k'` with `Cj p ρ' K k' z'`. By 5.4 `z' ∉ int M`. By Lemma 4 for `h₀, k'`: `z' = x ∈ int M` or `z' ∈ int M`. Contradiction.
**Step 3.** By the claim and 6.2 there are `H_n` with `normInf ≤ 1/r_n → 0`, `H_n(Kp p) ⊆ Kp q_n`. By 6.3 with `S = Kp p`, `T_n = Kp q_n`: `Hl p h'`. ∎

*Lean*: `main_of` in `~/.cache/mlc-scratch/tne/B.lean` states E1, 2.2, Lemmas 3, 4, 5.3, 5.4, 6.1-6.3, `1/4 ∉ int M` and the compactness of `Kp` as `Prop`s and derives this theorem from them (no `sorry`; the three standard axioms). The lemmas and Lemma Z were proved afterwards; the final form is `TnE.main` in `MLC/TnEJ.lean`.

*Why this covers non-hyperbolic components:* Step 3 never asks what `K(g₀)` looks like inside. A set of positive area on which `∂̄h' ≠ 0` could only arise if `K(g_k)` missed a part of `K(g₀)` of area bounded below; `H_k(K(g₀)) ⊆ K(g_k)`, `H_k → id` with dilatation `→ 1` excludes it.

## 8. Lemmas, sizes, what exists

| File | content | lines | risk |
|---|---|---|---|
| TnEA | 5.1, 5.2, `1/4 ∉ int M`, hull lemma | 250 | low |
| TnEB | E1: quantified `mot_ext`, `extend`, model, `straighten` | 450 | low, mostly repeated from `StrG`, `StrH`, `StrI` |
| TnEC | pairs, `Kp` compact, 2.2, 5.3 | 250 | low |
| TnED | Lemma 3, 5.4 | 350 | low-medium |
| TnEE | Lemma 4 | 350 | low-medium |
| TnEF | 6.1 | 200 | low |
| TnEG | 6.2 | 300 | medium: bookkeeping of lifts |
| TnEH | 6.3 | 200 | low-medium |
| TnEI | Lemma Z | 350 | medium: `σ_k`, its inverse |
| TnEJ | section 7, `clsLim`, `Lyu413`, `ChiCont` | 200 | low: `main_of`, `chiCont_of` are written; Lemma Z must be connected |

Sum about 2900 (guess; the plan said 3500).

Exists already: `Str.Trans.eq`, `Str.strUnique`, `Mod.bound`, `Mod.mu_spec`, `Mod.mu_zero`, `Mod.image_K`, `quad_of_fold`, `hol_quot`, `quot_hol`, `quot_det`; `Slod.slodkowski`, `BersR.isQCAnalytic`; `mrmt_holomorphic_dependence_principal`; `exists_subseq_tendstoLocallyUniformly_isQCGeometric`, `exists_subseq_weakGradient_package`, `isQCAnalytic_of_isQCGeometric`, `isQCGeometric_affine_comp`;
`McL.dense_pre` (from `Near.Schottky`, which is proved), `RootActual.Kf_full`, `HC.hurwitz`, `McM.mcm511`, `McL.mcM71`, `LitRen.Mod.sqrt_ball`, `TnF.coeff_inv`; `Tn.resOff`, `Tn.persist`, `Tn.semi`. `Tn.coCompact` and `Qch.charts` are not used.

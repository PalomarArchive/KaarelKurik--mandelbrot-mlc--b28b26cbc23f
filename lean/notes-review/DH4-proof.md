# `HC.DH4` without leaves: a paper proof

Status, 2026-12-23. Sections A-C are the CURRENT proof (second version). In Lean: `Dh.core` (the main step of B, direction 1) and the tools in `MLC/DhA.lean`, `MLC/DhB.lean`. The rest is on paper only. Sections A-C were checked by the main session, and the same repair was found independently by another agent (Lyubich99-plan.md, section 1, with a counterexample to the old Lemma D). NOT PURSUED at the moment: if Lyubich99-plan.md section 3 is carried out, `DH4` is not used by anything.
Sections 0-5 are the FIRST version. It has a GAP, found while formalizing Lemma D (see "The gap"), and is superseded. Section 0 (the reduction) is still used.

**Statement.** `F l`, `|l| < r`, is a holomorphic family of quadratic-like maps with fixed target `Q` and sources in a compact `T ⊆ Q`. Let `E = {l : F l has class y}`. Then `E` is the whole disk, or `0` is not an accumulation point of `E`.

**Result.** It holds for every `y ∈ M`, without leaves, centers, J-stability or Fatou components. The class `y` near a map of class `y` is given by the vanishing of a holomorphic function; then the identity theorem applies.

## A. Setup

By section 0 it is enough to prove (L): if `g = F 0` has class `y` and `F_{s_k}` has class `y` for some `s_k → 0`, `s_k ≠ 0`, then `F_s` has class `y` for all small `s`.
Coordinates of the target, critical value at `0` (`TnE.Pair`): `g` is `p w ↦ w²` and `F_s` is `q_s w ↦ w²`, `|w| < R`, `q_0 = p`, `|p|, |q_s| ≤ ρ < ρ₁ < 1`, `q_s(w)` holomorphic in `(s, w)`. Fix `s₀ < s₁ < R` with `ρ₁ < s₀²`.

* *One tubing.* `θ_s` is a quasiconformal homeomorphism of the plane with `θ_s ∘ p = q_s` on `|w| < s₁` and `θ_s = id` on `|z| ≥ ρ₁`; its coefficient is holomorphic in `s` at almost every point and is `O(|s|)`. (A cut-off, `θ_s = id + κ · (q_s p⁻¹ − id)`; or Slodkowski and Bers-Royden.)
* *The coefficient `ν_s`.* On the complement of `p{|w| < s₀}` it is the coefficient of `θ_s`; on `p{|w| < s₀} \ K(g)` it is the pull-back by the iterate of `g` that first leaves; on `K(g)` it is `0`. The iterate does not depend on `s`. So `ν_s(z)` is holomorphic in `s` for a.e. `z`, `‖ν_s‖ = O(|s|)`, `ν_s = 0` on `|z| ≥ ρ₁`, and `ν_s` is `g`-invariant.
* `φ_s` is the principal solution for `ν_s`: tangent to the identity at infinity.

## B. The criterion

**Lemma.** For small `s`: `F_s` has class `y` if and only if `φ_s(z) = z` for all `|z| ≥ ρ₁`.

1. Let `F_s` have class `y`. By `Dh.core` with `h₀ = θ_s` there is a conjugacy `φ` of `g` to `F_s`, conformal a.e. on `K(g)`, with `φ = θ_s` outside `p{|w| < s₀}`. Its coefficient is that of `θ_s` there, is `g`-invariant, and is `0` on `K(g)`: it is `ν_s`. `φ = id` near infinity, so `φ = φ_s` by uniqueness. So `φ_s = θ_s = id` on `|z| ≥ ρ₁`.
2. Let `φ_s = id` on `|z| ≥ ρ₁`. `φ_s ∘ θ_s⁻¹` is conformal on the (connected) complement of `θ_s(p{|w| ≤ s₀})` and is the identity near infinity, so it is the identity. So `φ_s ∘ p = q_s` on `s₀ < |w| < s₁`. `φ_s g φ_s⁻¹` is holomorphic because `ν_s` is invariant, and is `F_s` on an annulus, so it is `F_s`. `φ_s` is conformal a.e. on `K(g)`: `F_s` has class `y`. ∎

## C. The end

For fixed `z`, `s ↦ φ_s(z)` is holomorphic near `0`: `φ_s = id + C((1 − M_s S)⁻¹ ν_s)` in `L^p`, `p > 2`, with `M_s` the multiplication by `ν_s`, an analytic function of `s` with values in the bounded operators (`ν_s = Σ s^n a_n`, `‖a_n‖ ≤ C r^{−n}` by Cauchy).
For `|z| ≥ ρ₁`, `φ_s(z) − z` vanishes at the `s_k → 0`, so it vanishes for all small `s`. By B.2 every such `F_s` has class `y`. ∎

There is no power series for the unknown, no uniform constant, no weak limit, and no domain is lost.

**Missing in Lean:** the tubing `θ_s` with a coefficient holomorphic in `s`; `ν_s`; B.2 and the identification `φ = φ_s` in B.1; the holomorphic dependence in C (the ported theorem has only `t μ`); the passage from `F l` to pairs `q_s`; section 0. Rough guess: 1000-1500 lines.

## Remark (not checked): the class in a Banach slice

`s` can be a point `q` of a Banach ball of pairs instead of a number. Then `q ↦ φ_q − id` on `|z| ≥ ρ₁` is an analytic map to a Banach space of holomorphic functions, and the class `y` near `p` is its zero set.
Also `π(q) = φ_q g φ_q⁻¹` has class `y` for every `q`, and by B `π(q) = q` exactly if `q` has class `y`. So `π` is an analytic map onto the class that is the identity on it. An analytic idempotent has a submanifold as image (H. Cartan), with tangent space the image of `Dπ`; codimension one would mean that `ker Dπ` is one-dimensional.
Two points are open: `π(q)` is controlled only on a slightly smaller disk than `q`, so `π` is not a self-map of one Banach ball; and nothing here computes `ker Dπ`.

## The gap in the first version

Lemma D (section 2 below), step 1: `h₀ = id + χ (F_s⁻¹ q − id)` needs `q = φ_μ g φ_μ⁻¹` holomorphic on the whole support of `χ`. That support meets `A₀'`, where `μ` need not vanish; there `q` is not holomorphic, and `F_s − q` small in the sup norm gives no control of `h₀` in `C¹`.
For two pairs that are both holomorphic on `|w| < R` the lemma is true and proved: `Dh.close`. But it gives the conjugacy on a smaller disk `|w| < s < R`, so `ν` is in a larger space than `μ`. Infinitely many steps would lose the domain, and sections 3 and 4 do not follow.

---

# First version (superseded)

## 0. Reduction to a local statement

(L) *If `λ₀` is an accumulation point of `E`, then `E` contains a neighborhood of `λ₀`.*

(L) gives `DH4`: `E` is closed in the disk (`TnE.clsLim`; the critical orbit stays in `T`, and the sources converge because every map has degree 2 over `Q`). So the set of accumulation points of `E` is closed, and by (L) open and contained in `E`. The disk is connected.
In (L), `λ₀ ∈ E` because `E` is closed. Translate: `λ₀ = 0`, `g = F 0` has class `y`, `s_k → 0`, `s_k ≠ 0`, `F_{s_k}` has class `y`.

## 1. Setup

* `W ⋐ Q` a disk with analytic boundary, `K(g) ⊆ W`; `D' = g⁻¹(W) ⋐ W`; `A = W \ D'`; `A₀` a compact annulus in the interior of `A` that separates its boundary curves; `A₀'` the same in the interior of `A₀`. `D ⊇ closure D'` a slightly larger closed disk, with `g(D) \ W` and `D \ D'` disjoint from `A₀`.
* `X`: the `μ ∈ L^∞(ℂ)` with `μ = 0` outside `W`, `μ = 0` on `A \ A₀`, `μ = 0` a.e. on `K(g)`, and `μ(g z) · conj(g'(z)) / g'(z) = μ(z)` a.e. on `D'`. It is a complex linear subspace, closed under bounded weak limits.
  The condition on `A \ A₀` is essential. It makes `φ_μ` conformal near `∂W` and on both sides of `∂D'`, so `q_μ = φ_μ g φ_μ⁻¹` is holomorphic on a neighborhood of `φ_μ(closure D')` of uniform size, and no domain is lost in the steps below.
* `φ_μ`: the principal solution, `φ_μ(z) = z + C(μ + μSμ + μSμSμ + …)(z)`, for `‖μ‖ ≤ κ₀` small. With a fixed `p > 2`: `φ_μ = id + Σ_n T_n(μ,…,μ)`, `T_n` multilinear, `‖T_n‖ ≤ A B^n` as maps to bounded functions.
* `G(μ, s) = F_s ∘ φ_μ − φ_μ ∘ g` in `C(D)`, for small `μ ∈ X` and small `s`. `G(0,0) = 0`. Expanding `F_s(z + η)` in `s` and `η` shows that `G` is a power series in `(μ, s)`, with coefficients bounded by a geometric majorant. Its linear part in `μ` is `L₀ω = g' · Cω − (Cω) ∘ g`.

If `G(μ, s) = 0`, then `F_s` has class `y`: `φ_μ` conjugates `g` to `F_s` near `K(g)` and is conformal a.e. on `K(g)`; `φ_μ(K(g))` is the filled Julia set of the restriction `φ_μ(D') → φ_μ(W)` of `F_s`, and of `F_s` itself by `McM.mcm511`.

## 2. Close maps of one class: small dilatation

**Lemma D.** There are `C, d₀ > 0` such that for `μ ∈ X` and `s` small, with `F_s` of class `y` and `d = ‖G(μ, s)‖ ≤ d₀`, there is `ν ∈ X` with `G(ν, s) = 0` and `‖ν − μ‖ ≤ C d`.

Proof. Put `φ = φ_μ`, `q = φ g φ⁻¹`; `q` has class `y`, and `|F_s − q| ≤ d` on `φ(D)`.
1. *The annulus.* Near `φ(∂D')` the branch of `F_s⁻¹ ∘ q` near the identity is holomorphic, at distance `O(d)` from it with its derivative (Cauchy; the critical point is far). Let `χ` be a fixed cut-off, `1` near `∂D'` and `0` near `∂W`, with gradient supported in `A₀'`. `h₀(z) = z + χ(z)(F_s⁻¹(q z) − z)` is a diffeomorphism of the annuli with `|coefficient| ≤ C d`, holomorphic outside `A₀'`, the identity near `φ(∂W)`, and `F_s ∘ h₀ = q` near `φ(∂D')`.
2. *The complement of `K`.* Pull back by the dynamics: `Θ` from `φ(W) \ K(q)` to `φ(W) \ K(F_s)`, `Θ q = F_s Θ`, coefficient `≤ C d`; and `Θ = id` outside `φ(W)`.
3. *Across `K`.* Let `H` be a global straightening of `q` (`straighten'`: a conjugacy of the model map to `f_y`, conformal a.e. on `K(q)`). `H ∘ Θ⁻¹` is a tubing for `F_s`; let `k` be the straightening with that tubing. By uniqueness of the class (`TnE.uniq`) `k` goes to `f_y` too. `k Θ H⁻¹` is conformal on the complement of `K(f_y)`, commutes with `f_y`, and fixes infinity, so it is the identity (Böttcher uniqueness, `TnH.boett_uniq`). So `h = k⁻¹ H` is a homeomorphism of the plane that extends `Θ`, conformal a.e. on `K(q)`, with coefficient `≤ C d`.
4. `h ∘ φ` is tangent to the identity at infinity, so it is `φ_ν` for its coefficient `ν`. The composition formula gives `‖ν − μ‖ ≤ C d`. `ν ∈ X`: `h₀` is holomorphic outside `A₀'`, `φ⁻¹(A₀') ⊆ A₀`, and `h ∘ φ` conjugates `g` to `F_s`. `G(ν, s) = 0` on `D'` by the conjugacy, and on `D \ D'` because `F_s h₀ = q` there. ∎

`C` does not depend on `μ`, `s`, `d`. This is what makes the bound in section 3 uniform in `m`.

## 3. One coefficient

**Lemma S.** Let `μ₁, …, μ_{m−1} ∈ X`, `P(s) = Σ_{i<m} μ_i s^i`, and `G(P(s), s) = e_m s^m + O(s^{m+1})` in `C(D)`. Then there is `μ_m ∈ X` with `L₀ μ_m = −e_m` and `‖μ_m‖ ≤ C ‖e_m‖`. So `G(P(s) + μ_m s^m, s) = O(s^{m+1})`.

Proof. For large `k`, `P(s_k)` and `d_k = ‖G(P(s_k), s_k)‖ = |s_k|^m (‖e_m‖ + o(1))` are small, and `F_{s_k}` has class `y`. Lemma D gives `ν_k = P(s_k) + s_k^m ω_k` with `G(ν_k, s_k) = 0`, `ω_k ∈ X`, `‖ω_k‖ ≤ C(‖e_m‖ + o(1))`.
Expand: `0 = e_m s_k^m + s_k^m L₀ ω_k + o(|s_k|^m)`, because the derivative of `G` in `μ` at `(P(s_k), s_k)` tends to `L₀` in norm. So `L₀ ω_k → −e_m`. A weak limit `μ_m` of a subsequence is in `X` with the same bound, and `L₀ω_k(z) → L₀μ_m(z)` for each `z`, because the Cauchy kernel is in `L^q(W)`, `q < 2`. ∎

The start is `m = 1`, `P = 0`: `G(0, s) = F_s − g = O(s)`.

## 4. Convergence

`e_m` is the coefficient of `s^m` in `G(P(s), s)`. The linear part `L₀P(s)` has degree `< m`, so it does not contribute. With the majorant `N(a, s)` of `G − L₀` (a convergent series with coefficients `≥ 0`, `N(0,0) = 0`, `∂_a N(0,0) = 0`):
`‖μ_m‖ ≤ C · [s^m] N(Σ_{i<m} ‖μ_i‖ s^i, s)`.
So `‖μ_m‖ ≤ a_m`, where `a(s) = Σ a_m s^m` is the analytic solution of `a = C N(a, s)`, `a(0) = 0`. Hence `μ(s) = Σ μ_m s^m` converges in `X` for `|s| < ρ'`, and `G(μ(s), s)` vanishes to infinite order at `0`, so `G(μ(s), s) = 0` for `|s| < ρ'`. By section 1 every `F_s`, `|s| < ρ'`, has class `y`. This is (L). ∎

## 5. What is in the project, and what is missing

There: `exists_lp_fixedPoint_beltrami`, `isPrincipalSolution_unique`, `cauchyTransform_*`, `Analysis/WeakLimits/WeakCompactness` (ported); `Str.straighten` and `TnE.straighten'`, `TnE.uniq`, `TnE.clsLim`, `TnH.boett_uniq`, `McM.mcm511`, `BersR.det_wir` and the composition lemmas of `StrB`.
Missing: (a) the expansion `φ_μ = id + Σ T_n` as a multilinear series, and the majorant of `G` (the ported theorem has one parameter, `t μ`); (b) Lemma D, above all a straightening with a prescribed tubing (`e1` chooses its own); (c) Lemma S; (d) the convergence; (e) the reduction and the closedness of `E`.
Rough guess: 2000-3000 lines, most of it in (a) and (b).

# `Bdry` (package Y12): local connectivity of M at the closures of hyperbolic components

## 0. Decision

Route (ii), Yoccoz's inequality, but WITHOUT wakes, limbs, copies, the decoration theorem, closed disks, or the roots of components:

* Section 1: the set of points where a compact connected set in the plane is not locally connected is empty or uncountable. So for MLC the field `yoccoz` is needed only outside a COUNTABLE set.
  All parameters with a parabolic cycle (roots of primitive and satellite components, 1/4, all rational boundary points) are countable, and they can be left out. (So can the Misiurewicz parameters.)
* Section 2: at a parameter with an irrationally indifferent cycle, Yoccoz's inequality on connected subsets of M gives local connectivity directly.
* Attracting parameters are interior points.

The price: `Bdry` "exactly as stated" (all `c` with `InHyp c`) is NOT proved. At a parabolic parameter local connectivity follows only together with that at all other points outside a countable set,
including the infinitely renormalizable ones. The chain up to `mlc₇₅` has to accept a countable exceptional set (section 3).

## 1. Countable exceptions

Let X be compact and connected in the plane. X is *good* at q if q has arbitrarily small connected neighborhoods in X (not necessarily open: this is `LCAt`).

**Lemma.** If X is not good at p, there is ε > 0 such that for every 0 < ρ < ε there is a bad point q with |q - p| = ρ.

Proof. There is ε such that the component C of p in Z = X ∩ closedBall(p, ε) is not a neighborhood of p in X. So there are x_k → p in X \ C, in components C_k ≠ C of Z. Boundary bumping: C_k meets the sphere of radius ε
(X is not in the open ball, since else Z = X = C). By connectedness, C_k has a point q_k at distance ρ from p, for large k. Let q be a limit point of (q_k). If X is good at q, a connected neighborhood V of q in X, V ⊆ Z,
contains q_k for infinitely many k, so x_k is in the component of q in Z for these k. Components of Z are closed, so p is in it as well; it is C, and x_k ∈ C, a contradiction. ∎

So the bad points form an empty or an uncountable set. Lean: MLC/BdA.lean, `bad_spheres`, `cik_of_countable`, `lcAt_of_countable`.

## 2. Irrationally indifferent parameters

Let c₀ have a cycle of exact period n with multiplier λ₀, |λ₀| = 1, not a root of unity.

**2.1 Coordinates.** λ₀ ≠ 1, so there is an analytic x(c) near c₀ with f_c^n(x(c)) = x(c), of exact period n; m(c) is its multiplier, m(c₀) = λ₀. By `prop_9_2` there is an injective holomorphic Ψ on a disk about λ₀ with Ψ(λ₀) = c₀, such that
f_{Ψ(λ)} has an n-cycle of multiplier λ, and the cycle with multiplier near λ₀ is unique. So m(Ψ(λ)) = λ near λ₀.

**2.2 Rotation data.** Let x be a repelling fixed point of f_c^n, c ∈ M, of exact period n, and let the ray θ land at x. Its period under doubling is nq. The q angles 2^{nj}θ, sorted in [0, 1) as s_0 < … < s_{q-1}, are moved by 2^n as
s_j → s_{j+a}, with a prime to q: f_c^n preserves the cyclic order of rays at x (`Dyn.order_iter`), and a bijection of a finite cyclically ordered set that preserves the order is a rotation. This statement is about θ, n, q alone, not about c: if the same ray θ lands
at a repelling point x' fixed by f_{c'}^n, the same s, a serve for c'.

**2.3 The rays are constant on connected sets.** Let K ⊆ M be connected, near c₀, |m| > 1 on K. If a ray θ of period nq, q ≥ 2, lands at x(c₁) for one c₁ ∈ K, it lands at x(c) for all c ∈ K. The set E of these c is open in K by stability. Its complement is open: let c ∈ K \ E,
and let θ' land at x(c); it lands at x(c') for c' near c. If θ also lands at x(c'), then by [Mil00b, Lemma 2.7] (`cases_of`) θ = 2^i θ' mod 1 (the other case, all rays fixed by 2^n, is excluded by q ≥ 2); i is a multiple of n; so θ lands at x(c), a contradiction.

**2.4 Yoccoz's inequality** (`TnF.yocIneq`): with 2.2, 2.3, for all c ∈ K there is L with exp L = m(c) and |L - 2πi a/q|² ≤ (2 n log 2 / q) Re L, for ONE pair (a, q). So |L - 2πi a/q| ≤ 2 n log 2 / q, and m(K) is in a disk about e(a/q) with radius O(1/q).

**2.5 Small sets.** For every ε there is δ: if m(c₁) is δ-close to λ₀ for one c₁ ∈ K, then m is ε-close to λ₀ on K. For Re L = log|m(c₁)| → 0, so L - 2πi a/q → 0 and e(a/q) → λ₀; as λ₀ is not a root of unity, q → ∞. Use 2.4.

**2.6 End.** Let B be a small closed disk about λ₀, W = Ψ(B), and V the component of c₀ in M ∩ W. V contains Ψ(B ∩ closed unit disk), as this is connected and in M. If V is not a neighborhood of c₀ in M, there are c ∈ M \ V with m(c) as near to λ₀ as we like; let K be the component of c in
M ∩ W. K does not meet V, so |m| > 1 on K. By boundary bumping K meets Ψ(∂B). This contradicts 2.5. ∎

Hypotheses used: none beyond the library (`Quad.Charts` = `Qch.charts`, `SatTextbook` are theorems). NOT used: `DHT`, `SchFacts`, `RootBoundary` for new purposes, tuning.

## 3. The chain (done)

`yoccoz : ∀ c, ¬ T.InfRen c → LCAt c` is used only at the leaves of `Wr.reduction`. MLC/BdE.lean has `Wr.Out`, `Wr.sizes`, `Wr.dich`, `Wr.reduction` once more without this field (`Out₀`, `sizes₀`, `dich₀`, `reduction₀`), with the hypothesis
`∃ E : Set M, E.Countable ∧ ∀ c ∉ E, ¬ T.InfRen c → LCAt c` in `reduction₀`, and `Bd.lcAt_of_countable` at the leaf. `mlc_two` is the top theorem from two open inputs:
* `Core`: `LCAt d` for `d ∈ Mrep` with no renormalization;
* `Ren`: `LCAt c` for `c ∈ Mrep` with at least one and finitely many renormalization periods.
`YocCite` implies both (`core_of`, `ren_of`), and `mlc_yoc` is the top theorem from `YocCite` in this way.

## 4. Lean

| file | content |
|---|---|
| MLC/BdA.lean | section 1; `bad_continuum`, `bad_no_cut` (a bad point is in small continua of bad points that no closed set with finitely many points in X cuts), `cik_of_traps` |
| MLC/BdB.lean | 2.2, combinatorial part: `rot_comb` |
| MLC/BdC.lean | 2.2 - 2.5: `rep_data`, `ineq`, `lands_const`, `num`, `small` |
| MLC/BdD.lean | 2.1, 2.6: `exists_sec`, `cik_irr`, `bdry`; `par_countable`, `mis_countable`, `off_countable` |
| MLC/BdE.lean | section 3 |

# `Centers.QcDisk` without Mori's theorem

Goal: `Centers.QcDisk` from `CoverFacts.PlaneUnif`, `Ident.RiemannMapping`, `Annul.RingQc`. These are available in `mlc₃₆`.
Estimate: 300-450 lines of Lean. No stability of quasi-geodesics is needed.

Use of `ParamFacts.Mori` (grep): only through `ParamFacts.qcDisk`, in `TopCharts.lean` (`mlc₁₇`) and `TopSibling.lean` (`mlc₂₀`); all later top files pass it on.

Notation: `D` open unit disk, `d` its hyperbolic distance (`Moving.dD`, `d(x,0) = log((1+|x|)/(1-|x|))`), `φ_a(z) = (z-a)/(1-āz)`.
Data: `h` homeomorphism of the plane with dilatation at most 3, `Ψ, Ψ'` Jordan charts, `h(Ψ(cl D)) = Ψ'(cl D)`, `h(Ψ p) = Ψ'(p')`, `|p|, |p'| ≤ 1/3`.
Let `g : cl D → cl D` be the bijection with `Ψ' ∘ g = h ∘ Ψ`, and `k` its inverse. "Uniform" means: independent of `h, Ψ, Ψ', p, p'`.

## 1. `g` is a homeomorphism of `cl D` with `g(D) = D`
`g` and `k` are continuous, because `Ψ', Ψ` are homeomorphisms of the compact `cl D` onto their images (`RootMap.lift_tendsto`).
Let `a ∈ D` and suppose `|b| = 1` for `b = g(a)`. Choose a circle `a + r e^{2πit}` in `D`. The map `(s,t) ↦ k(s g(a + r e^{2πit}))`, `0 ≤ s ≤ 1`, takes values in `cl D`, and never the value `a`:
`k(w) = a` only for `w = b`, but `|s g(..)| < 1` for `s < 1`, and for `s = 1` the value is the point `a + r e^{2πit} ≠ a`. So the circle is freely homotopic in `ℂ \ {a}` to a constant, but it has winding number 1 about `a`. Contradiction. The same holds for `k`.
So `g` on `D` is a lift of `h` in the sense of `MotionFacts.HL` (`Ψ`, `Ψ'` are injective, so their derivatives do not vanish).

## 2. Large scales
`MotionFacts.coarse` for `g` and `k`: with a uniform `C ≥ 1`, `d(gx, gy) ≤ C(1 + d(x,y))` and `d(x,y) ≤ C(1 + d(gx, gy))`.
Because `d(p,0), d(p',0) ≤ log 2 ≤ 1`: `d(x,0) ≤ 1 + C(2 + d(gx,0)) ≤ C(3 + d(gx,0))`. With `α = 1/C` this gives
(2.1) `1 - |gx| ≤ e⁴ (1 - |x|)^α`.
From `|u-v|² ≤ e^{d(u,v)} (1-|u|²)(1-|v|²)` (`Moving.sq_of_dD`) and (2.1): there is a uniform `K` with
(2.2) `|gx - gy| ≤ K ρ^α` if `1-|x| ≤ ρ`, `1-|y| ≤ ρ` and `d(x,y) ≤ log 40`.

## 3. Small scales
`coarse` says nothing for `d(x,y) → 0`; this needs a separate argument.
Claim: for each `r ∈ (0,1)` there is a uniform `ρ₁ > 0` such that `|φ_u(v)| ≤ ρ₁` implies `|gu - gv| ≤ 6r`.
After Möbius maps (`HL.rebase`) `u = g(u) = 0`. Let `A = g{|z| ≤ ρ₁}`. The ring `D \ A` has modulus `m ≥ log(1/ρ₁)/(6π)` in the normalization `{0 < Im z < m}/ℤ` (`ring_big`).
Its core curve has hyperbolic length at most `π/m`, so by Schwarz-Pick it lies in `{|φ_c| ≤ (e^{π/m}-1)/(e^{π/m}+1)}` for a point `c` of the curve. The choice `ρ₁ = exp(-6π²/log(1+r))` makes this less than `r`.
The curve winds around `A`, so `|φ_c| < r` on `A` (`wind_ball`). As `0 ∈ A`: `|c| < r`, and `|q| ≤ |c| + 2|φ_c(q)| < 3r` for `q ∈ A`. Undoing the Möbius map costs a factor 2.

## 4. Radii
Let `|η| = 1`, `y(s) = (1-s)η`, `0 < s ≤ ρ ≤ 1/2`. For `2s ≤ 1/2`, `d(y(s), y(2s)) ≤ log 40`, so `|g y(s) - g y(2s)| ≤ K (2s)^α`. With `Λ = K/(1 - 2^{-α})`, induction on `n` for `ρ/2^n < s` gives
(4.1) `|g y(s) - g y(ρ)| ≤ Kρ^α + Λ(ρ^α - s^α)`.
Step: `K(2s)^α = Λ((2s)^α - s^α)`. Start `s > ρ/2`: (2.2).

## 5. Interior points
Given `ε > 0`, choose `ρ ≤ 1/4` with `(3K + 2Λ)ρ^α ≤ ε`, then `ρ₁ ≤ 1` from step 3 with `6r ≤ ε`, and `δ = ρρ₁/2`. Let `a, b ∈ D`, `|a-b| ≤ δ`.
* `1-|a| ≥ ρ/2`: `|φ_a(b)| ≤ |a-b|/(1-|a|) ≤ ρ₁`, so `|ga-gb| ≤ 6r ≤ ε`.
* `1-|a| < ρ/2`: then `1-|b| < ρ`. Let `a*, b*` be the points of modulus `1-ρ` on the radii of `a, b`. Then `|a*-b*| ≤ 3ρ`, so `d(a*,b*) ≤ log 40` (`Moving.dD_of_sq` with `T = 9`), and `|ga-gb| ≤ 2(K+Λ)ρ^α + Kρ^α ≤ ε` by (4.1) and (2.2).

## 6. Boundary points
For `a, b ∈ cl D` with `|a-b| ≤ δ` use `ta, tb`, `t → 1-`: `|ta - tb| ≤ δ`, and `g` is continuous on `cl D`. ∎

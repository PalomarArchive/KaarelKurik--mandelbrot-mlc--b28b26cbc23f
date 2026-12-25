# `CanonProof.CoreArea`: Gauss-Bonnet for the convex core of a disk with `p` holes

Goal: `CanonProof.CoreArea` from `Annul.ExtRiemann` alone (a theorem from `Ident.RiemannMapping`). Estimate: 800-1100 lines of Lean.

Notation: `Y = U \ ⋃ K_i`, `λ = Cusp.lam Y`. Ends `e`: the `p` holes and the outer end `0`. `P_e` on `S_e = {0 < Im z < h_e}`: the annular covers, period 1, end at `Im z → 0`. `A_e = P_e{0 < Im z < h_e/2}`.
Known (`CanonI.sys`, `Sys.triv`, `AF.lam`, `Gauss.lam_curv`): `P_e` is injective mod `ℤ` on the lower half strip; the `A_e` are disjoint; `λ(P_e z)|P_e'(z)| = (π/h_e)/sin(π y/h_e)`;
`V = u_x - i u_y`, `u = log λ`, is `C¹` on `Y` with `(∂_x + i∂_y)V = λ²` (`AF.univ` gives the universal covering, so no uniformization theorem is needed).

## 1. Turning numbers
`P'` has a logarithm `ℓ` on the strip, `ℓ(z+1) = ℓ(z) + 2πi N`. Claim: `N = -1` at a hole, `N = +1` at the outer end.

(1.1) Let `R` be holomorphic of period 1 with `R' ≠ 0` on a strip, injective mod `ℤ` on `{0 < Im z < δ}`, `Γ_y(t) = R(t + iy)`, `0 < y₁ < y₂ < δ`. Then `N = wind(Γ_{y₂}, R(iy₁)) + wind(Γ_{y₁}, R(iy₂))`.
`(R(z + iσs) - R(z))/(iσs)`, `s = y₂ - y₁`, `0 ≤ σ ≤ 1`, is nonzero, is `R'(z)` for `σ = 0`, and equals `∫_0^1 R'(z + iσsu) du`, hence is continuous. So `N` is the winding number about 0 of `t ↦ R(t + iy₂) - R(t + iy₁)`.
`R(τ + iy₂) - R(σ + iy₁)` has a logarithm on the square `0 ≤ σ, τ ≤ 1`; the increment along the diagonal is the sum of the increments along two sides.

(1.2) Let in addition `K` be a full continuum with `R ∉ K`, `R → K` for `Im z → 0`, and `wind(Γ_y, k) = -1` for `k ∈ K`. Then `N = -1`.
`{R(iy) : 0 < y ≤ y₁}` accumulates at a point of `K`; so `wind(Γ_{y₂}, R(iy₁)) = wind(Γ_{y₂}, k) = -1`. For fixed `y₂` join `q = R(iy₂)` to `∞` outside `K` (exterior Riemann map); for small `y₁` the curve `Γ_{y₁}` avoids this arc, so `wind(Γ_{y₁}, q) = 0`.

(1.3) Holes: `K = K_i`; the winding number is `FunnelFacts.AC_turn` with `AC_of`.

(1.4) Outer end: let `ψ : 𝔻 → U` be a Riemann map with `ψ(0) ∈ K_0`, `Q = ψ⁻¹ ∘ P_0`, `R = 1/Q`. Then `R` maps to `|w| > 1` and `|R| → 1`. For `t < h_0/2` the set `{|w| ≤ 1} ∪ R{0 < Im z < t}` is open:
a thin annulus `r < |v| < 1` misses `ψ⁻¹` of the `K_i` and of the compact curve `P_0{Im z = t}`; `Q{0 < Im z < t}` is open and closed in it and meets it, so contains it. So `R` is an annular cover at `closedBall 0 1` of `(1/Q)(strip)`, and (1.2) applies.
From `P_0 = ψ(1/R)`: `P_0' = ψ'(Q) · (-R'/R²)`, so `N = 0 + (-1) - 2·(-1) = 1`.

## 2. The cutoff
For `0 < η < 1/8`: `χ_e(y) = 0` for `y ≤ (1/2 - 2η)h_e`, `= 1` for `y ≥ (1/2 - η)h_e`, smooth, increasing. `Φ = 0` off `Y`, `Φ(P_e z) = χ_e(Im z)` on `A_e`, `Φ = 1` on the rest of `Y`.
* For `t < h_e` the set `P_e{0 < Im z ≤ t}` is closed in `Y`: near a point `w` of `Y` only `{ε ≤ Im z ≤ t}` matters, and this has compact image.
* `Y \ ⋃ P_e{0 < Im z < t_e}` is compact, `t_e < h_e/2`: the removed sets together with the ends are neighborhoods of the ends (`Collar.nhd`; (1.4) for the outer end).
So `Φ` is `C¹` with compact support in `Y`, `0 ≤ Φ ≤ 1`, and `Φ = 1` on the core.

## 3. The integral
Stokes (`Gauss.by_parts`): `∫ Φ λ² = -∫ (Φ_x + iΦ_y) V`, and the integrand vanishes off `⋃ A_e`. On `A_e` substitute `w = P_e(z)`, `0 ≤ Re z < 1`:
`conj(WΦ · P') = iχ'(y)` and `V(P z)P'(z) + ℓ'(z) = W(log (π/h)/sin(πy/h)) = i(π/h)cot(πy/h)`. So
`-∫_{A_e} = ∫∫ χ'(y)[(π/h)cot(πy/h) + iℓ'(x+iy)] dx dy = (π/h)∫χ' cot(πy/h) dy - 2πN_e ≤ (π/h_e) cot(π(1/2 - 2η)) - 2πN_e`.
Sum: `area(core) ≤ ∫Φλ² ≤ -2π(1 - p) + Σ_e (π/h_e) tan(2πη)`. Let `η → 0`. ∎

# `SepFact` for every `a ∈ M` ([McM94, Corollary 6.7]): paper proof

`K` the filled Julia set, connected; `v ∈ K`, not an interior point, `P^l(v)` a repelling periodic point. A *piece* at `v` is a subset `E ⊂ K∖{v}`, open and closed in `K∖{v}` (`McL.Pc`).

## N0. Truth test
The statement: if `x, w ∈ K∖{v}` are in the same component `S` of the complement of the star of `v` (`v` and the rays that land at `v`), they are in the same component of `K∖{v}`.
* `a = 1/4`: only repelling cycles are concerned; nothing special. * One ray at `v`: `S` is the complement of an arc, and the claim is that `K∖{v}` is connected; true.
* `0` on the orbit of `v`: the proof does not use the dynamics near `v`. * Components and quasi-components of `K∖{v}` could differ; the proof shows that `K ∩ S` is connected, so this is not needed.
* No ray at `v`: impossible, but not needed: then `K∖{v}` has no proper piece by N1, for any `v`.

## N1. Theorem (no dynamics at `v`)
*Let `E` be a piece at `v`; let the rays of angles `a < b` land at points of `E` and of `K∖({v} ∪ E)`. Then a ray of angle `θ ∈ (a, b)` lands at `v`.*

`A = E ∪ {v}`, `B = K∖E` are compact, `A ∩ B = {v}`, `A ∪ B = K`. `u(z) = dist(z, A) − dist(z, B)` is continuous; on `K` it is zero only at `v`. So (*) `u(z) = 0` and `G(z) → 0` imply `z → v`.
Half-plane `H = {Re ζ > 0}`, `Ψ(ζ) = Φ(exp ζ)`, `G(Ψ(ζ)) = Re ζ`. `σ(θ, ρ)` = half circle in `H` with center `2πiθ` and radius `ρ`.

*Step 1: there are `θ ∈ [a, b]`, `ρ₀ > 0` such that `u∘Ψ` has a zero on `σ(θ, ρ)` for every `ρ < ρ₀`.* If not, each `θ ∈ [a, b]` has arbitrarily small half circles on which `u∘Ψ` has no zero, so a constant sign. Finitely many of the intervals that they span cover `[a, b]`; take a cover with the least number of intervals, so that none contains another.
An interval that contains `a` has a half circle that meets the ray `a` near its end, so its sign is negative; the sign at `b` is positive. `[a, b]` is connected, so an interval of negative and one of positive sign overlap. Neither contains the other, so the half circles meet: contradiction.

*Step 2: length and area.* In the coordinate `ζ = exp(w) + 2πiθ`, `|Im w| < π/2`, `σ(θ, e^s)` is the vertical segment `Re w = s`. The area of the image of `s < Re w < s + 1` is at most that of `{0 < G < e^{s+1}}`, and tends to `0` for `s → −∞`. By Cauchy-Schwarz there is `s' ∈ (s, s+1)` such that the image of `σ(θ, e^{s'})` has length at most `ε(s) → 0`.

*Step 3.* This image contains a zero of `u`, near `v` by (*), and a point of the ray `θ`. So the ray `θ` is near `v` at the potential `e^{s'}`, and also at `e^s` (Koebe, `small_step`). So it lands at `v`; as `v ∉ E`, `v ∉ K∖({v} ∪ E)`, `θ ≠ a, b`.

## N2. `SepFact`
Let `D = K ∩ S`. If `D` is not connected, `D = D₁ ⊔ D₂`, open and closed in `D`. The complement of the star is open, so `D` is open and closed in `K∖{v}`, and so are `D₁, D₂`: pieces.
Each nonempty piece contains a landing point: it has boundary points of `K` (`Pc.near`), and preimages of the fixed point `β` are dense in the boundary (`McL.dense_pre`) and are landing points. Let the rays `a`, `b` land in `D₁`, `D₂`, `a < b < a + 1`. By N1 for `D₁` on `(a, b)` and for `D₂` on `(b, a+1)`, two rays land at `v` that separate the rays `a` and `b` (`StarRot.sep`).
But `S` with the rays `a`, `b` is connected and does not meet the star.
The star is closed: finitely many rays land at `v`, as `P^l(v)` is repelling.

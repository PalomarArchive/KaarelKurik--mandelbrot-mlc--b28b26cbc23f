# `Annul.RingQc` from the ring definition of quasiconformality

Notation. `Qc κ h` (`Centers.Qc`): for conformal embeddings `e`, `e'` of round annuli `1 < |w| < R`, `1 < |w| < R'` with `h(e(A)) = e'(A')`: `log R ≤ κ log R'` and `log R' ≤ κ log R`. The modulus of a
ring is `H = log R / 2π`; its strip is `S_H = {0 < Im z < H}`, period `1`, and `ex z = exp(-2πiz)` maps it onto the round annulus. No orientation is assumed for `h`.

Used: `PlaneUnif`, `ExtRiemann`, `Schoenflies` (all available in the top theorem), Schottky, `QcCompo.thick`, Gehring's theorem for the metric definition (`Gehr.MQc`, `BersR.sq_norm_le_det`).

## 1. The image of a ring is a ring
Let `e₁` be a chart of a bounded ring with complement `K ∪ E` (`K` a full continuum, `E` closed). `h(e₁(A))` has an annular cover `P : S_H → h(e₁(A))` (`exists_AC`), and `h∘e₁∘ex` lifts to a homeomorphism of
strips with inverse `L`, `L(v+1) = L(v) ± 1`, `h(e₁(ex(L v))) = P v` (`lift_ring`). If `P v = P v'`, then `ex(L v) = ex(L v')`, so `L v' = L v + j` and `v' = v ± j`. So `e'(ex v) := P v` is a well-defined chart of
`h(e₁(A))`. For a compact subring of ANY chart, `K` and `E` come from `Side.data` (after turning the annulus inside out if necessary).

## 2. Weak quasisymmetry
As in `qSmall`, with `κ` in place of `3`: the ring `δr < |w-a| < r`, `log(1/δ) = 2πκH₀`, has an image of modulus at least `H₀` by `Qc`, so by `thick`: `|z-a| ≤ δ|b-a| ⇒ |hz-ha| ≤ |hb-ha|/2`. The same holds for `h⁻¹`.
Contraposition: `|a-z| < 2|b-z| ⇒ |ha-hz| < δ⁻¹|hb-hz|`. For `|a-z| ≤ 2|b-z|` go through the midpoint of `z` and `a`. So `h` is weakly quasisymmetric with ratio `2` (`BersR.WQ`).

## 3. Length-area
`Q` measurable of finite area, `Φ` injective on `Q`, almost everywhere real differentiable with `|DΦ·1|² ≤ κ|det DΦ|`, `λ ≤ ∫_Q |DΦ·1|`. Then `λ² ≤ κ · area Φ(Q) · area Q`. (Cauchy-Schwarz and the area formula.)
For a chart `e'` of modulus `H`: if every horizontal closed curve `x ↦ e'(ex(x+iy))` contains two points with distance `≥ d`, then its length is at least `2d`, and `λ = 2dH`, `area Q = H`: **`4d²H ≤ area e'(A)`**.

## 4. The test rings
Let `0 < k < 1`, `δ > 0`, and `a(u)` the primitive of `(1-u²)^{-1/2}` on the unit disk (`arcsin` on the real axis). Near the unit circle put `F(w) = a(k(w - 1/w)/2i) + iδ(w + 1/w)/2`. On the circle, `F(w) = arcsin(k Im w) + iδ Re w`,
so `F` is injective there, and `|F'(w)|² = δ² (Im w)² + k² (Re w)²/(1 - k² (Im w)²) ∈ (0, 1 + δ²]`. By compactness `F` is injective on `U_t = {e^{-t} < |w| < e^t}` for small `t`, and `|F'|² ≤ 1 + 2δ²` there. So
`area F(U_t) ≤ (1 + 2δ²) π (e^{2t} - e^{-2t})`, and `F(iρ) - F(-iρ')` is close to `2 arcsin k`, thus to `π` for `k → 1`.
**For every `τ > 0` there are `t > 0` and `F` holomorphic, injective, bounded on `U_t` with `area F(U_t) ≤ 4πt(1+τ)` and `|F(iρ) - F(-iρ') - π| ≤ τ`.** (A thin ring about a doubled segment of length `π`, traversed with speed
almost `1`.)

## 5. The dilatation at a point of differentiability
Let `Qc κ g`, `g` real differentiable at `0`, `T = Dg(0)`, `det T ≠ 0`. **Then `|T1|² ≤ κ|det T|`.** Take `F`, `t` from 4 and `0 < b < t`. For small `r` the ring `rF(U_b)`, of modulus `b/π`, is mapped onto a ring of some modulus `H`, and
`b/π ≤ κH`. In the chart of the image every horizontal closed curve is `g(rF(c))` for a closed curve `c` in `U_b` that winds once (1), so it meets the two rays `iℝ₊`, `-iℝ₊`, and it contains two points with distance
`≥ r(π|T1| - τ|T| - τ) =: rd`. Also `g(rF(U_b)) ⊆ g(0) + rT(F(U_t))` for small `r`, since `F(closed U_b)` is a compact part of `F(U_t)` and `T` is invertible. By 3, `4r²d²H ≤ r²|det T|·4πt(1+τ)`. So `d² b/π ≤ κ|det T|πt(1+τ)`; `b → t`, then
`τ → 0`. No limit of moduli and no singular value decomposition is needed, and the orientation plays no role.
Composition with similarities preserves `Qc`; so at every point of differentiability `z` with `det Dh(z) ≠ 0`: `|Dh(z)v|² ≤ κ|det Dh(z)|` for `|v| = 1`.

## 6. Conclusion
In `RingQc` put `Γ(z) = G(iz)` on `N = {-m < Im z < 0}`, `q̃(z) = q(iz)`: `q'∘Γ = h∘q̃`. Locally `Γ = q'^{-1}∘h∘q̃`, so by 2 `Γ` is metrically quasiconformal on `N`: absolutely continuous on almost every horizontal line, almost everywhere
real differentiable, and `DΓ = 0` where `det DΓ = 0`. At a point of differentiability of `Γ` also `h` is differentiable, and 5 gives `|DΓ·1|² ≤ κ|det DΓ|`. On the segment `0 ≤ x ≤ 2π` the function `Im Γ` changes by `±2π`. With `Q = (0,2π) × (-m,0)`,
`λ = 2πm`, `area Q = 2πm`; `Γ(Q)` lies in `{0 < Re < m'}` and is disjoint from its translates by `2πi j`, so `area Γ(Q) ≤ 2πm'`. By 3: `(2πm)² ≤ κ · 2πm' · 2πm`, i.e. `m ≤ κm'`.  ∎

## 7. The converse
If `h` is weakly quasisymmetric and `|Dh(z)v|² ≤ κ|det Dh(z)|` (`|v| = 1`) at almost every `z`, then `Qc κ h`: `log R ≤ κ log R'` by 6 (which uses only these two properties), and `log R' ≤ κ log R` by the length-area argument of
`BersR.ring_le` along the radii. So the ring definition is equivalent to the analytic one, with the same constant.

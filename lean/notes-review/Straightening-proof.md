# Straightening: `LitRen.StrExists` and `Lit.StrUnique`

## 0. The statements

* `QL g U V`: Riemann maps `ψ : D → U`, `φ : D → V` with `ψ(0) = 0`, `φ(0) = g(0)`, `g(ψ t) = φ(t²)`; closure of `U` compact in `V`. So `g : U → V` is proper of degree 2 with the critical point 0. `g` is arbitrary outside `U`.
* `K = Kf g U = {z | gⁿ(z) ∈ U for all n}`, compact.
* `Hyb g K y`: an open `N ⊇ K` and `h` on `N`, continuous and injective, with (i) the metric condition `max_{|a-z|=r} |h a - h z| ≤ H min_{|b-z|=r} |h b - h z|` for all `z ∈ N` and `r < r(z)`; (ii) Jacobian `> 0` a.e.;
  (iii) `h(g z) = f_y(h z)` if `z, g z ∈ N`; (iv) `h(K) = K(f_y)`; (v) `h` is complex differentiable at almost every point of `K`.
* `StrExists`: `QL g U V`, `0 ∈ K`, `K` connected ⇒ there is `y ∈ M` with `Hyb g K y`.
* `StrUnique`: `QL g U V`, `y, y' ∈ M`, `Cls y g U`, `Cls y' g U` ⇒ `y = y'`.

Both are true, and are the statements of [DH85, Ch. I, Thm 1 and Cor. 3 of Prop. 6]:
* (i), (ii) on an open set are equivalent to "locally quasiconformal with one bound of the dilatation" (Gehring), and (v) is `∂̄h = 0` a.e. on `K`, because `h` is differentiable a.e.
* the boundary of `U` can be bad; it is never used (Section 3 works with `ψ(|t| ≤ s)`, `s < 1`);
* `h` need only exist near `K`; `N` may depend on everything; there is no normalization of `g` and none is needed, since `h` is arbitrary off `K`. No form `f_c^p` is assumed;
* in `StrExists` connectedness of `K` is not needed (it follows from `0 ∈ K`).

## 1. Metrically quasiconformal maps: large ratios, composition

`MQc N h H`: (i) with `h` continuous, injective on the open set `N`.

**Lemma 1 (large ratios).** For `H` and `L` there is `S` such that for `MQc N h H` and `z ∈ N`, for all small `r`: `|b-z| = r`, `|a-z| ≤ L r` ⇒ `|h a - h z| ≤ S |h b - h z|`.
Proof. It is enough to do `L = 2` (iterate at the same centre). Let `r` be so small that (i) holds for all radii `≤ 2r` at `z` and `B(z, 6r) ⊂ N`. Put `l₀ = |h b - h z|`. By (i) and since `h` is a homeomorphism (`ball_sub`), `|h - h z| ≤ l := H l₀` on
`B̄(z, r)`. Let `|a-z| = 2r`; then `|h - h z| ≥ m := |h a - h z|/H` at all points of `N` outside `B(z, 2r)`. Let `k` be the largest integer with `2^k l ≤ m`. Let `R = z + (0, 2r) × (-r/2, r/2)`. Each horizontal segment of `R` starts in `B̄(z, r)`
and ends outside `B(z, 2r)`; so for `j < k` its image crosses the ring `A_j = {2^j l < |w - h z| < 2^{j+1} l}`, and on almost every line `h` is absolutely continuous. With `Q_j = R ∩ h⁻¹(A_j)`: `2^j l · r ≤ ∫_{Q_j} |∂_x h|`, and by Cauchy-Schwarz
`(2^j l r)² ≤ H · π 4^{j+1} l² · |Q_j|` (`cs_area`). So `|Q_j| ≥ r²/(4πH)`; the `Q_j` are disjoint in `R`, `|R| = 2r²`; so `k ≤ 8πH`, and `|h a - h z| ≤ H · 2^{k+1} · H l₀`. ∎

**Lemma 2 (composition).** `h` with `MQc N h H`; `D` a homeomorphism of ℂ that is weakly quasisymmetric. Then `h ∘ D` is metrically quasiconformal on `D⁻¹(N)`. Proof: Lemma 1 with `L` the constant of `D`. ∎

**Lemma 3 (equal coefficients).** `D` a quasiconformal homeomorphism of ℂ (analytic definition), `N` open, `MQc N h H`, and at almost every `z ∈ N`: `Dh(z) = c(z) · DD(z)` with a complex number `c(z)`. Then `h ∘ D⁻¹` is holomorphic on `D(N)`.
Proof. `D⁻¹` is quasiconformal, hence weakly quasisymmetric; so Lemma 2 applies. `D` maps null sets to null sets. So at almost every `D(z)` the map `D⁻¹` has the derivative `DD(z)⁻¹` and `h ∘ D⁻¹` the derivative `c(z)`. Use `Gehr.MQc.holomorphic'`. ∎

**Lemma 4 (factorization).** `MQc N h H` with positive Jacobian a.e. Then `h = φ ∘ D` on `N`, with `D` a quasiconformal homeomorphism of ℂ, and `φ` holomorphic and injective on `D(N)`. Proof: `D` from `mrmt_exists` with the coefficient of `h` on `N`, `0` elsewhere; Lemma 3. ∎

## 2. Uniqueness

**2.1 Reduction to `g = f_y`.** Let `h₁, h₂` be hybrid conjugacies of `g` to `f_y`, `f_y'`, on a common `N`. `T = h₂ ∘ h₁⁻¹` on the open set `Ω = h₁(N) ⊇ K_y`. By Lemma 4 `h₁⁻¹ = D⁻¹ ∘ φ⁻¹`, so by Lemma 2 (and since `φ⁻¹` is locally bi-Lipschitz) `T` is metrically quasiconformal.
Null sets go to null sets under `h₁ = φ ∘ D`. So `T` has positive Jacobian a.e., and is complex differentiable a.e. on `K_y`. `T(K_y) = K_y'`, and `T(f_y w) = f_y'(T w)` if `w, f_y w ∈ Ω`.

**2.2 Outside.** `Y(·, y) : {|w| > 1} → ℂ ∖ K_y` is the inverse Böttcher map (`Btt.boe`; `G_y(0) = 0`). `B = Y(·,y') ∘ Y(·,y)⁻¹ : ℂ∖K_y → ℂ∖K_y'` is conformal and conjugates `f_y` to `f_y'`. Let `ε > 0` with `{G_y ≤ 2ε} ⊂ Ω`. Write `T(Y(e^s, y)) = Y(e^{ℓ(s)}, y')` for
`0 < Re s ≤ ε`, `ℓ` continuous, `Re ℓ > 0`; the exponential has continuous lifts on the convex set. There is `n ∈ ℤ` with `ℓ(s + 2πi) = ℓ(s) + 2πi n`, and `m ∈ ℤ` with `ℓ(2s) = 2ℓ(s) + 2πi m`.

**2.3 `n = 1`.** (The only topological point.) Let `E : D → {G_y < ε}` be a Riemann map, `a₀ = E(0)` chosen such that `T` is differentiable at `a₀` with positive Jacobian. `wind(γ, x)` is the winding number.
(a) For `0 < r < 1` the loop `T(E(r e^{2πit}))` has winding number 1 about `T(a₀)`: it does not depend on `r`, since `T ∘ E` is injective, and for small `r` it is that of `t ↦ DT(a₀)(E'(0) e^{2πit})`, which is 1 as the determinant is positive.
(b) If `K_y ⊂ E(|b| < r₀)`, `r₀ < r < 1`, then the winding number about `T(p)`, `p ∈ K_y`, is also 1, since `T(p)` can be moved to `T(a₀)` in `T(E(|b| ≤ r₀))`, off the loop. The same with the identity instead of `T`.
(c) For `q ∈ K_y'` the function `w/(Y(w,y') - q)` on `|w| > 1` is holomorphic, zero-free and tends to 1 at ∞; so it has a holomorphic logarithm (in `1/w`, on the disk), and a loop outside `K_y'` has the same winding number about `q` as its image under `Y(·,y')⁻¹` about 0. The same for `y`.
(d) So the loop `Y(·,y)⁻¹(E(r e^{2πit})) = e^{s(t)}` has `s(1) = s(0) + 2πi`, and `e^{ℓ(s(t))}` has winding number 1. Hence `n = 1`.

**2.4 The bound.** Replace `ℓ` by `ℓ + 2πi m`: then `ℓ(2s) = 2ℓ(s)`. `ℓ(s) - s` is periodic, so bounded on `ε/2 ≤ Re s ≤ ε`; scaling gives `|ℓ(s) - s| ≤ C Re s` for `0 < Re s ≤ ε`, and in the same way `Re ℓ(s) ≥ c Re s`.
For `p, q` in the right half-plane with `|p - q| ≤ C' min(Re p, Re q)`: `|Y(e^p) - Y(e^q)| ≤ C'' dist(Y(e^p), K')`: divide the segment from `p` to `q` into equal parts, so many that Koebe's distortion theorem applies to `Y(e^·)` on each disk `B(p_i, Re p_i)` (or to the disks on which the
exponential is injective), with `dist(Y(e^p), K') ≥ ¼ |derivative| · radius`. So for `z ∈ {G_y ≤ ε} ∖ K_y`
  `|B z - T z| ≤ C₁ dist(T z, K')` and `|B z - T z| ≤ C₁ dist(B z, K')`.   (∗)

**2.5 Gluing.** `F = T` on `K_y`, `F = B` outside. `F` is injective. For `z ∈ K_y` and `a` near `z`: (∗) with `T z ∈ K'` gives `|F a - F z| ≤ (1 + C₁)|T a - T z|` and `|T a - T z| ≤ (1 + C₁)|F a - F z|`. So `F` is continuous, and satisfies the metric condition at every `z ∈ K_y` with
the constant `(1 + C₁)² H`; at the other points it is conformal. So `F` is metrically quasiconformal on ℂ. **No Rickman/Bers gluing lemma is needed.**
`F` is complex differentiable at almost every point: outside `K_y` always. For almost every `z ∈ K_y`, `T` is complex differentiable at `z` and `z` is a point of density of `K_y`. Then `dist(a, K_y) = o(|a - z|)`; with `k ∈ K_y` nearest to `a`, `|F a - T a| ≤ C₁|T a - T k| = o(|a - z|)`,
because `T a - T k = T'(z)(a - k) + o(|a - z|)`. So `F` has the derivative `T'(z)` at `z`.
By `Gehr.MQc.holomorphic'` `F` is entire; it is injective, so `F(z) = αz + β`, `α ≠ 0`. `F ∘ f_y = f_y' ∘ F` outside `K_y`, hence everywhere: `αz² + αy + β = (αz + β)² + y'`. So `β = 0`, `α = 1`, `y = y'`. ∎

## 3. Existence

(As formalized. All is done in the coordinate `φ`; no normalization by a rotation, no first exit time.)

**3.1 Extension** (`extend`). Let `m` be holomorphic and injective on `|t| < R`, `R > 1`, with values in `|z| < ρ`. There are `c ≠ 0`, `|c| ≤ ρ`, and a quasiconformal homeomorphism `Ω` of ℂ with `Ω(c t) = m(t)` for `|t| < 1` and `Ω(z) = z` for `|z| ≥ ρ`.
Proof. By the theorems of Słodkowski and Bers-Royden, the time maps of a holomorphic motion, over the unit disk, of a set `D ⊂ {|z| < ρ}` that stays in this disk extend to quasiconformal homeomorphisms that are the identity on `|z| ≥ ρ` (`mot_ext`). Two motions:
(A) `n_σ(t) = dσ m(0) + (m(dσ l t) - m(0))/(dσ)`, with `l > 0` small and `d > 1` near 1; `n_0(t) = l m'(0) t`, `n_{1/d}(t) = m(l t)`; so `c = l m'(0)`.
(B) `m(l t) ↦ m(e^{Λσ} l t)`, `Λ = log(R/l)`; at `σ = log(1/l)/Λ` it is `m(l t) ↦ m(t)`. The exponential function makes a covering of a half-plane unnecessary. Compose. ∎

**3.2 The model map** (`exists_model`). `g(ψ(t)) = φ(t²)`. Choose `ρ < 1` with `φ⁻¹(U) ⊂ {|z| < ρ}` and `s < 1` with `s² > ρ`. Apply 3.1 to `m(t) = φ⁻¹(ψ(s t))`. Let `L = (s/c) Ω⁻¹`, `Q(z) = L(z)²`, `A = Ω({|z| < |c|})`, `O = {|z| > ρ}`. Then
* on `A`: `L = ψ⁻¹ ∘ φ`, so `Q` is holomorphic and `φ ∘ Q = g ∘ φ`; on `O`: `Q(z) = (s/c)² z²`, `|Q(z)| ≥ (s²/ρ)|z|`; so `Q(O) ⊂ O`, and orbits in `O` tend to infinity;
* `z ∉ A` implies `|L(z)| ≥ s`, so `Q(z) ∈ O`. **So every orbit is at most once at a point where `Q` is not holomorphic.**
* `Kf g U = φ(K*)`, `K* = {z | Qⁿ(z) ∈ A for all n}`.

**3.3 The invariant coefficient** (`mu`). `μ(z)` = the limit of the Beltrami coefficients of `Qⁿ` at `z`, `n → ∞`. For almost every `z` this sequence is eventually constant: `0` if the orbit stays in `A`; if `Qⁱ(z) ∈ O`, `Qⁿ` is `Qⁱ` followed by a map that is conformal at `Qⁱ(z)`.
All these coefficients are `≤ k`, `k` that of `L`, because one step only is not conformal (`bound`). `Q⁻¹` maps null sets to null sets, so almost every orbit avoids a given null set. Let `W` be the quasiconformal homeomorphism with the coefficient `μ` (`mrmt_exists`).

**3.4 `P = W ∘ Q ∘ W⁻¹` is entire** (`Mod.straighten`). For almost every `z` and large `n`: `DW(Q z)` is a complex multiple of `D(Qⁿ)(Q z)`, so `D(W∘Q)(z)` is one of `D(Qⁿ⁺¹)(z)`; so `W ∘ Q` has the coefficient `μ`. Near `z ≠ L⁻¹(0)` it is metrically quasiconformal: `W`, a branch where `w²` is injective, and `L`.
Lemma 3: `P` is holomorphic outside `ζ₀ = W(L⁻¹(0))`; it is continuous, so entire.
**`P` is a quadratic polynomial** (`quad_of_fold`). `P(ζ) = P(ζ')` iff `v(ζ) = ±v(ζ')`, with the homeomorphism `v = L ∘ W⁻¹`. So `P' ≠ 0` outside `ζ₀`, and the involution `τ = v⁻¹ ∘ (-v)` satisfies `P ∘ τ = P`; so `τ` is entire and injective, so affine: `τ(ζ) = 2ζ₀ - ζ`.
So `P(ζ₀ + x) = r(x²)` with `r` entire and injective, so affine. ∎ With `h = a (W - ζ₀)`: `h ∘ Q = f_y ∘ h`.

**3.5 The conjugacy** (`exists_hybrid`). `h ∘ φ⁻¹` on `φ(A)`. `μ = 0` on `K*`, so `h` is complex differentiable at almost every point of `K*`. `h(K*) = K(f_y)`: orbits in `K*` are bounded, all others tend to infinity. `φ⁻¹(0) = L⁻¹(0)`, `h(L⁻¹(0)) = 0`; so `0 ∈ K` gives `0 ∈ K(f_y)`, `y ∈ M`. Connectedness of `K` is not used. ∎

## 4. The Lean files

| File | Content | Lines |
|---|---|---|
| StrA | Lemma 1 | 245 |
| StrB | Lemmas 2-4, inverse, null sets | 240 |
| StrC | 2.1 | 91 |
| StrD | 2.2, 2.3 (winding number, logarithmic coordinate) | 354 |
| StrE | 2.4 | 212 |
| StrF | 2.5, `strUnique` | 141 |
| StrG | 3.1, `quad_of_fold` | 316 |
| StrH | 3.3, 3.4 | 330 |
| StrI | 3.2, 3.5, `strExists` | 236 |

In 2.5 the density points are not used by hand: `F` and `T` are real differentiable almost everywhere and equal on `K_y`, so `DF = DT` almost everywhere on `K_y` (`Coarea.ae_uniqueDiffWithinAt_of_measurableSet`).

# `Lit.LitRen`: a complete proof from literal citations

Step 1 of the task in `LitRen-plan.md`. The plan's gap argument (its steps 1-4) is NOT used; it is replaced by a count of periodic points against periodic angles. Differences and errors in the plan: last section.

Notation: `c ∈ M`, `f = f_c`, `p ≥ 2`, `F = f^p`; `f^p : U → V` quadratic-like with critical point `0`, connected filled Julia set `K_0`; `K_i = f^i(K_0)`. All small sets lie in `K(f)`. Angles in `ℝ/ℤ`. "`F`-fixed ray": angle `θ` with `2^p θ ≡ θ`.

## Citations used (new hypotheses, `MLC/LitRenD.lean`; compared with the texts)
* `Mil00bP`, [Mil00b, arXiv math/9905169]: `sector` Thm 1.1; `cases` Lemma 2.7; `pull` Lemma 8.1 with the thickening `f^n : U' -> U` described after it; `wake` Thm 1.2, repelling orbit; `nontrivial` Thm 1.4; `rayPeriod` Section 1, before Thm 1.4 (Milnor refers to [GM] for it); `root` Thm 1.2, parabolic orbit.
* `McM94P`, [McM94]: `landing` Thm 6.8 (a repelling periodic point is a landing point); `beta` Thm 6.10; `almost` Thm 7.3.
* `StrExists`, [DH85] Ch. I, Thm 1(a).
* `PortCopies`: `word` [Mil00b, Thm 8.2, Lemma 6.3] with [Lyu99, 5.1] (Milnor's copies `P*M` are the copies of `T`); `attached` [Mil00b, Lemmas 6.1, 6.2, 2.7]. For Thm 8.2 Milnor says "The proof is beyond the scope of this note" (Douady-Hubbard); so this is the weakest of the new citations. `Fib.Copies`, already in the top theorem, uses the same theorem.
Already in the top theorem and used: Riemann mapping theorem, `Pseudo.Rays`, `RecordWire.Boe`, `hRY`, `Centers.RaysLand`, `Orbit.Mil00bL` (`period`), `RootMap.Flower`.

## How `LitRen` is used (step 2 of the task)
All parts of `LitRen` are used in `Lit.renormAnyP` and the proof of `yoccoz`: the word, the period, the parameter, `not Attached` for the disjoint type, `y != 1/4` for the `beta`-type. Only `Attached` in `beta` is more than needed. So nothing is gained by a weaker statement; the full `LitRen T` is proved.

## Lean
`LitRenA` section 0; `LitRenB` 3.5 for abstract rays; `LitRenC` the arc argument of section 1; `LitRenD` the citations; `LitRenE` 3.3-3.6; `LitRenF` section 1 (`Hyps.one_point`); `LitRenG` domains with a critical point `e`, and `S'` against `Fib.piece`; `LitRenH` sections 2, 3.1, 3.2, 3.7-3.9, 4 (`litRen`); `LitRenTop` (`litRen_of`, `mlc_35_ren`), `LitRenTopB` (`mlc_38_ren`).
In Lean the count 3.3/3.6 is done at once for all angles fixed by `2^p` (`2^p - 1` angles, `2^p` fixed points of `F`), without the induction over divisors: the assignment keeps the exact period, it misses `a` (if `a` is on no orbit of an `alpha_P`) and one of the two fixed points of `f`.

## 0. Quadratic-like maps
(0.1) Riemann maps `ψ : 𝔻 → U`, `φ : 𝔻 → V` with `F(ψ t) = φ(t²)`. [`F` proper of degree 2 with the only critical point `0`: `φ⁻¹∘F` has a square root on the simply connected `U`; it is proper and locally injective, hence onto `𝔻`; both signs of a root occur, so by degree 2 it is injective.]
(0.2) `ψ` is odd, so `U = -U`, and `F(u) = F(v)` in `U` only for `v = ±u`. [`F` is even; `(ψ⁻¹(-z))² = (ψ⁻¹ z)²` near `0`; derivative at `0`; identity theorem.]
(0.3) `0 ∈ K_0`. [Otherwise pull back until `F(0) ∉ U`. Then `φ⁻¹` has a square root `τ` on `U` and `ψ⁻¹(z)/τ(F z) = ±1` is continuous on the connected set `K_0`, but changes sign under `z ↦ -z`.]
(0.4) *Fixed points.* `F` has exactly two fixed points in `U`, with multiplicity (double means `F' = 1`). [With `ι = φ⁻¹∘ψ`, `|ι| ≤ ρ < 1`: zeros of `h = t² - ι(t)`. On `|t| = r`, `r² > ρ`, `Re(t²/h) > 1/2`. If `h` had no zero, `t²/h` would vanish at `0` against the maximum principle for `exp(-w)`.
  If its only zero `a` were simple: the factor `(t-a)(r² - āt)/t = |t-a|²` is positive on the circle, `t²/h` times it is holomorphic and `0` at `0`: same contradiction. Three zeros: the same with `h/t²` divided by three such factors.]
(0.5) `U` is closed in `F⁻¹(V)`; so a connected set in `F⁻¹(V)` that meets `U` lies in `U`. All of (0.4), (0.5) hold for a quadratic-like map with critical point `e ≠ 0`.
(0.6) `f^{p-i}` is injective on `K_i`, `1 ≤ i ≤ p`, and `f^{p-i}(K_i) = K_0`. [`x = f^i u`, `x' = f^i u'`, `F u = F u'`, so `u' = ±u`.]

## 1. `F`-fixed rays land at one fixed point of `K_0` only
Let `h` be a hybrid equivalence of `F` near `K_0` to `f_y`, `y ∈ M`; `b = h⁻¹(β_y)`, `β_y` the landing point of the ray `0` of `f_y`. If an `F`-fixed ray lands at `w ∈ K_0`, then `w = b`.
Proof. `γ(t) = h(R_θ(t))`, small `t`, is an arc outside `K(f_y)` with `f_y(γ(t/2^p)) = γ(t)`, landing at `h(w)`. Write `γ = E∘ζ`, `E(ζ) = B⁻¹(e^ζ)`, `Re ζ > 0`, `B` the Böttcher map of `f_y`. `2ζ(t/2^p) - ζ(t)` is a constant in `2πiℤ`; change `ζ` by it: `ζ(t/2^p) = ζ(t)/2`.
So `E(ζ(t)/2^n) → h(w)` for every `t`. The maps `ζ ↦ E(ζ/2^n)` are locally uniformly bounded; a limit is `h(w)` on the infinite set of the `ζ(t)`, which accumulates in the half-plane, hence constant. At `ζ = 1` the limit is `β_y`. So `h(w) = β_y`. ∎
`K_0 \ {b}` is connected [McM94, 6.10], and by (0.6) `K_i \ {f^i b}` is connected.

## 2. Case I: some fixed point `w` of `F` has `F'(w) = 1`
`w` has exact period `d | p`, multiplier a primitive `q`-th root of unity, `dq | p`. By the flower theorem `f^{dqk}(0) → x₀` in the cycle of `w`. As `F^k(0) ∈ K_0`, `x₀ ∈ K_0`. If `d < p`, then `x₀ ∈ K_0 ∩ K_d`, and [McM94, 7.3] says that `x₀` repels: contradiction. So `d = p`, `q = 1`.
Since `c ≠ 1/4` (its non-repelling cycle has period 1), [Mil00b, 1.4, 1.2]: `c = r_P`, `P` of ray period `p`, primitive. So `c ∈ P*M`.
If `K_i`, `K_k` met (`i<k<p`), at `f^i β = f^k β`, then `β` would be a fixed point of `F` of smaller period, so `≠ x₀`; with the double point `x₀` this is too much for (0.4). So the type is disjoint.

## 3. Case II: `F' ≠ 1` at all fixed points of `F`
**3.1 Two fixed points.** By (0.4) `K_0` contains exactly two fixed points of `F`, `b` and `a ≠ b`; no `F`-fixed ray lands at `a`.
**3.2 `a` has exact period `p`. This is the place where simplicity is used.** Suppose `f^d a = a`, `0 < d < p`. Then `a ∈ K_0 ∩ K_d`. Disjoint type: impossible. `β`-type: `a` is the given point `β`, so `K_0 \ {a}` is connected; `a` repels (7.3), so a periodic ray lands at `a` (6.8).
`K_0 \ {a}` lies in one sector at `a`; so `u` and `F(u)`, `u ∈ K_0` near `a`, are in the same sector, and then a ray at `a` is `F`-fixed (`StarRot.Dyn.local_fixed`): contradiction. (For a crossed renormalization `K_0 \ {a}` is disconnected and the argument stops here, as it must.)
**3.3 Count.** For `d | p` the polynomial `f^d(z) - z` has simple zeros: `2^d` of them; there are `2^d - 1` angles fixed by `2^d`. By induction over divisors: for `d ≥ 2`, as many points as angles of exact period `d`. So `|A| = |B|`, `A`, `B` the angles and points of exact period `p`.
**3.4 Rays of `A` land at repelling points.** If `θ ∈ A` lands at a parabolic point of period `d`, multiplier of order `q`, then `p = dq` [Mil00b, Section 1], so `F' = 1` there: excluded. All angles at one point have the same exact period (`Dyn.all_fixed`).
**3.5 The second fixed point of a sector.** Let at least two rays of `A` land at a point of an orbit `O`. Thm 1.1: angles `0 < t < t' < 1` at `y₀ ∈ O` that bound the sector `S ∋ c`, `S̄ ∩ O = {y₀}`, no ray at `y₀` has its angle in `(t,t')`. Let `ℓ = t'-t`, `S'` as in Lemma 8.1, `F : U' → U` the thickened map, critical value `c`,
`S̄ ∩ K(f) ⊂ U`, `K' = {z ∈ K(f) : F^k z ∈ S̄' for all k}`. `y₀ ∈ K'`; by (0.4) there is another fixed point `α_P ∈ K'` of `F`. It is not on `∂S'` (`F z' = y₀ ≠ z'`), so `α_P ∈ S'`.
 (i) *No `F`-fixed ray lands at `α_P`, nor at its orbit.* Its angle would be in `(t, t+ℓ/2^p)` or `(t'-ℓ/2^p, t')`; with `u` the distance to `t` (`t'`), `(2^p-1)u ∈ (0,1)` would be an integer.
 (ii) *`f^i(α_P) ∉ S` for `0 < i < p`; so `α_P` has exact period `p`.* `S'` avoids `f^{-i}` of the rays `t, t'` and of `y₀`: `F(S') ⊂ S`, and `S` meets no ray that lands on `O`. So `f^i(S')` is connected in the complement of these two rays. If it met `S`, it would lie in `S`, and the angles `2^i(t+ε)` would be in `(t,t')` for small `ε>0`.
  So `2^i t ∈ [t,t')`; it lands on `O`, so `2^i t ≡ t`: `p | i`.
 (iii) *Uniqueness and disjointness.* Two such pairs `(t,t')` at `y₀`, `(s,s')` at `y₂`. If `y₀ ≠ y₂`: `c ∈ S ∩ S₂`; exactly one of `y₂ ∈ S`, `y₀ ∈ S₂` holds [neither: `S` avoids the rays at `y₂`, so `S ⊂ S₂`, `y₀ ∈ S̄₂`; both: `s ∈ (t,t')` and `t ∈ (s,s')`, and the same for `s', t'`]. So `y₀, y₂` are in different orbits.
  Say `y₂ ∈ S`; then `S₂ ⊂ S`. If `α_{P₂} = f^i(α_P)`, `0 ≤ i < p`, then `i = 0` by (ii). `s` is fixed by `2^p`, so `s ≥ t+ℓ/2^p`, and the rays at `y₂` do not enter `S'`; so `S' ⊂ S₂`, and the angles next to `t` are in `(s,s')`: contradiction. So different orbits `O` give disjoint orbits of `α_P`. If `y₀ = y₂`, the pairs agree.
**3.6 Pigeonhole.** `φ : A → B`: if `θ ≡ 2^i t`, `0 ≤ i < p`, for a pair `(t,t')` as in 3.5, `φ(θ) = f^i(α_P)`; else `φ(θ)` is the landing point. `φ` is injective: by 3.5, and because of two angles at one point at least one is `2^i t` (Lemma 2.7: in the primitive case there are only two, in the satellite case all are in one cycle). The values have exact period `p` (one ray: clear; Lemma 2.7 otherwise).
As `|A| = |B|`, `a = φ(θ)` for some `θ`. No `F`-fixed ray lands at `a`; so `a` is on the orbit of some `α_P`: **`α_P = f^i(a) ∈ K_i` for some `P` of ray period `p` and some `1 ≤ i ≤ p`.**
**3.7 `i = 1` and `K_1 ⊂ K'`.** `K_i ⊂ S̄`: if `y₀ ∉ K_i`, `K_i` avoids the rays `t,t'`. If `y₀ ∈ K_i`, an `F`-fixed ray lands there, so `y₀ = f^i b` and `K_i \ {y₀}` is connected, contains `α_P ∈ S` and avoids the rays. So `K_i ⊂ U`, `K_i ⊂ F⁻¹(U)`, and by (0.5) `K_i ⊂ U'`.
`K_i` contains `e_i` with `f^{p-i}(e_i) = 0`, a critical point of `F`. The only one in `U'` has the value `c`. So `c = F(e_i) ∈ K_i ∩ K_1`. If `i ≠ 1` (`mod p`): impossible for the disjoint type; for the `β`-type `c = f(β)`, `β = 0`, not repelling, against 7.3. So `K_1 ⊂ U'`, invariant under `F`: `F^k(c) ∈ S̄'` for all `k`.
**3.8 Parameter plane.** Thm 1.2: the parameter rays `t, t'` land at `r_P`, `c ∈ W_P`, `0 ∉ W_P`. So `c ∈ P*M`, `c ≠ r_P`.
**3.9 Types.** `y₀, f(a), f(b)` are fixed points of `F` in `U'`, `y₀ ≠ f(a)`; by (0.4) `y₀ = f(b)`. Disjoint type: `b` has exact period `p` (else `b ∈ K_0 ∩ K_d`), so `t'` is not in the cycle of `t`: `P` is primitive.
`β`-type: some `f^i β = f^k β`, so `β` has period `< p`; `β ≠ a`, so `β = b`, the orbit `O` of `y₀` has period `< p`, and `P` is a satellite portrait (2.7).

## 4. Conclusion
`P*M` is the copy of a word `u ≠ []` of `T` of period `p` with root `r_P`, attached iff `P` is a satellite portrait. In case II `c ≠ r_P` gives `y ≠ 1/4`. This is `LitRen`.

## Tests
By computer (points of `f^p`, rays by Newton's method; cycles of period `p` without a ray of period `p` = `Z`, portraits of ray period `p` = `W`; 3.3 with Lemma 2.7 says `Z = W`):
| parameter | p | Z = W | comment |
|---|---|---|---|
| `0` | 2, 3 | 0 | not renormalizable |
| `-1`, `-5/4`, `-1.5437` (III) | 2 | 1 | `(1/3,2/3)`, `β`-type; `F' = -1` at `-5/4` |
| `-1` | 3, 4 | 0 | |
| `-1.3107`, Feigenbaum | 4 | 1 | `(2/5,3/5)`, copy in a satellite copy |
| `-1.7549` | 3 | 1 | `(3/7,4/7)`, disjoint type |
| `-1.7729` (I) | 6 | 2 | two wakes of ray period 6; only 3.6 selects the right one |
| crossed IV `0.3890+0.2158i` | 2, 3 | 0 | conclusion false; `a` is fixed by `f`, 3.2 fails |
| crossed V `0.4196+0.6063i` | 2 | 0 | the same |
| V | 4 | 1 | `(1/15,2/15)` |
By hand: `1/4` (`x₀ = 1/2`, `d = 1 < p`: no renormalization), `-3/4` with `p = 2` (case I, `d = 1 < 2`: none), `-7/4` with `p = 3` (case I, root). The run for IV with `p = 6` was numerically unreliable (6 rays did not converge) and is not used.
How far to trust the table: a first run (depth 60 of the ray iteration) gave a false `Z = W = 1` at `c = 0`, `p = 2`. The table is from a second script that has no fallbacks and checks `landing point of 2θ = f(landing point of θ)` and the distance to the nearest periodic point, at depths 20, 30, 40.
At depth 40 every row passes (distance `< 10^-2`, no equivariance failure). At smaller depths the values `Z`, `W` are the same, but at some parameters the distance is larger. This is a floating point test, not a proof.

## The plan: errors and gaps
1. Its steps 1-2 need that the end rays of a gap land on `K_1`; a proof needs a contraction argument that is missing. Not needed now.
2. Step 3 takes the critical value sector of the orbit of `y` without showing that its base point is in the same `K_i`; true, but only by Thm 1.1.
3. Step 6: "`K_1` does not meet the rays that bound `S'`" is not enough: `K_1` contains the point `z'` with `F z' = β_1`, where two of these rays land. Replaced by (0.5) and the thickened map.
4. Step 5 excludes proper divisors of the ray period in one sentence; for the `β`-type this is a real step. Here the ray period is `p` from the start.
5. `LitRen` does not assume `0 ∈ K_0`; see (0.3).

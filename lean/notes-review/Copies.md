# Small copies of bounded type: exponential shrinking and the scaling factor

Sections 1-3: proved in Lean on 28 December 2026, `MLC/CpA.lean` and `MLC/CpB.lean`. Sections 4 and 5: the same day, `CpC`-`CpH`; section 6: `CpI`-`CpL`. First steps toward the unstable direction of renormalization.

## 1. Statements

A word `w` is a finite sequence of renormalization types, `copy w` the little Mandelbrot set of the parameters that are renormalizable with these types in this order.

* **`copy_half`.** For each `b` there is `m` such that `diam (copy (w ++ v)) ≤ diam (copy w) / 2` for all words `w`, `v` with relative periods `≤ b` and `|v| ≥ m`.
* **`copy_exp`.** For each `b` there are `C` and `r < 1` such that `diam (copy w) ≤ C r^|w|` for all words `w` with relative periods `≤ b`.

`m`, `C` and `r` depend on `b` only. They come from compactness, so there is no number for them.

## 2. Proof

Suppose there are `w_k`, `v_k` with `|v_k| → ∞` that violate `copy_half`.

* *`|w_k|` bounded on a subsequence.* Then `w_k` is constant on a subsequence, and `diam (copy (w_k ++ v_k)) → 0` (`copy_small`: MLC and compactness).
* *`|w_k| → ∞`.* Choose `x_k ∈ copy (w_k ++ v_k)` of bounded type (`exists_feig`). Its map of the level `|w_k|` has a class `d_k`; pass to a subsequence with limits of these maps and of `d_k → y₀`.
  1. *Coordinate* (`Wi.section`). There is one `κ` and for large `k` a univalent `ψ_k` on `B(0, κ)` with `ψ_k(0) = x_k`, whose variable is the height of the level map over the leaf of `d_k`. Put `D_k = |ψ_k'(0)|`.
  2. *Classes near `y₀`* (`Wi.unif`). The heights over a center `w` near `y₀` and over `d_k` differ by little, uniformly. So the height over `w` has a zero `t` near `0` (`zero_near`), and `ψ_k(t)` is the point of the copy with class `w` (`om_param`). By Koebe's theorem its distance from `x_k` is at most `η D_k`, with `η → 0` as `w → y₀`.
  3. *Lower bound* (`Wi.apart`). For one fixed center `w ≠ y₀` the zero has `|t| ≥ a`, because two different classes have no common map in the slice. By Koebe's quarter theorem `diam (copy w_k) ≥ (a / 4) D_k`.
  4. *All points of the small copy.* The classes in `copy v_k` tend to `y₀`. Step 2 is about centers only. The distance from `x_k` to the points of a copy is maximal at the image of a point of `∂M`, by invariance of domain, and centers are dense there (`copy_far`).

## 3. Families of towers

The parameter plane part of the proof that `∂M` has area zero (`ArZR`-`ArZW`) was about one parameter `x`. To get constants that depend on `b` only, `Ct`, `Ld` and `Wi` now speak about a family of towers and a sequence `u k` of members of the family; the zero-area proof is the case of a family with one member. New for this: `base_near` has one radius for all towers (`Bs`, `bs_lim`), `om_lim` says `c_k - x_{u k} → 0`, and `itin_cpt`.

## 4. The scaling factor of one repeated word

Proved in Lean on 28 December 2026, `MLC/CpC.lean` to `MLC/CpG.lean`.

* **`exists_fix`.** For each word `v ≠ []` the tuning map `T = comp v` of the Mandelbrot set has exactly one fixed point `x`; its types are `v v v …`.
* **`exists_scale`.** There is a complex number `ζ` with `|ζ| > 1` such that `(T^k(w) - x) / (T^(k+1)(w) - x) → ζ` for all `w ≠ x` that are centers or points of `∂M`. `ζ` does not depend on `w`.
* **`exists_feigenbaum`.** Also `(T^k(w) - T^(k+1)(w)) / (T^(k+1)(w) - T^(k+2)(w)) → ζ`.
* **`feigenbaum`** (period doubling, stated with Mathlib alone). There are real numbers `0 = c_0 > c_1 > c_2 > …` such that `0` has the exact period `2^k` under `z² + c_k`, and `(c_k - c_(k+1)) / (c_(k+1) - c_(k+2)) → δ` with `δ > 1`.

### Proof

Let `z_k(w) = T^(k+1)(w) - x`. Then `z_(k+1)(w) = z_k(T w)`: passing to the next level is the same as changing the class from `w` to `T w`.

1. *One slice for all levels* (`exists_wi_all`). The maps of `x` at the levels `|v| (k + 1)` all have the class `x`, and all their limits have one germ and one filled set, since the letters determine a two-sided tower (`tow_same`, `lev_germ`). So the slice at one limit serves the whole sequence, not only a subsequence. In the coordinate `ψ_k` of section 2 the point `T^(k+1)(w)` is `ψ_k(t_k(w))`.
2. *The positions converge:* `t_k(w) → t(w) ≠ 0` for `w ≠ x` near `x`. For `w` of bounded type the level maps of `T^(k+1)(w)` converge (`lev_cv`), so their heights do (`Wi.cv`). The heights over other classes are obtained by Vitali's theorem, from a sequence of classes of bounded type that tends to `x` (`Wi.vit`).
3. *Ratios* (`der_ratio`, `pos_ratio`). With `D_k = ψ_k'(0)`, Koebe's theorem gives `z_k(w) / D_k = t(w) (1 + O(|t(w)|))` for large `k`. Apply this to `w` and to `T w`: `D_(k+1) / D_k` is close to `t(T w) / t(w)`, with an error that tends to `0` as `w → x`. So `D_(k+1) / D_k` is a Cauchy sequence. Its limit `μ` is not `0`, and `z_(k+1)(w) / z_k(w) → μ` for every `w`.
4. `|μ| < 1` by `copy_exp`, and `ζ = 1 / μ`.

An earlier sketch used the derivative of the renormalization operator on the slice, a Banach space. It is not needed.

For `feigenbaum`: the root of the copy of period `2` is `-3/4`, it is the only copy of period `2` (`doubling`), so its tuning map commutes with the complex conjugation (`tau_conj`), maps `M ∩ ℝ = [-2, 1/4]` into itself and is increasing there (`tau_mono`).

## 5. The unstable curve

Proved in Lean on 28 December 2026, `MLC/CpH.lean`.

**`exists_unstable`.** Let `v ≠ []` be a word, `q` its period, `x` the fixed point of its tuning map, `ζ` the number of section 4 and `μ = 1/ζ`. There are a domain `U` around `0` and maps `Φ_t : U → ℂ` for `|t| < κ`, holomorphic in `t` and `z`, such that

1. each `Φ_t` is normalized (`Φ_t(z) = Φ_t(0) + z² + O(z³)`) and has a quadratic-like restriction in `U`; this has the class `x` only for `t = 0`;
2. **`Φ_t` is the renormalization of period `q` of `Φ_(μt)`**, near `0`. So renormalization maps the curve to itself and multiplies the parameter by `ζ`, and `Φ_0` is a fixed point;
3. each `Φ_t` is the limit of the maps of the levels `|v|, 2|v|, …` of quadratic polynomials with parameters `c_k → x`.

*Proof.* Let `h_k(c)` be the map of the level `k |v|` of the parameter `c`, in the slice.
* `t ↦ h_k(ψ_k(t))` is a bounded sequence of holomorphic curves. It converges at the positions of the copies of one point of bounded type, which tend to `0`. By Vitali's theorem it converges for all `t`, in the norm of the slice (`Frm.curve`).
* `ψ_(k+1)(t) = ψ_k(X_k(t))` for small `t`, and `X_k → χ` by the same theorem; `χ'(0) = lim D_(k+1)/D_k = μ` (`Frm.shift`).
* `h_(k+1)(c)` is the renormalization of `h_k(c)`. With `c = ψ_(k+1)(t)` the limit is: `Φ_t` is the renormalization of `Φ_(χ(t))` (`Frm.renorm`).
* Koenigs' theorem for `χ` gives the parameter in which `χ` is multiplication by `μ`.

Together with the exponential attraction inside the class (`Shoe.rate`) these are the stable and the unstable direction at the fixed point. It is not a proof of hyperbolicity: there is no statement about the derivative of the operator, or about maps outside the curve and the class.

## 6. Unstable curves for all sequences of types

Proved in Lean on 28 December 2026, `MLC/CpI.lean`-`CpL.lean`.

Let `ω : ℤ → P` be a two-sided sequence of letters of period `≤ b`, and `ω_j(i) = ω(i - j)`. Renormalization of period `ω(-j)` leads from `ω_(j+1)` to `ω_j`.

**`exists_fan`.** For each `b` there are numbers `κ ≤ κ₁`, `ρ`, `A`, `C` and `r < 1`, and for each `ω` a domain `U^ω` and maps `Φ^ω_t : U^ω → ℂ` for `|t| < κ₁`, holomorphic in `t` and `z`, such that

1. each `Φ^ω_t` is normalized and has a quadratic-like restriction in `U^ω`; this has the class with the letters `ω(1), ω(2), …` only for `t = 0`;
2. `|t|/A ≤ sup_U |Φ^ω_t - Φ^ω_0| ≤ A |t|`, and different `t` have different maps;
3. **each `|t| < κ` has a backward orbit** `t_0 = t, t_1, t_2, …`, holomorphic and injective in `t` (`Fan.injOn`): `Φ^(ω_j)_(t_j)` is the renormalization of period `ω(-j)` of `Φ^(ω_(j+1))_(t_(j+1))` on `|z| < ρ`, and `|t_j| ≤ C r^j |t|`.

The constants depend on `b` only. So renormalization expands the curves uniformly over all these sequences. For a sequence that is not periodic there is no multiplier `ζ`; its place is taken by the exponential bound in 3.

*Proof.*
* *One slice for a window* (`exists_dat`). The slice at the map of `ω` also serves the sequences that agree with `ω` on `|i| ≤ m`: their maps are close to the map of `ω` near the filled set (`tow_cv`). All constants stay the same.
* *Constants* (`exists_atlas`). The sequences form a compact space, so finitely many windows cover them. The radius of the coordinates `ψ` of a level becomes uniform, and `|ψ'(0)|` is comparable to the diameter of the copy a fixed number of levels below.
* *Curves* (`Dat.At.curve`). Vitali's theorem, as in section 5, for the parameters with the letters `ω(i - k)` at the levels `k`.
* *Backward orbits* (`Dat.At.step`). `j` more letters make a copy smaller by a factor `≤ C r^j` (`copy_geo`). By Koebe's theorem the coordinate of the level `k` followed by the inverse of the coordinate of the level `k - j` is defined on a disk that does not depend on `j` and `ω`, and it is bounded by `C' r^j |t|`. It converges for `k → ∞`, again by Vitali.
* *Renormalization* (`ren_lim`). Pass to the limit in the relation of the levels `k - j - 1` and `k - j` of one parameter.

## 7. Hyperbolicity

Proved in Lean on 28 December 2026, `MLC/HyA.lean`-`HyC.lean`.

**The operator.** `Tan U` is the Banach space of the maps `h(z) + z²` on `U`, `h(z) = h(0) + O(z³)`, with the sup norm of `h`. `Rop q U` sends a map to its `q`-th iterate, normalized and restricted to `U`. It is defined on the open set `Dop q U` of the maps for which the orbits of the scaled points of `closure U` stay in the domain (`dn_open`). It is differentiable there (`rn_diff`), and it composes (`rn_comp`).

**`exists_hyp`.** For each `b` there are `n₀`, `C`, `ε` and `r < 1`, and for each two-sided sequence `ω` of letters of period `≤ b` a domain `U_ω` that contains `|z| < ε`, a map `F_ω` in `Tan U_ω`, a functional `ℓ_ω` and a vector `e_ω`, such that for `R = R_ij`, the renormalization from the slice of `ω_j` to the slice of `ω_i`, and `n = j - i ≥ n₀`:

1. `R` is defined and differentiable near `F_(ω_j)`, and `R(F_(ω_j)) = F_(ω_i)`;
2. the class of `ω` is near `F_ω` the zero set of a holomorphic function with derivative `ℓ_ω`. On it `|R(h) - F_(ω_i)| ≤ C r^n`;
3. `|ℓ_ω| ≤ C`, `|e_ω| ≤ C`, `ℓ_ω(e_ω) = 1`;
4. **`DR` maps `ker ℓ_(ω_j)` to `ker ℓ_(ω_i)`, and `|DR v| ≤ C r^n |v|` there**;
5. **`DR e_(ω_j) = m e_(ω_i)` with `|m| ≥ 1 / (C r^n)`**;
6. the derivatives are a cocycle: `DR_ik = DR_ij DR_jk`.

*Proof.*
* *Differentiability.* A locally bounded map into a Banach space is differentiable if it is so after each functional of a norming family (`weak_diff`), here the values at the points of `closure U`.
* *Contraction* (`Core.stab`). For `v` in the kernel the curve `F + t v + Λ(F + t v) e` lies in the class and has the tangent `v`. Its maps have a definite modulus, so `R` sends them to distance `≤ C r^n` from `F_(ω_i)` (`tow_rate`). Schwarz's lemma gives the derivative.
* *Expansion* (`Core.unst`). `e_ω` is the tangent of the unstable curve of section 6. `R` sends the point `χ(t)` of one curve to the point `t` of the other, and `|χ(t)| ≤ C r^n |t|`.
* *Invariance of the kernels.* If `DR v = a e + w` with `w` in the kernel, then `m` more renormalizations multiply `a e` by at least `1 / (C r^m)`, while the image of `v` stays bounded. So `a = 0`.

## 8. The scaling factor is an eigenvalue

Proved in Lean on 28 December 2026, `MLC/HyD.lean`.

Let `v` be a word of period `q`, `x` the fixed point of its tuning map and `ζ` the scaling factor of section 4: the limit of the ratios of the distances from `x` in the parameter plane.

**`exists_eig`.** In the Banach slice `Tan U` of section 5 there is a fixed point `F` of the renormalization of period `q`, of the class `x`, and for `n ≥ n₀` the operator `R_n = Rop (q^n) U` is defined and differentiable near `F`, with `R_n(F) = F`. There are a vector `e` and a functional `ℓ` with `ℓ(e) = 1` such that

1. **`DR_n(F) e = ζ^n e`**;
2. `ker ℓ` is invariant, and `|DR_n(F) v| ≤ C r^n |v|` on it, `r < 1`.

So `ζ^n` is in the spectrum of `DR_n(F)`, and all other points of the spectrum have modulus `≤ C' r^n` (`Eig.spec`).

**`feigenbaum_eig`.** For period doubling `ζ` is the real number `δ > 1` of `feigenbaum`: the limit of `(c_k - c_(k+1)) / (c_(k+1) - c_(k+2))` for the real centers `c_k` of period `2^k` found there.

*Proof.* The coordinate of the level `k + n` followed by the inverse of the coordinate of the level `k` converges to the `n`-th iterate of `χ`, `χ'(0) = 1/ζ` (`Frm.trans`, `Frm.many`). The operator sends the level `k` map of a parameter to its level `k + n` map (`rop_hR`). In the limit `R_n(Φ(χ^n(t))) = Φ(t)` for the unstable curve `Φ`; take the derivative at `0`. The rest is as in section 7, with one slice for source and target.
For this the domain `U` has to be close to the filled set. `exists_wi_all` now gives that, and `Frm.tk` records it.

## 9. Self-similarity along the copies

Proved in Lean on 28 December 2026, `MLC/SmA.lean` to `MLC/SmE.lean`.

Let `x` have the letters `l`, all of period `≤ b`, and let `Mⁿ(x)` be the small copy of the word `l₀ … l_(n-1)`, so `x ∈ Mⁿ(x)`.

**`self_sim`.** There are `C`, `r < 1` and `n₀` that depend on `b` only, such that for all such `x` and all `τ_i` of period `≤ b` there is a number `a` with `1/C ≤ |a| ≤ C` and

`|τ_i z - τ_i x - a (z - x)| ≤ C r^n |z - x|` for all `n ≥ n₀` and all `z ∈ Mⁿ(x)`.

*Proof.* Let `ρ(z) = (τ_i z - τ_i x) / (z - x)`.
* *Two levels in one slice.* The level `j` of `x` and the level `j + 1` of `τ_i x` have the same class `y`, and as maps they are `C r^j`-near each other: both are near the map of the horseshoe with the letters around that place (`lvl_rate`, from `tow_rate`). So one slice of section 6 has both.
* *Positions.* Let `Λ_w` be the height of the class `w` in the slice. The position `t` of a parameter in the coordinate of its level is the height of its map over the class `y`. If the level map at the position `t` has the class `w`, then `(Λ_w - Λ_y) = -t` there. So positions can be read from the function `D_w = Λ_w - Λ_y` on the ball, at points close to the center.
* *Schottky.* For `w ≠ v`, both `≠ y`, the functions `D_w`, `D_v`, `D_w - D_v` have no zeros. So `D_w / D_v` omits `0` and `1`, and where it is bounded its relative change over a distance `ε` is `O(ε)`, whatever the size of the positions (`pair_var`, `slice_var`). The two points where `D_w` and `D_v` are read are not the same; their distance is `O(|t|)`, and the loss `log (1/|t|)` is absorbed.
* So `ρ(z) / ρ(u) = 1 + O(r^n)` for `z`, `u` in `Mⁿ(x)`, in `∂M` or centers, with `|z - x|` and `|u - x|` comparable (`copy_var`).
* *All scales.* `diam Mⁿ(x) ≤ K diam Mⁿ⁺¹(x)` (`diam_step`), so there is a center `v_n ∈ Mⁿ(x)` at each scale. `ρ(v_n)` converges to `a`, exponentially (`geo_lim`), and each `z` is compared with the `v_N` of its scale.
* *The interior of `M`.* `τ_i` is holomorphic there (`comp_hol`): it preserves the multiplier of the attracting cycle, up to a power, and the multiplier is a coordinate. The estimate extends from the boundary of a component by the maximum principle. `x` is not in the closure of a component, as all its cycles repel (`from_idx`).

This leaves the points of `M` outside the small copies, or close to `x` compared to the last small copy that contains them ("decorations"). They are the subject of the next section.

## 10. Theorem D: self-similarity for all points of `M`

Proved in Lean on 28 December 2026, `MLC/SnA.lean` to `MLC/SnO.lean`.

**`self_sim_all`.** There are `C` and `δ > 0` that depend on `b` only, such that for all `x` of type `≤ b` and all `τ_i` of period `≤ b` there is a number `a` with `1/C ≤ |a| ≤ C` and

`|τ_i z - τ_i x - a (z - x)| ≤ C |z - x|^(1+δ)` for all `z ∈ M`.

**`straight_sim`** is the same for the inverse map, the straightening `χ` of the copy `τ_i(M)`. This is Theorem D of [DL]: `χ` is `C^(1+δ)`-conformal at each `c` of type `≤ b`, with uniform constants.

*Proof.* Let `d_N = diam M^N(x)`. The points `z` are in `∂M` or centers until the last step.

1. **`τ_i` is quasisymmetric near `x`** (`tau_unif`, SnA-SnC), with uniform constants. The parameters near `x` are marked by the heights of their classes along a holomorphic curve of maps; two such markings are quasisymmetrically equivalent by Schottky's theorem.
2. **Points without escape at a level.** `Nesc n` (SnK) is the set of the parameters `c` near `x`, in `∂M` or centers, whose first `n` levels are near those of `x` and whose critical point does not escape at the level `n`. These sets decrease, `Nesc n` is in the copy of depth `n + 1`, and contains the points of the copy that is `m` levels deeper, for a fixed `m` (`WU.deep`).
3. **The critical orbit moves fast** (`fast`, SnD-SnF). Take a curve of quadratic-like maps through a class of `∂M`, transversal to it, and a parameter `t → 0` on it whose critical point escapes. The derivative in `t` of the critical orbit at the time of escape tends to `∞`. If it did not, the direction of the curve would be infinitesimally trivial (`esc_sol`, `no_fo`).
4. **Chains** (`Sys.reach`, SnG-SnH). So the escaping point `w = f_t^S(0)` can be moved over a disk of a fixed size by changing `t`. The inverse branches `w ↦ t` are univalent and omit `t = 0`, and by Koebe's theorem `t` stays small. A bounded number of steps leads from `t` to a `t'` for which the critical orbit goes to a prescribed point `r₀` near the filled set. The disks around the steps do not meet `Nesc n`.
5. **The target** (SnI). For `r₀` take a point outside the filled set of the level `n` that is mapped to the critical point by the maps of the level `n - 1`. It exists, as the preimages of `0` are dense in the filled set of the level `n - 1`, which is larger near the filled set of the level `n` (`pre_dense`, `exists_tgt`). Then `t'` is a center in `Nesc (n - 1)`. By compactness the number of steps has a bound `J` that depends on `b` only (`WU.chain`, SnJ-SnM).
6. **The points of `Nesc m` are dense near `x`** (`WU.near`, SnN): if `|z - x| ≤ c d_N` and `m ≤ N`, there is a `v ∈ Nesc m` with `|z - v| ≤ C κ^(N-m) d_N`, `κ < 1`. For let `λ_n` be the largest `|φ'(0)|` of the holomorphic disks `φ` in the complement of `Nesc n` with `φ(0) = z`. A disk in the complement of `Nesc (n - 1)` omits the end of the chain, so `λ_(n-1) ≤ κ λ_n` (`gain_hops`). And `λ_N ≤ C d_N`, as such disks omit `x` and a second point of `Nesc N` at a distance of about `d_N`.
7. **The end** (SnO). Let `|z - x|` be of the size `d_N`, and `v` from step 6 with `m = N/2`. `self_sim` gives the estimate at `v`, with the error `r^m |v - x|`. By step 1, `|τ_i z - τ_i v| ≤ C κ^(m/A) |τ_i z - τ_i x|`. So the total error is `O(μ^N) |z - x|` with `μ < 1`, and `μ^N ≤ C |z - x|^δ` because `d_N ≥ c D^(-N)` (`diam_step`).
8. *The interior of `M`.* With `δ = 1/q` the function `(τ_i z - τ_i x - a (z - x))^q / (z - x)^(q+1)` is holomorphic on the components of the interior, and the maximum principle applies (`from_idx_pow`).

## 11. Hyperbolicity of one renormalization, in one Banach space

Proved in Lean on 28 December 2026, `MLC/HyE.lean`-`HyO.lean`; the final statement is in `HyR.lean` (section 13).

In section 7 the Banach space depends on the sequence, and the operator is defined for `n ≥ n₀` renormalizations only. Both restrictions are removed here.

**`HypSet`.** A hyperbolic set with one unstable direction, for a map `f` that is holomorphic on an open set of a complex Banach space: a compact set, given by an embedding `h` of a compact space `X` with a homeomorphism `S`, `f ∘ h = h ∘ S`; at each point a closed hyperplane `ker ℓ_x` and a line `ℂ e_x`, `ℓ_x(e_x) = 1`, with `|ℓ_x|, |e_x| ≤ C`. `Df^k` maps the splitting at `h(x)` to the one at `h(S^k x)`, contracts the hyperplanes by `C r^k` and expands the lines by at least `1/(C r^k)`, for all `k ≥ 0`.

**`exists_hyp_one`.** For each `b` there are finitely many bounded domains `U_i ∋ 0` and a holomorphic map `f` on an open subset of the Banach space `E = ∏ Tan U_i` with a hyperbolic set, conjugate to the shift on the compact space `Seqz b` of the two-sided sequences of letters of period `≤ b`. The point `h(ω)` has the map `F_ω` in one slot `k(ω)` and `0` in the others. **Near `h(ω)` the map `f` is one renormalization:** `f(g)` has the renormalization of `g_(k(ω))`, of the period of the letter `ω_1`, in the slot `k(S ω)`, and `0` in the others. There are `0 < δ ≤ ε`, `η, κ > 0`, `r < 1` and `C`, such that

1. *Stable sets.* A point `g` with `|g - h(ω)| < δ` has a quadratic-like map in the slot `k(ω)`, and this map is in the hybrid class of `h(ω)` **if and only if** the orbit of `g` stays at distance `< ε` from the orbit of `h(ω)`. Then `|f^j(g) - h(S^j ω)| ≤ C r^j`.
2. *Unstable sets.* There is an injective holomorphic curve `Ψ_ω` on the disk of radius `κ` with `Ψ_ω(0) = h(ω)` and `Ψ_ω'(0) = e_ω`. A point `g` with `|g - h(ω)| < δ` has a backward orbit at distance `< ε` from that of `h(ω)` **if and only if** it is on `Ψ_ω`. The points of `Ψ_ω` have backward orbits at distance `≤ C r^j` from `h(S^(-j) ω)`.
3. *Shadowing.* A point whose orbit stays at distance `< η` from the horseshoe follows one orbit of it at distance `< δ`. So by 1 it is in one of these classes.

4. *Multipliers.* If `ω` is periodic with the word `v`, the unstable eigenvalue of the derivative of `f^|v|` at `h(ω)` is the scaling factor `ζ` of `v` from section 4: the limit of the ratios of the distances of the small copies with the words `v … v` from the parameter `y(ω)`.

**`exists_eig_one`, `feigenbaum_one`.** So the statements of section 8 hold for a single renormalization: `ζ` is the unstable eigenvalue, and for period doubling it is Feigenbaum's `δ` of the real quadratic family.

*Proof, one renormalization at a time* (`HyH`-`HyK`).
* *Domains* (`Core.exists_dom`). Let `V` be the domains of the slices of section 6 and `U_ω` the points whose first `m` iterates stay in `V_ω`. One step of the renormalized map is `p ≥ 2` steps of the map, so a point with `4m/5` steps for `S ω` has more than `6m/5` steps for `ω` after scaling, if `m` is large. This is the room that one renormalization needs. That finitely many steps are lost by the change from `ω` to a sequence with the same letters in a window, and that points which stay long are near the filled set, are uniform in `ω` because the space of sequences is compact (`stay_ws`, `stay_thick`).
* *Splitting.* The size of the slices of section 6 cannot be prescribed; it can only be made small. So take a second family of slices with the same maps `F_ω`, on domains `V'_ω ⊂ U_ω` (`core_two`). The renormalization of a map on `V'` has the domain `U` after `n₀` steps (`near_wide`). So the splitting on `V'` lifts to `U`: the hyperplane is the preimage under restriction, the line the image of the line `n₀` steps before (`Wd.hy1`). Both are invariant under one step by algebra alone. The estimates for `n ≥ n₀` carry over; those for the finitely many small `n` follow from the invariance and the compactness (`HypSet.of_ev`).

*Proof, one Banach space* (`HyE`, `HyL`).
* *Finitely many domains.* The choice of the slice is made by a rule that looks at the letters in a fixed window only (`cover_loc`), so the domain is a locally constant function of `ω` (`Slc`).
* *Embedding.* `ω ↦ h(ω)` is continuous by the compactness of the horseshoe (`tow_cv`), and injective since the germ of `F_ω` at `0` determines `ω` (`tow_inj`). So points of the horseshoe at a small distance have the same letters in a given window (`Seqz.sep`).
* *One map.* Hence on small balls around the points of the horseshoe the slots and the period of the renormalization do not depend on the choice of the point, and `f` is well defined (`Rsy.rf_eq`). The slots other than `k(ω)` are in the hyperplane; `Df` is `0` on them.

*Proof, stable and unstable sets* (`HyF`, `HyL`, `HyM`, `HyO`). The cone argument is for an iterate `f^N` that contracts by `1/2` and expands by `2`. `Df^N` is uniformly near its values on the horseshoe by Schwarz's lemma (`lin_near`).
* *Class ⇒ near orbit* (`Hy1.orb`). `f^j(g)` is the renormalization of `j` steps, which is `C r^j`-near to the horseshoe for `j ≥ n₀`. For the finitely many small `j` the Lipschitz constant of `f` is enough.
* *Near orbit ⇒ class* (`Hy1.conv`). Move `g` along `e_ω` to a point `g'` of the class. The orbit of `g'` also stays near. But `g' - g` is in the cone around the unstable direction. Such differences stay in the cone, and their heights grow by the factor `3/2` (`HypBlk.cone`). So `g' = g`.
* *The curves* (`Wd.crv`) are the images of the curves of section 6 under `n₀` renormalizations. The backward orbit is a limit of levels of one sequence of parameters, on which the renormalizations compose (`step_lim`).
* *Backward orbit ⇒ curve* (`Crv.unst`). Take the point `g'` of the curve with the same height as `g`. If the backward differences are all outside the cone, the stable part of `g' - g` is contracted by `3/4` in each step from bounded values, so it is `0`; if one is in the cone, then so is `g' - g`, which has height `0` (`HypBlk.no_back`). In both cases `g' = g`.
* *Shadowing* (`Seqz.shadow`). If `f^j(g)` is near `h(ω_j)` for all `j`, then `S ω_j` and `ω_(j+1)` have the same letters in a window. So they are the shifts of one sequence, up to that window (`Seqz.glue`).

*Proof, multipliers* (`HyN`). Section 8 computes the eigenvalue `ζ^n` in another slice `Tan U'`, for `n ≥ n₀`. Let `F ∈ Tan U` and `F' ∈ Tan U'` be the fixed points of the same class. All quadratic-like maps of the class converge to the fixed point, in both slices (`Glob`, `Frm.att`). So for large `m` the renormalization is also an operator from `Tan U'` to `Tan U` near `F'`, and it maps `F'` to `F` (`FixP.cross`). Its derivative `A` commutes with the renormalizations, and it is not `0` on the eigenvector `e'`, since going back to `Tan U'` gives `ζ^(2m) e'`. So `A e'` is an eigenvector in `Tan U` with the eigenvalue `ζ^n` for `n` renormalizations. This does not decay, so it has a component along the unstable line, whose eigenvalue is `λ^n`. So `λ^n = ζ^n` for all large `n`, and `λ = ζ` (`eig_unique`).

The product has directions without a meaning for renormalization; they are contracted at once.

## 12. Universality

Proved in Lean on 28 December 2026, `MLC/UvA.lean`-`UvD.lean`, `UwA.lean`, `UwB.lean`.

**`QFam x F X Y`.** A family `F_t(z)`, holomorphic in both variables near `{0} × X`, with the critical point `0` for all small `t`, such that `F_0 : X → Y` is quadratic-like and hybrid equivalent to `z² + x`, and **each class of `∂M` or of a center is met at most once near `t = 0`**. The quadratic family is one (`quad_fam`). In a slice the last condition follows from transversality to the class of `F_0` (`Curve.of_trans`).

**`universal_fam`.** Let `v` be a word, `x` the fixed point of its tuning map `τ`, and `ζ` the scaling factor of section 4. In every such family through the class `x`, for every `w ≠ x` in `∂M` or a center, there are parameters `t_k → 0`, unique for large `k`, for which `F_(t_k)` is hybrid equivalent to `z² + τ^k(w)` on a part of `X`, and **`t_k / t_(k+1) → ζ`**.

**`feigenbaum_univ`.** For period doubling: `F_(t_k)` is hybrid equivalent to `z² + c_k`, with the `c_k` of `feigenbaum`, so `0` has the exact period `2^k`, and `(t_k - t_(k+1)) / (t_(k+1) - t_(k+2))` converges to the same `δ`.

*Proof.* The unstable curve and the derivative of the operator are not used.
1. *Parameters and heights* (`Curve.asym`). Let `γ` be a curve in a slice and `Λ_w` the height of the class `w`. `Λ_w ∘ γ → Λ_x ∘ γ`, whose zero at `0` is simple. So the parameters `s_k` of the classes `w_k` satisfy `Λ_(w_k)(γ(0)) / s_k → a ≠ 0`: the ratios of the parameters are those of the heights over the base point, in the limit.
2. *Two base points* (`height_ratio`, `Curve.ratio`). `(Λ_w - Λ_x) / (Λ_w' - Λ_x)` omits `0` and `1`, because different classes have different heights. By Schottky's theorem its values over two points `p`, `p'` of the class `x` differ by `O(|p - p'|)`, with one constant for all `w`, `w'`. So the ratios of two curves differ by `O(|γ(0) - γ'(0)|)` in the limit.
3. *The class of a map from its renormalization* (`cls_up`). If the renormalization of a map near `F_0` has the class `y`, the map has the class `τ_w(y)`. For the quadratic family this is the definition of the tuning map. In general it follows from a limit argument with quasiconformal conjugacies (`copy_lim`, now for all words).
4. *Renormalize* (`Frm.down`). `R^n F_t` is again a curve, with the same parameters `t`, and the class `y` for it is the class `τ^n(y)` for `F_t`. So the sequence of ratios is only shifted. The base point `R^n F_0` tends to the fixed point of the renormalization as `n → ∞`.
5. So for two families the limits of the ratios differ by `O(|R^n F_0 - R^n G_0|)`, for every `n`, and this tends to `0` (`ratio_two`). For `G` take the quadratic family.

**Explicit families** (`MLC/UwA.lean`, `UwB.lean`). Let `u` be holomorphic on `|z| < 5` with `|u| ≤ 1/100`. The family `z² + z³ u(z) + l`, `|l| < 3`, satisfies the hypotheses; for constant `u` it is a family of cubic polynomials.
* `pert_one`: it has the class of each boundary point and of each center of `M` for **exactly one** `l`.
* `feigenbaum_pert`, stated with Mathlib alone: there are `a_k` for which `0` has the exact period `2^k`, and `(a_k - a_(k+1)) / (a_(k+1) - a_(k+2)) → δ`, the `δ` of the real quadratic family. If `u` is real on the real axis, the `a_k` are real. `feigenbaum_cubic`: this for `z² + e z³ + l`, `e` real, `|e| ≤ 1/100`.

*Proof.* Replace `u` by `s u`, `0 ≤ s ≤ 1`. For `s = 0` this is the quadratic family.
1. *Quadratic-like maps, for all `s` and `l` at once* (`Sm.ql`). `z² + z³ u(z) = w(z)²` with `w` univalent on `|z| < 7/2`. So the map is `z² + l` after `w`, with the target `|z| < 4` and a source in `|z| < 11/4`. If the critical orbit does not escape, `l` is in the source, so `|l| < 11/4`: such `l` stay away from the boundary of the disk of parameters.
2. *Centers* (`DFam.center`). The parameters of the class of a center are locally the zeros of `l ↦ F^n(0)`. They are isolated (`iso`), since otherwise the whole disk would have this class. The set of the `s` with exactly one such parameter, a simple zero, is open and closed by Hurwitz's theorem. It contains `s = 0` by Gleason's lemma.
3. *Boundary points* (`DFam.one`). Existence: limits of centers. If there were two parameters for one class, then near centers would have two as well, by the heights of the classes (`exists_ht`) and Hurwitz's theorem.

`DFam.one` is stated for any connected space of deformations.

*What it does not say.* `λ sin z` and `λ cos z` are not covered: they are not small perturbations of the quadratic family. For them step 1 needs other domains. A remark that is not checked in Lean: in the sine family the fixed point `0` is a triple one at `λ = 1`, so there is no quadratic-like map of the class `1/4` there, and a deformation has to avoid a neighborhood of this class. Maps that are not holomorphic, and other degrees of the critical point, are not covered.

## 13. Continuity of the splitting and of the unstable curves

Proved in Lean on 28 December 2026, `MLC/HyP.lean`-`HyR.lean`. `exists_hyp_one` now states it all in one structure, `Horseshoe`.

* **The unstable curves form a continuous family** (`Crv.cts`): `(ω, t) ↦ Ψ_ω(t)` is continuous.
* **The splitting is continuous** (`HypSet.cont_split`): `ω ↦ ℓ_ω` in the operator norm, `ω ↦ e_ω` in the norm.
* **The maps are those of every horseshoe in the sense of `Shoe`** (`Hy1.shoe`), as germs at `0`. So the horseshoe of `exists_shoe` and that of `exists_hyp_one` are the same.

*Proof.*
* *The projections.* For any `HypSet` the projection `v ↦ ℓ_x(v) e_x` is a continuous function of `x` (`HypSet.cont_proj`). The splitting at `x'` near `x`, moved `k` steps, is near the one at `x`: after `k` steps the part in the wrong direction is of the order `r^(2k)`, and `Df^k` is a continuous function of the point. For `ℓ` and `e` separately a normalization is needed: `ℓ_x'(e_x) → 1`.
* *The normalization* (`Hy1.ell_cts`). The height `Λ_ω(h)` is a continuous function of the pair (`LCt`, `Wd.lct`), as it is the graph function of section 6 at the renormalized map. `ℓ_ω(v)` is the difference quotient of `Λ_ω` at `h(ω)`, up to an error that is uniform by Schwarz's lemma.
* *The curves.* Let `d = Ψ_ω'(t) - Ψ_ω(t)`. Both points have backward orbits near that of `h(ω')` for `J` steps, if `ω'` is near `ω`. So `d` is in the cone of `e_ω'`, or its part along the hyperplane is `≤ C (3/4)^J` (`HypBlk.back_near`). Its height `ℓ_ω'(d)` is small, because `Λ_ω'(Ψ_ω'(t)) = t` and `Λ_ω'(Ψ_ω(t)) → Λ_ω(Ψ_ω(t)) = t`. In `t` the curves are uniformly Lipschitz by Schwarz's lemma.
* *The identification.* Both maps at `ω` are limits of the renormalizations of the maps of the sequences `S^(-n) ω`.

## 14. Universality in the dynamical plane

Proved in Lean on 28 December 2026, `MLC/DyA.lean`, `DyB.lean`.

Let `v` be a word of renormalization types, `q` its period and `x` the fixed point of its tuning map.

**`exists_dyn`, `exists_dyn_orb`.** There are a quadratic-like map `F` of the class `x` and a number `α`, `|α| > 1`, with `F(z) = α F^q(z / α)` (the Cvitanović-Feigenbaum equation, `CvF`). For **every** quadratic-like map `g` of the class `x`, let `a_n` be the coefficient of `z²` in `g^(q^n)`. Then with errors `O(r^n)`, `r < 1` independent of `g`:
* `a_n g^(q^n)(z / a_n) → F(z)`, uniformly on the domain of `F`;
* `a_(n+1) / a_n → α`;
* `a_n g^(j q^n)(0) → F^j(0)` for each `j`. So `g^(q^n)(0) / g^(q^(n+1))(0) → α`.

And `α^n g^(q^n)(0)` has a limit `≠ 0`. The last two statements hold for the maps with the types `w v v v …` too, with `p q^n` in place of `q^n`, `p` the period of `w`.

*Proof.* The convergence to `F` is that of section 11 at a periodic point of the horseshoe. The coefficient of `g^(q^(n+1))` over that of `g^(q^n)` is the coefficient of the `q`-th iterate of the normalized map, and this is a holomorphic function of the map in the slice (`near_lip`). `|α| > 1` (`cv_lt`): `K / α ⊂ K` for the filled set `K`, so `|α| ≥ 1`. If `|α| = 1`, this isometry of a compact set is onto, so `F^q(z) = F(α z) / α` on `K`; then only `z = 0` has the image `F^q(0)` in `K`, but `F^q` has degree `2^q > 2` there.

**`feigenbaum_alpha`** (Mathlib only). For period doubling `α` is real and `α < -1`. The ratios `P^(2^n)(0) / P^(2^(n+1))(0)` under `P(z) = z² + c'`, `c' = lim c_k`, converge to it, and to the same `α` under `z² + z³ u(z) + a'`, `|u| ≤ 1/100` on `|z| < 5`, at the limit `a'` of the cascade. `feigenbaum_alpha_ql` is the statement for all quadratic-like maps.

*The sign* (`dbl_sign`). For real `c` in `M` and the period doubling map `τ`, the numbers `f_c^n(0)` and `f_(τ c)^(2n)(0)` have opposite signs, or both are `0`. At `c = 1/4`, `τ c = -3/4` this is a computation. Both are `0` for the same `c`; there both change the sign, since the zeros are simple (Gleason) and `τ` is increasing. So the product never becomes positive. At `c = τ c = c'` the numbers `P^(2^n)(0)` alternate in sign.

## 15. Tripling

Proved in Lean on 28 December 2026, `MLC/DyC.lean`. **`tupling`** (Mathlib only), for `q ≥ 2` and each primitive root of unity `ω` of order `q`: the hyperbolic components of the cascade that starts with the main cardioid, and in which each component is attached to the one before at the point with the multiplier `ω`. They are given by their multiplier charts `ψ_k`. The centers `ψ_k(0)`, of period `q^k`, and the points `ψ_k(1)` converge to one parameter `c'`, the ratios of the successive differences converge to one `δ`, `|δ| > 1`, and the ratios `P^(q^n)(0) / P^(q^(n+1))(0)` at `c'` to an `α`, `|α| > 1`. For `q = 2` this is period doubling, for `q = 3` (`tripling`) the limits of Golberg, Khanin and Sinai.

New here is only the letter for each `ω` (`exists_sat`), by the portrait of the parabolic cycle at the point of the cardioid; the rest follows from sections 4 and 14 and the charts of the satellite components.

## 16. Not covered

* **Numerical values.** `δ = 4.669…` and `α = -2.502…` are known from computations; the proofs give only `δ > 1` and `α < -1`.
* In section 12: families that are not holomorphic, critical points of other degrees, and families like `λ sin z` that are not near the quadratic one.
* The statement of `feigenbaum` does not say which real parameters of period `2^k` the `c_k` are. The proof takes the images of `0` under the period doubling map.
* A speed of convergence of the ratios in the parameter plane (section 14 has one in the dynamical plane); types that are not eventually one repeated word.
* In section 11: unbounded types.
* A value for `δ` in section 10. The proof gives some `δ = 1/q`.

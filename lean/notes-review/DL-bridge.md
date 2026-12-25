# From Claim A in the plane of the polynomial to bounds for all widths `w_n`

Uses `DL-waves.md` (cited as [W]), `ClaimA-second.md` (cited as [C2]), `ClaimA-proof.md` ([C1]), [DL] = arXiv:2309.02107v3. Hand proof, read by nobody else; nothing in Lean.

## 0. Answers
1. **The short end is correct** (section 5), if Claim A holds with `K₀` independent of `n`. The bound `w_n ≤ AΔⁿ` is needed only for each `c` separately: `A` may depend on `c`, `Δ` only on `b`.
2. **The danger is real but harmless.** A leaf that crosses another flower of level `n-1` does not lift to the plane of `F_{n-1}`. It need not. The proof of [W], section 7, looks only at the first part `α_a` of a leaf. If this part does not lift, its lift runs from `B_F` to the outer boundary, and all such paths together
   have width `≤ 2^m w_{n-1}`. So they are one more family on the side of the first alternative (section 3). Rectangles stay in the plane of the polynomial. No argument about the middle of the rectangle is needed, and nothing is special for `q = 2`. Another surface, such as the covering of `V \ 𝔅^n` that belongs to the flower, is not needed either; I did not examine it.
3. **No ψ•-ql theory is left.** Only annular covers of `V` minus finitely many disjoint full continua, filled in at one of them, and lifts of `f^k` and of inclusions (section 1). No iterated renormalization, no sup-chain rule. [DL, Lemma 3.6] becomes three lines.
4. (H1)-(H4) follow from [C2] in a slightly weaker form (H4′), which is enough (sections 2, 4). For denominators `q ≥ 3` I write out what [C2], section 6, leaves open in its section 5(d), given its sections 2-4.

**Theorem.** Let `c ∈ M` be infinitely renormalizable, all renormalizations satellite, relative periods `≤ b`. Assume (CA): the masses of [C2], sections 2-4, for denominators `≤ b`; and (GR): `limsup w_n^{1/n} ≤ Δ(b)`. Then `w_n < K₁(b)` for all `n`.

## 1. The surfaces
`V = {G_c < 1}`, `U_k = f^{-k}(V) ⊂ V`, `P_n` the periods, `𝔅^n = ⋃ B^n_j`, `j ∈ ℤ/P_n`, the bushes of level `n`: disjoint full continua, `B^n_j` = the flower of little Julia sets of level `n+1` in `K^n_j`; `f(B^n_j) = B^n_{j+1}`, `0 ∈ B^n_0`; `𝔅^{n+1} ⊂ 𝔅^n`.
`w_n` := width of the annular cover of `V \ 𝔅^n` at `B^n_0`. (`n = 0`: `V \ B^0` is an annulus, and `w_0 ≤ 2π`, as `B^0 ⊂ K(f)`.)
**(1.1)** *The annular cover at any `B^n_j` has width `≤ w_n`.* [W, Lemma 7 (a)]; there `ι^i` is now the inclusion `U_i ⊂ V`.
  *Correction (DL-waves-check.md, R1): Lemma 7 (a) bounds paths, not the annulus.* Proof: let `i ≥ 0` be minimal with `f^i(B_j) = B_0`; `f^i` is injective on the component `B_j` of `f^{-i}(𝔅^n)`, so the annular cover of `U_i∖f^{-i}(𝔅^n)` at `B_j` is that of `V∖𝔅^n` at `B_0`; the inclusion lifts to a map of it into the cover at `B_j`, of degree 1 on the core; by Schwarz the width is `≤ w_n`. ∎

Fix `n ≥ 1` and a bush `B := B^{n-1}_i`; `P' = P_{n-1}`, `p = P_n/P'`. For `k ≥ 0` let `Y_k` be the component of `f^{-kP'}(𝔅^{n-1})` that contains `B`; `Y_k ⊂ K^{n-1}_i`, so it contains no other bush of level `n-1`.
* `𝕍` := the annular cover of `V \ 𝔅^{n-1}` at `B`, with `B` filled in. `ρ : 𝕍 → V`. More generally `𝕌^k` := the annular cover of `U_{kP'} \ f^{-kP'}(𝔅^{n-1})` at `Y_k`, with `Y_k` filled in, `ρ_k : 𝕌^k → U_{kP'}`; `𝕌^0 = 𝕍`.
  They are disks, `ρ_k` is a local homeomorphism, holomorphic, injective near `Y_k`, and `ρ_k^{-1}(f^{-kP'}(𝔅^{n-1})) = Y_k` (I write `Y_k` also for its copy).
* `𝐟^k : 𝕌^k → 𝕍`, the lift of `f^{kP'}`, proper of degree `2^k`, `(𝐟^k)^{-1}(B) = Y_k`, critical values in the critical orbit, so in `𝔅^{n+1} ∩ B`. *Proof.* `f^{kP'} : U_{kP'} \ f^{-kP'}(𝔅^{n-1}) → V \ 𝔅^{n-1}` is a covering and has degree `2^k` on `∂Y_k`. ∎
* `ι^k : 𝕌^k → 𝕍`, the lift of the inclusion, `ρ∘ι^k = ρ_k`, the identity near `B`. *Proof.* A loop around `Y_k` is in `V \ 𝔅^{n-1}` homotopic to a loop around `B`, so the lift exists on `𝕌^k \ Y_k`. In a neighborhood `O` of `Y_k` that contains no other bush, `O \ B` lifts for the same reason, and the lift extends by the identity to `B`. ∎
* **(1.2)** `(ι^k)^{-1}(B) = B`. *Proof.* `ι^k(z) ∈ B` gives `ρ_k(z) ∈ B ⊂ Y_k`, so `z ∈ Y_k`. On `Y_k` the map `ρ_k = ρ∘ι^k` is injective, so `z ∈ B`. ∎ This is what [W] uses from [DL, Lemma 3.6], for all closed subsets of `B` as well.
* **(1.3)** `W(𝕍 \ B) ≤ w_{n-1}`, by (1.1).
* **(1.4)** For closed `A ⊂ Y_k`, a union of components of `f^{-kP'}(𝔅^n)` or `f^{-kP'}(𝔅^{n+1})`: `ρ_k` is injective on `π_1(𝕌^k \ A)`. `𝕌^k` retracts to a disk near `Y_k`, on which `ρ_k` is injective, and the loops around the components of `A` are part of a free basis below. ∎

With `F = (𝐟, ι)`, `B_F = B`, all of [W], sections 1-5 and 7, can be read with these definitions. The properties used there are exactly those listed. `W•(F) ≤ w_{n-1}` by (1.3); [W, Lemma 7 (b)] is (1.4) with (1.1), and its `w_*` is `w_{n+1}`.
The level 1 and level 2 bushes of `F` are the parts of `𝔅^n` and `𝔅^{n+1}` in `B`. The trees `T₂`, `Υ` are subsets of `B`.

## 2. What is needed of the rectangle, in `V`
`B_a, B_{a'}` ⊂ `B`: two neighboring bushes of level `n`; `α` = the common point of the petals of `B`; `q = P_{n+1}/P_n`, `s₀` = the least multiple of `q` that is `≥ 3q+5`. `B_a^{(s)}` = the component of `f^{-sP_n}(𝔅^n)` that contains `B_a`.
* (H1) `R` is the **canonical** rectangle, of width `K`, in `V \ 𝔅^n` of the class of the arc from `B_a` to `B_{a'}` through `α`. So the class rectangle `Q̂` in the universal cover has width `K+2`, and `R` is `Q̂` without its two 1-buffers.
* (H2) `𝒢`: leaves of `R`, `W(𝒢) ≥ (1-δ)K`.
* (H3) For `s ∈ {1, s₀}` the leaves in `𝒢` are in `U_{sP_n}`.
* (H4′) For these `s`, `γ ∈ 𝒢` is `α_a # γ'' # α_{a'}`; `γ''` is a path in `U_{sP_n} \ f^{-sP_n}(𝔅^n)` from `B_a^{(s)}` to `B_{a'}^{(s)}` of the class of the periodic lift `R^{(s)}`; all components of `α_a \ B_a^{(s)}` are trivial in `U_{sP_n} \ f^{-sP_n}(𝔅^n)`.
In [W] (H4) `γ''` had to be in `R^{(s)}`.

**Lemma 1.** *If `δ < 1/8` and `K ≥ 6/δ`, there is `𝒢' ⊂ 𝒢`, `W(𝒢') ≥ (1-2δ)K`, for which `γ''` starts at the base of `R^{(s)}` and has `|dφ|`-length `≥ 1` in `R^{(s)}`.* So [W, Lemma 4] holds for `𝒢'` with `Q = R^{(s)}` and `2δ`.
*Proof.* `f^{sP_n}` is a covering, so `R^{(s)}` is the class rectangle `Q̂^{(s)} = [0,K+2]×[0,1]` without 1-buffers. The paths in `Q̂^{(s)}` from base to roof with an end at distance `≤ 2` from the left side have width `≤ 3` (metric `|dφ|` on `{Re φ ≤ 3}`); the same on the right. Remove the `γ` whose `γ''` is one of these: width `≤ 6 ≤ δK`.
Any other `γ''` either stays in `{1 < Re φ < K+1}` or leaves it, and then it has moved horizontally by `≥ 1`. In [W, Lemma 4] the point where the earlier part ends is on the boundary of `R^{(s)}`, and only this and the length of `γ''` are used. ∎
(6.1) and (6.2) of [W] are statements on the base of `R` in the universal cover of `V \ 𝔅^n`; they hold for `𝒢'`, with the same proofs.

## 3. The bridge
**Theorem A′.** Let `R` have (H1)-(H3), (H4′), `δ < 1/8`, `K ≥ 6/δ`. Then `max(w_{n-1}, w_{n+1}) ≥ C K`, `C = 2^{-6b³}/(2δ) - 1`.
*Proof.* Let `s = 1` in the spiraling case and `s = s₀` otherwise ([W], section 7, Cases 2 and 1), `m = sp`; so `mP' = sP_n`. For `γ ∈ 𝒢'` lift `α_a ⊂ U_{mP'}` by `ρ_m : 𝕌^m → U_{mP'}`, from its start on `∂B_a`, `B_a ⊂ B ⊂ Y_m`. Let `α̂` be the maximal lift.

*(i) `α̂` leaves every compact subset of `𝕌^m`.* This happens when `α_a` meets another component of `f^{-mP'}(𝔅^{n-1})`, for example another flower of level `n-1` near its center. Then `α̂` contains a path from `B` to `∂𝕌^m`. By [W, (W3)] these `α_a` have width
`≤ W(𝕌^m \ B) ≤ W(𝕌^m \ Y_m) = 2^m W(𝕍 \ B) ≤ 2^m w_{n-1}`.

*(ii) `α̂` is a full lift, with end `ŷ` over `y ∈ B_a^{(s)}`.* As `B_a^{(s)} ⊂ Y_m` and `ρ_m^{-1}(Y_m) = Y_m`, `ŷ ∈ B_a^{(s)}`. `α̂` is simple, because `α_a` is. By (1.4) for `A = (𝐟^m)^{-1}(𝔅^n ∩ B)`, the components of `α̂ \ B_a^{(s)}` are trivial in `𝕌^m \ A`. `ρ_m` lifts to a map of universal covers that is the identity on the line over `∂^c B_a` and commutes with
the translation by 1; so `ŷ` is attached to this line at the same place as `y`, and `c_s(ŷ) = c_s(y) ∈ [x₁,x₂]`. Now [W], section 7, applies to the path `α̂` in `𝕌^m`:
 - *Case 2* (`x₁ ≥ 5` or `x₂ ≤ -5`): `α̂` contains a simple arc over a side of a petal of `B_a` in `𝕌^m \ T₂^{(m)}`. (Lemma 5 of [W] is applied with `E = B_a`; `α̂` avoids `B_a` because `γ` is a leaf in `V∖𝔅^n`.)
 - *Case 1* (`[x₁,x₂] ⊂ [-6,6]`): `ŷ` is behind `P_{2q+1}`. So `α̂` contains an arc over one of 8 sides of level `n+1` petals in `𝕌^m \ T₂^{(m)}`, or over one of 4 sides of level `n+2` petals in `𝕌^m \ Υ^{(m)}`, or a nontrivial path of `𝕌^m \ (𝐟^m)^{-1}(𝔅^{n+1} ∩ B)` between two components.
 These arcs `κ` give parts `ρ_m∘κ` of `α_a`, and by (W3) the width of the family of these parts is not larger than that of the family of the `κ`, which [W] bounds by `W(𝕍 \ B) ≤ w_{n-1}` and `w_{n+1}`.

*Sum.* Lemma 1 and [W, Lemma 4], in `U_{sP_n}`, with `Γ` = the arcs of (i) and (ii), `M = max(w_{n-1}, w_{n+1})`: `K/(200δ) ≤ 8(ω₂+6m) + 4(ω₃+6m) + 2^{m+1}w_{n+1} + 2^m w_{n-1}`. The new term changes `S` in [W] to `S + 2^{4b²+4b}`, still `≤ 2^{5b³}`. ∎

*What was used of the plane of `F_{n-1}`.* Only that the Wave Lemma needs a surface in which the petals have period `≤ b³`. In `V` itself its constant would depend on `n`. The rectangle, the series law and the position of the base are in `V`.

## 4. (H1)-(H4′) from ClaimA-second
> **OPEN, found after this section was written** (`DL-width.md`, section 4; `ClaimA-check.md`, R4). At times `t < N` the pieces live in `V \ B^{(N-t)}`, whose islands are larger than those of `V \ B`. Weights there are not bounded by weights in `V \ B`.
> So (i2) and the bound "area `≤ X_x`" in (4.1) are not justified, and (4.2), (4.3), which use (4.1), are conditional. For the same reason [C2], 5(a) and 5(c), are. Sections 1-3 and 5 do not use this section.

Take [C2], sections 2-4, as given for denominators `≤ b` (that is (CA)). Let `P = P_n`, `w = w_n`. A *star*: the `q_* = P_n/P_{n-1}` flowers of level `n` in one flower of level `n-1`; its arcs join two of them near the center. `E_j = B_j^{(N)}`, `N = (l+10b+3)P` a multiple of `P`; pieces are read at a time `t ≤ 10bP`, between components of `A_t`.
The case `q_* = 2` is [C2], section 5. I use from [C2], for a set of stars that carries all but a fraction `ε₁` of the total weight, the following *input for good stars* `x`: with `X_x` = the total weight of the star arcs in `V \ 𝔅^n`,
 (i1) all leaves of the canonical rectangles of the star arcs, but a mass `≤ ε₁ w`, stay in `U_N` and contain a piece whose class is a star arc at time `t`; (i2) the width of `V \ B^{(N-t)}` at each flower of the star is `≤ 2bw`; and (i3) the total weight `Σ_x X_x` is `≥ (1/4 - ε₁)Pw`.
(i1)-(i3) come from the counting by averaging over the stars, as in [C2], 5(a), (b), (d). *For `q_* = 2` this is written there; for `q_* ≥ 3` it is a sketch there, and I have not written the averaging either.* What follows is complete, given (i1)-(i3).

**(4.1) One piece only.** Let `t ≤ 10bP` be a multiple of `P/q_*`. *In a good star the leaves of the star arcs with two star pieces, or with a star piece and another nontrivial piece at an `E_j` of the star, have mass `y ≤ C_b ε₁^{1/3} w`, for `w ≥ w(ε₁, b)`.*
*Proof.* `f^t` permutes the classes of star arcs. Let `ρ₁ = |dφ|` on the canonical rectangles of the star classes at time `t`; they are disjoint, the area is `≤ X_x`. As in Lemma 1, each star piece has `ρ₁`-length `≥ 1`, except for leaves of mass `O(b²)`.
Let `ρ₂` be the sum over the `E_j` of the star of the flat metric of the annular cover at `E_j`, pushed down; its area is `≤ D_b w` by (i2) and the degree `≤ 2^{10b}` of `f^t` at `E_j`, and each nontrivial piece at `E_j` has `ρ₂`-length `≥ 1`.
Let `0 < θ < 1/2`, and let `O` be the points of the rectangles at `φ`-distance `< θ` from their boundaries, of `φ`-area `≤ C_b θ w`. Put `ρ = ρ₁`, plus `θρ₂` on `O` and outside the rectangles. This is the device of [W, Lemma 4]. A leaf has length `≥ 1` by a star piece. A second piece that is not in the first one adds `≥ θ`: by `ρ₂`, or,
if it enters a rectangle beyond `O`, by crossing `O`. The area is `≤ X_x + 2θ(C_bθw·D_bw)^{1/2} + θ²D_b w`. The mass of the leaves used is `≥ X_x - ε₁w - O(b²)`. Length-area (`(x + θy)² ≤ area·x`, so `x + 2θy ≤ area`) gives
`2θy ≤ ε₁w + O(b²) + C_b θ^{3/2} w`. Take `θ = ε₁^{2/3}`. ∎ (*Corrected:* I had written that [C2], 5(c), overlooks a mixed term. It does not: its two metrics are carried by disjoint sets of leaf pieces, so there is none, and the exponent `1/2` is right. The set `O` is not needed.)

**(4.2) Non-neighbors carry little.** (`q_* ≥ 4`.) Let `e` join non-neighbors. For some `k < q_*` the map `f^{kP/q_*}` rotates the star by one position, and the rotated arc `e'` crosses `e`. If `X_e > 0`, then `e'` has weight 0, so the paths of its class have width `≤ 2`. By (4.1) at the time `t = kP/q_*` the leaves of `e`, but a mass `y`, have one star piece, which joins the ends of `e`; its image is of class `e'`. So `X_e ≤ y + ε₁w + 2`.

**(4.3) The rectangle.** The good stars carry `≥ (1/4 - 2ε₁)Pw` in total, there are `P/q_*` stars, so one good star has `X_x ≥ (1/4 - 2ε₁) q_* w`. It has at most `q_*` arcs between neighbors and at most `b²` others. By (4.2) one arc `e` between neighbors has `X_e ≥ w/5` if `ε₁` is small and `w` large. Let `R` be its canonical rectangle; (H1) holds.
Use (4.1) at the time `t = 10bP ≥ s₀P`. The leaves of `R`, but a mass `≤ y + ε₁w ≤ δX_e`, are in `U_N` (H3), and consist of a path `β` made of parts in `E_a` and pieces trivial at `E_a`, one piece `κ` of the class of the lift of `e`, and such a path `β'` at `E_{a'}`.
Let `s ≤ 10b`. `f^{-sP}(𝔅^n) ⊂ A_t`, and its part in `E_a` is `B_a^{(s)}`, one component ([C2], 5(d)). `β` can be deformed into `E_a` in the complement of the other components, and a neighborhood of `E_a` without `B_a^{(s)}` is an annulus. So the components of `β \ B_a^{(s)}` with both ends on `B_a^{(s)}` are trivial, and the path from the last point of `β` on `B_a^{(s)}` through `κ`
to the first point on `B_{a'}^{(s)}` has the class of `R^{(s)}`. This is `γ''`, and (H4′) holds. ∎

**What is missing for `q_* ≥ 3`:** (i1)-(i3), and Lemma G and the alignment of [C2] with stars in place of single edges. [C1], section 5, has the same metric argument as (4.1), (4.2), under its hypothesis (W).

## 5. The end
Let `C := 2·max(1, Δ(b))`. Choose `δ < 1/8` with `(2^{-6b³}/(2δ) - 1)/20 ≥ C`, then `K₀(δ,b)` from Claim A, `K₁ := max(K₀, 120/δ, 7)`. Then for all `n ≥ 1`:
 (5.1) `w_n ≥ K₁` implies `w_{n-1} ≥ C w_n` or `w_{n+1} ≥ C w_n`.
Suppose `w_n ≥ K₁`; then `n ≥ 1`, as `w_0 ≤ 2π < 7`.
* If `w_{n+1} ≥ C w_n`: then `w_{n+1} ≥ K₁`, and `w_n ≥ C w_{n+1}` is false, so `w_{n+2} ≥ C w_{n+1}`, and so on: `w_{n+k} ≥ C^k w_n` for all `k`. So `limsup w_j^{1/j} ≥ C > Δ`, against (GR).
* If `w_{n-1} ≥ C w_n`: then `w_{n-1} ≥ K₁`, `n-1 ≥ 1`, and `w_n ≥ C w_{n-1}` is false, so `w_{n-2} ≥ C w_{n-1}`, and so on, down to `w_0 ≥ K₁`. Contradiction. ∎

**(GR).** From [DL, Prop. 2.7]: `f^{P_n}` has a ql restriction `X_n → Y_n` with `W(Y_n \ X_n) = O(Δⁿ)` and no other bush of level `n` in `Y_n`. Then `Y_n \ B^n_0` lifts to an essential annulus in the annular cover, so `w_n ≤ W(Y_n \ B^n_0) ≤ W(Y_n \ X_n)`. The constant in `O` may depend on `c`. I have not checked Prop. 2.7.

## 6. What the chain now needs, and what is not used
| input | status |
|---|---|
| [C2], sections 2-4: masses, alignment, growth | **open**: weights in `V \ B^{(k)}` against weights in `V \ B` (note at the head of section 4) |
| (i1)-(i3) | **open**, same reason; for `q_* ≥ 3` see also `ClaimA-check.md`, R3 |
| [W] sections 1-5, 7 | hand proof, one reading by the coordinator |
| this note | hand proof, no reader |
| (GR) | [DL, Prop. 2.7], not checked |
| from `w_n < K₁` to quadratic-like restrictions | [DL, Theorem 7.2, (7.2)]: open here. (7.2) uses Theorem 6.1 with a petal in place of `B_{a'}` and needs its own rectangle. |

Not used: Theorem 4.1, Covering Lemma, Quasi-Additivity Law, iterated ψ•-renormalization, (3.17), (3.21), Lemma 3.10 of [DL], Remark 3.13 of [DL].

**Check first:** step (ii) in section 3 (position of `ŷ`), the existence of `ι^k` in section 1, the metric in (4.1).

**Lean, only a remark.** The mismatch named in [W], section 10 (`ι` is not an inclusion) remains for `𝕌^k → 𝕍`. But `𝕍` and `𝕌^k` are now annular covers of plane domains, of the kind of `Height.AnnularCover`, and `ι^k`, `𝐟^k` are lifts of plane maps.

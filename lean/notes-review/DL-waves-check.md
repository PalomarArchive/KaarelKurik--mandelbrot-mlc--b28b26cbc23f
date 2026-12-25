# Check of DL-bridge.md, sections 1-3 and 5, and of DL-waves.md, sections 1-5 and 7

[Br] = `DL-bridge.md`, [W] = `DL-waves.md`. Read as an opponent, all steps redone by hand. [Br], section 4, was not checked. Nothing in Lean.
Section 6 of [W] is included, since (6.1), (6.2) are used.

## Verdict
**I found no error that touches the results. Theorem A′ holds:** a canonical rectangle of width `K` with (H1)-(H3), (H4′), `δ < 1/8`, `K ≥ 6/δ` gives `max(w_{n-1}, w_{n+1}) ≥ C K`, `C = 2^{-6b³}/(2δ) - 1`. Theorem A and Theorem B (Wave Lemma) of [W] hold as well.
**Two arguments are not sufficient as written and have short repairs: (1.1), see R1, and the proof of [W, Lemma 7 (b)], see R2.** The other remarks are about wording.
The end ([Br], section 5) is correct **given Claim A with `K₀(δ,b)` independent of `n`, which is open**.

## R1. (1.1) does not follow from [W, Lemma 7 (a)] as cited
(1.1) is about the width of the annular cover `A_j` of `V∖𝔅^n` at `B_j`. Lemma 7 (a) bounds a family of paths in `V`. By (W3) such a family has at most the width of the annulus, not the other way round. (1.3), so the bounds in step (i) and in the Wave Lemma, need the annulus.
*Repair.* Let `i ≥ 0` be minimal with `f^i(B_j) = B_0`. No critical point is met, so `f^i` is injective on the component of `f^{-i}(𝔅^n)` that contains `B_j`; this component is `B_j`. So the annular cover of `U_i∖f^{-i}(𝔅^n)` at `B_j` is isomorphic to the one of `V∖𝔅^n` at `B_0`, of width `w_n`. The inclusion lifts to a holomorphic map of it into `A_j`, of degree 1 on the core curve. By Schwarz the core geodesic of `A_j` is not longer, so `width(A_j) ≤ w_n`. ∎
With (1.1) proved in this way, Lemma 7 (a) follows by lifting to `A_j`: a nontrivial path from `B_j` joins its two boundary circles.

## R2. The proof of [W, Lemma 7 (b)] uses (W3) in the wrong direction (I had missed this)
The lemma bounds the width of a family `Γ` in `𝕍`. The proof pushes it to `V` by `ρ` and quotes (W3) and (a). But (W3) gives `W(ρ∘Γ) ≤ W(Γ)`, not the converse; `ρ` is not injective. The lemma is used in step 3 of [W], section 7, and so in Theorem A′.
*Repair:* `DL-depth.md`, Lemma 1: `𝕍∖𝔅^{n+1}` **embeds** in a covering of `V∖𝔅^{n+1}`, with the same `π₁`. So its annular cover at a bush embeds in that of `V∖𝔅^{n+1}`. Nontrivial paths from this bush to `𝔅^{n+1}` lift to paths that join the two boundary circles of the larger annulus; so `W(Γ) ≤ w_{n+1}`. ∎

## The points named by the author
1. **[Br] 3, step (ii), position of `ŷ`.** Holds. `B_a^{(s)} ⊂ Y_m` since `f^{-sP_n}(𝔅^n) ⊂ f^{-mP'}(𝔅^{n-1})`. The components of `α_a∖B_a^{(s)}` avoid `f^{-sP_n}(𝔅^n)`, so their lifts avoid `A`, and by (1.4) they are trivial there. So `α̂` deforms into `B_a^{(s)}` in `𝕌^m∖A`, and `ŷ` lies on the lift of `B_a^{(s)}` attached to the line over `∂^cB_a`. `Y_m` contains no other bush of level `n-1`, so `ρ_m^{-1}(𝔅^n) = 𝔅^n ∩ B`, and `ρ_m` does lift to universal covers of the complements of these sets.
   `c_s(y) ∈ [x₁,x₂]` uses that `γ''` starts at the base of `R^{(s)}`: this is what Lemma 1 gives.
2. **[Br] 1, `ι^k`.** Exists. The two lifts (on `𝕌^k∖Y_k`, and on `O∖B`) agree on the ring near `Y_k`, since both are normalized to be the identity there. (1.2) holds. `Y_k ⊂ K_i^{n-1}`: a preimage component of a little set without critical value is one homeomorphic copy, so nothing is added.
3. **[W] (2.6).** Holds. `-a₀` is in the sector at `α₂` that contains the angle `1/2`. This sector does not contain the angle 0 and doubles onto the one that does; so its petal is the one that `g` maps to `Q'_0`, that is `Q'_{q'-1}`. [num, all rotation numbers, `q' ≤ 10`] The coordinate at `u` is `1/2`, since `g : Q'_{q'-1} → Q'_0` has degree 1 and sends `u` to `-α₂`.
4. **Invariance of `Υ`.** Holds. `f^{p₂}(Υ) ⊂ Υ` is immediate from the definition. It is open where it must be: `Q_0∖t₀` is open in `T₂`, because `T₂` is attached to `Q_0` only at `±a₀ ∈ t₀`. `𝔅 ⊂ Υ`: another petal is mapped to itself by `g` and meets `Q_0` at most in `a₀`.
5. **[W] 7, step 2.** Holds, *with the proof of "attached at one point" that was added later in [W], section 2, (2.0′); here I had taken it for granted, and also that `c_s(y) ∈ [-6,6]` puts `y` behind `w_{2q+1}` between the integers, now (6.3). Both additions are mine and have no second reader.* `Υ ⊂ Υ^{(m)}` needs `p₂ | m`: true, since `q | s₀`. For `q = 2` the indices `q+1` and `2q-1` coincide, which is harmless. (2.7) is needed for `E_q`, and `E_q` is all of `f^{-m}(𝔅) ∩ P_q`, a copy of `g^{-k}(B') ∩ Q_0` with `k = (s₀-q)/q`.
6. **[W] Lemma 3.** Holds. The segment has length `≤ u-v+1 ≤ 1`, the ends have distance `≥ 1`; so `s* ≤ 1+π/2`.
7. **[W] Lemma 7 (b).** **Corrected after the first version of this check: the statement is true, the proof as written is not sufficient (R2).** Nontriviality holds, by the injectivity on `π₁`: if a path from `B'` back to `B'` became trivial, its loop would be in the image of the peripheral group, so it was in this group before.

## Places where an estimate in one region is used along a whole path
(I had thought that `DL-frame.md`, section 3, has this fault. It does not; see the status note there.) Here every width bound comes from an explicit metric, and each path is measured only in a named part of it.

| place | what is measured, and where | result |
|---|---|---|
| Lemma 1 | the part in the `2^t`-neighborhood | the path must cross it. Right |
| Lemma 3 | `|dφ|` in the strip `s* < Re φ < s*+1` only | two full crossings. Right |
| Lemma 4 | `|dφ|` on `Q`, `hρ_Γ` on `O` and outside `Q` | `ρ_Γ` is not counted in `Q∖O`. If the arc `λ` enters there, the path must cross `O` before `γ''` starts, since `γ''` starts on `∂Q`. Right |
| [Br] Lemma 1 | `|dφ|` in `R^{(s)}` | `γ''` may leave `R^{(s)}`, but only after a horizontal way `≥ 1`. Right |
| Theorem B | `|dφ|` on `Z_a`, `Z_b` only | ends have `Re φ ≥ 5`, so a path that leaves `{Re φ > 4}` has length `≥ 1` before. `κ_a`, `κ_b` are different parts of `γ'`. Right |
| Theorem B | the maximal lift by `ι^N` | both outcomes are treated |
| [Br] 3 (i) | the maximal lift by `ρ_m` | also covers a path that leaves `Y_m`, goes around another flower and comes back to `Y_m`: in `𝕌^m` it runs to the boundary. Right |
| Lemma 5 | a crossing of one lift `τ̃` | the complement of `L ∪ R` is the universal cover of `D∖T*`, since `D∖T* ⊂ D∖E` is a homotopy equivalence of annuli. So "from `L` to `R`" is "over `X`". Right |

Except for the core geodesic in R1, no hyperbolic length and no contraction is used, and no compactness. So the constants do not depend on `n`.

## Rest of the reading
* **[W] 1.** (W1)-(W4), Lemmas 1, 2: right. In Lemma 2 a lift and its translate by `2^m` are disjoint because the arc is simple in `Σ/2^mℤ`; the parts `κ` used later are parts of simple paths.
* **[W] Lemma 4.** Right; the constant 100 also holds numerically for all `δ < 1/4` in steps of `10⁻⁴`.
* **[W] 2.** (2.1)-(2.5), (2.7), (2.8): right. In (2.4) `P_t ⊂ T₂` needs that a preimage of `a₀` inside a petal does not cut the petal; true, it corresponds to a preimage of the β-fixed point.
* **[W] Theorem B.** Right. `ω(I) < ∞` is needed at the end, to subtract `(K-4)/2`; it holds as `v-u < 1`.
* **[W] 6, 7.** (6.1) right, for embedded `R`. (6.2) right. Case 2: `k+1 ≤ x` for `x ≥ 5`; `X` lies between the integers `k` and `k+1`, since for `s = 1` everything of `T₂^{(p)}` outside `B_a` is attached at integers. `α̂` avoids `B_a`, as `γ` is a leaf in `V∖𝔅^n`: this is needed for Lemma 5 with `E = B_a` and should be said. Case 1: `6/2^{s₀} < 2^{-3q-2}`.
* **[Br] 1.** (1.2), (1.4), degrees `2^k`: right. In (1.4) `A` must be *all* components in `Y_k`; so it is where it is used.
* **[Br] 2, Lemma 1.** Right. It uses that the canonical rectangle, the class rectangle without 1-buffers, is embedded; this is standard, and I did not re-prove it.
* **[Br] 3, sum.** With the new term `S + 2^{4b²+4b} ≤ 2^{5b³}` for `b ≥ 2`. [num, `b ≤ 8`]
* **[Br] 5.** Right: `K = w_n/20 ≥ 6/δ`; `C ≥ 2`, so the two alternatives exclude each other at neighboring levels; upwards against (GR), downwards against `w_0 ≤ 2π < K₁`.

## Two updates for [Br]
* **(GR)** need not be taken from [DL, Prop. 2.7]: `DL-frame.md`, section 2, proves `w_n ≤ 2πΔⁿ` for all `c ∈ E_b`. (I am the author of that note, so this is not an independent check.)
* The row "from `w_n < K₁` to quadratic-like restrictions" in section 6 can go: `PartB-widths.md` takes `w_n ≤ K` directly. It is a hand proof that waits for its second reader.

So "Claim A ⇒ bounded widths" rests on [Br] 1-3, 5, [W] and (GR) only, and **Claim A is what is missing**.

## Not checked
[Br], section 4. The remarks (S1)-(S10) as statements about the text of [DL]. Section 8 of [W], in particular the remark on (7.2). The facts that [W], section 12, lists as standard (prime ends, limbs, external angles).
Script: `/tmp/claude-1000/s/464792251143/scratchpad/litren/waves.py` (constants, `s₀`, (2.3), (2.6), (2.8), Lemma 4).

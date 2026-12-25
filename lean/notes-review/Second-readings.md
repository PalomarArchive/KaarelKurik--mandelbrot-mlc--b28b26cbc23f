# Second readings: DL-waves.md section 2 (new parts), PartB-blueprint.md 8.6, DL-depth.md Lemmas 3, 4, Proposition 6

Reader: a05ce48083d866b65, as opponent. By hand, one reading each; nothing in Lean, no numerics redone. For each place: verdict, and a repair where one is needed. The repairs have no reader.
Summary: **no error that changes a result.** Two repairs are needed in 8.6: the collar radius, and the start of the isotopy. There are five small gaps in DL-waves section 2, each with a one-line repair; the most important is that (2.0′) is stated for finite unions, while Lemma 5 is also applied with `E` = the tree. DL-depth Lemmas 3 and 4 and Proposition 6 hold as written.

## 1. DL-waves.md, section 2 (author aaa9c56bfccd25659) and the lines of section 7 that use it

**Local connectivity.** None is used. What is used: landing of rays at repelling preperiodic points and of rational rays of the straightened map; the ray-cut degenerate ql map in (2.0)(1) ("`K¹` = points whose `g`-orbit stays in `S̄'`", standard via thickening); accesses and prime ends (Carathéodory, Lindelöf); connectedness arguments. **Limbs by ray sectors do what the Wave Lemma needs**: attachment at one point and at one prime end ((2.0′)), and attaching points of petals at `{0}` / `{0,1/2}` ((2.6)), hence `T^{(N)}` attached to `Q` at the 4-preimages. One extension is needed (W5 below).

| place | verdict | remark / repair |
|---|---|---|
| (2.0)(1) | holds | Checked: the pullback of `L` along the orbit in `S̄'` gives sectors at points of `K¹`. At `y'` exactly two rays land, since none is in the interior of `S̄'`, so `L` is the big sector at `y'` and `σ_S(x)` = the pulled-back `L`. The disjointness criterion (different vertices, neither in the other sector) is right: a ray of one sector cannot enter the other, since it does not meet its rays and lands outside its closure. |
| (2.0)(2) | holds, one line missing | **(W1)** "`f^i` injective on `S̄'`, `0 < i < P`": say why. Take the regions `f^l(S̄')` as the pullbacks of `S̄` along the cycle. The degrees of the `P` steps multiply to 2, and the step with `0 ∈ f^{P-1}(S̄')` has degree 2, so all others have degree 1. |
| (2.0)(3) | holds | Both cases (`v ∈ S`, `v ∉ S`) were checked, including that the preimage sectors are again complements of neighbouring-ray sectors (local homeomorphism at the vertex). |
| (2.0′) existence | holds | `S₂ ⊂ τ̄₁` uses `y₁ ∈ V_{S₂}`, which is the hypothesis on meeting points. `σ_{S₂}(y₂) ⊂ τ₁` follows from `y₁ ∉ σ_{S₂}(y₂)`. The number of sets that meet the sector decreases strictly. |
| (2.0′) prime ends | holds, one line missing | **(W2)** Different maximal sectors with *different vertices* give different prime ends. This is not covered by the argument written, which treats one vertex. Repair: by Lindelöf, two accesses that define the same prime end land at the same point. |
| (2.0′) scope | **gap** | **(W5)** (2.0′) is stated for a *finite* union `E`. Lemma 5 is also applied with `E = T` (`T₂` or `Υ`), `T* = T^{(N)}`, in Theorem B. It needs there that each component of `T^{(N)}∖T` is attached at one prime end. Repair, short: every `z ∈ 𝒦∖T` lies in a sector with vertex in `T` that misses `T`. If `z ∉ B_F`, use (2.0′) for `E = B_F`; if the vertex lies in a removed limb, or `z ∈ B_F∖T`, use the removed limb, whose maximal sector has its vertex in `T`. Two such sectors (vertices in `T`, missing `T`) are disjoint or have the same vertex, because neither can contain the other's vertex. So there are no chains: components lie in one maximal sector, as in (2.0′). The same for `Υ`. |
| (2.0″) | holds, wording | **(W3)** "Of two sectors either one is redundant or they are disjoint" is false for two overlapping sectors *at the same vertex*. Replace them by their union, which is a sector disjoint from `A₀`. Also say that after removing redundant sectors each remaining vertex lies outside all other sectors; this is what makes `A∖(σ_1 ∪ … ∪ σ_k)` connected step by step. |
| (2.1) | holds | "near `K_a`" must mean in the ql domain of `g₁`, where `Q_0` carries the only critical point. |
| (2.4) | holds, one claim unproved | **(W4)** "`T₂` contains all `P_t`" is stated, but no proof is given. Repair: let `L` be a removed limb at `x` that meets `P_t`. The chain `⋃P_s ∪ {α}` is a continuum containing `Q_0` and `α`, both outside `σ`; so `x ∈ P_s` for some `s`. By (2.0) for `P_s`, `P_s∖{x} ⊂ σ` if `σ` meets `P_s`. Then the chain on the side away from `x` brings `Q_0` or `α` into `σ`. Full continuum and invariance hold as written. |
| `t₀`, `Υ` connected | holds | `T₂ ∩ σ = L` (via (2.0′) for `Q_0` and (2.6)). `σ` misses all of `𝔅`, not only `B'`, since the other bushes are in the sectors at `±a₀`. The sectors of `g^{-k}(σ)` that meet `T₂` have their vertex in `T₂`, since otherwise `T₂ ⊂` sector `∋ α`. So (2.0″) applies. |
| (2.6) with sectors | holds | A component of `T₂∖Q` at a vertex `e ≠ ±a₀` lies in removed limbs: no `α`, no other petal of `B_a`. |
| (2.7) | holds | The step "`σ` would be in `σ₊` and in `σ₋`" is case (b) of the dichotomy. `g^{-k}(B')` is connected, as every stage contains the critical value. |
| (6.3) | holds | Read "the angle `θ` of `K_a` is in a sector" as "the landing point of the `K_a`-ray of angle `θ` is in it"; then (1)-(3) are right. `-α'` (angle 1/2) is not in the closure of `σ_w`, since the limb at `-a₀` with `α` and the limb at `a₀` with angle 1/2 are disjoint (disjointness criterion). `6/2^{s₀} < 2^{-3q-2}` from `s₀ ≥ 3q+5`. |
| section 7, Case 1, steps 1-2 | holds | The pieces at `w_{t-1}` and `w_t` are different by (2.0′) for `E = P_t`. `y ∈ T₂^{(m)}`. Step 2: `P_{q-1}` is in the piece at `w_{q-1}`. |
| section 7, Case 2 | holds | The remark "`α̂` avoids `B_a`" for Lemma 5 is now in `DL-bridge.md`. |

## 2. PartB-blueprint.md, section 8, Proposition 8.6 (author not named in the file; reader of section 2: af50c8d5a12442cac)

* **(3) One path for all `i`: holds.** The straight homotopy on the first part needs `F₁` chosen after the `λ_i`; this is so. The last parts: paths in a punctured disk that land at the puncture from one start point are all `≃` (straight homotopy in `log`-coordinates; all intermediate paths land). The common `κ = κ₁κ₂` is right.
  **Repair (P2), start of the isotopy.** "Let `ε` go from 1 down": at `ε = 1`, `Sq'` is `w ↦ |l_i|w`, not the identity, and for `|l_i|ρ ≥ r` it is not a map of 8.11 at all. Use two parameters: the factor of `Sq` from 1 to `ε`, and that of `Sq'` from 1 to `|l_i|ε`, with `ε ≤ 1/|l_i|`, both monotone and `≤ 1`. This is an isotopy from `F₁` to `H₁` that fixes the `a'_i`, and `F₁(o)` stays in `D'_0`, because `o` is in the linear region at `∞`. The conclusion is unchanged.
* **(4) Turn at `∞`: holds.** `t_0 ≡ -arg l_0 (mod 2π)` is forced by `T_0H₁(m_X) = m'_X`, so `T_0H₁` is `w ↦ w` on `|χ_0| ≤ ρ`. The isotopy moves only the start point, along an arc `≃ β` in `D'_0∖{∞} ⊂ P'`.
* **(5) Turns at the `a_i`, integer turns: holds.** `γ := T_0H₁(τ_i)` and `τ'_i` continued radially are `≃` as landing paths. Landing classes are the cosets of `π₁(P')` modulo the loop around `a'_i`. So there is a real `t_i`, integer part included, with `γ ≃ τ'_i·arc(-t_i)` with fixed ends; it is determined by the exact class of `γ`. 8.11 allows any real `t`. `T_i` is isotopic to the identity rel all `a'_l` and rel the ends of the other `τ'_l`, so it changes only the class of `γ_i`.
* **(P1) Collar radius: gap, needs a repair.** `Mp` (and so `PieceQc`) asks `H(φ_i w) = φ'_i w` on the whole collar `1/r < |w| < r`. The `H` of 8.6 is `w ↦ w` only on `|w| ≤ ρ < r`: `Sq`, `Sq'`, `T_i` interpolate on `ρ < |w| < r`, and there `H₁` contains `F₁`. Repair: give `PieceQc` the radius `r_P` with `1 < r_P ≤ ρ`, so collars `{1/r_P < |χ_i| < r_P}` and `O := {|χ_i| > 1/r_P}`, and keep `ρ < r` only for the interpolation. Check that the other fields of `Pie` (disjointness, `O ⊆ ball 0 r_P` in the normalized coordinate, `big`) still hold with `r_P`, and that the `u_i`, `v_i` (ends of lifts at `χ_i = 1`) are unchanged.
* Orientation (`l w`, not `l w̄`) and "`P'` retracts to `O'`": right.

## 3. DL-depth.md, second version (author aaa9c56bfccd25659): Lemmas 3, 4, Proposition 6

* **Lemma 3: holds.** `φ → 0` because `λ > Δ`, so the maximum over `{w_k ≥ K₁}` exists. `n ≠ 0` since `w_0 < K₁`. For `k < n` either `w_k ≤ λ^{k-n}K < K` or `w_k < K₁ ≤ K`. The same for `n+i`.
* **Lemma 2 (used in Lemma 4): holds.** The new upper bound is right: the fibre sum of `u` is `ω_i`, because a Brownian path to `C_i` has exactly one lift ending at the inner circle, and the flux is compared by `ω_i ≤ v` on `𝕍∖B` (Hopf).
* **Lemma 4: holds.** Points I checked:
  - `𝐟^i : 𝕌^{Tp+i} → 𝕌^{Tp}` and `ι^{p-i} : 𝕌^{Tp+p} → 𝕌^{Tp+i}` exist, as lifts of `f^{iP_j}` and of the inclusion; [Br, 1] defines only maps to `𝕍`, so one sentence is worth adding.
  - `ι` is the identity on the `Y_k`: `f^{-kP_j}(𝔅^j) ∩ K^j = g^{-k}(B)` is connected for every `k`, because every stage contains the critical value. So `Y_{k+l}` contains no other component, and `C_l^{(Tp+i)} ⊂ Λ_l = C_l^{(Tp+p)}` (`f^{-(p-i)P_j}(C) ⊃ C`).
  - (W3) with `P = 𝐟^i∘ι^{p-i}` has the right direction.
  - The `Λ_l` are disjoint, since each maps onto one flower.
  - `ξ = 2/δ₁` from `Z' ≤ 2pK`, and `X ≥ pδ₁²K/(4·4^{T+1}) ≥ 3K > W(𝕍∖B)`.
* **Proposition 6: holds.**
  - (i) follows from Lemma 2 with `w_j ≤ K`, and (iii) from `j < n`.
  - (ii) for `n ≥ m` holds because `p = P_n/P_{n-m} ∈ [2^m, b^m]`, so the constants of Lemma 4 for `p ≤ b^m` are covered by `K₁`.
  - (ii) for `n < m` holds by `W(U_{Tp}∖K) = 2^{Tp}W(V∖K) ≤ 2π·2^{Tb^m} ≤ δ₁K`.
  - `W(R) ≥ K/20 ≥ 6/δ` needs `K₁ ≥ 120/δ`, which is chosen.
  - Both alternatives contradict (iv).
  - The order `Δ → λ → δ → (T,δ₁) → p₀ → m → K₁` has no circle.

## Not checked
DL-waves (2.2), (2.3), (2.5), (2.8) and the numerics; sections 3-5 beyond their use of (2.0′); the Lean names in (2.0)(1). PartB-blueprint 8.1-8.5, 8.7-8.11, and whether the changed `r_P` fits section 7 / `PieceQc`'s proof. [KL, 3.1.4] itself, and (AL).

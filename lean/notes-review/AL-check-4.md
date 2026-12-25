# Referee report on `AL-proof.md` (fourth check)

Read: first the version before 12:32 (259 lines), then the version of Dec 23, 12:32 (284 lines). No other report on this proof was opened.

## Verdict

**I find no error in the version of 12:32. The proof of (AL) is correct, given the quoted facts (CD), (Jas 3.2) and the library theorems behind (J3), (J4).** What is missing are small steps (section 2); none changes a constant.

**The old (J3) was false.** I found this in the first version, before the correction was announced. Counterexample: doubling nest, `k = 2`, `L = K^2_0`, `g = f^4`. The strip has angles `(1/5,3/10) ∪ (7/10,4/5)`; its width times 16 is `16/3` times the width of `S_L`, not 2 times. The ray `4/15` lands at a point fixed by `g` in the strip and not in `L`. Numerically, at `c = -1.401155189`: `z ≈ -0.01857 + 0.57960i`, `|f^4(z)-z| ≈ 10⁻¹²`. Over a sample of nests the degree was not 2 for 3868 of 11600 strips. The old (J3) was used only in 3.2 (2), and the *statement* of 3.2 was always true. The new text repairs it.

## 1. Item by item

| item | judgement |
|---|---|
| 1.1-1.3 | correct. "`p ≥ 2` always" needs `m ≥ 1`; for `m = 0`, `j ≥ 1` one has `p = 1`, and (AL) is empty there |
| 2 (W3), (W4) | correct |
| 2 (LA) | correct for measurable `𝒢`; see 2.1 |
| 2 (CD), (Jas 3.2) | quoted. The statement of (Jas 3.2) agrees with the text; I checked the bound by the strip argument. (CD) not re-proved |
| 3.0 | correct |
| 3.1 (J1), (J2) | correct; the added proofs are complete at the level of the quoted lemmas |
| 3.1 (J3), (J4) | true as mathematics; Lean statements only partly opened, see section 4 |
| 3.1 (J5) | **correct**; two half-sentences missing, 2.2 |
| 3.1 "no centre in a strip" | **correct**; a proof without `tri`/`deep_of` for one half in 2.3 |
| 3.2 | **correct**, with the new (2) and the new `Ω_1`. Second proof of (2) in 2.4 |
| 3.3, 3.4 | correct |
| 3.5 (a) step, (b) | correct. `y` is behind `y'_h` because `Σ'` is exactly the part of the sector of `x` before `y'_h`; and since `y` separates `x` from `C_a`, `C_a` is behind `y'_h` too |
| 4.1-4.3 | correct; 2.5 for the leaves that end at a cusp |
| 5.1-5.4 | correct; count `3(b+1)² + b² = 4b²+6b+3` checked |
| 6.1, 6.2 | correct |
| 6.3, 6.3′ | **correct**; case `r = 0`, see 2.6 |
| 6.4 | correct; one step missing, 2.7 |
| 6.5, 6.6, 6.7 | correct |
| 7 (S1)-(S5) | correct; one fact used silently in (Inner) and (S4), 2.8 |
| 8, 9, 10 | correct; all constants recomputed |

**(J5), in detail.** By (J4) `f^{i-1}` is injective on `S̄'`, and it is open and proper. So the boundary of `M = f^{i-1}(S')` is exactly the image of `∂S'`, and `M` is the middle one of the three components of the complement of the two pairs of rays. No further ray at `β(L)` or `β'` enters `M`. So `M` is a component of the complement of the two full stars. It contains `L∖{β,β'}`, so it is `S_L ∩ T'`, `T'` the sector at `β'` that contains `L∖β'`; and that is `S_L∖S'_L`.

**3.2 (2), in detail.** `Ω_i ⊂ S_L`, so `x ∈ S̄_L∖star(β) = S_L`; not in the strip; so in `S'_L`. `S'_L` is connected, contains `β' ∈ T_{-1}`, and misses the star of `a_i` (`a_i ∈ L∖β'`). So `S'_L ⊂ T_{-1} ≠ T_0 ∋ β`. No circularity: the lemma in 3.1 uses (J1), (J3), (J4) only.

**6.3, in detail.** The points where it could fail, and why it does not:
* `F ∩ C = {-a_0}`: the algebra is right.
* The closed arc `v'` misses `F`: its only possible common point is `-a_0`, and every access to `-a_0` off `C_0 ∪ F` is a mark.
* `O∖C` for `G = F`: `C_0` is connected and not inside `O`, so `C_0 ∪ (sphere∖O)` is connected. Components are simply connected, and old and new `ζ_k` have the same ends, so they are in one component.
* A junction cannot go from fan to fan past `Q_0`: a side-trivial piece or hop from the fan to `τ^±` ends on `C`.
* A class in `𝕌^1∖Z_1` is a class in `𝕌^1∖C` after forgetting `F`, `-C_i`; so the new path has class `a`.

## 2. Missing steps

1. **(LA), 9.2, 10.1: measurability.** 1.2 says no set need be measurable, but (LA) integrates over `𝒢`. *Step:* replace the good leaves by the measurable set `𝒢'` of leaves at `x` with complete lift and `L_ρ ≥ 1`, and the leaves with `L ≥ 2` by `{L_ρ ≥ 2}`. For `y' = μ(𝒢') ∈ [y - O_p(1), X]`: `(y'+y₁)² ≤ y'X` gives `2y₁ ≤ X - y'`. The same in 10.1.
2. **(J5).** (i) `f^{i-1}(S̄')` is closed because `f^{i-1}` is proper; without this "its boundary is the image of the boundary" is not justified. (ii) A ray at `β(L)` inside `M` pulls back to a ray at `y` inside `S'`, because `y` is the only preimage of `β(L)` in `S̄'`. "Local homeomorphism" alone does not say this.
3. **No centre in a strip.** `y_k ∈ S_m` for `m < k` is direct: `y_k = α(K^{k-1}_1) ∈ K^m_1`, `y_k ≠ y_m` (periods `P_{k-1} ≠ P_{m-1}`), and `K^m_1∖y_m ⊂ S_m`. Only `y_m ∉ S_k` needs `tri`. Say also that the first alternative of `tri` (`y_k = y_m`) is excluded by the periods.
4. **3.2 (2), independent proof** (no strip lemma; useful as a cross-check). Let `W` be the component of `f^{-P_n}(Ω_i)` that contains `C_i`; `W ⊂ Ω_i`, and `g : W → Ω_i` has degree 2, since only `Ω_1` contains `c`. If `∂Ω_i` has `β` and `x`, `∂W` has in cyclic order `β, x_1, β', x_2`, `g(x_1) = g(x_2) = x`. If `x = x_1` or `x_2`, a gate of `W` equals the gate of `Ω_i` it is mapped onto: impossible, `g` expands angles. If `x` is behind `x_1` or `x_2`, a gate of `W` between that star and `β'` is mapped over itself, so it contains a `g`-fixed angle. Its ray lands at a fixed point of `g` in `W̄`, so at `β` or `a_i`; but the rays at `a_i` are not fixed (`q ≥ 2`), and `β` has no ray inside `S_L`. So `x` is behind `β'`.
5. **4.3.** "Only finitely many leaves end at a cusp": different leaves end at different prime ends, and a cusp has finitely many accesses. One line.
6. **6.3, `r = 0`.** `δ` may have no `β_k`: hop `τ^± →` fan, stay there, hop back to `τ^±`. The text introduces `ζ_k` only between two `β`'s. The same construction covers this case with `ζ_0 = δ` (such a `δ` is side-trivial in `V∖C`, so in fact excluded). The parts before `β_1` and after `β_r` should be named too.
7. **6.4.** `|v|` is defined by the flower class; the representative with fewest crossings may start on another side than `v`, and its lift may land on the fan. *Step:* the slide along the circle of `C_1` lifts to a slide along the circle of `C_0 ∪ F`, which avoids `f^{-1}(Γ) ⊃ Γ`. So the lift is still a representative of the flower class of `v'` in `V∖C` after a slide along `F` to `C_0`, without new crossings.
8. **7 (Inner), (S4).** Used: each component of `V∖f^{-t}(Γ)` contains exactly one island of time `t`, and the one that contains `C_i` contains no other `C_{i'}`. *Proof:* it is a branched cover of a disk `Ω_{i'}` with critical values in `C_{i'}`; so it is a disk, and the preimage of `C_{i'}` in it is connected. It is contained in `Ω_i`. This turns 3.5(b) into "the island next to `Δ_x` is `C_a^{(t)}`", and gives "`𝐟^k(C_i^{(t)}) ∋ 0` only for `i+k ≡ 0`".

## 3. Quantifiers and constants

* `N - |S_♭| ≥ (4b²+157b+3)p - (4b²+6b+3)p = 151bp ≥ lp`. The times used are `lp` (8.2), `t < p` (9.3), `sp ≤ (4b+4)p` (10): all `≤ lp`.
* `s₀ ≤ 4q+4`. `bδ₁D_b = δ²/400`, so the loss in 10.2 is `δ/10 + 2bδ₁ < 0.11δ < δ/6`. `δ₁ ≤ 1/(100b)`, `2bδ₁ ≤ 0.02 < 1/5 - 1/6`. 9.1: `0.25-0.005-0.01-0.02 = 0.215`. `D_b` has a spare factor 2.
* `O_p(1)`: `c₀` uses only the constants of (CD) for `χ = 1-p`, `(q+1)²·5`, the 8 of the corners, and `2/W_i ≤ 2` (from `W_i ≥ K/2 ≥ 1`). The factors `2^t`, `4^N`, `qp` depend on `b, p`. **Nothing depends on `K`, on `k`, or on the conformal structure.** In 10.1 the error is divided by `θ(b,δ)`: `O_{p,δ}(1)`, as stated.
* The bound of 5.3 is used in `𝕌^{N-t}∖C` for all `t`; it is uniform because `W_i(𝕌^k∖C) - X|_{C_i} = O(p)` on each surface separately. `W_i` itself may be larger than `2K` there; this is not used.
* (W4), not (W3), is used for light and exceptional pieces, with degree `2^t`: right direction.
* `T`, `δ₁` depend on `b, δ` only.

## 4. Computer tests, and what was not checked

Exact rational angles; scripts in `/tmp/claude-1000/s/464792251143/scratchpad/referee/` (temporary).
* **3.1, 3.2.** 1545 levels, 37143 strips: no centre in an `S_k` or a strip, strips disjoint, `S_k ⊂ S_m`, outer rays of the strips as in (J5): no exception. 11600 regions: at most two centres, one for `Ω_1`; in all 4302 regions with two centres `x` is behind `β'` and not in the sector of `β` at `a_i`.
* **3.5.** Four nests with outer stars, `h ≤ 3`: at least `2h` separating stars at outer centres, 0 at inner ones.
* **6.3.** A word model of side classes in `V∖C` and `U_1∖Z_1` (cut along the rays at the `a_i`; linking on the tree of cells; `𝓡(E)` by a finite automaton). Nests by denominators: (2,2), (2,2,2), (2,3), (3,2), (3,3), (2,4), (2,3,2), the last with outer stars. About 358,000 pairs (`v'`, class in `𝓡(E)`) with `v` disjoint from a random `E`: none linked. (A first run reported violations; this was a bug in my linking test, not in the proof.)
* **Invariant sets.** (2,2), (2,2,2), (3,2) for `1/3` and `2/3`, (3,3), (2,3), (2,3,2), (3,2,2), words of 3 to 7 crossings: about 84,000 random maximal disjoint sets, each containing a non-aligned class, reduced to their largest `A ⊂ 𝓡(A)`: **never a non-aligned class left.** The whole pool, without disjointness, is invariant and not aligned in all 8 cases, so disjointness is essential, as 5.2 says.
* **6.5.** In the same 8 cases the periodic lifts of the standard arc at `C_1` give exactly as many flower classes as there are standard arcs.

These are samples, not exhaustive searches.

*Not checked:* the proof of (CD). For (J1)-(J4) I read the Lean statements of `tri`, `deep_of`, `sub_sec`, `inj_i`, `orb_disj`, `clos_inj`, `clos_surj`, `sec_surj`, `cases_of`, `exists_val`, `resOff_beta`, `hdat_img`, `exists_zero`, but not `LitRen.Data` with its fields `pull`, `Kf`, `ql`, nor `sat_root`, `land`; and no Lean was run. Milnor's paper was not opened. That (AL) in this form suffices for `DL-depth.md` was not examined. *Only skimmed:* the note 6.3′ (its counts are right; it is not used). Sections 4.3-7 were read in full in the first version; in the version of 12:32 I compared only the beginning of each paragraph.

## 5. Second reading of the additions (AL-proof.md of 12:55)

Read: only the four places named by the coordinator, with what they use. **No error. All four additions are right and close the gaps 2.6, 2.7, 2.8 and the remark on `p`.**

* **"`p ≥ 2` if `m ≥ 1` or `j = 0`".** Right. `m ≥ 1`, `n ≥ 1` give `j < n`. `j = 0` gives `p = P_n ≥ 2`. The remaining case `m = 0` has `j = n ≥ 1`, `p = 1`, and there (AL) is empty, as "`p ≥ 100` or `j = 0`" fails.
* **3.4, one island in each region.** Right. The critical values of `f^t` are in `C`, those in `Ω_{i'}` are in `C_{i'}`; so the preimage of `Ω_{i'}∖C_{i'}` is a covering, and its components are annuli. The end of `A` over `C_{i'}` accumulates at one island only: small neighbourhoods of the finitely many islands are disjoint, and the end is connected. So `A ∪ Z` is open and closed in `W`. `C_i^{(t)} ⊂ W`, since `f^{-t}(C)` and `f^{-t}(Γ)` are disjoint. *One word is loose:* `f^t` maps `V` to `{G < 2^t}`, not to `V`; "proper onto `Ω_{i'}`" is meant with the rays of `Γ` continued to `{G < 2^t}` (or with `W ∩ U_t`). Nothing depends on it.
  - *(Inner)*: 3.5(b) says that `x` and `C_a` are next to the same region of time `t`; by the lemma its island is `C_a^{(t)}`. `f^t` is a local homeomorphism at `x`, so the star at `x` has the same rays at time `t`. Right.
  - *(S4)*: `𝐟^k(C_i^{(t)})` is an island and contains `C_{i+k}`. If it contains the critical point, it contains `C_0`; so `C_{i+k} = C_0` by the lemma. This happens for `s` of the `k < sp`; so the degree is `2^s`. Right.
* **6.3, the ends of `δ` and `r = 0`.** Right.
  - The start cannot be a limit of pieces: `-C_i ∩ C = ∅` for `i ≢ 0`, and `F ∩ C` is a cusp.
  - The list of first pieces is complete: `β_1`; side-trivial; hop to a periodic petal; hop over `-a_0`. A hop stays at one island, and only `C_0 ∪ F` has both kinds of petals.
  - The new start is between the landing point of `v'` and the mark at `-a_0`, on `τ^±`. This is a slide in `σ_0`, so the class in `𝕌^1∖C` is unchanged.
  - `r = 0`: slide both ends near `-a_0`. Then `δ` and the short arc along the circle of `C_0` over `-a_0` have the same ends in `O∖C`, so they are homotopic there. The short arc stays in `σ_0`, because `-a_0` is not a cusp of `C`. So `a` is side-trivial. Right.
* **6.4, the slide.** Right. The slide from `v` to `w` lifts to a slide along the circle of one island. Slid back, `w'` has exactly the class of `v'`, also if turns are involved. The circle can be taken off `f^{-1}(Γ)`, as this set is closed and misses the island. So the count is `≤ |v|`. *Halving:* `f` permutes the rays of `Γ`, so each point of `w ∩ Γ` has exactly one preimage in `Γ`; the slides add none; so `|v'| + |-v'| ≤ |v|`. A lift does not increase the count, so the halving can be repeated.

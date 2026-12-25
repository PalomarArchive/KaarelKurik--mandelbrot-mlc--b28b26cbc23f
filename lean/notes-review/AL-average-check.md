# Cold reading of `AL-average.md` (version 13:08)

**Verdict: it holds.** (AL) is true with (ii) on average, with the same `T`, `δ₁` and conclusion, and the average follows from the counting of [Jas26a, 3]. I found no error in the mathematics. The Quasi-Additivity Law, [KL, 3.1.4] and Lemma 4 of `DL-depth.md` are then not needed for Proposition 6. This is a hand check: nothing of the changed count is in Lean, and the theorems of `Walks.lean` cannot be applied as they stand (`8`, `2^8` and two fields are built in).
Three things to enter; none of them touches the truth: A1 (a hypothesis of the library that is false for flowers and is missing from 3.2 and 3.3), A2 (`K₁`), A3 (thin disks).

*Read:* `AL-average.md`; `AL-proof.md` 1-5, 7-10; `DL-depth.md`; in `Walks.lean` the structures `Tower`, `Arcs`, `Base`, `Cover` and the proofs of `mass_exit_le`, `mass_rejected_le'`, `mass_flanked_le`, `mass_long_le`; [Jas26a], 3.1-3.8; `Trim`, `SegData`, `Cyc`. *Not read:* the proofs in `SurfaceCover*`, and `SurfaceTrim*` except for the places named. No Lean was run.

## (a) Section 1 and the new 9.1

* **Where (ii) is used.** Only in 5.4, "lift not complete": at time `N`, for `ι^N`, once. The second half of 5.4 (light pieces) sums over all sides of all islands of all times, so it bounds the *total*, as claimed. Sections 6-8 speak of good leaves only. 5.4 is used in 9.1 (total), and as `X - y ≤ bδ₁K + O_p(1)` for the one star in 9.2, 9.3, 9.4, 10.1, 10.2. In (LA) the set `𝒢'` consists of complete lifts at `x`; this needs the bound at `x` only.
* **"Only through the inner stars"** is right: the outer stars (8.2) are bounded by the good leaves alone.
* **Inner stars divide the flowers.** Right. `V∖Γ` has exactly `p` components `Ω_i ⊃ C_i` (3.2); the inner centre at `Ω_i` is `β(K^n_i) = α(K^{n-1}_l)`, `l = i mod P_{n-1}`, by (J1). So each flower is next to exactly one inner centre, and each inner centre has `q_*` flowers. (A flower can also be next to an outer centre. Then `B_x` counts some leaves of the outer star too; harmless, since `B_x` is only an upper bound.)
* **Constants of 9.1**, recomputed: `0.25 - 0.005 - 0.02 - δ₁' > 0.224`. Spoiled stars: fewer than `δ₁'pK/(q_*δ₁K) = p/(100q_*)`; each has `X_x ≤ ½·q_*·2K = q_*K`; together `≤ 0.01pK`. There remain `0.214pK > 0.2pK` on at most `p/q_*` stars, so one has `y ≥ q_*K/5`. If `p/q_* ≤ 100` there is no spoiled star, in agreement with `B_x ≤ δ₁'pK ≤ q_*δ₁K`. ✓
* **Later uses**: 9.2 (`2y₁ ≤ X - y`), 9.3 (`2bδ₁K`), 9.4 (`K/5 - 2bδ₁K`), 10.1, 10.2 (the bad leaves of `R` start at a flower next to `x`): unchanged, same constants. ✓
* **(ii) with `δ₁'` implies (ii_avg)**: yes, by the old 5.4 summed over `i`. The set of incomplete leaves is measurable, since "complete" is an open condition.
* **Lemma 5** uses the conclusion of (AL), `w_{n-1}`, `w_j`, `w_{n+1}`, and nothing about escape; the parts of `α_a` that do not lift are bounded by `2^kW(𝕍'∖B')`. Not affected.
* **Proposition 6**: (ii_avg) in place of (ii), nothing else. Order `Δ → λ → δ → (T,δ₁) → [m', cutoffs, C] → p₀ → m → K₁`, where `m'` is the `m` of the count. No circle: `C` depends on `T, δ₁'` only. **A2.** In the list for `K₁` replace "the constants of Lemma 4 for `p ≤ b^m`" by `4C/δ₁'`, and `2π·2^{Tb^m}/δ₁` by `2π·2^{Tb^m}/δ₁'`. The note says the second in section 2; the first is only in 3.1 ("and `K ≥ 4C/δ₁'`").

## (b) The count for `𝐟^N : 𝕌^N → 𝕍`

* **What replaces "`U_N ⊂ U`": nothing is needed.** [Jas26a, 3] is itself written for maps `f_n, ι_n : U_{n+1} → U_n` with `ι` *not* an inclusion (ψ-quadratic-like maps); `ι` enters only through the lifted leaves and Lemma 2.3 with `φ = ι`, resp. `ι∘ϖ`. The inclusion is an assumption of the *Lean construction* (`SurfaceTrimC.lean`, field `sub : F^[n] ⁻¹' U ⊆ U`), not of the proof, nor of `Walks.Base`, `Walks.Cover`. The proof needs of `ι^N`: conformal, and lifts of disjoint leaves are embedded and disjoint. Both hold.
* **Different tower maps.** `Tower` allows a different set and map at each level. Used: the critical values `𝐟^{k+1}(c_k)`, `k < N`, of `𝐟^N` lie in `C_{k+1}`, so `T` of them in each `C_i`; at each level the critical point is in the primary island at `C_0`. True: `𝐟(C_i) = C_{i+1}`, `𝐟^t(C_i^{(N)}) = C_{i+t}^{(N-t)}`. `𝐟^N` is a proper branched covering of disks; so `𝕌^N` is connected, and the sheets are permuted transitively. ✓
* **The new start.** This is the real difference from [Jas26a], and it comes from the satellites, not from `ι`: there `ι⁻¹(K_j)` is a whole component of `g⁻¹(K)`; here `C_l^{(N)} ≠ C_l`, and a leaf of `𝕍∖C` may run through `C_l^{(N)}∖C_l` (the fans) and come back. Taking the part after the last point in the primary islands repairs this. I checked each use of the start:
  - `mass_rejected_le`: over each `C_i` lies one primary island; so `p` starts, `≤ M_s` islands over each `C_i`. ✓
  - `trim` (no return to a primary island; used for "`λ̃` does not return to `R`" and in the tracing of 3.9): holds by the choice of the last point. ✓
  - Bundles, `coord`, `coord_inj`: ordered by the *new* starting points on the circle of the island; different leaves have different ones, as the lifts are disjoint. ✓
  - `≤ ep` starting islands; `encard_deck_le` with degree `≤ de`. ✓
  - The last point exists: an incomplete lift leaves every compact set, and the primary islands are compact. There is a nontrivial segment, because the part ends at `∂𝕌^N`.
  - `start_low` (author's point 2): `SurfaceTrimF` uses it only to show that the first gap is nontrivial when a lift comes *back* to its primary disk. The new part does not come back. So it can be dropped.
* **Every escaping leaf is rejected or long.** Its last segment has `sTgt = none`, so `proj = none` by `proj_tgt`: not allowed. If at most `m` islands have been met then, it is rejected; otherwise `m + 1` have been met, which is `Reaches m`. ✓
* **`W_out`** is used only as `Σ_i V_i ≤ W_out`, the vertical canonical weight of the *base* `𝕍∖C`. A vertical leaf crosses `𝕍∖B`, so `W_out ≤ K` by (iii). The vertical width of `𝕌^N`, which may be `2^N` times larger, does not occur. ✓ (The term `C·W_out` is small against `pK` only for `p ≥ p₀`: here the depth `m` is used.)
* **Hypotheses of `Arcs`** with `w = 2K`, `κ = 1`: `inc_le`, `err` from (CD) (leaving out the outer end drops a term `≥ 0`); `card_arc`: `≤ 3p` arcs, two orientations; `lw_le` is (i). `lw_ge` would need `W_i ≥ K` and is not available; it occurs only in `horiz_ge`, and that only in `prop_3_11`. `mass_ge` and `ends` also occur only in `prop_3_11`. So they can be dropped, as the note says.
* **`end_metric`, `test_metric`, `Cover`** speak of coverings of `𝕍∖C` by `𝐟^N` and by its Galois closure. The annular cover of `𝕌^N∖Z_N` at an island of degree `d'` covers that of `𝕍∖C` at `C_i` with degree `d'`. No `ι`. Each component of `Σ°` covers `𝕍∖C`, so it reaches the outer boundary ([Jas26a, 3.6]). ✓
* **Constants**, compared with the Lean statements: rejected `≤ η·2pK + C₁(p + W_out)`, with `η = δ₁'/8`: `δ₁'pK/4`. Long `≤ 4d·2pK/m + C₂p`, with `m ≥ 64d/δ₁'`: `δ₁'pK/8`. `C(p+K) ≤ δ₁'pK/2` for `p, K ≥ 4C/δ₁'`. Sum `≤ (7/8)δ₁'pK`. ✓ `C₁` contains `d, m`, the cutoffs, `C_err`; `C₂ = C310` contains `m, d, d_* = (d!)^{(d!)^T}, a_m` and the universal function of surface topology. **None contains `p` or `K`**, and the cutoffs are chosen from `d, η, m`. ✓

**A1 (missing in 3.2 and 3.3).** The library's cycle `Cyc` has the field `pre : F ⁻¹' K 1 = K 0`. For flowers it is **false**: `𝐟⁻¹(C_1) = C_0 ∪ F` (4.2). With it falls `prim_comp` ("`K_j` is a component of `(F^n)⁻¹(𝒦)`", `MLC/Surface.lean:658`), on which `tower`, `tower_prim` and so `Frame.prim` rest. `Walks.Base` and `Walks.Cover` do not contain it, so the author's comparison of the fields is right; but the *construction* must be redone with "the component that contains `K_j`". The other fields `compact`, `conn`, `disj`, `crit`, `onto` remain true, and I believe they suffice: two primary components are different since `𝐟^N(C_i) = C_i`, and degree 2 occurs exactly at the primary component of the critical point. It looks local to `Surface.lean`, but it is not in the author's table.
**A3.** The construction works with thin closed disks around the islands. So "last point in the primary islands" becomes "last point in the closed primary *disks*"; the same argument. "Incomplete" must still mean "leaves `𝕌^N`", so that the leaves counted are those of (ii_avg).

## (c) The cases

* **`n < m`, `j = 0`:** no count, `p` may be small. An incomplete lift crosses `𝕌^N∖Y_N`, so for each flower the width is `≤ 2^{Tp}·2π ≤ δ₁'K`; the sum over `i` gives (ii_avg). In 9.1 `K/2` becomes `π`, so `p ≥ 100` is not needed. ✓
* **`n ≥ m`, `j = n - m`:** `p ≥ 2^m ≥ p₀`, and the count applies; for `n = m` (`j = 0`) with `W_out ≤ 2π`. ✓
* **`n = j + 1`:** `p = q_* ≤ b`, one inner star, not spoiled, no outer star; 9.1 is right there. (With `j > 0` the condition `p ≥ 100` then forces `b ≥ 100`.) In Proposition 6 `2^m ≥ p₀ ≥ 100`, so `n = j + 1` occurs only for `n = 1`, `j = 0`: the case without count. ✓
* `p = 1` is excluded in both statements; `χ(𝕍∖C) = 1 - p < 0` needs `p ≥ 2`. ✓

## Least sure

1. I read the abstract theorems and [Jas26a, 3] closely, but not the proofs of `SurfaceCoverA`-`K`, `Q`, `R`, `CountA`-`D`. By a search neither `F^[…]` nor `SegData` occurs in them (`Frame` once, in a comment). That confirms the author's row "probably nothing".
2. The number of lines in 3.3 I have not checked; A1 comes on top.

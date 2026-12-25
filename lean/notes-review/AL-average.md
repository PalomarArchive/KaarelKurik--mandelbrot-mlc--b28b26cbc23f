# (AL) with hypothesis (ii) only on average

Question: the Quasi-Additivity Law ([KL]) is used only to get hypothesis (ii) of (AL) for *every* flower. The counting of `ClaimA-second.md`, section 2, gives it only on average. Is that enough?

**Answer: yes.** The proof changes in one place, 9.1 of `AL-proof.md`: the inner star is chosen by an average over the inner stars. Constants of the conclusion, `T` and `δ₁` stay. Hand proof by the author of `AL-proof.md`. **Read cold by af30… (`AL-average-check.md`): holds, no error**; the three points A1-A3 found there are entered (3.1, 3.2, 3.3). The changed count is not in Lean. The new hypothesis and the new 5.4, 9.1 are now the main version of `AL-proof.md`; "old" below means the version before. [KL] is no longer used anywhere. Section 3 says what the count needs in `𝕍`, and what of it is already in the library (most of it).

Notation of `AL-proof.md`, `DL-depth.md`. `N = Tp`, `K` as in (AL), `C_i^{(N)}` = the component of `(𝐟^N)⁻¹(C)` that contains `C_i` ("primary island").

## 1. The weaker hypothesis

A leaf of a horizontal canonical rectangle of `𝕍∖C`, lifted by `ι^N` from its start, is *incomplete* if the lift does not reach the end of the leaf.

> **(ii_avg)** The incomplete leaves have total mass `≤ δ₁'pK`, `δ₁' := δ₁/100`.

* (ii) for all `i` with `δ₁'` for `δ₁` implies it (5.4). So does `Σ_i W(paths from C_i^{(N)} to ∂𝕌^N) ≤ δ₁'pK`.
* One time only: the lift is by `ι^N`, once, from the start of the leaf. No leaf has to be thrown away "at each of the `N` times", and how the flowers are permuted does not matter. At the other times only *light* pieces are thrown away; that costs `O_p(1)` and does not use (ii).

**(AL_avg).** *(AL) holds, with the same `T`, `δ₁` and the same conclusion, if (ii) is replaced by (ii_avg).*

## 2. Proof

(ii) is used in `AL-proof.md` only in 5.4, "Lift not complete". 5.4 is used in 9.1 (total bad mass), and through `X - y ≤ bδ₁K + O_p(1)` for the *one* star chosen there, in 9.2, 9.3, 9.4, 10.1, 10.2. Section 8 and the areas in 9, 10 do not use it.

**New 5.4.** *The bad leaves are the incomplete ones, of mass `≤ δ₁'pK` in all, and others of mass `O_p(1)` in all.* (The second half is the old proof.)

**New 9.1.** As before `X^h ≥ pK/4 - K/2 - O(p) ≥ (0.25 - 0.005)pK - O(p)` for `p ≥ 100` (`K/2` becomes `π` if `j = 0`), and the good leaves in outer stars have mass `≤ 0.02pK + O_p(1)`. So the good leaves of inner stars have mass
 `≥ (0.25 - 0.005 - 0.02)pK - δ₁'pK - O_p(1) ≥ 0.224pK - O_p(1)`.
*The inner stars divide the flowers among themselves.* The inner centres are the points `α(K^{n-1}_l)`, `l ∈ ℤ/P_{n-1}`, those in `B` being `P_{n-1}/P_j = p/q_*` in number; they are different, since `α(K^{n-1}_l)` has period exactly `P_{n-1}` (J1). At `x = α(K^{n-1}_l)` exactly `q_* = P_n/P_{n-1}` rays land, so there are `q_*` sectors; each contains one of the sets `K^n_i ⊂ K^{n-1}_l` (J1), and with it the flower `C_i ⊂ K^n_i`. No star separates `x` from this `C_i` (3.5(b) with `t = 0`), and the region of `ℂ∖Γ` in a given sector at `x` contains only one flower. So the flowers next to `x` are exactly the `q_*` flowers in `K^{n-1}_l`. As `K^n_i` lies in exactly one `K^{n-1}_l`, namely `l = i mod P_{n-1}`, **each flower is next to exactly one inner centre, and each inner star has `q_*` flowers.** (`AL-proof.md`, 9.1, says this without proof; the references are 3.1 (J1) and 3.5(b) there.) Both counts below use it.

For an inner star `x` let `B_x` be the mass of the incomplete leaves that start at one of its `q_*` flowers. By the last paragraph `Σ_x B_x ≤ δ₁'pK`. Call `x` *spoiled* if `B_x > q_*δ₁K`. The number of spoiled stars is
 `< δ₁'pK/(q_*δ₁K) = p/(100q_*)` (or there is none).
By 8.1 the weight of one star is `X_x ≤ ½Σ_{C_i next to x} W_i(𝕍) ≤ q_*K`. So all spoiled stars together carry `≤ 0.01pK`, and the good leaves of the inner stars that are not spoiled have mass `≥ 0.214pK - O_p(1) > 0.2pK`. There are `p/q_*` inner stars, so at most as many such stars. **So one of them has good leaves of mass `y ≥ q_*K/5`.** Its leaves all start at its own flowers, so
 `X - y ≤ B_x + O_p(1) ≤ q_*δ₁K + O_p(1) ≤ bδ₁K + O_p(1)`.
These are the two facts that 9.1 states. 9.2-10.2 use nothing else about bad leaves: the bad leaves of `R` (10.2) are bad leaves of the star `x`. ∎

**Proposition 6 of `DL-depth.md`** then needs (ii_avg) only. For `n < m` (`j = 0`) the trivial bound there holds for every flower, with `δ₁'` for `δ₁` in the choice of `K₁`: `K₁ ≥ 2π·2^{Tb^m}/δ₁'`. And **`K₁ ≥ 4C/δ₁'`** (3.1) replaces "the constants of Lemma 4" (A2). For `n ≥ m` it is section 3 below, with `p₀ = p₀(T, δ₁')`; the order `Δ → λ → δ → (T,δ₁) → p₀ → m → K₁` is unchanged, as `p₀` does not depend on `p` or `m`. The maximal level is used as before and for nothing more.

## 3. What the counting gives

### 3.1. The statement, with constants

Setting: a disk `U` with `p` disjoint full continua `C_i`, local widths `W_i ≤ κw`; a branched covering `g` onto `U`, branched only over `C`, of degree `≤ d` on each island (component of `g⁻¹(C)`); `W_out ≥` the total vertical canonical weight. Fix `m ≥ 1` and cutoffs `a_1 ≥ a_2 ≥ …`. The leaves are cut into segments by the islands; a segment is *allowed* at stage `s` (= number of islands met so far, the start included) if its image lies in a horizontal canonical class of weight `≥ a_s w`.
* *Rejected* leaves (a segment that is not allowed while at most `m` islands have been met): mass
 `≤ Σ_{s=1}^{m} κ d M_s ((C_err+14)p + W_out + 6p·a_s w)`, `M_s = Σ_{k<s} (⌊2/a_{s-1}⌋d)^k`.
 With `7d·(Σ_{k≤s}(2d/a_s)^k)·a_{s+1} ≤ η/m`: `≤ ηpw + C₁(d,m,η)(p + W_out)`.
* *Long* leaves (not rejected, and `m` islands met besides the start): mass `≤ 4κd·pw/m + C₂(d,m,a_m)p`. Here the Galois cover of `g` enters.
* **Each escaping leaf is in one of the two sets**, because a segment that ends at `∂` is never allowed.

This is [Jas26a, 3.5, 3.10], and **it is a theorem of the library**, for abstract data: `Walks.Base.mass_rejected_le`, `mass_rejected_le'`, `Walks.Cover.mass_long_le` (`MLC/Walks.lean`), there with `g = f^{8p}`, `d = 2⁸`. No constant depends on `p`.

*Consequence.* In (AL): `w = 2K`, `κ = 1`, `d = 2^T`, `W_out ≤ K` by (iii). Take `η = δ₁'/8`, `m = ⌈64d/δ₁'⌉`, then the cutoffs, and `C = C₁ + C₂ + 1`. The escaping mass is
 `≤ δ₁'pK/4 + δ₁'pK/8 + C(p + K) ≤ δ₁'pK` as soon as `p ≥ 4C/δ₁'` and `K ≥ 4C/δ₁'`.
So `p₀ = max(100, 4C/δ₁')`. It is far larger than the `p₀ = 12·4^{T+1}/δ₁²` of Lemma 4; that does no harm.

### 3.2. Transfer to `𝕍`

`g = 𝐟^N : 𝕌^N → 𝕍`. The leaf, a path in `𝕍∖C`, is replaced by its `ι^N`-lift, a path in `𝕌^N`.
1. *Which part of the lift.* For an incomplete leaf take the part after its last point in the union of **all** closed primary disks = thin closed disks around the primary islands `C_l^{(N)}`, as in the construction in the library (A3). "Incomplete" still means that the lift leaves `𝕌^N`. The last point exists, since the lift leaves each compact set. It starts at some primary island (perhaps not at the one where the leaf starts: it may have reached `C_l^{(N)}`, left it again and then escaped), meets no primary disk any more, and ends at `∂𝕌^N`. The count is of the total mass, and in (ii_avg) only the total matters, so the change of the start is harmless. *This is why (ii_avg) speaks of incomplete leaves and not of paths from `C_i`.*
2. *Disjointness and mass.* Lifts of disjoint leaves are disjoint, because their `ι^N`-images are; `ι^N` need not be injective. `ι^N` is conformal, so a metric of area `A` on `𝕌^N` that gives length `≥ 1` to the lifts bounds the mass of the leaves by `A`. No comparison of surfaces is needed.
3. *Islands.* The critical values of `𝐟^N` are in `C`. Under one map `𝐟` an island goes to an island with degree 2 if it is the primary one at `C_0`, and 1 otherwise; so the degree on each island is `≤ 2^T` in `N = Tp` steps. Over each `C_i` lies exactly one primary island.
4. *Widths.* All metrics come from `𝕍∖C` (annular covers at the `C_i`, canonical rectangles) by `𝐟^N`. Needed: `W_i(𝕍) ≤ 2K` (from (i)), the canonical diagram of `𝕍∖C`, vertical weight `≤ K` (from (iii)). The lower bound for `W_i` is not used in the count.
5. *Galois cover.* It is that of `𝐟^N`; `ι^N` enters only through the paths of 1. So `ι` being an inclusion is used in [Jas26a, 3] only to say which paths are lifted.

I compared this with the fields of `Walks.Base` and `Walks.Cover` and found none that fails, with four changes: `8` becomes `T` (`d = 2^T`, `d_* = (d!)^{(d!)^T}`); the leaves are the incomplete ones only, so `mass_ge` is dropped (`ends` holds trivially); `lw_ge` is dropped (it is used only in `Arcs.horiz_ge`; with `w = 2K`, (i) gives `W_i ≥ w/4`, not `w/2`); the start of 1.

### 3.3. What it costs in Lean

| part | files | what is to be done |
|---|---|---|
| the count | `Walks.lean`: `mass_rejected_le'`, `mass_long_le` | proofs should stay; the four changes above |
| surfaces, arcs, rectangles, crossing | `SurfaceCoverA`-`K`, `Q`, `R`, `CountA`-`D` (about 4,500 lines) | probably nothing: the map `F` does not occur in them |
| **primary islands** (A1) | `Surface.lean`: `Cyc`, `prim_comp` (line 658), `tower`, `tower_prim`, `Frame.prim` | **redo.** The field `pre : F ⁻¹' K 1 = K 0` of `Cyc` is *false* for flowers: `𝐟⁻¹(C_1) = C_0 ∪ F` (`AL-proof.md`, 4.2). In place of "`K_j` is a component of `(F^n)⁻¹(𝒦)`" take "the component that contains `K_j`". The other fields (`compact`, `conn`, `disj`, `crit`, `onto`) stay true and should suffice: two primary components are different, as `𝐟^N(C_i) = C_i`; degree 2 occurs exactly at the primary component of the critical point |
| the cover of an actual map | `SurfaceCoverL`-`P`, `S`-`X` (about 2,200 lines) | adapt; `F^[…]` occurs in some 40 lines |
| frame, monodromy, segments | part of `Surface.lean`, `SurfaceTrimC`-`I` | adapt, see below |

The real difference: there `g = F^[n]` for **one** double cover `F` of the *whole plane*, and the leaf itself is the path upstairs. Here `𝐟^N` is a composition of `N` different double covers `𝕌^{k+1} → 𝕌^k` of *disks*, and the path upstairs is the lift of the leaf. So `Frame`, `Trim`, `SegData` must be stated for a sequence of maps (`Tw.ft fs 0 N`, `MLC/TwA.lean`) and for a map `z ↦` lifted leaf. For the topological part each disk may be replaced by ℂ.
*Guess, not a count:* 1,500-3,500 lines, most of them copied and changed. It replaces `KLZ`, `QALaw` **and** `NoEscape`, and needs no new theory. (AL_avg) itself changes only the planned proof of 9.1, by a short averaging argument.

## 4. Least sure

1. 3.2 was checked against the statements of the fields of `Walks.Base`, `Walks.Cover`, not against the proofs in `SurfaceTrimC`-`I`, `SurfaceCoverL`-`X`. A hidden use of `U_N ⊂ U` there would raise the cost, not the truth of 3.1.
2. 3.2, item 1: whether something in `SegData` needs the path to begin at the start of the leaf. `Trim.start_low` says this now.
3. The size in 3.3.

Points 1 and 2 are settled by `AL-average-check.md`: `start_low` is used in `SurfaceTrimF` only for lifts that come back to their primary disk, so it can be dropped; neither `F^[…]` nor `SegData` occurs in `SurfaceCoverA`-`K`, `Q`, `R`, `CountA`-`D`.

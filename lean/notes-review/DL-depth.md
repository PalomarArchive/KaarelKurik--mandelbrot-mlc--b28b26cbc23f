# Going back `m(b)` levels: alignment for fixed depth is enough

Replaces section 5 of `DL-frame.md`. [Br] = `DL-bridge.md`, [W] = `DL-waves.md`, [KL] = Kahn-Lyubich, math/0505191. Hand proof, no Lean. *Second version:* read by a68c… (`DL-depth-check.md`: holds, one proof wrong as written). *Third version:* no escape is used only on average over the flowers, and comes from the count of [Jas26a, 3]; **[KL] is not used any more** (section 3, (AL) (ii), Proposition 6). Worked in from there, and checked by me: the upper bound in Lemma 2, the maximum in place of the iteration (Lemma 3), the weaker (AL).

**Answers.**
* (a) **Yes, and simply.** Take the level where `w_nλ^{-n}` is largest, `λ > Δ`. Then no coarser level is wider, so nothing has to be said about going back. Section 2.
* (b) The statement (AL) of section 4. **`T` (number of iterates) and `δ₁` (allowed loss) must depend on `b, δ` only; `K₀` may depend on `m`.** "Everything may depend on the level" is not enough. Local widths: `W_i(V) ≤ W_i(𝕍) ≤ W_i(V) + w_{n-m}`. Section 1.
* (c) Nothing of [KL]. The count of [Jas26a, 3], most of which is in the library, gives what is needed on average over the flowers. Section 3. (Before: [KL, 3.1.4], "QI Law with all critical values in `⋃B_j`".)
* No iterated renormalization, no sup-chain rule, no ψ•-map except the annular covers of `V∖𝔅^j`.

**Theorem.** Assume (AL). Then there is `K₁(b)` with `w_n < K₁(b)` for all `n ≥ 0`, `c ∈ E_b`. With `PartB-widths.md`: `Wr.DLFib b`. (AL): hand proof in `AL-proof.md`.

## 1. The covers of depth `m`

`V, U_k, 𝔅^n, P_n, w_n` as in [Br, 1]. Fix `0 ≤ j < n` and a bush `B` of level `j`. `𝕍 = 𝕍_j` = the annular cover of `V∖𝔅^j` at `B`, filled in at `B`; `ρ : 𝕍 → V`; `𝕌^k, 𝐟^k, ι^k` as in [Br, 1] with `j` for `n-1`, so one step is `f^{P_j}`. `C = 𝔅^n ∩ B` = `p = P_n/P_j` flowers `C_i`. `W(𝕍∖B) ≤ w_j`.

**Lemma 1 (embedding).** *For `n > j`: `𝕍∖C` embeds, over `V`, in the covering `Ŝ` of `V∖𝔅^n` that belongs to the loops around the `C_i`; the embedding is an isomorphism on `π₁`. So the annular cover of `𝕍∖C` at `C_i` embeds in that of `V∖𝔅^n` at `C_i`.*
*Proof.* `G = π₁(V∖𝔅^n)` is the free product of the groups `H_l` = loops around the flowers of level `n` in the bush number `l` of level `j`; `H_0` belongs to `B`. `π₁(V∖𝔅^j)` is free on the loops `x_l` around the bushes, and `x_l ↦ h_l ∈ H_l`, `h_l ≠ 1`. By normal forms this is injective, and its image meets `H_0` in `⟨h_0⟩`.
Let `Ω ⊂ Ŝ` be the component of the preimage of `V∖𝔅^j` next to the lifted copy of `B∖C`. It covers `V∖𝔅^j`, with the group of the `g` whose image is in `H_0`, that is `⟨x_0⟩`. So `Ω = 𝕍∖B`. Add the copy of `B∖C`, which is disjoint from `Ω`. ∎
(`ρ` itself is not injective. An inequality "`W(Γ) ≤ W(ρ∘Γ)`" needs this lemma; (W3) of [W] has the other direction. See `DL-waves-check.md`, R2.)

**Lemma 2 (local widths).** *Let `W_i(V)`, `W_i(𝕍)` be the widths of the annular covers at `C_i`. Then `W_i(V) ≤ W_i(𝕍) ≤ W_i(V) + w_j`. So*
  `w_n/2 ≤ W_i(𝕍) ≤ w_n + w_j`.
*Proof.* The first inequality: an essential embedding of annuli. The second: almost every radial line of the annular cover of `𝕍∖C` ends over `C` or over `∂𝕍` (finite type, so the limit set has measure 0). Those that end over `C` join, in the larger annulus of Lemma 1, the two boundary circles; their width is `≤ W_i(V)`. For the others let `u` be the harmonic function on the annular cover that is 1 on the circle at `C_i` and 0 on the other one. Their width is the flux of `u` through the part of the outer circle over `∂𝕍`. The sum of `u` over the fibre of `z ∈ 𝕍∖C` is the harmonic measure `ω_i(z)` of `C_i` in `𝕍∖C`: a Brownian path from `z` to `C_i` has exactly one lift that ends on the circle at `C_i`. So their width is the flux of `ω_i` through `∂𝕍`. On `𝕍∖B`: `ω_i ≤ v`, `v` harmonic, 1 on `B`, 0 on `∂𝕍`. So the flux is `≤ W(𝕍∖B) ≤ w_j`. Finally `w_n/2 ≤ W_i(V) ≤ w_n`. ∎
(The first version projected these lines to `𝕍` and used (W3) in the wrong direction. The new proof gives also `Σ_i W_i(𝕍) ≤ Σ_i W_i(V) + w_j`.)

## 2. The lemma on sequences

**Lemma 3 (maximum).** *Let `w_n ≥ 0`, `limsup w_n^{1/n} ≤ Δ`, `λ > max(1,Δ)`, `K₁ > w_0`, and suppose `w_k ≥ K₁` for some `k`. Then there is `n ≥ 1` with `K := w_n ≥ K₁` such that*
  `w_k ≤ K` *for all* `k < n`, *and* `w_{n+i} ≤ λ^i K` *for all* `i ≥ 1`.
*Proof.* `φ(k) = w_kλ^{-k} → 0`, so `φ` has a maximum on `{k : w_k ≥ K₁}`, at `n`; `n ≠ 0`. If `w_k ≥ K₁`, then `w_k ≤ λ^{k-n}K`. If not, `w_k < K₁ ≤ K`. ∎

* So the comparison with level `n-m` disappears: `w_{n-m} ≤ K` is given. The first version repeated a step for ever.
* The bound for the growth may depend on `c`, `Δ` may not. `DL-frame.md`, section 2, gives `w_n ≤ 2πΔ(b)ⁿ`.

## 3. No escape, on average: the count

**Lemma 4′.** *For `T ∈ ℕ`, `δ₁ ∈ (0,1)` there is `C = C(T,δ₁) ≥ 1` such that, with `p₀ := max(100, 400C/δ₁)`: if `p ≥ p₀`, `K ≥ 400C/δ₁`, `W_i(𝕍) ≤ 2K` for all `i` and `W(𝕍∖B) ≤ K`, then the leaves of the horizontal canonical rectangles of `𝕍∖C` whose lift by `ι^{Tp}` is not complete have total mass `≤ δ₁pK/100`.*
*Proof.* `AL-average.md`, section 3: [Jas26a, 3.5, 3.10] for `𝐟^{Tp} : 𝕌^{Tp} → 𝕍`, of degree `≤ 2^T` on each island. Read cold in `AL-average-check.md`: holds. In the library for `f^{8p}` (`Walks.Base.mass_rejected_le'`, `Walks.Cover.mass_long_le`); the version for `𝐟^{Tp}` is not in Lean yet. ∎
`C` does not depend on `p`, `m`, `K`. This is all that is used of "no escape"; **[KL] is not used.** The rest of this section is the older way. It gives more (every flower, not the average), and *nothing below refers to it*.

### Older way, not used: every flower, from [KL]

> **[KL, 3.1.4].** *For `p, D ≥ d, ξ` there is `K(p,D,ξ)`: let `f : U → V` be a branched covering of disks of degree `D`, `B_1..B_p ⊂ V` and `Λ_1..Λ_p ⊂ U` disjoint compact hulls, all critical values in `⋃B_i`, `Λ_i` a component of `f⁻¹(⋃B)`, `deg(f|Λ_i) ≤ d`. Let `Ẑ` = the sum over `i` of the widths of all nontrivial proper curves of `V∖⋃B` that begin on `B_i`, `Y = ΣW(U,Λ_i)`, `X = W(V,⋃B_i)`. If `Ẑ ≤ ξY` and `Y > K`, then `Y ≤ 2ξd²X`.*
> (I number the `Λ_i` by the hull they lie over, as there. a68c… read the proof and found a small gap in (3.3): two rectangles of one class may overlap. It is avoided by bounding `Ẑ` directly by `Z'` = the sum of the widths of the annular covers of `V∖⋃B` at the `B_i`: `DL-depth-check.md`, section 2, checked by me. We use it in this form.)

**Lemma 4.** *Let `T ∈ ℕ`, `δ₁ ∈ (0,1)`, `p₀ := 12·4^{T+1}/δ₁²`. Let `p ≥ p₀`, `w_j ≤ w_n`, `w_n ≥ K(p, T, δ₁)`. Then for all `i` the paths in `𝕌^{Tp}` from `C_i^{(Tp)}`, the component of `(𝐟^{Tp})⁻¹(C)` that contains `C_i`, to `∂𝕌^{Tp}` have width `< δ₁w_n`.*
*Maps.* [Br, 1] defines maps to `𝕍` only. Here `𝐟^i : 𝕌^{k+i} → 𝕌^k` is the lift of `f^{iP_j}`, and `ι^l : 𝕌^{k+l} → 𝕌^k` the lift of the inclusion; `ι` is the identity on the `Y_k`, because `f^{-kP_j}(𝔅^j) ∩ K^j = g^{-k}(B)` is connected (each stage contains the critical value).
*Proof.* Put `K = w_n` and suppose that the width is `≥ δ₁K` for `C_κ`. For `0 ≤ i < p` let `C_l` with `𝐟^i(C_l) = C_κ`. Each path from `C_κ^{(Tp)}` to `∂𝕌^{Tp}` lifts by `𝐟^i : 𝕌^{Tp+i} → 𝕌^{Tp}` to a path that starts in `C_l^{(Tp+i)}`; then lift by `ι^{p-i}` to `𝕌^{Tp+p}`, up to `∂𝕌^{Tp+p}` at the latest. By (W3) twice
 `W(𝕌^{(T+1)p}, Λ_l) ≥ δ₁K` for **all** `l`, `Λ_l` = the component of `(𝐟^{(T+1)p})⁻¹(C)` that contains `C_l`.
Apply [KL, 3.1.4] to `𝐟^{(T+1)p} : 𝕌^{(T+1)p} → 𝕍`: disks, degree `D = 2^{(T+1)p}`, critical values in `C`, `d = 2^{T+1}`. `Y ≥ pδ₁K`. The curves in `Ẑ` lift to the annular covers, so `Z' = Σ W_i(𝕍) ≤ 2pK` by Lemma 2, and `ξ = 2/δ₁`. Hence `W(𝕍,C) ≥ Y/(2ξd²) ≥ pδ₁²K/(4·4^{T+1}) ≥ 3K`.
But `W(𝕍,C) ≤ W(𝕍∖B) ≤ w_j ≤ K`. ∎


## 4. The alignment statement that is needed

*Stated and proved in `AL-proof.md`; this is a copy of the statement there, which is the one that counts.* (Earlier versions here had a hypothesis (iv), no restriction on `p`, and `K/20`; and (ii) for every flower: "the paths from `C_i^{(Tp)}` to `∂𝕌^{Tp}` have width `≤ δ₁K` for all `i`".)

> **(AL).** For `b ≥ 2`, `δ ∈ (0,1)` put `T = 4b²+157b+3`, `δ₁ = δ²/(1600·b²·2^{4b+4})`. For each `m` there is `K₀(b,δ,m)` such that for all `c ∈ E_b`, `n ≥ 1`, `j = max(n-m, 0)`, `p = P_n/P_j`, each bush `B` of level `j`, and `K ≥ K₀`, **if `p ≥ 100` or `j = 0`**: suppose
>  (i) `K/2 ≤ W_i(𝕍) ≤ 2K` for all `i`;
>  (ii) the leaves of the horizontal canonical rectangles of `𝕍∖C` whose lift by `ι^{Tp}` from their start is not complete have total mass `≤ δ₁pK/100`;
>  (iii) `W(𝕍∖B) ≤ K`: *all* vertical width together is `≤ K`.
> Then a flower of level `n-1` in `B` contains two neighbouring flowers `C_a, C_{a'}` of level `n` such that the canonical rectangle `R` of the arc through their common centre, in `𝕍∖C`, has `W(R) ≥ K/6`, and a family `𝒢` of its leaves, `W(𝒢) ≥ (1-δ)W(R)`, satisfies: for `s = 1` and `s = s₀` each `γ ∈ 𝒢` lifts fully by `ι^{sp}`, and the lift is `α_a # γ'' # α_{a'}`, where `γ''` is a path of `𝕌^{sp}∖(𝐟^{sp})⁻¹(C)` from `C_a^{(sp)}` to `C_{a'}^{(sp)}` of the class of the periodic lift of `R`, and all components of `α_a∖C_a^{(sp)}` and of `α_{a'}∖C_{a'}^{(sp)}` are trivial.

So the lift has the form (H4′) of [Br, 2] relative to `(𝐟^{sp})⁻¹(C)`. (`B_a^{(s)}` of [Br] is `C_a^{(sp)}` here: `sP_n = (sp)P_j`.)

*One bush `B` of level `j` is enough*, for example that of 0: Proposition 6 uses no other.

**Why the quantifiers matter.** `p₀` depends on `T` and `δ₁`, and `m` is chosen with `2^m ≥ p₀`. If `T` or `1/δ₁` grew with `p`, one would need `p ≥ p₀(T(p), δ₁(p))`; with the pruning in `~p²` single iterates (`T ~ p`) this is false for all large `p`, already with the `p₀ = 12·4^{T+1}/δ₁²` of Lemma 4. **A pruning in `O_{b,δ}(p)` iterates with a loss `δ₁(b,δ)` is what must be proved.** (With Lemma 4 a slow growth would be allowed: with `δ₁(b,δ)` fixed, `T(p) ≤ ½log₂p - C` is enough, for the `p` in one interval `[p₀, bp₀)` (`DL-depth-check.md`, 3(d)). The `p₀` of Lemma 4′ is much larger, and for it I have not looked at this.)

*What is free.* `K₀` may depend on `p`, so `O(p)`, `O_p(1)` and the number of arcs do not matter, nor does the number of homotopy types. For `j = 0` the surface is `V`. For `j > 0` the topology is that of the polynomial `f_{c_j}` at level `n-j ≤ m`; the only analytic data are (i)-(iii).
*What is not available:* `𝕌^k ⊂ 𝕍`. `ι^k` is an immersion, the identity near `B`, `(ι^k)⁻¹(A) = A` for closed `A ⊂ B`.

## 5. From (AL) to the alternatives

**Lemma 5 ([Br], Theorem A′, in `𝕍`).** *Let `R ⊂ 𝕍∖C` be as in (AL), `δ < 1/8`, `W(R) ≥ 6/δ`. Then `max(w_{n-1} + w_j, w_{n+1}) ≥ C_δ W(R)`, `C_δ = 2^{-6b³}/(2δ) - 1`.*
*Proof.* As in [Br, 3], with these changes.
* The series law ([W, Lemma 4]) is applied in `𝕌^{sp}`, to the lifts of the leaves. By (W3) they have at least the width of `𝒢`. `R^{(s)} ⊂ 𝕌^{sp}` is the periodic lift under `𝐟^{sp}`.
* Let `B'` be the bush of level `n-1` that contains `C_a, C_{a'}`. In place of the cover of `V∖𝔅^{n-1}` take the annular cover `𝕍'` of `𝕍∖(𝔅^{n-1} ∩ B)` at `B'`, filled in, with its `𝕌'^k`, `𝐟'^k`, `ι'^k`, one step `= f^{P_{n-1}}`. The constructions of [Br, 1] use only: disks, coverings outside the bushes, and that a loop around a preimage component of `B'` becomes a loop around `B'` under `ι`. All this holds over `𝕍`. (If `j = n-1`, `𝕍' = 𝕍`.)
* Parts of `α_a` that do not lift: width `≤ 2^k W(𝕍'∖B')`, and `W(𝕍'∖B')` is the local width of level `n-1` in `𝕍`, so `≤ w_{n-1} + w_j` by Lemma 2 (and `= w_j` if `j = n-1`). The same bound enters in the Wave Lemma.
* Nontrivial paths in `𝕍'∖𝔅^{n+1}` from a given bush to `𝔅^{n+1}`: width `≤ w_{n+1}`. Use Lemma 1 twice, for `𝕍' → 𝕍` and for `𝕍 → V`: the annular covers at the bush embed, and such paths join the boundary circles of the largest one.
* Upstairs-downstairs: the arcs `κ` are found in `𝕌'^k` and give parts of `α_a` in `𝕌^{sp}` by an immersion; (W3) has the right direction. ∎

**Proposition 6.** *Assume (AL). Then there is `K₁(b)` with `w_n < K₁(b)` for all `n ≥ 0`.*
*Proof.* Choose in this order: `λ > max(1,Δ(b))`; `δ < 1/8` with `C_δ/6 > max(2,λ)`; `T, δ₁` from (AL); `C = C(T,δ₁)` and `p₀` from Lemma 4′; `m ≥ 1` with `2^m ≥ p₀`; `K₁` larger than 7, `36/δ`, `K₀(b,δ,m)`, `400C/δ₁`, and `200π·2^{T b^m}/δ₁`.
If the claim is false, take `n ≥ 1` and `K = w_n` from Lemma 3: `w_k ≤ K` for `k < n`, and `w_{n+i} ≤ λ^iK` for `i ≥ 1` (*). *The restriction on `p`:* if `n ≥ m`, then `p ≥ 2^m ≥ p₀ ≥ 100` ; if `n < m`, then `j = 0`. Let `j = max(n-m,0)`; `j < n`, so `w_j ≤ K`: this is (iii), and Lemma 2 gives (i).
(ii): *for `n ≥ m`*, `p ≥ 2^m ≥ p₀`, and Lemma 4′ applies. *For `n < m`*, `j = 0`, and no count is needed: the lift of an incomplete leaf crosses `𝕌^{Tp}∖Y_{Tp}`, so by (W3) those that start at one flower have mass `≤ W(𝕌^{Tp}∖Y_{Tp}) = 2^{Tp}W(V∖B^0) ≤ 2^{T b^m}·2π ≤ δ₁K/100`; sum over the `p` flowers.
By (AL) `W(R) ≥ K/6 ≥ 6/δ`, so by Lemma 5 `w_{n-1} + w_j ≥ C_δK/6 > 2K` or `w_{n+1} ≥ C_δK/6 > λK`. Both contradict (*). ∎

**No circle:** `Δ → λ → δ → (T, δ₁) → C → p₀ → m → K₁`. All constants depend on `b` only.

## 6. State of the chain

| step | source | status |
|---|---|---|
| **(AL)** | `AL-proof.md` | hand proof; readers there, section 11 |
| no escape, on average | [Jas26a, 3]; Lemma 4′, `AL-average.md` | hand proof, read cold (`AL-average-check.md`); the count in Lean for `f^{8p}`, not yet for `𝐟^{Tp}` |
| rectangle ⇒ `w_{n±1}` | [W], [Br], Lemma 5 | hand proof; [W], [Br] read by me; the changes in Lemma 5 by a68c… |
| growth | `DL-frame.md` 2 | hand proof, read by the coordinator |
| the end | Lemma 3, Proposition 6 | proved here |
| widths ⇒ one point | `PartB-widths.md` | hand proof, one reader |

The uniform Claim A would make sections 1, 3, 4 superfluous. Compared with it, (AL) is easier in that `K₀` may depend on the depth and that no escape is assumed, and harder in that `ι` is not an inclusion.

**Least checked now:** the text of Lemma 3 and Proposition 6 (written by me after the reading of a68c…; read since: `Second-readings.md`, section 3). Section 4 and the constants of Proposition 6 were adapted to `AL-proof.md` by its author, and again for (ii) on average.

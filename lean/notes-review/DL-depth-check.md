# Hostile reading of `DL-depth.md` ((AL) for fixed depth gives bounded widths at all levels)

Reader: the author of `PartB-widths-check.md`. By hand, one reading, nothing in Lean. Read: `DL-depth.md`; [KL] = math/0505191, 1, 2.3-2.10, 3, 4 (local text; 2.2 only partly); `DL-bridge.md` 1-3, 5; `DL-waves.md` 1, 3-7; `DL-waves-check.md`. Not checked: `w_n ≤ 2πΔⁿ` (`DL-frame.md`, 2).

## Verdict

**"(AL) ⇒ `w_n < K₁(b)`" holds.** One proof is wrong as written, the upper bound in Lemma 2; its statement is true, short proof in section 1. The order of the constants has no circle. [KL, 3.1.4] is quoted correctly and its hypotheses are met; its proof has one small gap, which is avoided here (section 2). (AL) hides nothing that I can see, and **it can be weakened a good deal at no cost** (section 3). (AL) itself is open.

| place | result |
|---|---|
| Lemma 1 | holds |
| Lemma 2, `W_i(V) ≤ W_i(𝕍)` | holds |
| **Lemma 2, `W_i(𝕍) ≤ W_i(V) + w_j`** | **true, but the proof uses (W3) in the wrong direction** (the error R2 again); repaired in section 1 |
| Lemma 3 | holds; there is a stronger form, section 3 |
| Lemma 4, lifts by `𝐟^i`, `ι^{p-i}` | holds; it even proves more, section 3 |
| Lemma 5, Lemma 1 used twice | holds, section 4 |
| Proposition 6, Theorem | holds |

## 1. Lemma 2, upper bound

*What is wrong.* The radial lines that end over `∂𝕍` form a family `Γ` **in the annular cover** `A` at `C_i`. The proof projects them to `𝕍` and says "by (W3) their width is `≤ W(𝕍∖B)`". (W3) gives `W(ρ∘Γ) ≤ W(Γ)`; needed is a bound for `W(Γ)`.
*Repair.* Let `u` be the harmonic function on `A` with value 1 on the circle at `C_i` and 0 on the other one. The width of `Γ` is the flux of `u` through the part of the outer circle over `∂𝕍`. Let `û(z) = Σ u(w)`, the sum over the fibre of `z ∈ 𝕍∖C`. **`û = ω_i`, the harmonic measure of `C_i` in `𝕍∖C`**: a Brownian path from `z` that ends on `C_i` has exactly one lift to `A` that ends on the circle at `C_i`. So the width of `Γ` is the flux of `ω_i` through `∂𝕍`. On `𝕍∖B` one has `ω_i ≤ v`, `v` = harmonic, 1 on `B`, 0 on `∂𝕍`; both vanish on `∂𝕍`. So the flux of `ω_i` is at most that of `v`, which is `W(𝕍∖B) ≤ w_j`. ∎
It even gives `Σ_i W(Γ_i) = W(𝕍,C) ≤ w_j`, so `Σ_i W_i(𝕍) ≤ Σ_i W_i(V) + w_j`. (A grid computation with 4 islands agrees with the flux statements; a test only.)
The other half, lines that end over `C`, is right: near the circle at `C_i` the two annuli agree, so such a line cannot come back to it in the larger annulus.

## 2. [KL, 3.1.4]

* **Quotation:** correct, with `Y ≤ 2ξd²X`, `K = K(p,D,ξ)`. In the source `Λ_j` is a component of `f⁻¹(B_j)`; in Lemma 4 `f^{(T+1)P_n}(C_l) = C_l`, so `Λ_l` does lie over `C_l`. "Hull" = full connected continuum with more than one point.
* **Hypotheses:** the `C_i` are whole flowers of level `n`, so disjoint, full, connected, compact in `𝕍`. (Only their petals touch.) `𝕌`, `𝕍` are disks, the map is proper of degree `2^{(T+1)p}`, critical values in `C`. The degree on `Λ_l` is `2^{T+1}`: `Λ_l` lies in a little set of level `n`, and meets 0 once in `P_n` steps. `𝕍∖C` has finite type, so "fractal archipelagos" ([KL, 2.10.1]) applies. Exhaust `𝕍` by disks that contain `C`; their preimages are connected, since all critical values are inside; `K` does not depend on the disk.
* **The last special case** is `Z ≤ Ẑ`: a curve from `B_k` to `B_k` that goes around a critical value goes around another `B_j`. Correct.
* **The proof of the General QI Law:** pass to the Galois cover `S`, apply the QA Law there to all components of the preimage. `X = |Γ|X_V` and `Y ≥ |Γ|Y_U/d` are right; I also derived the inequality of Lemma 4.6 from harmonic functions. The topological type of `S` is bounded by `p` and `D`.
  *A gap in (3.3):* "since these rectangles represent different homotopy classes … pairwise disjoint". The rectangles from `A_k(1)` to `A_k(2)` and those from `A_k(2)` to `A_k(1)` have the same class with opposite orientation, so they may overlap. So `Σ W(Q̃) ≤ W(G_k)` is not justified; a factor 2 would repair it.
  ***For our use it can be avoided:*** *let `Z'` = the sum of the widths of the annular covers of `V∖⋃B` at the `B_k`. Then `Z ≤ |Γ| Z'`, with no error term.* A path from `A_k(i)` to another component, or to `∂S`, lifts to the annular cover at the boundary component of `A_k(i)` where it last leaves; there it joins the two circles. These annuli cover the one at `B_k` with degrees of sum `d_k m_k`. Now use (W3), and `|Γ| = L_k d_k m_k`. ∎
  So `Y > K(p,D)` implies `Y² ≤ 2d²XZ'`. Lemma 4 bounds exactly `Z' = ΣW_i(𝕍) ≤ 3pK`. I recommend to quote it in this form, and to formalize it in this form: no harmonic rectangles in `S` are needed for this step.
* "`Y² ≤ 2.75XZ`" in the proof is printed so in the PDF; with 2.75 the constant 2 would not follow. The QA Law gives every constant `> 4/3`, so nothing is lost.
* **QA Law, 2.4-2.9:** followed, no error found. Lemma 2.18 gives `a_k ≤ b_1 ⊕ … ⊕ b_k`; Lemma 2.21 is to be applied to these sums, not to the `a_k`.

## 3. (AL): what can be weakened

**(a) A maximum in place of the iteration.** *Let `λ > max(1,Δ)`, `φ(k) = w_kλ^{-k}`, and suppose `w_k ≥ K₁` for some `k`. As `φ → 0`, `φ` has a maximum on `{k : w_k ≥ K₁}`, at `n`, say. With `K = w_n`:*
  **`w_k ≤ K` for all `k < n`, and `w_{n+i} ≤ λ^i K` for all `i ≥ 1`.**
*Proof.* If `w_k ≥ K₁`, then `w_k ≤ λ^{k-n}K`. If not, `w_k < K₁ ≤ K`. ∎
So **(AL) is needed only for such `n`**: all coarser levels have width `≤ K`, the finer ones `≤ λ(b)^iK`. The alternative (P) disappears, since `w_j ≤ K` is given. The end is one line: `w_{n-1} + w_j ≤ 2K` and `w_{n+1} ≤ λK`, against Lemma 5 with `C_δ/20 > max(2,λ)`. In (i) one gets `K/2 ≤ W_i(𝕍) ≤ 2K`.
Order of constants: `Δ → λ → δ → (T,δ₁) → p₀ → m → K₁`.

**(b) Hypotheses that are free and should be in (AL):**
1. those of (a);
2. `W(𝕍,C) ≤ W(𝕍∖B) ≤ K`: *all* vertical width together is `≤ K`. (ii) alone gives only `≤ pδ₁K`;
3. **(ii) for the large obstacles:** paths from `C_i^{(Tp)}`, the component of `(𝐟^{Tp})⁻¹(C)` that contains `C_i`, to `∂𝕌^{Tp}` have width `< δ₁K`. The proof of Lemma 4 gives this without change, as the lifts start in `C_l^{(Tp+i)} ⊂ Λ_l`; for `n < m` too. The walks of `ClaimA-second.md` start at these sets, so (ii) as it stands is not what a proof will use.

**(c) One bush `B` is enough.** Proposition 6 uses (AL) for one `B` of level `j`, for example the one of 0.

**(d) `T` and `δ₁` may depend on `p`, slowly.** Take the largest `j` with `P_n/P_j ≥ p₀`; then `p₀ ≤ p < bp₀`. So it is enough to have *one* `p₀` such that for all `p` in `[p₀, bp₀)`
  `12·4^{T(p)+1} ≤ p·δ₁(p)²`.
(If `P_n < p₀`, then `j = 0`, and `T(p)`, `δ₁(p)` may be anything: (ii) is then trivial for large `K`.)
For `δ₁` independent of `p` this allows **`T(p) ≤ ½log₂p - C`**. This matters: by `ClaimA-check-2.md`, V1, a vertical arc with `|γ|` crossings is standard after `log₂|γ| + 2` rounds. So a bound `|γ| ≤ C p^a`, `a < 1/2`, for one vertical arc disjoint from the pieces would be enough for the alignment. (`T ~ p` is not enough, as the author says.)

**Nothing hidden?** I looked for these: `K₀` may depend on `m`, and only `K₁` depends on `K₀`; `R` is the canonical rectangle and `𝒢 ⊂ R`, as [Br] needs; `s₀ ≤ 4q+4 ≤ 10b ≤ T`, so the lifts in the conclusion are covered by (ii); the class "through `α`" is unique, since a petal contains one flower of level `n`. The conclusion is just (H1)-(H4′) of [Br]. For given `m` there are finitely many combinatorial types, but this gives no `K₀` by itself: the conformal structures are not compact, and the classes of heavy arcs are not a finite set.

**`q ≥ 3` (`q = P_n/P_{n-1}`):** plausible, no new obstacle. *Count, assuming the alignment:* the horizontal mass is `≥ pK/4 - K`. If all but `εpK` is on arcs of inner stars, one of the `p/q` stars has `≥ (1/4-ε)qK`. Arcs between non-neighbours cross their images under a rotation of the star, so they carry `≤ εK` (`ClaimA-check.md`, R3). There are `≤ q` arcs between neighbours, so one has `≥ (1/4-2ε)K`; `K/20` leaves room. For `q = 2`: `≥ (1/2-2ε)K`.
The difficulty is the same for all `q`: that the heavy arcs are aligned after `T` rounds, with obstacles that change (R4).

## 4. The other steps

* **Lemma 1.** `G` is the amalgam of the `H_l` and the free group on the `x_l` along `x_l = h_l`, so the free product of the `H_l`. An element of `⟨h_l⟩` that lies in `H_0` is a power of `h_0`. `𝔅^n ⊂ 𝔅^j`, so `V∖𝔅^j` is open in `V∖𝔅^n`, and `Ω` is as claimed. A neighborhood of `B∖C` lifts to `Ŝ` in one copy, and its ring next to `B` is in `Ω`; so the union is an open embedded copy of `𝕍∖C`. Correct.
* **Lemma 5, twice.** The proof of Lemma 1 uses only: a disk or `V`, disjoint hulls, and hulls inside them. So it holds for `(𝕍, 𝔅^{n-1} ∩ B, 𝔅^{n+1})` with the cover `𝕍'`. The annular covers at a bush of level `n+1` are then `A(𝕍') ⊂ A(𝕍) ⊂ A(V)`, essentially. A nontrivial path in `𝕍'` lifts to a path in `A(𝕍')` between the two circles, and so in `A(V)`; (W3) is used from the cover to the surface, the right direction.
* **Lemma 5, (W3) elsewhere:** parts that do not lift, arcs of the Wave Lemma, leaves lifted by `ι^{sp}`: right direction each time. The local width of level `n-1` in `𝕍` uses Lemma 2, so section 1.
* **Lemma 4.** `𝐟^i : 𝕌^{Tp+i} → 𝕌^{Tp}` exists and is proper; a path to `∂𝕌^{Tp}` has a lift to `∂𝕌^{Tp+i}`. `(ι^{p-i})⁻¹(Y_{Tp+i}) = Y_{Tp+i}`, by the proof of [Br, (1.2)], so the lift by `ι^{p-i}` starts in the copy of `Λ_l`. It leaves every compact set, or it would extend. For `i = 0, …, p-1` every `l` occurs once. `X ≥ pδ₁²K/(6·4^{T+1}) ≥ 2K`: right.
* **Lemma 3, Proposition 6:** right. `n' ≠ 0` as `w_0 < K₁`. `n < m`: `p ≤ b^m`. `C_δ/20 ≥ C+2`, `w_j < 2w_n`.

## 5. What to check first here
Section 1 (the identity `û = ω_i`), section 2 (`Z ≤ |Γ|Z'`), section 3(a). None has a second reader.

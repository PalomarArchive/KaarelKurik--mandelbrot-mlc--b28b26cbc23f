# Referee report: from (AL) to bounded widths at all levels

Texts: `DL-depth.md` (12:33), `DL-waves.md` [W], `DL-bridge.md` [Br], `DL-frame.md` section 2, [KL, 3.1.4] with its proof. No `*-check*` file, `Second-readings.md`, `Chain.md`, `DL-verdict.md`, `PLAN.md` was opened before this was written.

## Verdict

**The implication (AL) ⇒ `w_n < K₁(b)` for all `n`, `c ∈ E_b`, is correct**, given (AL) and the Quasi-Additivity Law of [KL]. Proposition 6 closes, and the order of constants has no circle.

* **One proof is wrong as written:** [W, Lemma 7 (b)], quoted in [Br, 1] and used in step 3 of Theorems A and A′. It uses (W3) in the wrong direction (section 2). The statement is true, and `DL-depth.md`, Lemma 1 with the fourth item of Lemma 5, gives the right proof. So the chain is not affected, but [W] and [Br] read alone are.
* **One inequality is used without proof:** `w_n/2 ≤ W_i(V)` in Lemma 2 of `DL-depth.md`. It is true; proof in 3.1. It is needed for (i) of (AL).
* The other missing steps (section 3) are short.

## 1. The questions

**`C_δ → ∞` with constants depending on `b` only: yes.** `C_δ = 2^{-6b³}/(2δ) - 1`. The factor `1/δ` comes from [W, Lemma 4] alone. The other factor contains `p_3 ≤ b³` and `m ≤ 4b²+4b`, which are periods *relative to level `n-1`*. It does not contain `P_n`, `n`, `j` or `m(b)`: the Wave Lemma is applied in `𝕍'`, the cover for level `n-1`, not in `𝕍`.

**The maximal level: closes.** At the level `n` of Lemma 3, `w_k ≤ K` for `k < n` and `w_{n+1} ≤ λK`. Lemma 5 gives `w_{n-1}+w_j ≥ C_δK/6 > 2K` or `w_{n+1} ≥ C_δK/6 > λK`. Both are excluded.
Order: `b → Δ → λ → δ → (T, δ₁) → p₀ → m → K₁`. `T, δ₁` do not depend on `m`; `K₀` and the constant of [KL] do, and are chosen after it. `p ≤ b^m` takes finitely many values. The two ranges `n ≥ m` (`p ≥ 2^m ≥ p₀ ≥ 100`) and `n < m` (`j = 0`) are those of (AL).

**Nothing called `O_p(1)` or `K(p,…)` depends on `K`.** The constant of [KL] is used with `D = 2^{(T+1)p}`, `ξ = 2/δ₁`: `b, δ, p` only. In [W], [Br] all constants are explicit.

**Surfaces, obstacles, indices: they agree.**

| use | surface | obstacle | one step | check |
|---|---|---|---|---|
| (AL), Lemmas 2, 4 | `𝕍` = cover of `V∖𝔅^j` at `B` | `C = 𝔅^n ∩ B` | `f^{P_j}` | `p = P_n/P_j`; `(i)` from `w_j ≤ K`, `j < n` |
| rectangle, series law | `𝕌^{sp}` over `𝕍` | `(𝐟^{sp})⁻¹(C)` | `f^{P_j}` | `(sp)P_j = sP_n`, same as [Br] |
| waves, crossing | `𝕍'` = cover of `𝕍∖(𝔅^{n-1}∩B)` at `B'` | `T₂, Υ ⊂ B'`; `𝔅^{n+1} ∩ B'` | `f^{P_{n-1}}` | in [W] `p_1 = P_n/P_{n-1}`, `p_2 = P_{n+1}/P_{n-1}`, `p_3 = P_{n+2}/P_{n-1}` |
| vertical width in `𝕍'` | `𝕍'∖B'` | | | `≤ w_{n-1}+w_j` (Lemma 2 for level `n-1` in `𝕍`) |
| crossing width | `𝕍'∖𝔅^{n+1}` | | | `≤ w_{n+1}` (Lemma 1 twice) |

`p` has two meanings: `P_n/P_j` in (AL), `P_n/P_{n-1}` in [W], [Br]. `s₀` is the same number in all texts. **The bound `m = s₀p ≤ 4b²+4b` in [W] is right only for the second meaning**; `DL-depth.md`, Lemma 5, should say so.

## 2. The wrong proof: [W, Lemma 7 (b)]

`ρ : 𝕍 → V` is an immersion of infinite multiplicity. (W3) gives `W(ρ∘Γ) ≤ W(Γ)`. Lemma 7 (b) needs an upper bound for `W(Γ)`, `Γ` in the *cover*, and says "use (W3) and (a)". (W4) does not help, the multiplicity is infinite.
*Right proof.* Lift `γ ∈ Γ` to the annular cover `A` of `𝕍∖𝔅` at the given bush. It joins the inner circle to a point of the outer one over `𝔅`. By `DL-depth.md`, Lemma 1, `A ⊂ A'` = the annular cover of `V∖𝔅^{n+1}`, and points over `𝔅` are on the outer circle of `A'` too. So `W(Γ) ≤ W(A') ≤ w_{n+1}`. That the paths end on `𝔅`, not on `∂𝕍`, is essential; step 3 has this. For *all* paths one gets only `w_{n+1}+w_{n-1}` (Lemma 2).
*To do:* replace the last sentence of the proof in [W], and in [Br, 1] "[W, Lemma 7 (b)] is (1.4) with (1.1)", by a reference to Lemma 1.

## 3. Missing steps

1. **`w_n ≤ 2W_i(V)`** (`DL-depth.md`, Lemma 2, last sentence). Let `f^k(B_0) = B_i`, `0 < k < P_n`, and let `B̂` be the component of `f^{-k}(𝔅^n)` that contains `B_0`; it contains no other bush of level `n`, and `f^k` has degree 2 on it. So the annular cover of `U_k∖f^{-k}(𝔅^n)` at `B̂` has width `2W_i(V)`. The inclusion into `V∖𝔅^n` lifts to a map of degree 1 on the core into the annulus of width `w_n`. By Schwarz `w_n ≤ 2W_i(V)`. ∎
2. **[KL, 3.1.4] with `Z'`** (`DL-depth.md` refers to another note; here is the proof). Let `S → V` be the Galois cover of [KL], group `Γ`. The annular cover of `S∖A` at `A_k` covers that of `V∖⋃B` at `B_k` with degree `d_km_k`, so `W(S∖⋃_{l≠k}A_l, A_k) ≤ d_km_k W'_k`. There are `|Γ|/(d_km_k)` islands over `B_k`. So `Z_S ≤ |Γ|Z'`, without additive constant. With `X_S = |Γ|X` and `Y_S ≥ |Γ|Y/d`, the QA Law gives `Y² ≤ 2d²XZ'`, so `Z' ≤ ξY` gives `Y ≤ 2ξd²X`. ∎ This avoids the disjointness of the projected rectangles in (3.3) of [KL], which I also find not justified there.
3. **Lemma 4.** `(ι^k)⁻¹` is used on `C_l^{(Tp+i)}`, which is not in `B` but in `Y_{Tp+i}`. (1.2) of `AL-proof.md` covers this, (1.2) of [Br] as stated ("closed subsets of `B`") does not. "Identity near `B`" should be "near `Y_k`". Paths lift under `𝐟^i` also through critical values, not uniquely; that is enough. `C_l^{(Tp+i)} → C_κ^{(Tp)}` is onto.
4. **[W], (2.4).** That `T₂ ⊃ P_t` is claimed and not proved. If a removed limb `L` at `x` met `P_t`, then `P_t∖x ⊂ L`; the chain joins `P_t` to `Q_0` and to `α`, and `x` can cut off at most one of them. So `L` contains `α` or meets `B_a`.
5. **[W], `Υ`.** (2.0″) needs vertices in `T₂`. A sector of `g^{-k}(σ)` whose vertex is not in `T₂` does not meet `T₂`, since `T₂` is connected and contains `α`. One sentence.
6. **[W], Lemma 5.** `L`, `R` contain parts of the line `X̃` itself. Say that `λ` meets `E` at most at its ends and that these are not in `X̃`; so the ends of the component found are not over `X`.
7. **`DL-frame.md`, 2.1.** `E_b` is closed: it is the intersection over the levels of finite unions of closed copies, and the root of a copy is in no satellite copy of the next level (`1/4` is in none). Finiteness also gives that nearby `y' ∈ E_b` are in the same copies of levels 1 and 2 as `y`, which "the same `Y` works" uses.

## 4. Step by step

**`DL-depth.md`.** Lemma 1: correct (free products, normal forms). Lemma 2: correct with 3.1; the flux argument is right, since the lifts of a Brownian path to `C_i` end on the inner circle for exactly one starting point of the fibre. Lemma 3: correct; `w_k ≤ K` also for `w_k < K₁`. Lemma 4: correct with 3.2, 3.3; `Y ≥ pδ₁K`, `Z' ≤ 2pK`, `X ≥ pδ₁²K/(4·4^{T+1}) ≥ 3K > K ≥ w_j`. Lemma 5: correct. Proposition 6: correct; all four requirements on `K₁` are used and suffice; (ii) for `n < m`: `2^{Tp}W(V∖B^0) ≤ 2^{Tb^m}·2π ≤ δ₁K`.

**[W].**
* Lemmas 1-4: correct. In Lemma 3, `s* ≤ 3` and the crossing count are right; `Z` is disjoint from *all* its translates, so `Z_a`, `Z_b` are disjoint in `Σ/2^N`.
* (2.0)-(2.8): correct with 3.4, 3.5; (2.7) for all `k` is right.
* Lemma 5, Theorem B, Corollary 6: correct. `K-4 ≤ 2^N W + 12N + 24 + (K-4)/2`. An arc over both `X_a` and `X_b` cannot have its ends in the two sides of `Q_I + j_a`, so it is counted as bad.
* Lemma 7 (a): correct. (b): section 2.
* (6.1)-(6.3): correct. (6.1) needs disjoint leaves: true for a canonical rectangle.
* Section 7: Case 2, `k = ⌈(x+1)/2⌉` gives `x+1 ≤ 2k` and `x ≥ k+1` for `x ≥ 5`. Case 1: `f^m(P_q) = Q_0`, `w_{q-1} ↦ a₀`, `w_q ↦ -a₀` under `g₁^q`, so (2.7) applies; `P_{q±1}`, `P_{2q±1}` are fat for all `q ≥ 2`. Steps 1-3 cover all leaves. The count `8, 4, 2·2^m` is right.

**[Br].** Section 1: correct except for the reference to Lemma 7 (b). Lemma 1: correct, loss `6 ≤ δK`, so `2δ < 1/4` in the series law. Theorem A′: correct; (W3) is used from `𝕌'^m` down to `𝕌^{sp}`, the right direction; the leaves that do not lift cost `2^m w_{n-1}`. Sections 4, 5: replaced by `AL-proof.md` and `DL-depth.md`; section 4 says itself that it is open, and nothing here uses it.

**`DL-frame.md`, section 2.** Correct with 3.7. `w_n ≤ W(Y_n∖K_0) ≤ 2πΔⁿ`; the induction `Y_n ∩ B_i^{[m]} = ∅` is right. So `limsup w_n^{1/n} ≤ Δ(b)`, all that Lemma 3 needs.

## 5. Numbers tested (`tests/referee/middle.py`)

* Exact: (2.1), (2.3), the position of `[-6,6]/2^{s₀}`, `s₀ ≤ 4q+4`, and "the sector before the critical one contains `1/2`" (2.6), for all 45 `r/q`, `q ≤ 12`; (2.8); the turn count of Case 2; `S + 2^{4b²+4b} ≤ 2^{5b³}`, `100·(…) ≤ 2^{6b³}`, additive terms `< S` for `b < 40` (`5424` for `b = 2`); the `3K` in Lemma 4.
* Floating point: Lemma 4 of [W], least `C` allowed by its inequality: `C·100δ ≥ 5.0` for six `δ` between 0.003 and 0.2499; so `1/(100δ)` holds with room. Lemma 3 of [W] in the half plane: the family that bounds `s*` has width `≤ 0.64`, claimed `≤ 3`.

These test numbers, not the topology of section 2 or 7 of [W].

## 6. What was read, what was not

*Read in full, line by line:* `DL-depth.md`; [Br] sections 0-3 and 5; [W] sections 1-7; `DL-frame.md` section 2; [KL] sections 3 to 3.1.4.
*Skimmed:* [W] sections 0, 8-13; [Br] sections 4, 6; `DL-frame.md` 0, 1; [KL] 2.5-2.9 (proof of the QA Law, not verified: quoted as published).
*Not checked:* [DL] itself; `PartB-widths.md`, so "widths ⇒ one point" and `Wr.DLFib b`; the Lean names mentioned in [W, (2.0)]; standard facts on prime ends and on straightening with bounded dilatation. (AL) is taken as given (`AL-check-4.md`).
*Not self-contained:* `DL-depth.md`, section 3 (the form with `Z'`, supplied in 3.2 above), its Lemma 1 (remark only), and [Br, 1] ("Correction") refer to check files; no other step depends on them.
*Least redundancy:* [W] (2.0)-(2.0″), (6.3) and step 2 of Case 1. I found them right, but there is no second proof or machine test of them.

# Check of `W4-blueprint.md`, section 1, and of the statements of `tests/BlueW.lean`

Reader: af3023335605eeae1. Read: `W4-blueprint.md` (all), `BlueW.lean`, `DL-waves.md` sections 1-7, `DL-bridge.md` sections 0-3. Not read: the Lean proofs in `WvA`-`WvC`.

## Verdict

**The new route suffices for [W], Case 1 (steps 1-3), Case 2 and Theorem B, and for [Br], section 3. I found no error.** `Obst`, `WaveSide`, `ObstSide`, `Separ`, `Island`, `Behind` are true as compiled (hand proofs below, complete up to standard facts; nothing of them is compiled). The larger `T` is harmless everywhere. No constant changes.

**One statement is missing** (R1): the integers of the coordinate `c_s` as angles. It is used in both cases and is in none of A-E. **One hypothesis to watch** (R2): `Tree` for `Υ` needs a level `N+3`.

## 1. What is missing or easy to overlook

**R1 (missing, 100-200 lines, a guess).** *Let `E = f^i(K_N) ∩ f^{-sP}(flower)`, `s ≥ 0`. For a word `ω` of `s` digits the rays `2^i h_ω(h₀²(s'))`, `2^i h_ω(h₁²(s))` land in `E`. The arcs `G_ω` of angles from `h_{ω-1}(h₁²(s))` to `h_ω(h₀²(s'))` (for `ω = 0…0`: from `h₁^s(h₁²(s)) - 1`) are disjoint, in the order of the integers `ω`, and are the `2^s` accesses of `E` over the access of the flower at `x_1`.*
`Pos` and `Behind` speak about angles, the rectangle about `c_s ∈ [x₁,x₂]`. This statement connects them; section 1, *Coordinates*, only asserts it.
*Proof.* Let `i = 0`, `g = f^P`. A ray `h_ω(θ)`, `θ ∈ [t,t']`, stays in the closed strip under `g, …, g^s`, and `g^s` maps it to the ray `θ`. So its end is in the closed strip for these times, and then in `K_N`; by `Lv.kf` it is in `K_N`, so in `E`. `E` is connected, since it contains the critical points of `g^s|K_N`; `g^s` has degree `2^s` on it, so there are `2^s` accesses over one. The `2^s` arcs `G_ω` are different, so they are all. Order: `h₀`, `h₁` are increasing with disjoint images. For `i > 0` apply `f^i`, injective on the closed strip. ∎
[num: order and disjointness for `s ≤ 5`, 216 chains, 0 failures]

**R2.** `Tree` has the hypothesis `f^k(c) ≠ y`. For `Υ` this is `y_{N+2}`, and it follows from level `N+3` (`crit_off`), not from `Nst c (N+2)`. In `WdH` this is no problem (`Lvs` has all levels), but W5, W6 must take `Nst c (N+3)` or the hypothesis.

**R3.** `T ⊆ T^{(m)}` for `Υ` needs `n_{N+1} ∣ sP`, so `q ∣ s`. True for `s₀`; `s = 1` is used only with `T₂`. The class condition of `ObstSide` does not contain this, so W6 has to say it.

**R4.** The islands of step 3 are in the bushes of level `N+1` (union of the petals of level `N+2`). `Island` is stated with `Lit c (n (N+2))`: right.

## 2. Does it suffice?

**Theorem B.** Yes. The ends of `κ_a` are not over `X_a`: they are in `T^{(N')}∖Q`, which misses `Rgn(X_a)`, or they are the ends of `γ'`, which are not over `I ⊃ X_a`. `X.2 ≤ Y.1` gives `j_a ≢ j_b`. The complement of a side contains the other side, so `v - u < 1`.

**Case 1.** Let `x_g`, `g = 2q+2`, be the place `w_{2q+1}`.
* *Start:* on the flower, so in `closure (Gs i 1)` (`Obst`), and `j ≥ q-1 ≥ 1`. For `q = 2` this is used with equality; it is right.
* *End:* by R1, `Pos` with `l = s₀-3 ≥ g+q` and `Behind`, `ŷ ∉ Gs i g`. All words with `|c_s| ≤ 7` begin with `s₀-3` equal digits; 7 is needed for the left end of the gap of `-6`. `x_g ∈ E`, as `P_{g-1}` is in `E` for `g ≤ s₀`. The order `a < e < e' < b < a+1` holds with the *same* normalizing integer at all places and for `b`: the difference of a point of `2^i[t,t+δ]` and one of `2^i[t'-δ,t']` is never an integer.
* *Step 1:* if `α̂` misses `S = f^i(P_j)`, then so does `ρ∘α̂`, since `ρ⁻¹(S)` is one copy. Cut the strip over `ℂ∖S` along all lifts of the two rays. By `Separ` the piece with the start projects into `Gs i (j+1)`, and `ŷ` is not there. So one lift separates the ends. Both ends are in `𝒦`, so on no ray, and in `T₂^{(m)}`: the end because `E ⊆ f^{-m}(petals)`. Then `Crossing` with `ObstSide`.
* *Step 2:* `P_{q-1} ⊆ closure (Gs i q)` and `P_{q+1} ∩ Gs i (q+1) = ∅`, by `Obst`. They are in `Υ^{(m)}`: `f^m` maps them to the petals `i` and `i + (q-2)P` (mod `qP`), the thin one is `i + (q-1)P`; then `Fat` and the last clause of `Tree`. The direction in which the path runs does not matter.
* *Step 3:* the islands through `S_q`, `S_{2q}` are in `P_q`, `P_{2q}`, which are disjoint, as `q+1 < 2q`. The path from the last point on the first island to the next island joins different components, so it is nontrivial.
* *Count:* 4·2 fat sides, 2·2 thin sides, one family in step 3. As in [W].

**Case 2** (`x₁ ≥ 5`, `s = 1`). With `Q_0` in place of `B_a`: let `k = ⌈(x+1)/2⌉`, so `c_1(ŷ) ≤ 2k` and `x ≥ k+1`. In real angles (for `i = 0`) the end is before `h₀³(s') + k`, the start is behind `h₁²(s) + k`, and
`h₀³(s') < h₀(s)`, `h₁(s') ≤ h₁²(s)`. So each first ray `X.1 + k` of a side of `Q_0`, for both `ε`, is strictly between them. The other case is the mirror image. The strip over the complement of `B_a` maps to the strip over the complement of `Q_0`, and this respects the halves of a ray that lands on `Q_0`. For `q = 2` equality holds in the second inequality; the first one stays strict. [num]
`ObstSide` with `j = 0`, `s = 1` is allowed (`j < s`), and the class condition is empty.

**[Br], section 3.** `N` = level of the petals of the flower of level `n-1` there; `P = P_n`, `m = sp`, `M = n(N-1)`, `M ∣ P`. Periods in `𝕍`: `n(N+1)/M ≤ b²`, `n(N+2)/M ≤ b³`. `ObstSide` and `Separ` are used for `ρ_m∘α̂`; `S ⊆ Y_m`, as `S ⊆ f^i(K_N)`. Part (i) (paths that leave `𝕌^m`) uses nothing of W4. In a tower with base `J < l` the second cover is over `𝕍`; `ρ⁻¹(S)` is one copy again, by the same argument twice.

## 3. The larger `T`

* `W(V∖T) ≤ W•(F)`: only `T ⊆ B_F` is used. A path from `T` to `∂V` contains one from `B_F`.
* Corollary 6: used are `T ⊆ T^{(m)}`, that `T` is a full continuum with the critical values of `f^m`, and that `f^m(X)` is a side in the *same* `T`. The critical orbit in `E` is in petals, so in `T` (`Tree`, sixth clause).
* More attaching points mean shorter sides. Theorem B bounds `ω` for each side, and `Σ/ℤ` has length 1 for each `T`.
* In step 2 the thin tree may be taken in `E` = the flower, or in `T₂`; both have the properties used.

## 4. The statements

*D0 below:* a full continuum `S ⊆ 𝒦` with two rays separates the rays of the two arcs.
* **`WaveSide`: true.** `Rgn(X)` contains only rays with angles in `X`, so it does not meet the four rays of the strip. Outside the petal `g = f^n` does not map a point of the strip into the petal. So `z`, `g(z)`, `g²(z)` stay in the strip and outside the petal, against `g²(z) ∈ T`.
* **`Obst`: true.** Compact, full (maximum principle for `f^{(j+1)P}`; a bounded component of the complement cannot leave the strip). Connected: the preimage in the place 0 contains the critical point of `f^P`. The flower: all petals at `v` except `Q_0` are in `closure (Gs i 0)`, `Q_0 = P_0` is in `closure (Gs i 1)`. Last clause: only neighbouring places meet.
* **`ObstSide`: true.** `i + (s-j-1)P = l + r·n_k`, and `l ≥ i`, because `P ∣ n_k` and `i < P`. Take `X = h_ε^{j+1}(k_d^r(I_d))`. The region stays in the strips for `(j+1)P`, then `r` times `n_k`, then `l - i` steps; at the end `T` meets the strip `l` only in the petal (class condition), so `z ∈ S`, a contradiction. The bounds for `X` hold with equality for `r = 0`.
* **`Separ`: true**, also for `a`, `b` at the ends of their intervals. For `q = 2`, `k = N+1` the ray `a` can bound `Gs i (j+1)`; then the component is still inside, since it contains only rays with angles in the open interval `(a,b)`.
* **`Island`: true**, for `k`, `m` as stated. No point of the grand orbit of `v` is in a petal of level `N+2`, and the set of petals is invariant; so the island misses the four rays with their ends at all times, and `Lv.kf` for level `N+1` gives the claim.
* **`Behind`: true.** The region misses the rays `e`, `e'` and `x ∈ E`, so it is in one component of their complement, and not in the sector. The sector is open, so the closure misses it too. That `E` is full is not assumed and not needed: bounded components of `Eᶜ` meet no ray.

## 5. Tests

`tests/referee/w4.py`, exact, 216 chains of 2 or 3 levels, independent of `wv*.py` except for the generator of chains: Case 2 (inequalities above), R1 (order), same normalizing integer at 9 places for each `i < min(P,40)`, order in `Behind`, class of the fat neighbours. 0 failures. Not tested: everything that is not a statement on angles.

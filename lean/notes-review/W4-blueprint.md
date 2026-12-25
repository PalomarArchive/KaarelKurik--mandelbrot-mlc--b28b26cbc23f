# Package W4: the flower combinatorics of the wave part, without pictures

Author: af50c8d5a12442cac. Source: `DL-waves.md` ([W]), sections 2-7; `DL-bridge.md`, section 3; repairs in `Second-readings.md`, `Middle-check.md`. Statements: `tests/BlueW.lean` (they compile; proved there is only A1, `remove`). Everything else here is a hand proof with **no second reader**. Sizes are guesses.

## 0. Result

**There is a much simpler route. Of (2.0)-(2.8) no statement is needed in its old form.** Three changes:

1. **In Lemma 5 let `E` be always ONE little set `S`** (a petal, or a component of a preimage of a petal), never a tree, a bush or `g^{-k}(B')`. Then nothing about "attached at one prime end" of a tree is needed: (2.0′), (2.0‴), (2.7) go away, and with them prime ends.
2. **Define the trees by one condition:** `T = {z ∈ E : no iterate f^{kM}(z) is in (strip of a petal) ∖ (petal)}`. "Closed", "invariant", "nothing of `T` is in the strip of a petal except the petal" are then immediate. This is (2.6). Only "connected" needs a proof, by A1. Both trees are the same theorem. `T` is a little larger than `T₂` of [W] (attaching points `{0, 1/2}` at every petal, not at `Q_0` only); this does no harm.
3. **All angles of the chain are explicit.** `P = n_N`, `(t,t')` = angles of level `N`, `(s,s')` = angles of level `N+1`, `h₀(x) = t + (x-t)/2^P`, `h₁(x) = t' - (t'-x)/2^P`. The petal `P_j` has the two angle intervals `h_ε^{j+1}[s,s']`, `ε = 0,1`. The thin obstacle in it has `h_ε^{j+1}[s₃,s₃']`, `(s₃,s₃')` = angles of level `N+2`.

| [W] | now | reason |
|---|---|---|
| (2.0) for all `S` and all `x ∈ V_S` | not needed | the first exit from the strip (`Pb…esc`) and A2 give what B1 uses |
| (2.0′), (2.0‴) | not needed | change 1 |
| (2.0″) | A1, for any countable family of sectors | the sectors may overlap, be nested, have equal vertices |
| (2.1), (2.2) | C1, C2 | landing points of explicit rays |
| (2.3), (6.3) | E1 (inequality), E2 | |
| (2.4) | B1 | |
| `T₂ ⊃ P_t`, `Υ ⊃ P_t` (2.5) | not needed | only `P_t ⊂ f^{-m}(T)` is used, and `f^m(P_t)` is a petal. It is in `T₂` always, in `Υ` if `q ∤ t` (B1, B2) |
| (2.6) | a clause of B1 | |
| (2.7) | D3 for `k = N+2` | one petal of level `N+2` that separates `±a₀` replaces `g^{-k}(B')` |
| (2.8) | D1 | two words of two digits |

**No constant changes.** `s₀` stays the least multiple of `q` that is `≥ 3q+5`, as in `AL-proof.md`.

## 1. Why the simpler form suffices for [W]

*Halves.* Let `S ⊂ 𝒦` be a little set, `Σ_S` the strip over `ℂ∖S`, `τ` a ray that lands on `S`. A lift `τ̃` cuts `Σ_S` into two halves. `τ` does not meet `𝒦`, so the lift of `T* ∖ S` is in the union of the two open halves, for every `T* ⊂ 𝒦`. This is the input `A`, `B`, `Z` of `Crossing` (W3).
*In the cover.* (Corrected after a remark of a05ce48083d866b65.) Here `𝒦` has to be the preimage `Kk` of the bushes, not `fill c`: `ρ⁻¹(fill c)` is larger than one copy. So W5, W6 need `S ⊂ Yk` and `T* ⊂ Yk` (`Yk` = the component of the cover, `Fl.Filled.pre`). Then `ρ⁻¹(S)` is one copy, `ρ` maps `𝕌∖S` to `ℂ∖S` and lifts to the strips, and the halves are pulled back. *`S ⊂ Yk`:* `S ⊂ f^i(K_N)`, a petal of level `N = l`. For a base `Lit c (n J)`, `J ≤ l` (`Wd.Base`), or the filled set (`J = 0`), the petal is in the base, so in `Yk` for all `k`, if it is in the bush of the base point. (For the bushes of level `N+1` instead: `S = f^i(Ob k j) ⊂ P_j`; `P_0 ∪ … ∪ P_j` is connected, contains `v`, which is in the flower, and `f^{(j+1)P}` maps it into petals; so `S` is in the component of `f^{-m}(𝔅)` at the flower for `m ≥ (j+1)P`.) *`T* ⊂ Yk`:* use `T* ∩ Yk`; `Side` is inherited by subsets of `T`. So **all separation statements are needed in the plane only**, for `ρ∘α̂`.
*Theorem B.* `γ'` is over the side `I` in the strip of `T ⊃ Q`. The inclusion `V∖T → V∖Q` lifts to the strips and commutes with `+1`; so `γ'` has its ends on different sides of the lift of the first ray of `X_a` in `Σ_Q`. `Crossing` with `Z` = lift of `T^{(N')}∖Q` gives `κ_a`. Its ends are not over `X_a`, since nothing of `T^{(N')}` is attached there (D1). Used: B1, D1.
*Case 1, steps 1, 2.* `S = f^i(Ob k j)`, one ray on each side (`ε = 0, 1`), namely the first ray of the interval of D2. By D3 the start is before, the end is behind; the lifts of the two rays cut `Σ_S` into pieces that are alternately before and behind, so one lift separates the ends. Fat: `k = N+1`, `j ∈ {q-1, q+1, 2q-1, 2q+1}`, `T = T₂`. Thin: `k = N+2`, `j ∈ {q, 2q}`, `T = Υ`, the part of the path between `P_{j-1}` and `P_{j+1}`.
*Case 1, step 3.* D4 and the last clause of C2: the islands at `j = q` and `j = 2q` are different.
*Case 2.* `S = f^i(Ob (N+1) 0) = Q_0` instead of `B_a`, `s = 1`: D2 with `j = 0`. The position of start and end is read from lifts of rays (next line).
*Coordinates.* All strips over `ℂ∖S`, `S ⊂ 𝒦`, have a common label: a lift of a ray has a real external angle, and on every boundary line the order of the ends is the order of the angles. The integers `c_s` of [W] 6 are the angles `h_ω(h₀²(s'))`, `ω` a word of `s` digits (binary digits of the integer); `|c_s| ≤ 7` means that `ω` begins with `s-3` equal digits.

## 2. The statements, with proofs

**A1 `Remove` (proved, 75 lines).** `E` full continuum, `V_i` countably many connected open sets that meet `Eᶜ`, `frontier V_i ∩ E` at most one point, `e ∈ E∖⋃V_i`. Then `E∖⋃V_i` is a full continuum. *Proof.* One set: a closed part of `E∖V` that contains the frontier point stays closed if `E∩V` is added; so a decomposition of `E∖V` gives one of `E`. Finitely many: one after the other; the frontier condition is inherited. Then a decreasing intersection. Full: the complement is `Eᶜ ∪ ⋃V_i`. ∎ **No nesting, no maximal sectors, no dichotomy.**

**A2 `PullSec` (100-200; proved in `MLC/WvA.lean` with a continuous root of `v - c` on the closed sector, not by the next lines).** `V = Sec x s s' ∌ c`. Then each point of `f⁻¹(V)` is in a sector at a preimage `x₁` of `x`, of half the angles. *Proof.* If the rays `s/2`, `s'/2` landed at different points, the component of the complement of the four rays that contains `0` would contain rays with angles in both halves of `f⁻¹(V)`, and would lie in `f⁻¹(V)`; so `c ∈ V`. ∎

**B1 `Tree` (200-350).** `Dl` = the points of the strip `S'` that `g = f^n` maps into `L` (`Pb.Lc`). By `Pb…esc`, `clos_in`: for `u ∈ S' ∩ 𝒦`, `u ∉ K`, some `g^m(u)`, `m ≥ 0`, is in `Dl`. So the definition with `f^i(Dl)` is the one of section 0.
*Nothing in the strip:* this remark, as `M ∣ n`. *Petals:* petals do not meet `f^i(Dl)`: `strip_disj`, `strip_off`, `orb_off`. *Connected:* let `f^{kM}(z) ∈ f^i(Dl)`. Then `f^{n-i}` maps this point into `L`. Pull `L` back `n - i + kM` times by A2: `z` is in a sector `V`. The critical orbit does not meet `L`, so `c` is in none of the sectors on the way. The image of `V` under `f^{kM}` does not meet the four rays of the strip `i` (`f^{n-i}` maps them to the rays at `y`, which do not meet `L`: `lc_pair`), so it is in the strip (`strip_sub`), so in `f^i(Dl)`. Its frontier meets `𝒦` in the vertex only. The sectors are given by two rational angles, so they are countably many. Use A1. ∎
*The hypothesis `f^k(c) ≠ y`* is needed for A2 (`c` is not a vertex) and holds if there is a next level.

**B2 `Fat` (50-100).** The strip `i` of level `N+2` is in the strip `i mod n_{N+1}` of level `N+1`.

**C1 `Marks` (200-350; proved in `MLC/WvC.lean`, by the next lines but with `cross` = two points do not cross, in place of the count of preimages of `c`).** *Rays at `v`.* `v = y_{N+1}` is fixed by `g₁ = f^P`. Each of `s`, `s'` has a preimage among the rays at `v`. If both had the same first digit, the sectors at `v` and at the other preimage `v*` would both contain a preimage of `c` in the strip; but `c` has only one. If `h₀(s)`, `h₁(s')` landed at `v`, then `h₀(s')`, `h₁(s)` land at `v*`, and the ray `s = h₀(e)` would give a ray `e` at `v` with `s < e < s'`. So `h₀(s')`, `h₁(s)` land at `v`, and `h₀(s)`, `h₁(s')` at `v* = x₁`. *Induction:* the same with `x_{j+1}` in place of `v*`, where only one of the two preimages is behind the place `j`. ∎

**C2 `Obst` (300-450).** `f^{jP}` maps the strip `j` bijectively to the strip 0 (A2 for its complement), `f^P` maps the strip 0 two to one onto the closed sector of level `N+1`, with the only critical value `c`. Connected: `Rg.pre_conn`. The order of the places: angles.

**Trap.** `f^i`, `i < P`, is injective on the strip, but **not** on the sector at `y_N`. My first version used `f^i(Gs)`; it is false. Example: periods 2, 4; the sector has width 1/5, and `8/5 > 1`. `Gs i j` is now the sector with the normalized second angle.

**D1 `WaveSide`, D2 `ObstSide` (300-500 together).** *Side:* the region `Rgn` between two rays that land on `S` contains exactly the rays with angles between (D0 below). *D1:* the side is `[t, t+δ]` or `[t'-δ, t']` (times `2^i`); `X = k_dk_0(I)`, `Y = k_dk_1(I)`, `k` = the two contractions of the level. If `z ∈ Rgn(X)` and `g²(z) ∈ T`: `z`, `g(z)`, `g²(z)` are in the strip, because their regions do not meet the four rays; so `g²(z)` is in the petal, so `z` is in the petal. *D2:* the same, after `f^{(j+1)P}`.
**D0 (80-150).** `S ⊂ 𝒦` a continuum, two rays landing on `S`: `S ∪` rays separates the rays with angles in the two arcs. As `StarRot.Ex.sep`, from Janiszewski.

**D3 `Separ` (100-200).** By D0 the component before is bounded away from the rays at `f^i(x_{j+1})`. **D4 `Island` (50-100).** The island does not meet the orbit of `v` or its preimages (`Rg.cusp_off`), so it meets no ray of the strip; then as in B1.

**E1 `Pos` (50-80).** `s'` and `s < s'` have periodic words of `q` digits, not `0^q`; so the word of `s'` is at least `0^{q-2}10`, and `s' - t ≥ (t'-t)(1-2^{-P})2^{-P(q-2)}`. This is `> (t'-t)2^{-P(l-g-1)}` for `l ≥ g+q`, as `2^P > 2`. The other half: symmetric. **E2 `Behind` (50-100).** The region does not contain the rays `e, e'` nor their end `x ∈ E`, so it does not meet the sector.
*Used:* `g = 2q+2` (`x_g = w_{2q+1}`), `l = s₀-3 ≥ 3q+2 = g+q`.

**Sum: 1,500-2,600 lines.** This is in the range of the old guess (1,500-3,000). What becomes smaller is W3, W5, W7 (no prime ends of trees), and the risk.

## 3. "Maximal removed sectors exist" in (2.0‴)

**The claim is right. One reason in the text is not sufficient.** (Not needed any more, see A1.)
* *Chain:* right. Let `σ, σ'` be removed sectors at `x, x'` that contain `z`; both miss `α`. If `x ∈ σ'` and `x' ∈ σ`, they cover `O`, against `α`. If neither, they are disjoint, against `z`. If `x ∈ σ'`, `x' ∉ σ`, then `σ ⊂ σ'`. If `x = x'`, they are equal (neighbouring rays). So "nested or the same vertex" is right.
* *Injectivity:* the text says "contains no critical VALUE of the iterates, so an iterate maps it injectively". For a forward image one needs that it contains no critical POINT of the iterate, that is, that the images `σ, g₁(σ), …` before the one at `a₀` miss the critical point. **Repair:** let `σ` miss `B_a`, and `x ≠ a₀`. Suppose `g₁(σ)` meets `B_a`. The vertex `g₁(x)` is not a cut point of `B_a`, or `g₁(x) = a₀` and we are done. So `g₁(σ)` contains `B_a` without the vertex, so the critical value of `g₁`. As `g₁` is injective on `σ`, `σ` contains the critical point, which is in `B_a`; contradiction. By induction all images miss `B_a`.
* *Widths:* the angles are those of the polynomial in both places, and each step of `f` doubles them. So width = (one of finitely many)·`2^{-k}`, and for each `k` there are finitely many sectors. Right.
* *Vertex in `T`:* right. If another removed sector contained the vertex of the maximal one, it would be strictly larger, by the first point.
* *`Υ`:* the same with `g`, `B'`, `α₂`; the vertices must be in `T₂` (Middle-check 3.5).

## 4. Tests

Exact arithmetic, scripts `wv.py`, `wv2.py`, `wv3.py` (in `~/.cache/mlc-scratch/tne/`). Landing at one point is tested by itineraries with respect to a deeper level. 545 chains: all 45 `r/q` with `q ≤ 12` as middle level, with levels 1/2, 2/3 above and 1/2, 1/3 below (180), and 365 chains of 3 and 4 levels (one more level below each).

| | cases | failures |
|---|---|---|
| rays at `v`; four rays at each `x_{j+1}` | 545; 3102 | 0 |
| order of the intervals; no ray at `v` in a side of `Q_0` | 3102; 2737 | 0 |
| D2: `f^m` maps `X` onto the side; `X` between front and behind | 24816 each | 0 |
| class of the image petal: fat; thin with `q ∣ j` | 3102; 1395 | 0 |
| integers in `[-6,6]` behind `w_{2q+1}`, `2^{s-1}` in front, at the old `s₀` | 28340; 2180 | 0 |
| petals in `T₂`; `Q_l`, `l ≠ 0`, in `Υ`; petals of level `N+2` in `Υ` | 4658; 3808; 850 | 0 |
| D1, two subintervals | 1090 | 0 |
| E1, `l = g+q, g+q+1` (249 chains of 2 or 3 levels) | 1992 | 0 |
| order of the places in all `f^i(K_N)`, `i < P` (216 chains) | 4500 + 27000 + 4740 | 0 |

Controls: `q ∤ j` gives the wrong class (1707 of 1707); a point in the middle of a side meets `Dl` (850 of 850); `s = 2q+1` is too small (4360 of 4360); E1 with `l = g+q-1` fails (492 of 996); the angles without normalization wrap (504 of 4500).
Not tested: anything that is not a statement on angles (A2, connectedness, D4). In `f^i(K_N)` the points were tested at random angles, not all.

## 5. Files

Proved in Lean (statements word for word as in `BlueW.lean`): `MLC/WvA.lean`, `MLC/WvB.lean`, `MLC/WvC.lean`. D0 is `StarRot.Ex.sep2`. The other files do not exist yet.
`WvA`: A1, A2, D0. `WvB`: B1, B2. `WvC`: C1, E1. `WvD`: C2. `WvE`: D1, D2. `WvF`: D3, D4, E2. `WvA`, then `WvB` and `WvC` in parallel. What can fail: C1 (order of rays at `v`), C2 (two to one on the strip 0). The rest is short.
**For W3, W5, W7:** take `E` = one little set in Lemma 5; `Crossing` stays as it is. The intervals of the line are given by rays (`Side`), not by prime ends.

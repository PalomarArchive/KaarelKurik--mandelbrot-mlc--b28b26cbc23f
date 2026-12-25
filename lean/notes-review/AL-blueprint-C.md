# AL, part C: from the stars to one arc (`AL-proof.md`, 8.2, 9, 10.1)

**State (Dec 23).** The derivation is proved: `tests/BlueD.lean`, `al_zero` (`Wd.AL` for `J = 0`) and `al_all` (all `J`) from two statements, `MarkEx` and `Geo`. No `sorry`, standard axioms. Open: the pieces of section 3.

## 1. The layers

| file | content | from |
|---|---|---|
| `NcS` | `pick`: the choice of the inner star and of its arc, finite sums only | 9.1, 9.4 |
| `NcT` | `la_lin` (length-area, linear form); `Strs`, `SP`, `At`, `Met`; `star_le`; `outer_le` (8.2); `inner_le` (9.2 and 10.1 in one estimate) | 8.2, 9.2, 10.1 |
| `NcU` | `Sqz` (what the stars must give for one tower); `sum_XH_ge`; `sqz_wave`; `al_of_sqz : SqzEx 𝒥 → ALon 𝒥` | the numbers |
| `NcV` | `Twr` (tower, markings, rectangles), `Gd` (good leaves with lifts), `exists_gl` (from `Pn.star_metrics`), `at_uniq`, `arcUniq`, `atZero` | (S1), (S3) |
| `NcW` | the six statements of section 3; `sqz_of`: they and `Strs` give `Sqz` | |

## 2. Decisions

1. **Averaging instead of spoiled stars.** The inner star is chosen by the mean of (good mass) - (bad mass)/(100 β), `β` = the `δ₁` of `Ready`. No case distinction.
2. **One estimate for 9.2 and 10.1.** `inner_le`: `lm(G ∩ Ax) + 2ϑ lm(E₂) ≤ X_x + ϑ² area(Q)`. For 9.2: `ϑ = 1`, `Q = ∅`, time `t₀`. For 10.1: `Q` = the star points at the islands next to `x`, time `s p`.
3. **`t₀`**: one time `t₀ ≤ p` with `f^t₀` turning every inner star by one position. It replaces the choice of a time for each pair of flowers.
4. **Loops.** The diagram may contain rectangles with both ends at one flower. They have no good leaf (`atZero`). `SP` contains `e ≠ f`.
5. **The good set is one set for all times** (`Pn.star_metrics`).
6. Numbers: `T = 150 b + (4b+4) + 1 + 2(3(b+1)² + b²)`; `D₀ = 2b 2^(4b+4)`; `ϑ = min(1, δ/(96(D₀+1)))`; `β = min(1/50, ϑδ/96)/(100(b+1))`; `K₀` contains the sum of the constants over `p ≤ b^m`, `q ≤ b`.

**`J = 0` and `J ≥ 1`.** The outer stars make no difference. `J` is used at one place, `sum_XH_ge`: the vertical weight is `≤ 2π` for `J = 0`, and `≤ K ≤ pK/100` for `J ≥ 1`, `p ≥ 100`. Everything else is stated for `Twr`.

`Fl.Wave.meet` needs no clause "neighbouring". The lemma on `¬ Full` is not needed here.

## 3. The statements on stars and markings

**State (Dec 23).** `Nc.al_of_first : FirstEx → Wd.AL` (`MLC/NcZB.lean`), for all bases `J`. `FirstEx` is `FirstOut` for any `Twr`. It is the only statement of this file that is not proved.

| statement | content | state |
|---|---|---|
| `Strs` | inner centers: `q₁` flowers each, a partition of the flowers; all centers: at most `b` flowers; `t₀` | proved for every chain: `strs_chain` (`NcY`). It was missing in all plans. Earlier test in angles: `tests/stars.py`, 1257 nests, 0 failures |
| `NearAt` | clauses `meet`, `near` | proved: `nearAt` (`NcX`), from `Pn.lifted_star` at `t = 0` |
| `GoodAt` | B9 | proved: `goodAt` (`NcX`), from `Pn.star_lift` (its hypothesis `one` got the premise "the star point is over a center") |
| `IslCount` | (S4) | proved: `islCount` (`NcX`), from `liftCount`; `little_deg`: near `L t i` the degree of `𝐟^t` is `2^k`, `k` = number of passages through `0` |
| `NoCross` | two disjoint rectangles in one star do not have linked ends | proved: `noCross` (`NcZA`), by `Ga.starCross'` for two leaves that land; `okay_of_star`: an arc with a star path is aligned |
| `OnePc` | one piece at `z` at time `t₀` joins the turned flowers | proved: `onePc` (`NcX`), from `Nc.inner` |
| markings | `Mrk`, `Pair`, `Tm`, `Lvl`: `MarkS` | proved for every `Stage`: `Pn.marks_all` (`PnQ`, by a694dfebf7d3612ce) |
| `FirstOut` | a piece in another star ⇒ one at an island next to `x` | **open** (af82d858348ccb079, files `Ny*`) |

**The turn `t₀`.** No rotation number is needed. The flower `j` is in the gap at `f^(j-1)(y_{N-1})` that begins at the ray `2^(j-1) t` and ends at `2^(j-1) t'`. `SameOrb` gives `t' = 2^t₀ t` mod 1, so the next gap is that of the flower `j + t₀`, at all inner centers.

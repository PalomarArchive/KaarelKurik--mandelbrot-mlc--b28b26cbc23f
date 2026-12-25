# Check of the interfaces of the middle part: `MLC/WdH.lean`, section 3, and `Ct.CountGoal` (`MLC/CtF.lean`)

Reader: af3023335605eeae1. Read: the statements in `WdH.lean`, `CtF.lean`, `FlA.lean` and the definitions they use (`Tower`, `Imm`, `Holes`, `Filled`, `Proj`, `Canon`, `Quads`, `Listed`, `Complete`, `Rect`, `Cv`); the proof of `bounded_lvs`. Compared with `AL-proof.md` (statement, 1, 7-10), `AL-average.md` 3, `DL-depth.md` (all), `DL-bridge.md` 0-3.

## Verdict

**I found no false statement and no wrong index. `Growth`, `StageEx`, `AL`, `WaveBd`, `Ct.CountGoal 53` say what the hand proofs prove, and I could not refute one of them.** This is a comparison and a search for counterexamples by reasoning. It proves none of them, and no numerical experiment was made. "Right" below means: given the hand proof cited.

Nothing has to be changed. Four remarks for the producers (R1-R4).

## 1. Remarks

**R1 (`AL`, `J = 0`).** `AL-proof.md` 9.1 uses for `j = 0` that the vertical weight is `≤ 2π`, not only `≤ K`: with `K/2` in place of `π` the estimate says nothing for `p = 2`. `Ready.out` gives only `≤ K`. The producer of `AL` has to get `2π` from `Stage` with `J = 0` (`gr_height`, `sum_XV_le`), as `ready_low` does. The statement is right.

**R2 (measurability).** `Ready.esc`, `CountGoal` and `Wave.most` bound the measure of sets that are not assumed measurable. For an upper bound this is harmless: there is a measurable superset of the same measure. In `Wave.most` the *complement* of `X` is bounded, again the right way round.

**R3 (`Full`).** `¬ Full` is the same as "the maximal lift leaves each compact subset of `U N`", also when the lift exists over all of `(0,1)` but ends in another sheet. *Proof.* A limit point of the lift in `U N` lies over `C 0 (ht)`, so by `Imm.pre` in `C N (ht)`. By `Imm.near` the lift cannot enter and leave a compact shell around `C N (ht)` infinitely often, since the leaf converges to `C 0 (ht)`; so it converges. ∎ This lemma is needed in the count and in the producer of `AL`.

**R4 (constants).** `δ₁` of `WdH` is `δ₁/100` of `AL-proof.md`. `T`, `δ₁` are chosen before `m`, `K₀` after it, as in `DL-depth.md`. Entry A2 of `AL-average-check.md` (`K₁ ≥ 4C/δ₁'`) is taken care of: `kA`.

## 2. `AL`

| | Lean | text |
|---|---|---|
| base | `J = 0`: `K(f)`; `J ≥ 1`: bushes of level `J-1` | `j = 0`: `B^0`; `j = J-1` |
| step, period | `f^{n(J-1)}`, `p·n(J-1) = n l` | `P' = P_j`, `p = P_n/P_j` |
| depth | `J ≤ l` | `j ≤ n-1` |
| restriction | `100 ≤ p ∨ J = 0`, `p ≤ b^m` | the same; `p` is all that `K₀` needs of `m` |
| conclusion | `K/6 ≤ W`, times `p`, `s₀p` | the same |

* *`J = 0` against `J = 1`.* Both have `𝕍 = V`. Only the base is different, and `W(V∖B^0) ≤ W(V∖K(f)) = 2π`. For `J = 1`, `p < 100` nothing is claimed and nothing is used.
* *Small `p`.* `p ≥ 2`, as `J - 1 < l`. For `p = 2`, `J = 0` the horizontal weight is `≥ K/2 - π - 53`, so positive for large `K`.
* *`J = l`.* One inner star, the `L_i` have one common point; `p = n_l/n_{l-1} ≥ 100` is possible only for `b ≥ 100`.
* *Degenerate diagrams.* No horizontal arc: `err` gives `pK/2 ≤ 53p + ∑XV`. This is impossible for `p ≥ 100` or `J = 0` and large `K`. Rectangles of width 0 are excluded by `pos`, double entries by `∃!` in `Complete`.
* *`δ` near 1:* `WaveBd` wants `δ < 1/8`; `bounded_lvs` takes `δ ≤ 1/16`.
* *`b ≤ 1`:* there is no `Lvs`.

## 3. `Fl.Wave` without "neighbouring"

`meet` says that `L 0 e` and `L 0 f` have a common point. Little sets of level `l` in different flowers of level `l-1` are disjoint, so both are in one flower and the point is its centre. So the outer stars are excluded, and `B'` in Lemma 5 exists.

*The class is determined.* In a thin neighbourhood of `L 0 e ∪ L 0 f` only the two flowers `C 0 e`, `C 0 f` are removed (`Little.off`). This is a disk with two holes, and it has one class of *embedded* arcs from one hole to the other, up to turns at the ends, which `Arc` does not see. `Rect.inj` makes the leaves embedded. Without `inj` the class would not be determined.

*Neighbours are not used by the consumer.* [W], 6 and 7 use of the other flower only the boundary line `J̃` where the leaves end: in (6.1), (6.2). The start is described by the access at `x_1` through which one goes from `C_e` to the centre, and this is the same for every other flower at the centre. So `WaveBd` is right in this generality.

*`Lifted`.* The periodic lift has all three properties: the preimage of `C 0 e` in `L t e` is connected, since it contains the critical points; so it is `Isl … t e`. `low`, `far` hold by periodicity of `Pt` and `Pt ∘ T'`.
*`Good`.* With `g.a = u` there is no part `α`; then `γ''` starts at `C t e ⊆ Isl`, which is consistent with `Thr`. The first component of `α` may start at `C t e` instead of a point of the island; `left` allows this.

## 4. `WaveBd`

* `(A/δ - 1)W ≤ max(w_{l-1} + v, w_{l+1})` is Lemma 5 with `A = 2^{-6b³}/2`. `Wat c n l` is the width for the union `Lit c (n (l+1))`, so `w'` belongs to `Lit c (n (l+2))`, the petals of level `l+2`: right.
* *`l = 1`:* `w_0`. *`J = l`:* the local width of level `l-1` in `𝕍` is `v` itself. *`J = 0`:* it is `≤ w_{l-1}`. In all cases `≤ w_{l-1} + v`.
* No bound for `p` is assumed and none is needed: the periods in `𝕍'` are `≤ b, b², b³`.
* `6/δ ≤ W` is for the canonical `W` (`b.wid = W + 2`), as in [Br], Lemma 1.
* All levels exist (`Lvs.ch`), so R2 of `W4-check.md` is satisfied.

## 5. `CountGoal`

It speaks about all towers. I went through `AL-average.md`, 3.2, and noted what is used of the polynomial. It is only this:
* critical values in `C`, covering off the islands, degree 2: `f_crit`, `f_cyc`, `f_cover`, `HasCrit`;
* degree `≤ 2^T` on each island for `Tp` steps. A component that contains `C_i` contains no other `C_{i'}`, because its image is connected and in one `C_k`. It has degree 2 at a step only if it is the primary one at `C_0`, and from then on it stays primary; so at most `T` times;
* lifts by `ι^N`: `Imm`, and R3;
* `W_i ≤ 2K`, `∑XV ≤ K`, `err`, `Quads` for the crossing.

No flower, no level and no lower bound for `W_i` enters. So the generality does no harm. Attempts to refute it:
* *All leaves escape at once* (`U 1` just around `C`): then each `C_i` has width of order `K` to `∂U 1`, by lifting also at time `p`, and pushing forward gives vertical weight of order `pK` (heuristic, as in the older proof with [KL]). This contradicts `∑XV ≤ K` for large `p`. So the hypothesis `A₀ ≤ p` is essential, and it is there.
* *`T = 0`:* each leaf is `Full` (`h_start`, `h_end`). *`δ ≥ 1`:* trivial, since `inc` gives `∑XH ≤ pK`.
* *Maps of degree 1:* excluded by `HasCrit`.
* *`XH a = 0`:* no mass. *Two rectangles of one class:* still disjoint, by `Rects`.
* `A₀` depends on `T`, `δ`, `Ce` only: this is Lemma 4′.

## 6. `Growth`, `StageEx`, `bounded_lvs`

* `Growth`: `Δ` depends on `b` only and the factor is `2π`; as in `DL-frame.md`, 2. `l = 0`: `w_0 ≤ 2π`, with `h = 1/2π` for `{0 < G < 1}`.
* `StageEx`: `f^{n(J-1)}` has critical points outside the flower of 0, but they are in other components of `f^{-n(J-1)}(𝔅)`; so `f_crit` is right for the cover. `li`: `L k i ⊆ Y k`, since `J ≤ l`.
* `bounded_lvs` is compiled. Its hypotheses are met as in Proposition 6: `l ≥ m` with `J - 1 = l - m`, `p ≥ 2^m`; `l < m` with `J = 0` and the bound `2π·2^{Tp}`.

## 7. What this check does not cover

The hand proofs behind the statements were not read again here. `Stage` with `J ≥ 1` and the conclusion of `AL` have no compiled instance; `Stage` and `Ready` with `J = 0` and `Wave` have one (`stage_model`, `ready_low`, `Fl.wave_model`).

# A priori bounds for quadratic polynomials of every bounded type

24 December 2026. **The result is now proved in Lean: `MLC.Mx.thmA : MLC.Mx.ThmA`** (`MLC/MxTC.lean`; statement in `MLC/MxA.lean`), [DL, Theorem A] for quadratic polynomials, with one modulus for each bound `b`, at all levels. No hypotheses; axioms `propext, Classical.choice, Quot.sound`. Section 5 says which step is which theorem. Not covered: general quadratic-like maps ("beau"), which [DL] claims too.

`E'_b` = parameters in `M`, infinitely renormalizable, relative periods `≤ b`, any types. `E'_b` is compact, contains no root of a copy, and renormalization maps it into itself.

## 1. Reduction to one satellite run that starts at the polynomial

**(P) Primitive levels.** If level `k` is primitive, `f_c^{P_k}` has a ql restriction with modulus `≥ μ₀`, `μ₀` absolute ([Jas26a, Theorem 1.3]).
**(T) Transfer.** Let `f_c^{P_k}` have a ql restriction with modulus `≥ μ`, `d = c_k ∈ E'_b` its straightening. If `f_d^s` has a ql restriction `X → Y` around `0` with modulus `≥ ν`, then `f_c^{sP_k}` has one with modulus `≥ ν'(μ, ν)`: restrict so that `Y ⊂ {G_d < 1}`, and pull back by the hybrid conjugacy, whose dilatation depends on `μ` only. (Choose the straightening so that its image contains `{G_d < 1}`. After the restriction the modulus is `≥ 1/(1/ν + 4π)`: a path from `X'` to `∂Y'` crosses `Y∖X` or `{1/2 ≤ G < 1}`.)
**(C) One step.** There is `ν₁(b)` such that for all `d ∈ E'_b` the first renormalization of `f_d` has a ql restriction with modulus `≥ ν₁(b)`: it exists for each `d` and persists near `d`, as `d` is not a root; `E'_b` is compact.
**(C) and (T): a bound at level `k` gives one at level `k+1`.** The constant gets worse, so this may be used a bounded number of times only.

Let `k` be a level of `c`, and `k₀` the last primitive level `≤ k` (`0` if there is none). By (P) and (T) it is enough to treat `d = c_{k₀}` and its level `k - k₀`; all levels `1, …, k-k₀` of `d` are satellite. So:

> **Theorem R.** There is `ν(b) > 0`: if `d ∈ E'_b` has satellite levels `1, …, N` (`N ≤ ∞`) and, if `N < ∞`, a primitive level `N+1`, then for every finite `l ≤ N` the map `f_d^{P_l}` has a ql restriction with modulus `≥ ν(b)`.

For `l = 1` this is (C). For `l = N < ∞` it follows from `l = N-1` by (C), (T). **So `2 ≤ l ≤ N-1` is left, and then the bushes of the levels `l-1` and `l` are flowers.**

## 2. Widths in a finite run

`w_l` = width of `V∖𝔅^l` at the bush of `0`, for `0 ≤ l ≤ N-1`; all these bushes are flowers (level `l+1` is satellite). Put `w_N` := width of `V∖𝕶^{N+1}` at `K_0^{N+1}`: **the little Julia sets of the primitive level `N+1`**, not the bush of level `N`. By [Jas26a], `w_N ≤ 3.1/c₀`.

> **Proposition W.** `w_l ≤ K₁(b)` for `0 ≤ l ≤ N-1`.

*Proof.* As Proposition 6 of `DL-depth.md`, with the maximum of `w_lλ^{-l}` over the finite set of the `l ≤ N-1` with `w_l ≥ K₁` (over all `l` it could be at `l = 0` with `w_0 < K₁`, and nothing would follow). (So the growth estimate is not needed for `N < ∞`. For `N = ∞` all levels are satellite: this is `boundedWidths`, in Lean.)
Let `K₁ > max(2π, 3.1/c₀)`, and larger than the constants of Proposition 6, `K = w_l ≥ K₁`, `l` the maximum. `l ≥ 1`. (AL) uses the levels `≤ l+1 ≤ N` only, all satellite. It gives the rectangle `R`, `W(R) ≥ K/6`. The wave bound (section 3) gives `C_δ W(R) ≤ max(w_{l-1} + w_j, w_{l+1})`.
`w_{l-1}, w_j ≤ K`; `w_{l+1} ≤ λK` if `l+1 ≤ N-1`; `w_{l+1} = w_N ≤ K₁ ≤ K` if `l = N-1`. Contradiction for `δ` small. ∎

## 3. The wave bound at `l = N-1`

[W] = `DL-waves.md`. Its proof uses the levels `l, l+1, l+2`. For `l ≤ N-2` they are satellite. Let `l = N-1`: `l+1 = N` is satellite, `l+2 = N+1` is primitive. In the notation of [W]: `K_a`, `Q_j` as before; `Q'_0, …, Q'_{q'-1} ⊂ Q_0` are now **disjoint**, `q' ≥ 3`; `0 ∈ Q'_0`.
*Unchanged:* Case 2; Case 1, step 1 (fat tree `T₂`, sides of level `l+1`). They do not use level `l+2`.

**(3.1) The thin tree.** Use the definition that is in Lean (`Wv.Tre`): `Υ` = the points of `B_F` whose `f^{P_{l+1}}`-orbit never meets one of the sets `f^i(Dl)`, `i ≡ i₀` mod `P_{l+1}` (**the strips in one petal only**; with all `i` every `P_t` would be thin), `Dl` = the part of the strip of `Q'_1` that the return map sends out of the strip through its far end `y'`. It is made from the characteristic rays of level `l+2`, whatever its type. That it is a full continuum is `Remove` + `PullSec` (`W4-blueprint.md`, A1, A2, B1): no nesting of sectors, no maximal ones.
(With the definition in [W] 2 by limbs, the proof of (2.0‴) breaks here: the images of a removed limb can contain `0` without the critical value, since the `Q'_j` are disjoint.)

**(3.2) Attaching points.** *The points `Q'_i`, `i ≠ j`, and `±a₀` lie in no strip of a `Q'_j`; so everything in `Υ∖Q'_j` is attached to `Q'_j` at the angles `0`, `1/2`.*
*Proof.* `Π = {Q'_i} ∪ {a₀, -a₀}` is mapped by `g = f^{P_{l+1}}` into `Π∖{-a₀}`. Let `S` be the sector behind `y = β(Q'_1)`, bounded by the characteristic rays. `a₀ ∉ S`: the angle `0` is not in the characteristic interval of the straightened map `g|Q_0`. `Q'_i ∩ S = ∅` for `i ≢ 1`: else `Q'_i`, connected and without `y`, would lie in `S`, and with it `β(Q'_i)`, a point of the orbit of `y`.
Let `x ∈ Π∖Q'_j` lie in the open strip of `Q'_j`, `1 ≤ j ≤ q'` (`Q'_{q'} = Q'_0`). `g^{q'-j+1}` maps this strip into `S`, and at least one step is made, so the image of `x` is `a₀` or in a `Q'_i`, `i ≢ 1`. Contradiction. ∎
(`-a₀` may lie in `S`; for `j = 1` one makes `q'` steps, so this does no harm. That nothing else of `Υ` is in a strip is the definition of `Υ`; (3.2) gives `±a₀ ∈ Υ`.)
*Also needed:* `P_t ⊂ Υ^{(m)}` for `q ∤ t`. Each strip of level `l+2` lies in the strip of level `l+1` with index mod `P_{l+1}`; by (3.2) the rays at `±a₀` do not enter it.
*Test:* `mixed/short/attach.py`, exact: all 440 primitive centres of period `≤ 9`, no failure; with the point `1/4` added as a control, 60 failures. It tests the angles in the straightened plane, not `Υ` or (3.3). The reader tested 540 nests satellite∗satellite∗primitive in the original angles (inclusion of the strips, petals, `±a₀`): no failure.
So the sides are `(0,1)`, `(0,1/2)`, `(1/2,1)` as for flowers, (2.8) holds with `x ↦ 4x`, and **the Wave Lemma ([W], Theorem B) holds for `Υ` with the same constants**.

**(3.3) Thin obstacles.** `E_q` := the component of `f^{-m}(𝕶^{l+2})` in `P_q` over `Q'_0` under `g₁^q : P_q → Q_0`. It is a copy of `Q'_0` itself: `f^{-1}(Q'_1) = Q'_0` is connected. By (3.2) and the symmetry `z ↦ -z` of `Q'_0`, the points `a₀`, `-a₀` are attached to `Q'_0` at angles that differ by `1/2`. This is (2.7).
**(3.4) Crossing.** A path between two components of `f^{-m}(𝕶^{l+2})`, nontrivial, is mapped by the covering `f^m : U^m∖f^{-m}(𝕶^{l+2}) → V∖𝕶^{l+2}` to a nontrivial path from some `Q'` to `𝕶^{l+2}`. These have width `≤` the local width at `Q'`, so `≤ w_N`. This is step 3 of [W] 7 with `w_* = w_N`. ∎

## 4. From widths to quadratic-like restrictions

For `2 ≤ l ≤ N-1`: `DL-frame.md`, Theorem 3, with `k = l-1`. The bushes of the levels `k` and `k+1` are flowers, so it is needed only in the form in which it is written; `c ∈ E_b` is used there in 3.1(b), (d) only. For the uniform statement (II) in 3.1(b) use the compact set of the `y ∈ E'_b` whose levels 1 and 2 are satellite; `c_k` is in it. Together with section 1 this proves Theorem R, and Theorem A for polynomials.

**Now in Lean by another argument (table, L4).** Before that it was the least checked part of the whole chain: hand proof, one reader, seven additions (A1-A7 of `DL-frame-check.md`) that are not worked into the text. The proof of MLC in Lean goes from widths to rigidity without it.

## 5. What is needed in Lean

| | statement | state |
|---|---|---|
| L1 | the levels of a mixed parameter: satellite up to `L`, then of any type | **done**: `Wd.Lvm`, `Wd.exists_lvm` (`MxC`, `MxD`) |
| L2 | wave bound at `l = N-1` (and `l = N-2`, where level `l+3` is primitive) | **done**: `Rg.Nsw`, `Mx.Blk`, `waveBd` for `Wd.Lvm` |
| L3 | Proposition W, for every bounded type | **done**: `Wd.bounded_run` (`MxF`), `Mx.wid_run` (`MxH`) |
| L4 | widths ⇒ quadratic-like restriction (`DL-frame.md`, Theorem 3) | **done** for a level whose next level is also satellite: `Mx.ql_sat` (`MxT`-`MxZA`), argument in `DL-ql-short.md` |
| L5 | (P): an absolute modulus at all primitive levels | **done**: `Mx.prim_ql` (`MxI`), and with it `Mx.thmAPrim`, [DL, Theorem A] for all-primitive type |
| L6 | (T), (C), compactness of `E'_b`, assembly | **done**: (T) `Mx.cpy_unif`, `Mx.tr`, `Mx.tr_unif` (`MxTA`-`MxTC`); (C) `Mx.one_step`; compactness `Wd.ca_cpt` (`WdK`); one satellite run `Mx.run_ql`; `Mx.thmA` |
| | the hypothesis can be met | `Mx.exists_feig`: every sequence of relative types with periods `≤ b` belongs to a parameter; `Mx.exists_feig_sat`: one of all-satellite type (`MxTD`) |

"Done" = proved in Lean without hypotheses; `#print axioms` gives `propext, Classical.choice, Quot.sound`. The files are `MLC/Mx*.lean`.


# Hostile reading of `PartB-widths.md` (Theorem B': bounded widths at all levels for `c`, `c'` give a contradiction)

Reader: the author of `PartB-proof-2.md` (= [B2]). By hand, one reading, nothing in Lean. Read: `PartB-widths.md` (all), `DL-frame.md` 0-3.1, [B2]. [DL] was not opened.

## Verdict

**Theorem B' holds, after repairs.** One auxiliary statement, **4.1, is false as stated**, and 4.2, Lemma L (for fixed ends) and 5(a) rest on it. The repair (section 2 below) does not use 4.1; it is mine and has no second reader. Three smaller places need a sentence or a different argument (3.7, 4.2(1)-(2), 5(a)). The contraction factor `θ` is used in one place only, and there correctly.
The theorem stays conditional: its hypothesis `W` is open (`ClaimA-check.md`, R4).

| place | result |
|---|---|
| 2, 2(a), 2(b) | holds |
| 2(c), also `r + P_n > P_{n+1}` | holds, section 3 |
| 3.1-3.5 | holds |
| 3.6 core, `γ_X` short | holds; `D^X` need not contain `X` or `α_X`, section 4 |
| 3.7 contraction | holds with one addition (which component of the preimage), section 4 |
| **4.1** | **false**, section 1 |
| 4.2, Lemma L | statement holds in the form of section 2; step (1) correct; step (2) is needed only for the collar of `γ_X` |
| 5(a) | holds with a changed order of the steps, section 5 |
| 5(b), 5(c) | holds |
| what is taken from [B2] (1.2, 2.4, 4.1, 4.2, 5.1, 5.2, 6.2, 7) | no bounds and no straightening hidden there |

## 1. 4.1 is false

*Example.* `Z` = the closed unit disk, `Z̃ = Z ∪` an arc that starts at `1` and winds `m` times around `Z`, going outwards. Let `p = -1`. The radial arc to `p` for `Z` is a segment. The radial arc for `Z̃` has to come in through the channel between the windings: it makes about `m` rounds.
*The error in the proof:* `Im F` is not monotone on the boundary. `F` maps the half plane onto the half plane minus the hairs `Z̃∖Z`; along a hair `Im F` goes up and comes back.
For `Z = X`, `Z̃ = X̃` one needs only "at most `C` rounds". I do not know a direct proof: the limbs `X̃∖X` could wind around `X`, and `X` around them, like the two arms of a spiral. That they do not is a consequence of the bounds on arcs, not an input for them.

## 2. Repair: free ends first, rounds afterwards

**Step 1: free ends.** Consider the two families with the far end *free*: `δ_r` from `α_X` to `Y`, the end sliding on `Y`; `κ_a` from `α_X`, in the access `a`, to the outer boundary curve of the core, the end sliding there. These are cycles of `q` classes, and **the class `i` is exactly the `h`-lift of the class `i+1`**: for `δ` by 2(c), as the turn around `Y` slides away; for `κ` since `h` maps the access `a` to the next one. If `Y` contains the critical point, a lift ends on `Ỹ`; a curve around `Ỹ` is homotopic to one around `Y` in `S`, so the free class is well defined. Nothing about radial arcs is used.
Lemma L for free ends: section 4. Result: each free class contains an arc of length `≤ C` near the core.

**Step 2: markings.** The point `m_X` does not have to be on a radial arc. *Any* point of `∂X⟨s⟩` will do, with a class `κ^X` of arcs from `m_X` to `α_X` in the marked access: in [B2, 6.2] the ring map only has to send marking to marking, and [B2, 5.1] only sees the class of the whole path. So choose `m_X` and `κ^X` (fixed ends) of length `≤ C`, by step 1; for `c` and `c'` separately. `κ_a^X`, for the other accesses, := the arc obtained from `κ^X` by the true turn (less than one round) at `α_X`. It is also bounded: it is disjoint from `κ^X`, and it differs from a bounded arc of the same free class by a number `t` of rounds; two bounded arcs meet `≤ C` times, `t` rounds add `≥ |t| - 1` intersections; so `|t| ≤ C`.

**Step 3: rounds.** Let `r_j` be the number of rounds about `Y_j` by which the true arc `δ` (arriving at `α_{Y_j}` in the marked access) differs from (bounded free arc)·(`κ^{Y_j}` run to `α_{Y_j}`). Lift by `h`: bounded arcs go to bounded arcs, also the `κ^{Y_{j+1}}`, since lifts do not increase the length in `S_{n+2}` either. Two arcs of length `≤ C` with the same ends that differ by `k` rounds have `|k| ≤ e^C`. A round lifts to a round, or to half a round if `Y_j` contains the critical point. With 2(c)
  `|r_j| ≤ λ_j |r_{j+1}| + C`, `λ_j = 1/2` once in the cycle, `1` otherwise. So `|r_j| ≤ C`. ∎
Together: *the true arcs from `m_X` to `m_Y` have length `≤ C`*, which is what section 5 needs.

## 3. 2(c)

Correct. Written out: `F = f^{P_{n+1}-r+1}`, `F(α_X) = y`, `h = f^{r'-1}∘F` near `X`. The `h`-lift `ξ` of `δ_{r'}` has `F(ξ) = δ_1`, and `F(δ_r) = g(δ_1)`. Both are `F`-lifts from `α_X`, so the homotopy `g(δ_1) ≃ δ_1·(turn)` in `S` lifts. `2^{P_{n+1}}` maps `I_i` monotonically onto `[t,t']`, so `g(δ_1)` runs through angles of `[t,t']` once, from the same end as `δ_1`; hence less than one round. The lifted turn is less than half a round about `Ỹ`, so less than one round about `Y`.

## 4. 3.6, 3.7 and Lemma L

* **`D^X`.** `X` is not removed from `S_{n+1}`, only the `Y_j` are. So `γ_X` may cut through `X`, and `α_X` may lie outside `D^X`, at distance `≤ C` (it has a path of length `≤ C` to `∂X⟨s₁/2⟩`, by 3.4 in the limit). Use the `C`-neighbourhood of `D^X`: neighbourhoods of convex sets are convex. Where a disk is needed use `U_X` := `D^X ∪ X⟨s₁⟩` with its holes filled. The two disks have homotopic boundaries in `S`, so no hole contains a bush, and the bushes in `U_X` are the `Y_j`.
* **3.7.** "First lift a path to `X⟨s₁⟩`" could end in another component of `h⁻¹(X⟨s₁⟩)`, far from `X`. It does not: let `Ũ` be the component of `h⁻¹(U_X)` that contains `X`. `U_X` contains one critical value of `h`, so `Ũ → U_X` has degree 2, as `E_X → X⟨s₁⟩`. So over `X⟨s₁⟩` the points of `Ũ` are those of `E_X`. The lifts in question start at `α_X` and project into `U_X`, so they are in `Ũ`. Lift paths to `X⟨s₁/2⟩`, to stay away from `∂E_X`.
* **Where `θ` is used.** Only in step (1), and there for the part of `g_{i+1}` in the core, which is what 3.7 gives. In funnels and collars only "does not increase" is used. (An earlier version of this line spoke of an error in [F, 3.3-3.5]. The author has withdrawn that gap: a geodesic does not come back from a funnel. I have not re-read [F, 3.3-3.6].)
* **Step (1)** is correct. The sum over the cycle needs that the `|g_i|` are finite. So with free ends, `g_i` := the shortest arc of the class from `α_X` to the *curve* `∂Y_j⟨ε⟩`, `ε = 1/C` (for `κ`: to the outer boundary curve of the core), not to `Y_j` itself, which is at infinite distance. The lift of the curve at `Y_{j+1}` is a curve around `Y_j` (or `Ỹ_j`) at a distance `≥ 1/C` from all bushes, by 3.2, so it is within `C` of the curve at `Y_j`: that is the `+C`.
* **Step (2) is simpler than written.** A geodesic that starts in the core side and crosses `γ_j` does not come back, so there are no excursions in funnels. Winding around `Y_j` happens along `γ_j`; it costs length *in the core*, linear in the number of rounds, since `|γ_j| ≥ 1/C`. ("Costs only `2 log m`" is wrong for them.) So step (1) already bounds it; let the core contain the funnels down to the bounded depth of `α_X`.
  What remains is the collar of `γ_X`, if `γ_X` is short: there a winding `m` can cost only `2 log m`. A round lifts to half a round, for every `i`. *Tightening:* let `ε = |γ_X|`; the collar has width about `log(1/ε)`; projection to `γ̃_X` contracts by `≤ Cε` outside the lifted collar, and another lifted collar has a projection of length `≤ Cε`. So everything outside changes the winding by `≤ C` *rounds*, uniformly in `ε`. This is the point that has to be said, as `C` in length would not be enough. There are `≤ C` excursions by step (1). So `W(i) ≤ ½W(i+1) + C`, and `W ≤ C`. ∎
* **3.6, `γ_X` short:** the diameter of the core is `≤ C`: `≤ b+1` boundary curves, area `≤ 2πb`, no short geodesics except `γ_X`, whose collar is removed. `α_X` is not deep in the collar: `X` is connected, so it would cross an annulus of large modulus around the `Y_j`; but `diam X = 1` and `⋃Y_j` has diameter `≥ 1/C`.

## 5. 5(a)

* "`D^Y ⊂ D^X` (geodesics of one surface)" is not justified: in Lemma L `D^X` belongs to `S_{n+1}` and `D^Y` to `S_{n+2}`. It is not needed. *Instead:* the part of the path near `Y` is in `U_Y`, which contains no bushes except those in `Y`. Push it radially, in the coordinate `R_Y`, into `Y⟨ε⟩`, with `ε = 1/C` so small that `Y⟨ε⟩ ⊂ X⟨s/2⟩`; this exists by Grötzsch, as `mod(X⟨s/2⟩∖Y) ≥ mod(X⟨s/2⟩∖X)`. Lengths change by a factor `≤ C`. Do this for all intermediate `Y`, the deepest first; then push from `U_X` into `X⟨s⟩` with `R_X`.
* With that the step "into the piece" is correct: `U_X` contains no point of `A` outside `X`.
* 5(b): correct. The limit of `X_k` may enclose a region; this has no effect, since `Π_X` depends only on the curves `∂X⟨s⟩`, `∂Z⟨2s⟩`, and these converge. The markings converge after passing to a subsequence, as in the note.

## 6. Remarks

1. The simplification for [B2] is right: true rays for the arcs and bushes for the bouquets make 4.3-4.6 there unnecessary for the topology.
2. The missing condition in [B2, 4.7] (`Q⁺_X ⊂ V`) is added there.
3. What to check first here: section 2, step 2 (the bounded `κ_a^X`) and step 3 (rounds at the critical `Y_j`).

## 7. After the second version of `PartB-widths.md`

The section numbers above refer to the first version. The author has checked section 2 (steps 2, 3) as second reader and worked it in as sections 4.1-4.5.
**New argument in 4.3 there (change of access), read by me: holds.** The loop from `κ^X` and `β` is `x(xy)^t`, with `xy` the curve around `X`; `t` turns along a boundary curve and then a loop that is not a power of it give `≥ |t| - 2` self-intersections, for both signs of `t`. A loop of length `≤ C` near the core has `≤ C` of them, also if `γ_X` is short: with length `≤ C` it reaches only a bounded depth of the collar, where a round still has length `≥ 1/C`. This replaces my count in step 2, which did not treat homotopies over `α_X` (this point is not removed from `S`).

# Referee report: Part B (`BddW` ⇒ `PartB'` ⇒ `Wr.DLFib b`)

Read: `PartB-widths.md` (11:33) = [W], `PartB-blueprint.md` (12:03) = [BP], `PartB-proof-2.md` (11:30) = [B2]. The check files, `Chain.md`, `PLAN.md` etc. were not opened.

## Verdict

**The mathematical argument is right: bounded widths for `c` and `c'` give `c = c'`, with constants that do not depend on the level.**
**The packages as compiled do not yet give it: `PieceQc` (B11, [BP, 6]) is false as stated, and `Radial` (B12, [BP, 9]) is too weak for its use.** Both have short repairs that keep the proof.
**[BP, 2] and [BP, 7] (B4, being written in Lean): no error found.** I therefore sent no urgent message.

| | place | kind | repair |
|---|---|---|---|
| E1 | `PieceQc` / `Pie`, [BP, 6] | **false statement**, explicit counterexample | one more field in `Pie` |
| E2 | `Radial`, [BP, 9]; used in 8.6 (3)-(5) | **too weak**: does not see the number of full turns, and has no isotopy | state it with the angle function |
| E3 | 8.6, radius (P1) and isotopy (P2) | wrong as written; the repairs are **not** in the 12:03 text | below; they fit |
| M1 | B14, the outer region | missing step, in no package | below |
| M2 | B6, heights `≥ 1/(2K)` in `D` | not proved; my proof gives `1/(4K)` | below |
| M3 | [BP, 2], "large ring not needed" | uses an upper bound for a ring that is not among 7.1-7.3 | below |
| M4 | [W, 4.4], pairs `D₁ ≠ D₂` | no compiled statement | below |

## E1. `PieceQc` is false

`Pie` asks that `O ∖ ⋃ φ_i{1/r<|w|<1}` is compact. It does not ask that the inner end `|w| → 1/r` of a collar leaves `O`. So a hole may be *filled*: `O` may contain the inside of the collar. Then `H = φ'∘φ⁻¹` is prescribed on the boundary of the filled hole, and that boundary can degenerate.

*Counterexample.* `k = 1`, `r = 2`, `O = O' = ball 0 2`, `φ_0 = φ'_0 = 1/w`, `φ_1(w) = 0.21·(w + t/w)` with `t ↑ 1/4`, `φ'_1(w) = w/4`.
* All fields of `Pie` hold for `t` near `1/4`: `φ_1` is injective, since `φ_1(w) = φ_1(w')` needs `w = w'` or `ww' = t`, and `|ww'| > 1/4 > t`; the images lie in `|z| < 1/2`, the image of `φ_0` in `|z| > 1/2`; the diameters of the unit circles' images are `0.525`, `0.5`, `2`, all `≥ 1/2`; the set in `cpt` is a closed ball minus an open ring.
* `O` is a disk, so `p` is injective, `u_1`, `v_1` are single points in a fixed compact part, and `T 0 = 0`, `T u_1 = v_1` hold for every `H` that is right on the collars.
* Some `H` exists for each `t`: on the filled hole take the inverse of the linear map `w ↦ 0.21(w + 4t w̄)`, which has the right values on `|w| = 1/2`.
* No common `K₁`: the hole is an ellipse with half axes `a = 0.21(1/2+2t)`, `b = 0.21(1/2-2t) → 0`. The arcs `|arg w| < π/4` and the opposite one bound a quadrilateral of modulus 1 in the round disk; in the ellipse its width is `≤ πab/(√2a)² = πb/2a`. So every `H` has `K ≥ 2a/(πb) → ∞`. Numbers in `tests/referee/pie.py`: `t = 0.2499` gives `K ≥ 3182`.

*Repair.* Add to `Pie`: `ends : ∀ C ⊆ O, IsCompact C → ∃ s > 1/r, ∀ i w, 1/r < ‖w‖ → ‖w‖ < s → φ i w ∉ C`. It holds for the real pieces, since `O = {|χ_i| > 1/r}`. With it the compactness proof of [W, 5(b)] works: the `φ_i` are normal families, limits are injective by `big`, disjoint by Hurwitz, the curves `|w| = 1` converge smoothly, `p`, `u_i`, `v_i` converge, and the maps are changed only between the curves.

## E2. `Radial` loses the number of turns

8.6 (4), (5) need the turn by a *given real number* `t`. The conclusion of `Radial` is `T w = εe^{it}w` inside, `id` outside, and "some `s` with `|s| ≤ |t|`" between. For `t ≥ 0` a map for `t` satisfies it for `t + 2π` too: `e^{it}` is the same and `|s| ≤ t ≤ t + 2π`. So the class of `T_i(τ)` is not determined by the statement, and that class is all it is used for. Also (3) and (4) use a continuous family, and `Radial` gives one map for each parameter.
*Repair.* State the formula: there are continuous `m, s : ℝ → ℝ`, `m` increasing, with `T w = m(|w|)·e^{i s(|w|)}·w/|w|`, `m(u) = εu` and `s(u) = t` for `u ≤ ρ`, `m(u) = u` and `s(u) = 0` for `u ≥ r`, jointly continuous in `(ε, t)`. The proof (piecewise linear in `log w`) gives this.

## E3. The two repairs P1, P2 of 8.6

A search of the 12:03 text finds neither. I found both points while reading, and I state what is needed.
* **P1, radius.** With `D_i = {|χ_i| < r}` and `1 < ρ < r` the proof makes `H` equal to `w ↦ w` only for `|w| ≤ ρ`. `Mp` wants it on the whole collar, up to `r`. Take `r_P > r` with `{|χ_i| < r_P}` still disjoint, `D_i := {|χ_i| < r_P}`, and `ρ := r`. There is room, since `s ≤ s₁/3`. The constant may depend on `r_P`, as nothing in 8.6 is uniform. In 8.7 the chart must be `R/(1+2s)` down to `|w| = 1/r`; so `Chart` is used after a scaling, with its `ρ` below `(1+2s)/r`. This fits.
* **P2, isotopy.** "Let `ε` go from 1 down" does not start at `F₁`: at `ε = 1` the map `Sq'` has the factor `|l_i|`, not 1. Use `Sq'_{ε'}⁻¹∘F₁∘Sq_ε` with independent `(ε, ε')`, from `(1,1)` to `(ε, |l_i|ε)`. All these maps fix the values at the `a_i`, and `o` stays in `D'_0`, since `Sq` moves `o` towards `∞` and `Sq'⁻¹` keeps `D'_0`. So `κ₂` is as claimed, with one `κ` for all `i`. `Radial` needs `ε ≤ 1`, so also `|l_i|ε ≤ 1`. This fits.

The rest of 8.1-8.11 is right, in particular (3) (common `κ`) and (5) (homotopy in `P'` before the end).

## Missing steps

**M1. The outer region.** `Ψ_N` also needs *one* qc map from `ℂ∖⋃ Q_X` to `ℂ∖⋃ Q_{X'}` (`X` of level `n₀`), `w ↦ w` on the collars, in the right class, and **exactly `B` on `{G ≥ δ₀}`**, which `Htp` uses. [B2, 6.2] says "it exists"; no package has it. 8.6 does not give it: 8.8, 8.10 and the turn `T_0` change the map near `∞`.
*Proof.* Take `Ψ̂` for one fixed level and with `δ₀/2` in place of `δ₀`. Apply 8.8 and 8.9 at the points `a_X`, one for each `X`. The new map `F₁` is holomorphic and `C¹`-close to `B` on `{δ₀/2 < G < δ₀}`; interpolate there with a cut-off, so that it is `B` for `G ≥ δ₀`. Then squeeze and turn only at the `a_X`. No turn at `∞` is needed, as `F₁ = B` there and `Ψ̂(e_X) = e'_X`. The constant depends on `c, c'`, not on `N`. ∎

**M2. Heights in `D`.** `OneBush'` needs `h_j ≥ 1/K` for the annular covers of `D∖⋃Y`, `D` the filled cover at `X`. `BddW` bounds those of `V∖𝔅^{n+1}`. Schwarz-Pick for `D∖⋃Y → V∖𝔅^{n+1}` goes the wrong way: it gives `h_j ≤` the height in `V`.
*Proof.* Let `Δ = Y_j` with its half funnel in `V∖𝔅^{n+1}`, `Δ_X = X` with its half funnel in `V∖𝔅^n`; both rings have height `≥ 1/(2K)`, both sets are disks in `V`. Let `U` be the component of `Δ ∩ Δ_X` that contains `Y_j`; it is simply connected and contains no other `Y_i`. A curve in `U` from `Y_j` to `∂U` crosses the ring of `Δ` or that of `Δ_X`. So the width of `U∖Y_j` is `≤ 2K + 2K`. As `U ⊂ Δ_X ⊂ D`, `h_j ≥ 1/(4K)`. ∎ (The same `K` for all `X` of the level, since `w ≤ w_n` for the other bushes.) The constant "`1/(2K)`" in B6 becomes `1/(4K)`; nothing else changes. The ring `near` in `Pr` is the lift of `Δ_X` by a map of degree 2, so it has height `≥ 1/(4K)`, and `ι` is injective on it because it lies in `V`.

**M3. `diam X ≥ 1/C` in `D`.** The argument in [BP, 2] is right. It needs: *a ring that separates `A` from `b` and `∞`, with `diam A ≥ δ` and `dist(b, A) ≤ Cδ`, has height `≤ C'`.* This is not 7.1-7.3 (7.2 is for rings in a bounded disk). Proof: let `a ∈ A` be nearest to `b`, `R = 2(C+1)δ`, metric `|dz|` on `ball(a,R)`. Each level curve meets `[a,b]` and goes around `A`, so it has length `≥ 2δ` in the ball, whether it leaves the ball or not. So the height is `≤ πR²/(4δ²) = π(C+1)²`. ∎ The step from there to `diam X ≥ 1/C` in `𝔻` is Grötzsch for `𝔻∖{|z| ≤ diam X} ⊂ 𝔻∖X`, as `0 ∈ X`.

**M4. [W, 4.4].** The arcs `κ^{Y_{j+1}}` are lifted from `D_{Y_{j+1}}` to `D_{Y_j}`. `OneBush'` has only `D₁ = D₂`. Needed: for a `Pr` with `D₁ ≠ D₂`, `d ∈ {1,2}`, a map `G` with `G 0 = 0`, `p₁∘G = ι∘p'`. The proof is that of 7.11, and Schwarz-Pick gives `dd 0 (G u) ≤ dd 0 u`. State it with B6.

Small: the status texts still say that (AL) is open ([BP, 0, 4], [W], head).

## The questions

**1. Each step.** Checked line by line: [BP] 7.1-7.13, 8.1-8.11; [W] 2-5; [B2] 1.2, 2.4, Lemma 3, 4.1, 4.2, 5.1, 5.2, 6.2, 7. Points where I expected trouble and found none:
* 7.6: once around the cycle gives `diam Y_k ≤ C(diam Y_k)²`. Right, with `q ≤ b` steps.
* 7.8: `ζ` is not a value of `Λ`; it uses that `ι` is injective on `X̃`, and `q ≥ 2`.
* 7.12: `y*` lies in no `N_i`; it uses `ω ∉ Y'_j`. `J` omits all points over `y*`, as `y* ∉ S'`.
* 7.13 and `Foll`: the line that is hit is the right one, because `δ_r` ends at `Y_j`. So its lift starts at `a`, ends at `Y'_j`, not at `Y*`, and the lines form a cycle of length `q` as `CycL` wants. The turn in [W, 2(c)] does not change the line.
* [W, 2(c)]: `f^{P_{n+1}}` fixes `y` and the ray `t`, and moves `ϑ` to another ray at `α_Y`; the sector contains only `Y¹`. Right.
* [W, 4.4]: `λ = 1/2` once per cycle, so `|r| ≤ ½|r| + C(q)`. Right.
* The arcs `δ_r` lift to `D`: the region `f^{r-1}(S'_{n+1})` meets no other bush `X'` of level `n`, since its corners are `α_X` and a preimage of `α_X`, and `f^{P_{n+1}}(X') = X' ∌ α_X`.
* 2.4: my count gives `9/(ετ)²`, so `16/(ετ)²` is enough.

**2. Do the packages give `PartB'`?** After E1, E2 are repaired and M1, M2, M4 are added: yes. I looked for a counterexample to each other statement of section 9 and to `Htp`, and found none. `PartB' → PartB` ([B2, 1.2]) is right; the two points of `∂F` satisfy `SatFrom 0`, `FeigType`, `SameCopies` and, by the hypothesis of `PartB`, `BddW`.

**3. Uniform over all levels?** Yes.
* `C, θ, η, ρ` in section 7 depend on `K, b`; the lower bound for `diam X` depends also on `c`, through level 0 only.
* Then `s₁, s, τ, l` are chosen in this order from `K, b, c`; `l` is one number for all levels.
* `K₁` of the repaired `PieceQc` depends on `k ≤ b^l`, `r`, `C`. "There is some `H`" (B12) has no uniform constant, and none is needed.
* `Ψ_N` is made of maps on *disjoint* pieces, rings with constant 1, and one outer map. So the constant is a maximum, not a product, and does not grow with `N`. The lifts in 5.2 do not change it.

**4. Start of the pull-back.** Right. `Ψ_N(a) = a'` for `a ∈ A_N`, and `Ψ_N` is homotopic to `Ψ̂` relative to `A_N` and `{G ≥ δ₀}`. This is what gives the correct sign of the root at each step (`L_s(a)` does not depend on `s`, and `L_1` respects the sectors). The homotopy must stay in `ℂ∖A'` before the end; `Htp` says it correctly through lifts.

**5. The end.** Only `int K(f_c) = ∅` is needed, for `c` alone; it is `Pc.no_interior_infRen`, for `c ∈ ∂M` infinitely renormalizable. **The measure of the Julia set is not needed, nor a theorem on invariant line fields.** The limit `H` is qc and conjugates on the whole plane. If `J` carries a coefficient, `TnE.disc` (`MLC/TnEE.lean:175`) puts `c = c(0)` and `c' = c(1)` on a holomorphic disk in `M`. If `c ≠ c'`, it is open, so `c ∈ int M`, against `c ∈ ∂M`. If the coefficient is 0 almost everywhere, this gives `c = c'` as well. The hypothesis `c ∈ ∂M` does the work of a measure or line field theorem, and [B2, 1.2] supplies it.

## What was not checked

* No Lean was run, and `MLC/Pt*.lean` was not refereed; I saw only the statements and the structure `Wd` in `PtF.lean`.
* Library theorems were taken as they are named; I read the statements of `TnE.disc`, `Pc.no_interior`, `Pb.transfer`, `Ly.sublim`, `PbFA.qc_lift`, `StrG.extend`, `ArmLoop.log_growth`, `MQc`, not their proofs.
* [B2, 4.3-4.8] and Lemma 6 there: read, not checked, since [W] replaces them. [W, 3.6, 3.7, 4.2(2)] (collars, short `γ_X`): read only, since [BP] does not use them.
* The counterexample E1 is checked by hand and by `tests/referee/pie.py`, not in Lean.

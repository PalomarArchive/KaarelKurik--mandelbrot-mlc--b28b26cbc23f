# Blueprint: the topological half of (AL) (sections B, C, G4 of `R4.md`)

Companion of `AL-blueprint-A.md` ([A]). Hand proof: `AL-check-2.md`, sections 1, 2 ([C]), changed as in section 2 below.
**State (Dec 23).** Proved in Lean, no `sorry`, standard axioms: T1-T14 (section 4). T14 is `Pn.marks_all` (`MLC/PnQ.lean`), for every `Stage`. The statements compile (`tests/BlueC.lean`); their truth is checked by hand, the combinatorial ones also by computer (section 6).

## 0. The decision

**Words, but without homotopies and without crossing numbers of classes. Vertical arcs are actual curves.**
1. *Class of a curve* = (first petal, word, last petal). The word is in the free group on the `qp` rays at the cusps. It is read by a **reader**: a function `W` on the parameter space (interval, square, strip) that is constant off the rays and changes by the letter `l` where the curve passes to the positive side of the ray `l`. Two readers differ by a constant (proved, 22 lines). On a strip one reader serves all curves in it, so *same side class ⇒ same word* needs no homotopy.
2. *A vertical arc is not a class.* It is a curve that ends as an external ray. **`NC v σ`: some curve of the class `σ` avoids the given curve `v`.** Then C.2 is almost only the definition: the lifts of the curves that avoid `v` avoid the lifts of `v`.
3. *"No letter `l`" from "avoids `v`"* comes from two logarithms, one outside `C_j ∪ v`, one outside `C_j ∪ (ray l)`. Their difference is an integer-valued function that jumps exactly at the ray `l`. The library has the logarithm: `Pb.log_off`.
4. *Positions of flowers and centers* are statements on angles.

| candidate | verdict |
|---|---|
| (a) pairs of intervals, crossing = interleaving | **no.** Lifts under `𝐟` live in another universal cover (that of `𝕌∖𝐟⁻¹(C)`), and joining pieces across `Y` has no good form in intervals. Strips stay where [A] uses them; `StarStrip` is the bridge |
| (b) words, as in `ray.py` | **yes**, with 2. and 3. Purely combinatorial words would need crossing numbers of two words (cyclic order on a tree). `NC` avoids that |
| (c) the machinery of the primitive case | **not as it stands.** It needs disjoint closed Jordan disks with collars (`AlignM.Disks`, `Collar`), regulated arcs and a locally connected `K` (`KahnTreeB`). Petals touch and need not be locally connected. Single lemmas can be used, see section 4 |

## 1. What replaces the picture

| step in [C] | picture | replaced by |
|---|---|---|
| 1.0 `ι` not injective | "work near `B`" | everything happens in the plane of *one* polynomial `f_{c'}`. Leaves are carried there by markings `Θ_k` with `f∘Θ_{k+1} = Θ_k∘𝐟` (`Pair`) |
| 1.1 common realization | embedded, disjoint | leaves of disjoint rectangles, delivered by [A] (`Real`) |
| 1.2 first vertical arc | "go in until the first hit" | `StartV`: `ℂ∖C` is connected, so the outer face has a boundary point on some leaf. A neighbouring leaf of the same rectangle lies in the face; follow it to its end. **Proved.** Its end must not be an end of a chosen leaf, so `Real.leaf` lets the ends avoid a countable set. Finitely many crossings: near a ray the path is a parabola in the coordinates angle, potential |
| 1.3 joining at `Y` | "slide along the side" | balls around the points of `Y` (without the cusp, in the fan) form a connected open set off `C`, `ṽ` and all rays. So a path exists there and has the word 1. **No sides, no simple connectivity, no local connectivity** |
| 1.3 `b ∩ ṽ = ∅` ⇒ classes do not cross | interleaving | nothing to prove: `NC` is defined by curves |
| 1.4 V1 | "each crossing has two preimages" | count of parameter values, `cr v' + cr (-v') = cr v`. Finite at the start, since a leaf and a ray are analytic |
| 1.5 V2 | sectors of `y` cover a gate | **Proved, without inverse branches.** Start: `char` and `StarRot.sep` put the end of the arc at the petal 1 into a sector with all rays of the flower 1 and no other ray in play. Step: if nothing in play is between two angles, nothing is between their halves. So the lift ends beside the right ray or beside its opposite. At the petal 0 one of the two lifts is right. At another flower the petal, its ray, the lift and an arc at infinity form a connected set that `f` maps off `C_1` and its ray, so it lies in one half (`halfE`) and contains no point with its opposite |
| 1.6 V3 | "cut along the arcs, disks remain" | `Gauge` (two logarithms), then algebra in a free group with one letter for each flower: a letter other than those of the two ends does not occur, so by the gauge at the first flower the word is `A^m B^n`. **Proved** (`Ga.two`, `Ga.align`) |
| 1.6 "arc of one star" | star disks | `CoStar`: if a flower separated the two ends, two choices of its ray would give crossing numbers that differ by 1. Then finite combinatorics of angles |
| 1.7 classes around petals | separation | not needed. They only have to be in `Real` |
| 2 infinitely many hits | "small pieces are trivial" | `Rz` asks only that every piece is in `A` or trivial; finitely many are nontrivial by uniform continuity away from the cusps |
| V4 | nested sectors | `Growth`: fix a ray `ρ` at `z`; the next separator has the angles `ρ + s/2^{mp}`. Pure arithmetic after one step |
| S5 | "they cross" | `StarCross`: a logarithm of `γ(s) - γ'(t)` on a square; its four corners are pushed to infinity along the rays. **Proved** (`Ga.starCross`, `Ga.starCross'`); proof in section 4.1 |

**Planar topology that is left:** `Pb.log_off`, `StarRot.sep` (two rays at a point separate), simple connectivity of the complement of a closed connected unbounded set (`Yoc.sc_comp`). All three are in the library.

## 2. Changes to the hand proof

* The rays `Γ` and the rays at the cusps are treated together (`Th`), so V1 gives an arc that meets no ray of either kind.
* **Hops need no special treatment.** They are classes like the others, if [A] puts a rectangle for each hop into the system: in the strip, a small half circle around the mark.
* The landing point of a curve must exist in the plane. This holds for almost every leaf, although petals need not be locally connected.
* The end of `v` is a ray `x ∉ Th`. Then `x/2 ∉ Th`, so this is kept under lifts.

## 3. The interface (S1)-(S6) of [A]

| item | delivered by | remark |
|---|---|---|
| (S6) | `PairStep`, `Align` | input: `Real`, and `X_t ⊆ 𝓡(X_{t+1})` as in `Rz`. The pruning is finite set theory |
| (S1) | `Align`, `CoStar`, `StarStrip` | `AtStar γ s u e y`: the piece `(s,u)` is in the star `y` with image arc `e`: `y = χ(κ(1/2))`, `χ` the lift of the strip of `e` that contains the piece |
| (S2, outer) | `OuterStars`, `Visit` | `OuterStars`: `m+1` star points of time `mp`, which depend on the center and the flowers only, separate the two flowers (`Growth`, and the center itself). `Visit`: a leaf has a piece in the star of every point that separates its ends |
| (S2, inner) | `Inner`, `StarEqv` | `Inner`: the leaf has a piece in the star `z`, and if only one, its arc goes from the flower `j+t` to `j'+t`. `StarEqv`: center and flowers determine the arc |
| (S3) | `StarMid`, `LiftUnique`, `AtStarEqv` | star `y` and arc `e` determine `χ`: the star point in the strip is the same for all `κ` (`StarMid`, asked for by [A]), then `LiftUnique`. `AtStarEqv`: `e` only matters up to `Arc.Eqv` |
| (S4) | `LiftCount` | |
| (S5) | `StarCross` | for classes of actual curves; [A] applies it to two leaves |

**What I need from [A] in addition** (to be confirmed by its author):
* **(R1)** `Real`: for every class of `S_♭`, *including hops and classes around petals*, a rectangle, all of them disjoint. [A], 3(c), has this for classes inside listed flower classes only.
* **(R2)** almost every leaf lands in the plane, at a point that is not a cusp (length-area; for the cusps a metric `1/(|z|·|log|z||)`).
* **(R3)** the word of an `SC` class: a reader on the strip. This is `ReaderE` for a strip, and I deliver it.

## 4. Packages

| | package | statements | library | lines (guess) | needs |
|---|---|---|---|---|---|
| T1 | the nest | `Nest` for `c'` with `n-j` satellite levels: petals, cusps, rays, centers, `sepF`, `sepZ`, `char` | **done**: `Rg.nestAng`, `Rg.nestEx`, `Rg.exists_chain` (`MLC/RgA`-`RgI`, af82d858348ccb079); statements in `MLC/NcN.lean` | 1500-3000 → **1882** | — |
| T2 | readers | `ReaderU` (done), `ReaderE` | **done**: `Nc.readerU`, `Nc.readerE`, calculus of readers (`MLC/NcA`, `NcB`) | 250-450 → **292** | — |
| T3 | words of lifts | `HalfE`, `LiftW`, `run_mul` (done) | **done**: `Nc.NestP.halfE`, `Nc.NestP.liftW`, `Nc.run_mul` (`MLC/NcC`) | 400-700 → **427** | T2 |
| T4 | vertical arcs | `LiftV`, `Halve` | **done**: `Nc.Vrt.lift`, `Nc.liftV` (`MLC/NcD`). `Halve` goes to T7 | 250-400 → **112** | — |
| T5 | C.2 | `StepNC` | **done**: `Nc.stepNC` (`MLC/NcE`, `NcF`) | 400-700 → **454** | T3, T4 |
| T6 | start | `StartV` | **done**: `Ga.startV` (`MLC/GaE`, af50c8d5a12442cac) | 250-450 → **367** | T2 |
| T7 | gates | `Halve`, `Gates` | **done**: `Ga.halve`, `Ga.align0` (from `StartV` to the start of `Gates`), `Ga.gates`, `Ga.gates_real` (`MLC/GaF`, af50c8d5a12442cac) | 300-500 → **447** | T4-T6 |
| T8 | gauge | `Gauge` | **done**: `Ga.gauge_word` (`MLC/GaA`, `GaB`, af50c8d5a12442cac) | 350-600 → **516** | T2 |
| T9 | alignment | `Align` | **done**: `Ga.align`; `Ga.alignA` (one rectangle for each class); `Ga.align_chain` (for a `Chain`, through `Rg.nestEx`) (`MLC/GaG`, af50c8d5a12442cac) | 200-350 → **116** | T5-T8 |
| T10 | stars, angles | `CoStar`, `StarArc`, `Growth` | **done**: `Gr.coStar`, `Gr.starArc`, `Gr.growth`; cells `Gr.cell_ray`, `Gr.cell_adj`, arms `Gr.arm` ; for a `Chain`: `Gr.outer`, `Gr.inner` (`MLC/GrA`-`GrE`, af82d858348ccb079) | 500-900 → **1382** | T1, T7, T8 |
| T11 | strips | `WordInj`, `StarStrip`, `StarEqv`, `StarMid`, `StarNear` | **done**: `Nc.strip_inj`, `Nc.starStrip`, `Nc.starEqv`, `Nc.starMid`, `Nc.starNear` (`MLC/NcG`-`NcJ`), sections 4.3, 4.4 | 500-900 → **1260** | T2, T10 |
| T12 | lifts of strips, (S2) | `LiftUnique`, `LiftCount`, `Visit`, `OuterStars`, `Inner`, `AtStarEqv` | **done**: `Nc.liftUnique`, `Nc.liftCount`, `Nc.AtStar.eqv` (`MLC/NcK`), `Nc.visit`, `Nc.outerStars` (`MLC/NcL`), `Nc.inner`, for a `Chain` `Nc.inner_chain` (`MLC/NcO`), section 4.6 | 500-850 → **896** | T10, T11 |
| T13 | (S5) | `StarCross` | **done**: `MLC/GaC.lean`, `MLC/GaD.lean` (496 lines); no blocks, section 4.1 | 300-500 | T8 |
| T14 | `𝕍` for `j > 0` | `Pair` exists, `PairStep` | proved: `Pn.marks_all`, from `Fl.stage_down`; extension of the marking near `B` to a homeomorphism (`plane_ext`), then lifts of degree two (`ho_lift`), no homotopy in the Böttcher coordinate | 750-1450 → 905 | T3, A6 |

**Size.** For the count after T5 see the column: old guess → lines in Lean. T10 and T11 ended at about 1.4-1.5 times the upper guess (1382 and 1260 lines). T12 ended at 896 lines (guess 500-850). T14 is proved (`MLC/PnM.lean`-`PnQ.lean`), without a homotopy in the Böttcher coordinate.

*Order.* T14 waits for `Filled` (A6 of [BB]).
*For `j = 0`* (`MLC/NcM.lean`) all is proved: `Nc.mrk_poly`, `mrk_polys`, `tm_poly` (all `t`), `pair_poly`. `Θ_t` is the identity for `G ≤ 2^-(t+1)` and stretches the rays above: `Θ_t(r x s) = r x (φ(2^t s)/2^t)`. `Pn.pairStep` is the step for a `Pair`. T14 is proved for every `Stage`: `Pn.marks_all` (`MLC/PnQ.lean`, from `Fl.stage_down`). The use of all this for `AL`: `AL-blueprint-C.md`.
*Safe in any case:* T2, T3, T8 (general tools for curves and rays).

### 4.1 Proof of `StarCross` (replaces the 3×3 blocks; in Lean)

Let `γ` go from the flower 1 to the flower 3, `γ'` from 2 to 4, with rays `x₁ < x₂ < x₃ < x₄ < x₁ + 1` at these flowers. Suppose the curves are disjoint.
1. *Square.* `γ(s) - γ'(t)` has a continuous logarithm on `[0,1]²`. Its changes along the four sides add up to `0`. A side is the change of `log(γ(s) - c)`, `c = γ'(0)` or `γ'(1)`, or the same with `γ`, `γ'` exchanged.
2. *Sides* (`Ga.turn`). `c` is in a flower `j` that `γ` does not touch. The class is aligned, so the exponent sum of the letter of a ray `l` at `j` is `0` (`Ga.okay_ex`). So the change is `Φ_l(c, γ(1)) - Φ_l(c, γ(0))`, with `Φ_l(z, w)` a logarithm of `w - z` for `z ∈ F_l` = flower `j` with the ray `l`, `w ∉ F_l`.
3. *One family* (`Ga.fam`, `Ga.dbl`). `Φ_l` can be chosen continuous in each variable. No joint continuity is needed: the changes around a rectangle agree.
4. *Corners go to infinity* (`Ga.kap`). For two flowers with rays `l`, `m`, `Φ_l(z, w) - Φ_m(w, z)` is constant on `F_l × F_m`: it has discrete values and `F_l`, `F_m` are connected. So the four corners may be replaced by points `r(x_i, 1)` of the rays. No path inside a petal is used.
5. *At infinity* (`Ga.ell`). There all values come from one logarithm `ℓ(φ, ψ)` of `r(ψ, 1) - r(φ, 1)` on `φ < ψ < φ + 1`, and `ℓ(ψ, φ+1) = ℓ(φ, ψ) + κ` with `e^κ = -1`. The sum of the corners is `-2κ ≠ 0`. ∎

*Test before the proof:* slit model, 305156 interleaved aligned pairs of random curves, none disjoint; without alignment or without interleaving many are.

### 4.2 What changed when T3-T5 were written in Lean

* `Half` has two functions, `sg` for the rays and `sk` for the petals. That the ray `i` and the petal `i` are in the same half is true, but not needed, and it would have cost a field on the cyclic order at the cusp.
* On the ray `0` and on its opposite the half is fixed to be that of the negative side. Then half and word change at the same parameter, and `liftW` is an induction over nothing: a locally constant equality.
* C.2 needs `∀ σ ∈ A, ¬ σ.Triv`. A trivial class would need a small loop at a petal off `v`; the analytic half leaves such classes out.
* Joining at a non-periodic petal: the petal without its cusp lies in *one component* of the open complement of `C`, the lift of `v` and the closed rays. No balls are needed.
* Infinitely many hits: continuous induction over the closed set of hits (`Reach`), so nobody has to say that all but finitely many pieces are small.
* Fields of `Nest`: `two`, `nontriv` dropped, `mem` (the cusp is in the petal) and `sur` added. `Nest` has an instance for every chain, and chains exist (T1), so the fields are consistent.
* `Real`: continuous and open instead of holomorphic; the end points of a.e. leaf avoid a given countable set.

### 4.3 Strips are read by words (T11, in Lean; no homotopies)

`W` a reader on the strip of the flower `j`, `ω = proj s ∘ W`, with values in the free group on the flowers.
1. *`strip_inj`* (`WordInj`). Two points over one point of the plane with the same `ω` are equal. The complement of the flowers and of one ray for each flower is simply connected (`sc_comp`), so it has sections to the strip; the deck maps between them are read off from the words.
2. *`shift_word`.* `ω(y+1) = ω(y) j^{±1}` near the lower line. The exponent of `j` is a jump of a logarithm of `Θ∘P - a_j` (`Ga.cut`), so this is a winding number of the loop of the collar; it is `±1` by comparison with a circle of the exterior map (`coll_wind`).
3. *`Lw y`*: `ω(y)` is in `ω(low) ⟨j⟩`, `low` any point near the lower line. All powers of `j` occur over a given point (`lw_adj`), and two such points over one point differ by an integer (`lw_eq`). A curve that comes from the flower `j` and meets only rays of this flower can be lifted from the lower line to each end point with `Lw` (`land`).
4. The lower half of a star path is in the cell of its flower, so it meets only rays of this flower (`Gr.cell_ray`): the star point has `Lw`, in the strip of `e.e` and, through `T`, in the strip of `e.f` (`star_lw`).

*`StarMid`.* Two star points over `z`: their words differ by `e^m` and by `f^n`. So `e^m = f^n`, `m = 0`, and `strip_inj`. *`StarEqv`.* By `lw_eq` in both strips the star points differ by integers; then uniqueness of lifts.
*`StarStrip`, existence.* Let the arc have the word `w = e^m f^n` (aligned) and `g` the word at its lower end. Over a center `z` that faces both flowers, the points with `Lw` in the strip of `e.e` have the words `g e^*`, those with `Lw` in the strip of `e.f` the words `g w f^*`. So one point, with the word `g e^m`, has both; lift the two arms of `z` (`Gr.arm`) to it. *Uniqueness.* `z` is on the boundary of both cells, so it has rays (`ray_of_cells`) and faces both flowers (`Gr.cell_adj`); then `CoStar`.

### 4.4 `StarNear` (in Lean)

Asked for by the analytic half (`Wave.near`, `Lifted.near`). `L`, `L'` connected, around `C_e`, `C_f`, through `z`, off the other flowers and off the rays `θ l` *of the other flowers*. Take the open set `O` without the other flowers and their rays; the component of `z` contains `L`, so it has a path from `z` to `C_e`. Cut it at the first point of `C_e` and use `land` with the star point as end. The same for `L'`, then glue. No simply connected neighborhoods, no compactness or fullness of `L`.
For the lift at time `t`: `χ∘g` has its lower half in `F⁻¹(O)` and goes through the star point, so it stays close to the component of `F⁻¹(L)` that contains this point.

### 4.5 Changes to the statements

* `StarNear`: the sets are off the rays `θ l` of the other flowers (before: off the open rays of the centers). For sets with `Θ(L)` in the filled set both hold.
* `WordInj`: for a family of strips, one for each flower (before: for one strip). It is only used so.
* `Mrk.sur` (`Θ '' U = univ`), for T11: each ray is in one piece in `U`. So for `j = 0` the inclusion is not a marking; the instance (`Nc.mrk_poly`) stretches the outer annulus.
* `StartV`, `Gate`, `Gates`: the arcs also avoid the centers (`v t ∉ Z`; `cr = 0` forbids only the open rays). `Gates`: hypothesis `p = 1 → Z = ∅`, since `char` is empty for `p = 1`. It is now the field `Nest.one`, proved in `Rg.nestEx`; so `Ga.align` has no such hypothesis (`Ga.gates` still takes it: give it `N.one`). Both found by af50c8d5a12442cac in the proofs of T6, T7. For a chain the hypothesis holds: `n (N-1) = 1` gives `N = 1`.

* `Inner`: the hypothesis `¬ Outer` is replaced by what is used: no star of time `t` besides the one of `z` separates `z` from `j` or from `j'`. For a chain this is `Gr.inner`, and `¬ Outer` implies it (`Nc.inner_chain`). For a general `Nest` I have no proof with `¬ Outer`.
* `LiftUnique`, `LiftCount`: no `Holes`, no continuity of `P`.

### 4.6 `Visit` and `Inner` (T12, in Lean)

*`Visit`.* `w = Θ'(y)`, `R` a closed part of the star of `w` (two rays, or all). The hits of `F⁻¹(C)` are off `R`. *One piece* (`side_step`): its two ends are in one component of `ℂ ∖ R`, or it is in the star of `y`. For the star path of its arc, lifted to time `t`, meets the preimages of the stars at its middle only, and it joins the same two islands. *All pieces* (`side_walk`): an argument on the closed set of hits; without a piece in the star of `y` all hits are in one component, against `SepA`.
*`OuterStars`.* `Growth` gives `m` points between `z` and the flower `j`; `SepA` is transitive.
*`Inner`.* A piece exists by `Visit`. Suppose it is the only one. By `side_walk` with `R` = the star of `w`, the lower half of its lifted star path starts in the sector of `j`. It meets `f^{-t}(stars)` in `w` only. Each star of `f^{-t}(stars)` by itself does not separate it from the flower `j` (for `w' ≠ w` by the hypothesis, `no_sep_join`), so by Janiszewski their union does not (`join_fin`). The image under `f^t` joins the flower `j + t` to the start of the star path of the arc, off the stars. So both are in one cell.

## 5. Traps

* **Junctions only at non-periodic petals.** In `Rz` this is the condition that `γ` itself is off `C` inside. Without it the theorem is false (control in section 6).
* `NC v σ` for each `σ` separately. One must not ask for one system of curves that avoids several `v` at a time: after a lift the curves are others. So `Gauge` is applied to one `v` at a time, and the results are combined in the free group.
* The own rays of a flower: with all `q` letters of one flower at the same time the gauge does not close (`l^u m l^{-u}`). Hence `proj s`, one ray for each flower, and *all* choices `s`.
* `StarArc` cannot in general avoid the rays of its own two flowers; it is only asked to avoid those of the centers.
* `Rdr` for closed curves with ends on `C`: the ends are not on rays and not at cusps, so nothing special happens there. At a cusp there is no reader.
* `-a_0` is not a cusp of `C`, but it is one of `𝐟⁻¹(C)`: the condition `f(γ t) ≠ a_j` in `LiftW` and `Rz`.
* `K` may have no local connectivity: never ask for a path inside a petal.
* `Pair.near` holds near the flowers only. `Θ_{k+1} = Θ_k∘ι` is false further out.

## 6. Tests

* `tests/comb.py`: the combinatorial fields `sepF`, `sepZ`, `char`, `z_one`, and the angle part of `CoStar` (not separated by a flower ⇒ one common center), on 336 nests with `q ≤ 5`, up to 4 levels, exact angles: no failure. *`Growth`* (number of preimage rays only): 136 nests, 1089 cases: no failure.
* `tests/blue.py`: (i) `run` against the independent lifts of `ray.py`, 200000 words in 5 nests: equal. (ii) `Okay` against the alignment test of `ray.py`, 24831 classes: equal. (iii) Pruned random systems (1758 in 5 nests, `q = 2, 3`, one with an outer star): every class is `Okay`. (iv) *Control*, junctions at periodic petals allowed: 894 of the 1758 have classes that are not `Okay`.
* `tests/cross.py` ([C], 1.8): without disjointness (`Real`) the conclusion fails.
* `tests/visit.py` (`Visit`, `Inner`, `Pair`), before the proofs. Slit model, nests `1/2,1/2` (`t = 1,2,3`), `1/2,1/3` (`t = 2`), `1/3,1/2` (`t = 1,2`), `1/2,1/2,1/2` (`t = 2`), 3000 leaves each. `Visit`: no failure; control with pieces that are not aligned: 363-5096 failures. `Inner`: no failure; control at outer centers (three levels): in all 128 cases with one piece the arc is another one. `Pair`: a model of the outer annulus with a twist, 2000 words, all equal; control with the other branch of the lift: all 2000 differ.
* **Not proved:** `Pair`, `PairStep`. The test of `Pair` is a model of the outer annulus only.

## 7. Core statements

The definitions are in `MLC/NcN.lean` (the nest), `MLC/NcA.lean` (words, classes, vertical arcs), `MLC/NcF.lean` (`Pc`, `Rz` = `𝓡`), `MLC/NcR.lean` (`Real`). The open statements are in `notes-review/tests/BlueC.lean` (compiles; every statement has `Nest` as a hypothesis). `tests/BlueB.lean` is the first version, superseded.

# Blueprint: the analytic half of (AL) (G1, G2, G3, G5-G8 of `R4.md`)

Companion of `Bounds-blueprint.md` (cited [BB]); its two decisions are kept: one width `pw`, classes = lifts to strips. Hand proofs: `R4.md` G, checked in `AL-check-3.md`.
**No Lean proofs here.** The Lean text in section 7 compiles (`check.sh`). That shows that the statements are well formed; I checked their truth by hand only. One item is a theorem: `canonicalComplete'`. Line numbers of code to be written are guesses.

## 0. Answers

1. **Quoted facts.** [Jas26a, 2.3(a)-(d), 3.2] are all in `MLC/`, for *every* disk minus `p ≥ 2` disjoint full continua, with no polynomial and no smoothness. They cover `𝕍∖C` and `𝕌^k∖C` as soon as these are plane domains. Our proof of 2.3(d) is **independent of [KL26], [KKL26]**, and its hypotheses are all proved: `canonicalComplete'` has only the three standard axioms.
2. **`𝕍` cannot be avoided** if the bound is to be uniform in `n` (section 2). But it costs little *for this half*: everything is stated for an abstract tower of plane disks (`Tower`, section 7). `j = 0` is the instance `ι = id`. `j > 0` is the instance built from `Filled`, package A6 of [BB], which the wave part needs anyway for `j = n-1`.
3. **One library lemma does not apply, and its replacement is easier.** Monotonicity 2.3(c) is proved in the library for *injective* lifts (`WeightProj.width_le_arc`, `InjOn χ`). `ι^k` is an immersion, its lift need not be injective. A short argument with Cauchy's theorem (section 3) needs no injectivity, no duality and no separation of curves. It replaces the proof of G1.3.
4. Two more simplifications (section 3): no measurability of the sets of bad leaves, and no Euler count of side classes.

## 1. The quoted facts

Surface: `Holes U K` = `U` a conformal image of a disk, `K i` (`i ∈ ZMod p`, `p ≥ 2`) disjoint full nondegenerate continua in `U`. Annular covers `Height.AnnularCover`. "Proved" = no open hypothesis left, after `Uz.planeUnif`, `Unif.riemannMapping`, `QuadMap.quadMap`, `CoreA.coreArea`, `ArcFrom.arcCount`.

| fact | in `MLC/` | for which surfaces | for us |
|---|---|---|---|
| definition, disjoint rectangles, finiteness, `≤ 3p` arcs | `Canonical.canonicalComplete`: `Canon`, `Quads`, `Listed`, `Complete` | all `Holes` | as it is |
| 2.3(a) width of a class `≤ W_can + 2` | `SurfaceTrimB.test_strip` (metric in the strip, area `≤ X+3`); `AlignWeightB.test_surf` | all `Holes`; the second for the polynomial-like setting | restate for `pw`: `ClassWidth` of [BB] |
| 2.3(b) finite coverings | inside `WeightInjA`, `AlignWeightB`, for `F^t` | the maps `F^t` | **not needed** (section 3, d) |
| 2.3(c) monotone under `ι` | `WeightWidthA.width_le`, `wid_le`; `WeightProj.width_le_arc` | any `Sys`, but `χ` **injective** | not applicable; `LeWidthHolo` |
| 2.3(d), `X|_i ≤ w_i` | field `Canon.inc`, from `CanonJ.inc` | all `Holes` | as it is |
| 2.3(d), sum of the defects `≤ 53p` | field `Canon.err`; proof `CanonE`-`CanonG` | all `Holes` | as it is |
| 3.2 | `Walks.end_length`, `end_area`; `SurfaceTrimB.end_strip` | the strip; all `Holes` | restate for `pw` |

* *Independence.* The proof of `err` counts area of cells in the convex core (Gauss-Bonnet, `coreArea`). The docstrings of `Canon` still say PREPRINT; they are older than the proof (`ACCEPTED.md`, line 109).
* `Canon.err` sums over the `K i` only, not over the outer end. This is what G2(a), G7 use.
* `Complete`: every pair of intervals over two `K i` of width `> 2` is listed. *Vertical* arcs have no such statement. Not needed.
* The ends are the flowers `C_i` themselves. They are disjoint from each other; that petals touch inside one `C_i` does not matter. Nothing has to be smoothed.
* Existence of the annular covers: `Pw.exists_annular_family`, `Pw.exists_annular` (`PwE`, without hypotheses), from `CoverFacts.exists_family` and `FunnelFacts.annular_of`. `Tower` can be taken with bounded `U k`.
* **Missing:** everything about *sides* (parts of an end between two cusps).

## 2. Can `𝕍` be avoided?

| idea | verdict |
|---|---|
| `j = 0` only, surface `V` | `T, δ₁` are uniform, but `K₀ = K₀(b,δ,P_n)`. So `w_n` is bounded for `n ≤ m`, not for all `n`. Useful as a test, not as the theorem |
| stay in `V∖𝔅^n`, look only at the `p` flowers in `B` | fails: one flower may carry a defect up to `53P_n` (only the sum over all `P_n` flowers is bounded), so G2(a) gives `O(P_n)`. Also leaves go to other bushes of level `j`, which is not alignment in `B` |
| only strips, no plane surface | `Sys`, `Canon`, `lam`, `push_area` need the base as a set in `ℂ`; all of `CanonA`-`CanonL` would have to be generalized |
| a quadratic-like restriction in place of `𝕍` | the vertical width `W(𝕍∖B) ≤ w_j` is lost; that needs the maximal domain |

So **`Filled`** (`𝕍` as a plane disk, by welding with `Mr.smoothMRMT`, which is proved). I agree with [BB], decision 2. What this half needs beyond `Filled` and `PairM`:
* the maps between *consecutive* levels, `𝐟, ι : U (k+1) → U k`, with `𝐟∘ι = ι∘𝐟`; `PairM` has only the maps to `U 0`. I propose that A6 delivers `Tower`, and `PairM` is derived from it by composition;
* nothing about polynomials, rays or `V`.
**Where `𝕍` really costs** is the topological half (V1-V3 over `𝕍`), and Lemmas 1, 2, 4 of `DL-depth.md`. Not examined here.

## 3. Changes to the hand proof that make it shorter

**(a) `LeWidthHolo`, for G1.3.** *Let `G` be holomorphic from `(0,A)×(0,1)` to `(0,B)×(0,1)`, `Im G → 0` at the bottom and `→ 1` at the top, on each vertical line. Then `A ≤ B`.*
*Proof.* Let `u = Re G`, `v = Im G`, `U_ε(x) = ∫_ε^{1-ε} u(x,y)dy ∈ [0,B]`. By Cauchy's theorem on a rectangle (real parts: `u_x = v_y`), `U_ε(x₂) - U_ε(x₁) = ∫_{x₁}^{x₂} (v(x,1-ε) - v(x,ε))dx`. This tends to `x₂ - x₁` (dominated convergence). So `x₂ - x₁ ≤ B`. ∎
Applied to `G = Ψ₁∘χ∘Φ` it gives `W(I,J) ≤ W(I₁,J₁)` for any holomorphic `χ` that respects the intervals; for flower classes and for side classes. Mathlib has the Cauchy theorem; `StripHarnack` uses the same lemma.
(The proof in `AL-check-3.md`, by duality, is also right, but would need separation of disks by arcs. The library proof uses `∫ det DG ≤ B`, where injectivity enters.)

**(b) No measurability.** `volume X ≤ pw {leaves in X}` holds for *every* set `X` of leaves, with outer measure: for an admissible `ρ`, the leaves of length `≥ 1` form a measurable set that contains `X`. So bad leaves can be handled as arbitrary sets. This avoids the counterparts of `SurfaceTrimE`, `SurfaceTrimJ` (about 1300 lines there, much of it measurability).

**(c) No Euler count.** (*Replaced by a shorter argument, which is in Lean: see the end of this item.*) Take the threshold `W > 5` instead of `W > 1` in the definition of `S_♭` and of good leaves (G2 holds for any fixed threshold).
* A flower class with a side class of width `> 5` has `Ŵ > 5 > 2`, so it is listed by `Complete`: at most `3p` of them. Its core meets `≤ q+1` sides at each end, so `≤ (q+1)²` side classes for each.
* Such a side class contains leaves of the canonical rectangle (`|I∩J| ≥ W - 4 > 0`, Lemma S of `R4.md`, B). So **these classes are disjoint and simple for free**.
* Trivial flower classes: `CrossLe` with the translate by one turn shows that they go at most one turn, so `≤ q²` for each flower. Their disjointness from the others does **not** need `CrossLe`: see (R1) in section 4.
* With hops `|S_♭| ≤ (3(b+1)² + b² + b)p`. Then `T := 3(b+1)² + b² + b + 150b = 4b² + 157b + 3`. It depends on `b` only, so the order of constants is not affected (`p₀` grows). If the topological half wants the sharp count, `2b+3` can be proved later. *In Lean the time that is lost is `Pn.Lq p q = 2 (3 (q+1)² + q²) p`: twice the number of the classes, since each class is listed with both orientations. So `T := 2 (3 (b+1)² + b²) + (what B8 needs)`.*

* **What is proved (`MLC/SdF`, `SdG`, `SdH`):** `Sd.card_le`: pairwise unrelated nontrivial side classes with a rectangle of width `> 2` number at most `(3(q+1)² + q²)p`, classes around petals and hops included. So the threshold 5 is not needed for the count, `Complete` is not used, and `|S_♭| ≤ (3(b+1)² + b²)p`; `T = 4b² + 157b + 3` is still enough.
  *Proof.* (i) `Sd.turn`: a path in the closed upper half plane between two real points at distance `> 1` meets its translate by 1 (Poincaré-Miranda). (ii) `Sd.order`: take the middle lines of the rectangles of two classes over the same arc `(e, f, T)`. They are simple and disjoint in the surface. If they start at distance `> 1`, join them near `T⁻¹(ℝ)`; by (i) the path meets its translate, and this is impossible (`J ∩ (J + 1) = ∅` for the joining part). So the classes over one arc start on `≤ q+1` sides, and end on `≤ q+1`. (iii) The arcs have width `> 2`, so `≤ 3p` of them (`CanonProof.count`). (iv) If `T` is a translation, then (i) for one line shows: at most one turn, so `q²` classes for each flower, hops included. Lemma S and `CrossLe` are not used.

**(d) Pull back metrics, not covers.** The surfaces `𝕌^N∖(𝐟^t)⁻¹(C)` never need annular covers. A piece is read through its image in `𝕌^{N-t}∖C`. For everything that is `O_p(1)`, (W4) costs a factor `2^t`, which is allowed. This replaces G1.2. (`SurfaceCover*`, `SurfaceTCov*`, `WeightInj*` treat such covers in the primitive case; they are not needed.)
Only G5-G8 need areas without the factor. There the metric lives on chosen lifts of rectangles, and one needs *how many* lifts are used, not their covers. This is item (S3), (S4) below.

## 4. Interface to the topological half

G6-G8 use nothing else from it. `N = Tp`, good leaves as in G3; "piece" = component of a lifted leaf off `(𝐟^t)⁻¹(C)`, nontrivial for flowers. For `t ≤ lp` there is a finite set of *stars of time `t`* such that:
* **(S1)** every piece of a good leaf belongs to one star. The image class of the piece is an arc of the star `𝐟^t(star)` at time 0, or the piece is trivial for the flowers.
* **(S2, outer)** for a leaf of an arc of an outer star, at `t = lp`: it has pieces in `l+1` stars, which depend only on the arc.
* **(S2, inner)** for a leaf of an arc of an inner star `Q`, at multiples of `p/q_*`: it has a piece in the star at `x`, and if exactly one, this piece has the class of the rotated arc.
* **(S3)** for each star and each arc `e` of its image, all pieces of class `e` in it cross *one and the same* lift of the rectangle `R_e`; different stars have different lifts.
* **(S4)** pieces that start on `C_i^{(sp)}` and have image class `e` cross at most `2^s` lifts of `R_e`.
* **(S5)** rotated non-neighbouring arcs cross, so by disjointness of canonical rectangles at most one of the two has `Ŵ > 2`.
* **(S6)** the side classes of good leaves are the only input: a finite set of pairwise disjoint side classes with `X_t ⊆ 𝓡(X_{t+1})` gives (S1)-(S5).
I recommend to fix this list (with (R1), (R2) below) with whoever writes the other half before any Lean is written. (S3) and (S4) are not stated as such in `R4.md`; they are what "injective near a star" and "degree `2^s`" mean here.

**Two more items, asked for by the topological half (`AL-blueprint-B.md`, section 3).**

**(R1) Disjoint rectangles for ALL classes of `S_♭`, for hops and for classes around petals. True, with one change: `Real.holo` cannot be delivered for `j > 0`.**
***In Lean: `Sd.real`, `Sd.exists_flat` (`MLC/SdE`, `SdH`).** The proof there differs in item 2.*
1. *Classes that are not hops and not side-trivial, `W(σ) > 2`.* The two intervals `I, J` do not touch, so `W(σ) < ∞`, and the strip is a rectangle `[0,W]×[0,1]` for `(I,J)`. Take the middle part `(1,W-1)×(0,1)`. Let `(I',J')` be another pair, or a deck translate of `(I,J)` (these are never `(I,J)` or `(J,I)`: the deck group is free of torsion, and a deck map that fixes `I` is the identity). Two intervals are equal or have disjoint interiors. So one of `I, J` lies in a complementary arc of `(I',J')`: every vertical line of the first rectangle comes close to *one* vertical side of the second, always the same one; and conversely. That is the hypothesis of **`CanonProof.BI.cross'`** (`CanonC.lean`), and its conclusion is that the middle parts are disjoint. So they embed and are pairwise disjoint. **Flower-trivial or not makes no difference, and it is not used that the classes are unlinked.** `CanonD.lean`, 84-187, is this argument for whole lines in place of intervals.
2. *Hops.* **In Lean:** shorten the two intervals to `(s, m-ε)` and `(m+ε, v)`. Then the hop has a rectangle, of width `> 2` if `ε` is small (`Sd.exists_hop`), and is one of the classes of 1.; nothing else has to be proved. (`SC` allows intervals smaller than the sides for this reason.) *First hand proof:* Here `W(σ) = ∞`, and there is no middle part. Let `m` be the common mark. In the strip take `Φ(w) = m - r e^{-πw}`, `w ∈ (0,1)×(0,1)`: leaves are half circles around `m`, from the left interval to the right one. For small `r` it is disjoint from everything in 1. *Proof.* If `P(z_n)` is in the rectangle of `(I,J)` and `z_n → m`, then `P(z_n) → C_e`, so by the collar `z_n` is, up to an integer, in the rectangle and close to `[1,W-1]` on one of its two sides; this is a compact part of the interior of an interval, and does not contain `m`. For different marks: `P` is injective mod 1 near the line, and different ends have disjoint collars.
3. *Both orientations.* `Cl` is oriented, so `A ⊆ range σ` asks for `σ` and its reverse. Cut each rectangle at `W/2` and turn one half (`w ↦ W + i - w`).
4. *Petals and words.* `I` is an open interval between two marks. Near a compact part of `I` there is no lift of a ray (the lifts of the `q` rays at `a_i` end at the marks). So the image is connected and off these rays: it stays in one of their `q` sectors, and this contains one petal, without `a_i`. So all leaves that end on `I` and not at `a_i` end on the same petal. A reader on the strip is constant near a compact part of `I`; so the word depends on `(I,J)` only. No prime ends are needed.
5. *Number.* `≤ 3p(b+1)² + b²p` classes and `≤ bp` hops, orientation not counted. This is `T - 150b` times `p`, so **`T` is unchanged, also if hops are treated as classes and take part in the pruning.** The pruning has to be symmetric under reversal (`𝓡(A)` is, if `A` is); then every step removes at least one class with its reverse.
6. **`holo`.** `Real` is stated in the plane of the polynomial, so its rectangles are `Q = Θ∘P∘Φ`. For `j = 0`, `Θ` is the inclusion and `Q` is holomorphic. For `j > 0`, `Mrk` gives a homeomorphism `Θ` only, and `Q` is *not* holomorphic. What holds: `Q` is continuous, injective and open, and a.e. leaf lands. **Proposal: replace `holo` by `ContinuousOn (Q i) (Bx (W i))` and openness.** The use of analyticity (`StartV`: a leaf meets the rays finitely often) can be replaced: near its end points the leaf meets no ray of `Th`, since the closed rays do not contain points of petals other than the cusps; the compact rest can be replaced by a polygon inside the image of a thin rectangle around the leaf, and a polygon in general position meets the finitely many analytic rays finitely often.

*Status: done.* `BI.cross'` is used as it is. `SRec` (`SdA`) = rectangle with both maps, inverse to each other, and `near`. `Ends.meet`, `Ends.inj`, `Ends.disjoint` (`SdB`) = item 1. `Side`, `exists_side` (`SdD`) = item 4: exactly `q` marks in a period, the `q` sides of a period belong to the `q` petals, one each; `land`: a cluster value of `P` at a point of a side is in the petal of the side, or is the cusp. `Words`, `Words.inC_of` (`SdE`): EVERY curve in the strip from one side to the other, whose image lands off the cusps, has the class `SC.cl`. `Words.cl_rel`: the class depends on the side class up to deck maps only, and is reversed with it. `Words.trv_of`: a nontrivial side class has a nontrivial `Cl`; the injectivity it needs is `Nc.strip_inj` (T11), so `Sd.trv_iff`: `Cl` trivial iff the side class is trivial, without a hypothesis.
*Used from the other half:* `Nest`, with the new field `sect` (two petals of one flower lie in different sectors of its rays), and `Mrk` (`MLC/MrkA.lean`), with `Θ '' U = univ`. `U` has to be bounded.

**(R2) Almost every leaf lands in the plane, at a point that is not a cusp. True, and PROVED in Lean: `Pw.leaves_land` (`MLC/PwF.lean`).**
For `q` holomorphic and injective on `Bx W` with bounded image, and any **countable** `A ⊆ ℂ`: for a.e. `x ∈ (0,W)` the leaf converges at both ends to points outside `A`, and does not meet `A` in between. *Proof.* The leaves of infinite length for `|dz|`, or for `|dz|/(|z-a||log|z-a||)` at some `a ∈ A`, have width 0 (`Pw.pw_eq_zero`, `Pw.cusp_area`, `Pw.cusp_len`), so measure 0 (`Pw.leaf_lower`).
* *Which `A`.* For the pieces take `A` = the image under `ι^N` of the finite set of all cusps of times `≤ N`. Then no lift of a leaf meets a cusp, inside or at its ends.
* *The end point is in `C`:* the leaf tends to the line of the strip, use `collar`. It is in `U`, where `Θ` is continuous; so the leaf `Θ∘P∘Φ` lands too, at a point of a petal that is not a cusp.
* *Also useful for `Marks`:* the lift of a ray that lands at `a_i` converges to a point of the line. In Lean for every curve of the strip with a convergent image: `Sd.conv` (`SdC`). Two such curves with the same end point have images with the same limit: `Sd.koebe`, by half circles around the point.

## 5. Packages

| | package | content | status in the library | lines (guess) | needs |
|---|---|---|---|---|---|
| Q | quoted facts | section 1 | **as it is** | 0 | — |
| A1 (done, `PwA`) | widths [BB] | `W1`-`W4`, `LeafLower'` | new, shared; length-area as in `CanonC.LA`, `WeightWidthA` | (in [BB]) | — |
| A2 (done, `PwB`) | bridges [BB] | `ClassWidth` (now `wid - 2 ≤ pw ≤ wid`; with `=` it is false), `NontrivLe`; curves of infinite flat length have `pw = 0`, so almost every piece lands at a point of the line; landing in the plane: `PwF`, (R2) | new, shared; `QuadMap`, `Rec` proved | (in [BB]) | A1 |
| A6 | `Filled`, `Tower` for `j > 0` | [BB], with one-step maps | new, shared; `smoothMRMT` proved | (in [BB]) | — |
| B1 (done, `PwC`, `PwD`) | monotonicity | `LeWidthHolo`; `SideMono`; flower version | **new, easy** | 250-450 | A1 |
| B2 (done, `SdA`-`SdH`, `MrkA`) | side classes | `Marks`, `SC`, rectangles for two intervals, disjointness and hops, petals and words of the sides, `Nc.Real`, the finite family with its number: `Sd.exists_flat` | new, on `BI.cross'`, `QuadMap`, `CanonProof.count` | about 2600 | A1, A2, Q, `Nest`, `Mrk` |
| B3 (done, `LcA`-`LcD`) | light classes (G2) | `Lc.light_le`, constant `Lc.lightC p q θ`; `Lc.top_hop` (full sides and width `∞` only for hops and trivial classes) | new, on `exists_fam`, `Rec`, `Walks.end_area` | about 900 | B2, Q |
| B4 (done, `TwA`-`TwC`) | tower | `Imm`, `Tower`, compositions `ft`, `f_lift`, `f_uniq`; boundary values of lifts `Bd`, `Imm.height`, `side_le` ((G1.3) for marks that are pulled back); instances `tower_poly`, `tower_model` for `j = 0` | new | about 470 | — |
| B5 (done, `PnA`, `PnB`) | pieces | gaps of a compact set of times, landing (`Pn.land_lift`), a piece in the covers of its two ends (`Pn.piece`), its side classes upstairs and downstairs (`Pn.push`). It is not needed that all but finitely many pieces are trivial | new | 270 | A2, B4 |
| B6 (done, `PnC`-`PnF`) | good leaves (G3), invariance and alignment | `Pn.Good`; `Pn.mass_le`: complete lifts that are not good have mass `≤ massC p q N ϑ`; `Pn.pairStep`, `Pn.step`: `X_t ⊆ 𝓡(X_{t+1})`; `Pn.leaves_aligned`, `Pn.leaves_leaf` (as `Nc.Leaf`), `Pn.leaves_poly` (`J = 0`). Hypotheses: `Nest`, `Tower`, all `U k` bounded, `Pair` at the levels 0, 1, `h i ≤ 1` | new | 680 | B1, B3, B5, `Ga.align`, `Pair` (T14) |
| B7 (done, `PnG`-`PnJ`) | star metrics (G5), series law | `Pn.star_len`: for disjoint sheets with weights `w` a measurable `L` with `∫ L² ≤ Σ w² W`, `Σ w ≤ L ℓ` over the pieces of `ℓ`; `Pn.nar_mass`: pieces that stay at distance `< 1` from a vertical side have bounded mass; `Pn.star_metrics`: all of this for pieces in stars (`AtStar`), one set `G` for all times `t ≤ N`. Changed: threshold 3 instead of 5; the metric is pushed to `U 0`, so neither the set of leaves nor the choice of the lifts has to be measurable | new, on `AtStar.eqv`, `StarMid`, `LiftUnique`, `Listed`, `Complete` | 820 | A1, B6, T12 |
| B8 | G6, G7, G8 | masses; choice of `Q` and of the arc; `δ₁ = δ²/(1600b²2^{4b+4})` | new, mostly real arithmetic | 600-1000 | B6, B7, (S1)-(S5) |
| B9 (done, `PnK`, `PnL`) | (H3), (H4′) from the stars | in `U (sp)`, for all towers (`J ≥ 0`): `Pn.lifted_star` (`Fl.Lifted`), `Pn.good_star` (all fields of `Fl.Good`), `Pn.star_lift` (both, for the leaves of a canonical rectangle whose pieces in stars are over one center `x`, and at most one), `Pn.wave_star` (`Fl.Wave`). (Since Dec 23 the hypothesis `one` has the premise that the star point `y` is over a center, `Θs 0 (𝐟^t y) ∈ Z`.) `inner` is not needed: that there is a piece at `x`, and that its arc is `A a` with the right orientation, follows from the islands. `Pn.mem_lvl`: the markings of all times agree on the little sets. `Pn.adj_lvl`: an inner center is a point of the little sets of its flowers; `Pn.poly_lvl`: the hypotheses hold together for `J = 0`. The numbers and (S4) are in B8 | new | 450 | `star_metrics`, `FlE`, `FlI` |

Total B1-B9: **about 4k-7k lines**, besides A1, A2, A6 and the topological half. In `DL-verdict.md` the whole of (AL) was guessed at 15k-30k; that included the counting of [Jas26a, §3], which is gone.
*Order.* B1-B7 and B9 are done. B8 (choice of the arc, numbers) is in `NcS`-`NcZ`.
*The hypotheses `Nest`, `Pair`, `Mrk`, `Tm` and those on the little sets* hold for every `Wd.Stage`, all `J` (`Pn.stage_marks`, `Pn.marks_all`; `PnM`-`PnQ`, 900 lines, T14 of `AL-blueprint-B.md`). No isotopy extension: the marking of `U 0` is extended from a neighborhood of `ι(Y 1)` by Schoenflies and Alexander's cone (`Pn.ho_ext`), the next ones are square roots (`Pn.ho_lift`), and the words agree by a homotopy in the coordinate of the exterior of `ι(Y 1)` (`Pn.ret_htpy`, `Pn.word_same`).
*Safe in any case:* A1, A2, B1. B2-B9 are useful only if the topological half holds.

## 6. Traps

* `2.3(c)` for `ι`: do not use `width_le_arc`; `InjOn χ` can fail for lifts of immersions, and nothing gives it for `j > 0`. (For `j = 0` it is true, but `LeWidthHolo` covers both.)
* (W3) gives `pw (image) ≤ pw (curves)`. For pieces one needs the other direction: (W4) with the factor `2^t` (`AL-check-3.md`, R-b).
* `LightLe` needs local widths `≥ 1` (`h i ≤ 1`). For `U k` this comes from `W_i(U k) ≥ W_i(U 0) ≥ K/2`.
* Hops have width `∞`; there is no canonical rectangle for them (small ones exist, (R1)). Every statement on rectangles of side classes must exclude common end points.
* Whether a mark goes to a mark under the lift of `ι`: in `Tw.side_le` the marks upstairs are *defined* as the pullbacks (`Marks.pull`), so this is true by definition. For marks that come from `exists_side` upstairs one would have to use an access path to the cusp near `C_i`, where `ι` is injective. The cusps of `(𝐟^t)⁻¹(C)` never have to be named in this half.
* `Tower.i_pre` is needed for each `C k i` separately; for unions it would not say that the numbering is kept.
* The constants: `K₀` may depend on `p, b, δ, T`; `T` and `δ₁` may not depend on `p`. In Lean: `∀ b δ, ∃ T δ₁, ∀ p, ∃ K₀, …`, with `p ≥ 100 ∨ j = 0`.

## 7. Core statements (compiled)

*This was the plan. Since then: `Tower` is in `MLC/TwA.lean` (the `i_*` fields are now one structure `Imm`), `Marks`, `SC` in `MLC/SdB.lean` (`SC` has two intervals `(s,t)`, `(u,v)` inside the sides), and `CrossLe` is not needed (section 3 (c)). The files are what counts.*

`B8` and the interface of section 4 are *not* written in Lean yet: they depend on how the other half represents stars.
```lean
import MLC.Canonical
import MLC.AlignProjA
import MLC.WeightWidthA
import MLC.QuadMapC
import MLC.CoreAD
import MLC.ArcFromA
import MLC.SfM
import MLC.UzD
import MLC.UnifC
import MLC.Schoen
import MLC.PlaneRestB
import MLC.CaraC

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.BlueA
open MLC.Funnel MLC.Surf MLC.CanonProof

/-! ## Curves and width, as in `Bounds-blueprint.md` -/
structure Cv where
  a : ℝ
  b : ℝ
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  X : Set ℝ
  lt : a < b
  cont : ContinuousOn γ (Ioo a b)
  cnt : X.Countable
  der : ∀ t ∈ Ioo a b \ X, HasDerivAt γ (γ' t) t
noncomputable def Cv.len (ρ : ℂ → ℝ≥0∞) (c : Cv) : ℝ≥0∞ := ∫⁻ t in Ioo c.a c.b, ρ (c.γ t) * ENNReal.ofReal ‖c.γ' t‖
def Adm (ρ : ℂ → ℝ≥0∞) (Γ : Set Cv) : Prop := Measurable ρ ∧ ∀ c ∈ Γ, 1 ≤ c.len ρ
noncomputable def pw (Γ : Set Cv) : ℝ≥0∞ := ⨅ (ρ : ℂ → ℝ≥0∞) (_ : Adm ρ Γ), ∫⁻ z, ρ z ^ 2
def In (c : Cv) (D : Set ℂ) : Prop := ∀ t ∈ Ioo c.a c.b, c.γ t ∈ D

/-! ## 1. The quoted facts, without hypotheses -/
theorem riemannMapping : Ident.RiemannMapping := Unif.riemannMapping Uz.planeUnif schoenflies
theorem arcCount : ArcCount := ArcFrom.arcCount Sf.arcBound_all ArcCnt.punctRank (PlaneRest.collapseFact riemannMapping (Cara.caratheodory schoenflies))
theorem canonicalComplete' : CanonicalComplete 53 :=
  canonicalComplete riemannMapping QuadMap.quadMap Uz.planeUnif (CoreA.coreArea (extRiemann riemannMapping)) arcCount

/-- a leaf of a rectangle -/
def Leaf (q : ℂ → ℂ) (x : ℝ) (c : Cv) : Prop := c.a = 0 ∧ c.b = 1 ∧ ∀ y ∈ Ioo (0 : ℝ) 1, c.γ y = q (x + y * I)
/-- `LeafLower` for ALL sets of leaves (outer measure): the sets of bad leaves need not be shown to be measurable -/
def LeafLower' : Prop := ∀ (W : ℝ) (q : ℂ → ℂ), DifferentiableOn ℂ q (Bx W) → InjOn q (Bx W) → ∀ X ⊆ Ioo 0 W, volume X ≤ pw {c | ∃ x ∈ X, Leaf q x c}

/-! ## 2. Monotonicity without injectivity (G1.3) -/
/-- a holomorphic map of rectangles that takes bottom to bottom and top to top; NOT injective -/
def LeWidthHolo : Prop := ∀ (A B : ℝ) (G : ℂ → ℂ), 0 < A → 0 < B → DifferentiableOn ℂ G (Bx A) → MapsTo G (Bx A) (Bx B) →
  (∀ x ∈ Ioo 0 A, Tendsto (fun y : ℝ => (G (x + y * I)).im) (𝓝[>] 0) (𝓝 0)) → (∀ x ∈ Ioo 0 A, Tendsto (fun y : ℝ => (G (x + y * I)).im) (𝓝[<] 1) (𝓝 1)) → A ≤ B

/-! ## 3. The pair `(𝐟, ι)`, one step at a time -/
/-- `U k` = `𝕌^k`, `C k i` = the copy of `C_i` in it. `fs k`, `is k : U (k+1) → U k`. For `j = 0`: `is k = id`. -/
structure Tower (p : ℕ) [NeZero p] (U : ℕ → Set ℂ) (C : ℕ → ZMod p → Set ℂ) (fs is : ℕ → ℂ → ℂ) : Prop where
  holes : ∀ k, Holes (U k) (C k)
  f_holo : ∀ k, DifferentiableOn ℂ (fs k) (U (k + 1))
  f_cover : ∀ k, ∃ hm : MapsTo (fs k) (U (k + 1) \ fs k ⁻¹' ⋃ i, C k i) (U k \ ⋃ i, C k i), IsCoveringMap hm.restrict
  f_maps : ∀ k, MapsTo (fs k) (U (k + 1)) (U k)
  f_two : ∀ k, ∀ w ∈ U k, {z ∈ U (k + 1) | fs k z = w}.encard ≤ 2
  f_cyc : ∀ k i, fs k '' C (k + 1) i = C k (i + 1)
  f_crit : ∀ k, {z ∈ U (k + 1) | deriv (fs k) z = 0} ⊆ C (k + 1) 0
  i_holo : ∀ k, DifferentiableOn ℂ (is k) (U (k + 1))
  i_maps : ∀ k, MapsTo (is k) (U (k + 1)) (U k)
  i_imm : ∀ k, ∀ z ∈ U (k + 1), deriv (is k) z ≠ 0
  i_pre : ∀ k i, U (k + 1) ∩ is k ⁻¹' C k i = C (k + 1) i
  i_img : ∀ k i, is k '' C (k + 1) i = C k i
  i_near : ∀ k i, ∃ O, IsOpen O ∧ C (k + 1) i ⊆ O ∧ O ⊆ U (k + 1) ∧ InjOn (is k) O
  comm : ∀ k, ∀ z ∈ U (k + 2), fs k (is (k + 1) z) = is k (fs (k + 1) z)

/-! ## 4. Side classes -/
/-- the cusps at the lower line of the strip of `C_i`: `x i n`, `n ∈ ℤ`, `q` of them in one period -/
structure Marks {p : ℕ} (q : ℕ) (x : ZMod p → ℤ → ℝ) : Prop where
  two_le : 2 ≤ q
  mono : ∀ i, StrictMono (x i)
  per : ∀ i n, x i (n + q) = x i n + 1

/-- A side class: a lift `T` between the strips of the two ends (NOT required to be nontrivial: `T = z + n` gives the classes around petals of one flower) and the two sides -/
structure SC {p : ℕ} (P : ZMod p → ℂ → ℂ) (h : ZMod p → ℝ) where
  e : ZMod p
  f : ZMod p
  T : ℂ → ℂ
  T' : ℂ → ℂ
  L : Lift (P e) (P f) (h e) (h f) T T'
  k : ℤ
  k' : ℤ

namespace SC
variable {p : ℕ} {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ}
/-- the curves of the class, in the strip -/
def Fam (x : ZMod p → ℤ → ℝ) (σ : SC P h) : Set Cv := {c | In c (S (h σ.e)) ∧ ∃ s ∈ Ioo (x σ.e σ.k) (x σ.e (σ.k + 1)), ∃ s' ∈ Ioo (x σ.f σ.k') (x σ.f (σ.k' + 1)),
  Tendsto c.γ (𝓝[>] c.a) (𝓝 (s : ℂ)) ∧ Tendsto (fun t => σ.T (c.γ t)) (𝓝[<] c.b) (𝓝 (s' : ℂ))}
/-- `W_S(σ)` -/
noncomputable def w (x : ZMod p → ℤ → ℝ) (σ : SC P h) : ℝ≥0∞ := pw (σ.Fam x)
/-- `T` is a translation, and the sides differ by `d` -/
def Off (q : ℕ) (d : ℤ) (σ : SC P h) : Prop := σ.e = σ.f ∧ ∃ n : ℤ, (∀ z ∈ S (h σ.e), σ.T z = z + n) ∧ σ.k' = σ.k + n * q + d
def Trv (q : ℕ) (σ : SC P h) : Prop := σ.Off q 0
def Hop (q : ℕ) (σ : SC P h) : Prop := σ.Off q 1 ∨ σ.Off q (-1)
/-- a curve of the plane that belongs to the class -/
def Mem (x : ZMod p → ℤ → ℝ) (σ : SC P h) (c : Cv) : Prop := ∃ g ∈ σ.Fam x, g.a = c.a ∧ g.b = c.b ∧ ∀ t ∈ Ioo g.a g.b, c.γ t = P σ.e (g.γ t)
end SC

/-- (G1.3) for classes, `χ`, `χ'` the lifts of `ι` at the two ends -/
def SideMono : Prop := ∀ (p q : ℕ) [NeZero p] (P P₁ : ZMod p → ℂ → ℂ) (h h₁ : ZMod p → ℝ) (x x₁ : ZMod p → ℤ → ℝ), Marks q x → Marks q x₁ →
  ∀ (σ : SC P h) (σ₁ : SC P₁ h₁) (χ χ' : ℂ → ℂ), σ.e = σ₁.e → σ.f = σ₁.f → DifferentiableOn ℂ χ (S (h σ.e)) → MapsTo χ (S (h σ.e)) (S (h₁ σ₁.e)) → MapsTo χ' (S (h σ.f)) (S (h₁ σ₁.f)) →
  (∀ z ∈ S (h σ.e), χ' (σ.T z) = σ₁.T (χ z)) →
  (∀ s ∈ Ioo (x σ.e σ.k) (x σ.e (σ.k + 1)), ∃ u ∈ Ioo (x₁ σ₁.e σ₁.k) (x₁ σ₁.e (σ₁.k + 1)), Tendsto χ (𝓝[S (h σ.e)] (s : ℂ)) (𝓝 (u : ℂ))) →
  (∀ s ∈ Ioo (x σ.f σ.k') (x σ.f (σ.k' + 1)), ∃ u ∈ Ioo (x₁ σ₁.f σ₁.k') (x₁ σ₁.f (σ₁.k' + 1)), Tendsto χ' (𝓝[S (h σ.f)] (s : ℂ)) (𝓝 (u : ℂ))) → σ.w x ≤ σ₁.w x₁

/-- **(G2)**, proved as `Lc.light_le` (`LcD.lean`): all sides `k` of the flower `e` at once, only `h e ≤ 1` is needed, and `¬ Trv`, `¬ Hop` are not hypotheses: `w ≤ θ < ∞` excludes hops and trivial classes that have width `∞`.
`lightC p q θ = 1 + q (2q+1) θ + 53 p + 28 p (4 + (q+1)² θ)`, finite for `θ < ∞` (`lightC_ne_top`). -/
def LightLe : Prop := ∀ {p q : ℕ} [NeZero p] {U : Set ℂ} {C : ZMod p → Set ℂ} {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ} {x : ZMod p → ℤ → ℝ},
  Holes U C → (∀ i, Height.AnnularCover U (⋃ i, C i) (C i) (h i) (P i)) → Marks q x →
  ∀ e, h e ≤ 1 → ∀ θ : ℝ≥0∞, pw {c | ∃ b : SC P h x, b.e = e ∧ b.Full ∧ b.w ≤ θ ∧ b.Mem c} ≤ lightC p q θ

/-- (G1.4) crossing classes in one strip: `a₁ < b₁ < a₂ < b₂` as positions of four sides on the lower line -/
def CrossLe : Prop := ∀ (h : ℝ) (I₁ I₂ I₃ I₄ : Set ℝ), 0 < h → (∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃, ∀ d ∈ I₄, a < b ∧ b < c ∧ c < d) →
  let F := fun I J : Set ℝ => {c : Cv | In c (S h) ∧ ∃ s ∈ I, ∃ s' ∈ J, Tendsto c.γ (𝓝[>] c.a) (𝓝 (s : ℂ)) ∧ Tendsto c.γ (𝓝[<] c.b) (𝓝 (s' : ℂ))}
  pw (F I₁ I₃) * pw (F I₂ I₄) ≤ 1

end MLC.BlueA
#print axioms MLC.BlueA.canonicalComplete'
```
* `Tower` for `j = 0`: `U k = f_c^{-k}(V)`, `C k i = C_i`, `is k = id`, `fs k = f_c`.
* `SC` allows `T = z + n`, so that classes around petals of one flower and arcs between flowers are one type. `Trv`, `Hop` are the two exceptions.
* `LightLe` has no dynamics: any marks, any `K`. The proof of G2 uses nothing else.

# Blueprint, second version: from (AL) to bounded widths, and the input of Part B

By a05c…. Replaces the first version (Claim A, `PairM`, `ShortEnd`: all gone). For the chain as in `Chain.md`, sections 2.1-2.10, with the repairs of `Middle-check.md`.
[Dep] = `DL-depth.md`, [W] = `DL-waves.md`, [Br] = `DL-bridge.md`, [Fr] = `DL-frame.md`, [AP] = `AL-proof.md`, [AB] = `AL-blueprint-A.md`, [PB] = `PartB-blueprint.md`, [MC] = `Middle-check.md`.
**The Lean text of section 8 compiles** (`./check.sh`, scratch file `tn/bp3.lean`, imports `MLC.PwE, PwD, TwA, Canonical, WrC, Reduction, Tun`). That shows the statements are well formed, not that they are true. I checked them by hand only, and say below where I am not sure.

## 0. What is in Lean already, what is not

| | in `MLC/` | by |
|---|---|---|
| width `pw`, (W1)-(W4), leaves, `pwZ`, `Triv`/`Nontriv`, `nontriv_le`, `class_le`/`le_class` (`W-2 ≤ pw(class) ≤ W`, **not** `=`), `le_width_holo`, side classes, `dich`, `side_mono` | `PwA`-`PwD`, `PwF` | a694 (A1, A2, B1) |
| J8: annular covers exist, with the `AC` record | `PwE.exists_annular`, `exists_annular_family` | a694 |
| `Tw.Tower` (one-step maps), compositions `Tw.ft`, `comm'`, `imm`, `f_fib`, `f_lift`, `f_uniq`; instance `j = 0` (`tower_poly`) | `TwA` | a694 |
| canonical diagram for all disks minus `p ≥ 2` full continua (`CanonicalComplete 53`), Riemann mapping, uniformization, `smoothMRMT`, straightening (`TnE.straighten'`, `DhA`) | library | — |
| Mathlib: path and homotopy lifting, `monodromy_theorem`, `liftPath_apply_one_eq_of_homotopicRel`, `exp` is a covering | Mathlib | — |
| **everything else in this note** | nothing | — |

## 0a. Status in Lean (namespace `MLC.Fl`)

* `FlA`: common statement of (H1)-(H4′): `Wave`, with `Rect`, `Isl`, `Little`, `Near`, `Lifted`, `Good`; agreed with a694. `rect_of_listed` proved.
* `FlB`: `ann` (A6c). `FlC`: `Filled` (six new fields: `k_*`, `ac`), `lift_uniq`, `lift_filled` (A6b), `lift_disk` (A6c), all proved.
* `FlD`: `Uk`, `Kk`, `Yk`, `Bush`, `Flowers`, `Proj`. Instances: `filled_self`, `bush_poly` (all of `j = 0`), `flowers_model` (needs `BasinJordan`).
* `FlE`: `near_lift`: `Lifted.near` from `StarNear` of a657.
* `FlF`: `FillExists`, statement. **`FlM`: `fillExists`, its proof (A6a done).** `FlG`: `tw_proper`, `tw_proper_t`: `fs k`, `ft fs k t` are proper.
* `FlH`: **the primary islands**: `isl_eq`: `Isl t i = L t i ∩ (𝐟^t)⁻¹(C 0 (i+t))`; compact, connected, full. From `Tower` alone: `tw_onto`, `tw_onto_t` (the steps are onto), `isl_maps`, `isl_disj` (islands disjoint).
* `FlI`: `lifted_mk` (`Lifted.low`, `far` from `near`); `good_left`, `good_right` (`Good.left`, `right` from triviality downstairs).
* `FlJ`: **instances of `Little`**: `little_of_proj` (from `Tower`, `Proj` and `Petals`, any `j`); `little_chain` (two consecutive satellite levels of a chain, `j = 0`; `Tower` too).
* `FlK`: `canonical'` (`canonicalComplete` without hypotheses); `arc_of_rect`, `rect_of_wide`: from an embedded rectangle to its class and back (loss 2).
* `FlL`: **an instance of `Wave`**: `Model.wave_model` (`ball 0 10`, two islands, `𝐟 = -z`, `ι = id`, one rectangle). It has no critical point and no part of the islands outside the holes, so it does not test `Good.left`, `Good.right`; for these see the hand test in section 7a.
* `FlN`: **A6d done**: `bush_chain` (`Bush`, the bush of `0`), `bush_chain_all` (every bush of the level), `flowers_chain` (`Flowers`), `petals_bush` (`Petals`), all for `Nc.Chain` and levels `1 ≤ J < N`.
* `FlO`: `cov_of_proper` (proper + no critical points ⇒ covering); `LiftC.strip_inv`, `lift_proper`, `lift_two`: **the lift of a covering between filled covers is proper, and at most two to one if it is so near the base**.
* `FlP`: **A6e, part 1, done**: `tower_exists` (`Bush` + `Flowers` ⇒ `TowerX`: `Tower`, `Proj`, `U k` bounded, critical point, facts on `Y' k`); `tower_chain` (for `Nc.Chain`, `1 ≤ J < N`, with `Little`).
* `FlQ`: `stageEx : Wd.StageEx` (the form that package F uses, `WdH`).
* `FlR`: `lvs_shift`: **the levels `n (j+k) / n j` of the renormalized parameter `d`** (`Wd.Lvs`), `d` from the shifted itinerary, with `HRes c (n j) d`; `lvs_conj`: the hybrid conjugacy maps petals to petals, flowers to flowers.
* `FlS`: **A6e, part 2, done, for EVERY `Wd.Stage`** (`J = 0` too): `stage_towerX` (the facts `TowerX`), `stage_down` (`Down`: the conjugacy `Θ₀` at level `0`). So `Stage` needs no new field.
* `StarNear` is proved by a657: `Nc.starNear` in `NcI`. Open: the widths (a694, B8); the marking T14 itself (a657), from `stage_down`.

## 1. Decisions

* **Kept from the first version.** One width (`pw`, curves `Cv`); classes as lifts to strips; local widths as `1/h` of `Height.AnnularCover`; the wave part stated on strips.
* **New. `Filled` + `Tw.Tower` + `Proj`.** `𝕌^k` is the filled annular cover of `U_{kP'}∖f^{-kP'}(𝔅^j)` at `Y_k`, **for each `k` separately** (`FillExists` at every level), as a plane disk. `𝐟`, `ι` are obtained by one lifting lemma (`LiftFilled`). `Proj` keeps the projections `π_k` and the copies `Y'_k`; `Tw.Tower` keeps what the analytic half of (AL) uses. Not a tower by double covers: that saves the dynamical input above level 0, but loses "`𝕌^k∖Y'_k` is the annular cover", which Theorem A′ and Part B use.
* **New. No `PairM`, no `Bounds`, no `ψ•`, no restriction with one modulus.** The only restrictions are those of (GR), one level at a time, by compactness of `E_b`.
* **New. All bushes.** `Bush F V 𝔅 b₀ c₀` is about any bush (`b₀` any point of `𝔅^j`), as [PB, B6] needs.
* **Changed. The target** is `Bounded` (for every cover that exists), then `BddW` by J8. `Prop6Core` is pure arithmetic with the per-level statement as hypothesis.

## 2. The chain as Lean statements

| `Chain.md` | statement (section 8) | proof (hand) | status of the proof in Lean | needs |
|---|---|---|---|---|
| 2.1 (GR) | `Growth` | [Fr, 2] + [MC 3.7] | new; straightening in library | G |
| 2.2 widths of one level | lemma of B6 / D1: `[w_n/2, w_n]` | [Br 1, Correction]; [MC 3.1] | new | A6, `SchwarzAnn` |
| 2.3 [Dep, L. 1, 2] | `WidthLow`, `WidthUp` | [Dep]; [MC 3.1] | new | A6 |
| 2.4 [Dep, L. 3] | `MaxLemma` | [Dep] | new, real analysis | — |
| 2.5, 2.6 [Dep, L. 4′]: (ii) on average | package Count (section 4) | `AL-average.md` 3 | the count is in `Walks.lean`; to be adapted to `Tw.ft` | `Tw.Tower`, `FlG`, `FlH` |
| 2.7 (AL) | interface only (section 5) | [AP] | [AB] | A6 |
| 2.8 waves, [Dep, L. 5] | `FarArcs`, `QI`, `Series`, `Crossing`; Lemma 5: interface (section 5) | [W], [Br], [Dep, 5], [MC 2] | new | A6, W |
| 2.9 [Dep, Prop. 6] | `Prop6Core` + the per-level step (section 5) | [Dep] | new, arithmetic | all above |
| 2.10 | `Bounded`, `BddWOf` | J7-J9 | new, short | `PwE` |

## 3. Packages

Sizes: Lean lines, guessed by comparison with files of the same kind: `PwA`-`PwF` (1660 lines for widths and their laws), `TwA` (281), `CoverA`+`CoverB` (730, annular covers from the exterior Riemann map), `MrA`+`MrB` (300, `smoothMRMT` from the library MRMT). The guesses are ±50%.

### A6: the tower (I do this next, files `MLC/FlA.lean`, … ; `TwA` is a694's)

**A6a `FillExists`** (`Filled`). **Done: `FlM` (347 lines).** *Picture:* "fill the island back in". *Replacement:* a stretch, no welding of circles.
1. `P : S h → U∖𝒦` is injective mod 1 on a low strip `S ε`; `D₀ = K ∪ P(S ε) ⊆ U` is open, and its hull is in it (`ann_full`, `ann_hull`).
2. `σ(x+iy) = x + i s(y)`, `s` smooth, `s(y) = y` for `y ≤ ε/2`, `s(ε) = h`: a diffeomorphism `S ε → S h` with bounded dilatation. `g = id` near `K`, `g(P z) = P(σ z)`.
3. `smoothMRMT` gives `w` with `ρ = g ∘ w⁻¹` holomorphic. `D = w(D₀)`, `K' = w(K)`, `E = w ∘ P ∘ σ⁻¹`; `D` is a disk by the Riemann mapping theorem.

The first plan (reflection principle, interpolation in log coordinates; 900-1600 lines) is not needed, because `g = id` near `K`.

**A6b `LiftFilled`, `LiftUniq`.** *Picture:* "the map lifts, since it lifts near the island". *Replacement:* lift `G∘E₁` from the strip `S h₁` (convex) by `AC.lift`; near the lower line `G∘E₁` lies in a thin punctured neighbourhood of `K`, which by `AC.onto` and `AC.inj` is the homeomorphic image of `S(t)/ℤ`; the sheets over it are disjoint (`inj` ⇒ a deck transformation with a fixed point is a translation), so the lift stays in one sheet and `T(z+1) - T(z)` is a constant integer `d`. Glue with `g₀` near `K₁'`. `LiftUniq`: the set where two lifts agree is open (local homeomorphism) and closed. *Size:* 400-700. *Used for:* `𝐟_k` (`G = F∘π_{k+1}`, `g₀ = (π_k|near)⁻¹∘F∘π_{k+1}`, `d = 2`), `ι_k` (`G = π_{k+1}`, `g₀` from `LiftDisk`, `d = 1`), the pairs of [PB, B6] (`G = f∘π`, `d = 1, 2`), and the degree-one map of D1.

**A6c `Ann`, `LiftDisk`.** *Picture:* "a loop around `Y_{k+1}` is homotopic to one around `Y_k`, since `Y_{k+1}` contains no other component" (also J3 of `Chain.md`, [MC 3.1], [PB, B6]). This is the one place where the hand proofs use homotopy in the plane; the lift `ι` exists **only** because of it. *Replacement:* `Ann` = "a disk minus a full continuum is an annulus": the annular cover of `O∖K` is injective mod 1. Proof: `u = Θ_K ∘ P` maps the strip into `{|w|>1}`; `Ã = exp⁻¹(Θ_K(O∖K)) ∩ {Re > 0}` is connected (lift paths by `exp`) and has the hull property (a point of `exp⁻¹Θ_K(Oᶜ)` is joined to `Re = ∞` by a lifted path in `Θ_K(ℂ∖𝔻)` — in the Riemann chart of `O`, so `Oᶜ` is path connected), so it is a Riemann image, simply connected; the lift `S h → Ã` of `u` is then injective (monodromy theorem, Mathlib), and `L(z+1) = L(z) + 2πi` by the collar. `LiftDisk` follows: the inclusion `O∖K ⊂ U∖𝒦` lifts with `d = 1` (A6b argument), and `O` lifts injectively. *Size:* 400-900. *Risk:* moderate (point-set topology in the hull property).

**A6d `Bush`, `Flowers`. Done: `FlN` (535 lines).** Indices: `𝔅 = PBw.Lit c (n J)`, `F = f^P`, `P = n (J-1)`, `V = {G_c < 1}`, `b₀ = c₀ = 0`; flowers `C i = Rg.Bsh c (n (N-1)) (n N) (P i)`, `p P = n (N-1)`, `1 ≤ J < N`. The hand level is `j = J - 1`.
*Picture:* "`Y_k ⊂ K^j`, which contains no other bush". *Replacement:* a **cage** (`Cage`): sets `D i ⊇ B i` that meet no other `B j`, with `f⁻¹(D (i+1)) ⊆ D i ∪ -D i`, disjoint for `i ≠ 0`, and `f⁻¹(D 1) ⊆ D 0`. Then each component of `f^{-s}(𝔅)` at `B i` is in `D i` (`Cage.sub_D`), by induction on `s`; (Y-b) is `Cage.cut`, by induction on the earlier time.
(Y-c): `f^P = f^r ∘ f ∘ f^l`, the outer maps injective near the component (`Cage.inj_iter`). `D i` = the little sets of the level before; `D 0 = ℂ` for `J = 1`. No quadratic-like restriction, no tuning.

**A6e `TowerExists`, `Pre12`, (1.1).** `FillExists` at each level (input from `PwE.exists_annular` with `Bush.fin/full/nontriv`), `𝐟_k`, `ι_k` by A6b, (1.1) by `LiftUniq` (both sides lift `F∘π_{k+2}` and agree near `Y'_{k+2}`), `Pre12` from `Proj.pi` and `𝔅 ⊂ F⁻¹𝔅` (two lines, as in [AP 1.2]), then the fields of `Tw.Tower`: `f_cover` (proper local homeomorphism off `C` ⇒ covering; check Mathlib for `IsProperMap` + local homeomorphism), `f_two` from `d = 2` and (Y-c), `f_crit` from (Y-c), `Imm` from `Pre12` and `Proj.cover.near`. *Size:* 500-900.
*Part 1 is done* (`FlO`, `FlP`, `FlQ`; 634 lines). The degree in the strips is not computed: the lift `T` of `𝐟_k` to the strips has an inverse (lift `P_k` through `F ∘ P_{k+1}`), so `T(z + 1) = T z + d` with `d ≠ 0`; properness follows from it, and `|d| ≤ 2` from (Y-c). `f_cover` = `cov_of_proper`.
*The final theorem* (fields collected from the answers of a694, a657, af82), for a chain and `1 ≤ J < N`. The first three items are `tower_chain`, the last one is `stage_down`:
* `Tw.Tower`; `Fl.Proj`; `Fl.Little` with `L k i ⊆ Y' k`; `U k` bounded for every `k`; `fs k` proper and onto (these two follow from `Tower`: `tw_proper`, `tw_onto`);
* `∀ k, ∃ c₀ ∈ C (k+1) 0, deriv (fs k) c₀ = 0` (af82; no degree statement is needed: Count makes its own from this line);
* `Y' k ⊆ is k '' Y' (k+1)`, `is k` injective near `Y' (k+1)`. **Not `=`** (a657 asked for `=`): `Y_{k+1} = F⁻¹(Y_k)` contains `-Y_k`, and the bush is not symmetric. `=` holds only for `𝔅 = K(f)`;
* for T14, at level `0` only: `stage_down` (`FlS`). An open `V` with `ι(Y' 1) ⊆ V ⊆ U 0`, `Θ₀ = ψ ∘ π_0` a topological embedding of `V`, `ψ` = the hybrid conjugacy of `f^P` near `Kn c P` to `f_d` (`Y_1 ⊆ Kn c P`: `y1_sub`); flowers to flowers,
  `Θ₀(L_i) = f_d^i(Kn d p)`, `Θ₀ ∘ 𝐟 = f_d ∘ Θ₀ ∘ ι` near `Y' 1`, `ι(Y' 1)` full. `Nest` for `d` is `Rg.nestEx`, from `Lvs b d …`. The marking `Mrk` of `U k` is made from it by a657.

### D: widths in `𝕍`

**D1 `WidthLow` + 2.2.** Lift `ρ∘P₁` to the strip of `V∖𝔅^n` at `C_i` (A6b argument, `d = 1` because `ρ` is injective near `C'_i`), then `SchwarzAnn` (hyperbolic translation length `π/h` decreases; [MC 3.1] uses the same). `SchwarzAnn`: Schwarz-Pick for the strip; check `Hyp*`, `Koebe*` in the library. 2.2 (`w_n/2 ≤ W_i(V) ≤ w_n`): [MC 3.1] + [Br 1, Correction], with A6b, A6c and A6d at level `n` (`F = f^k`, the component `B̂`). *Size:* 300-600.
**D2 `WidthUp`** (Lemma 2, upper half). Two proofs: (a) [Dep]: harmonic measure and fibre sums (no harmonic-function theory in the width files; new, 800-1500); (b) **with (W1), (W2):** a curve of the annular cover of `𝕍∖C` at `C'_i` either crosses `𝕍∖B'` (width `≤ 1/h`) or its `ρ`-image joins the ends of the annular cover of `V∖𝔅^n` at `C_i` (width `≤ W_i(V)`). The second alternative for curves that return to `C'_i` needs [Dep, Lemma 1] (`π₁`-injectivity of a disk with `p` holes into the plane domain), a generalization of `Ann` to several holes. I recommend (b) if `Ann` goes well; 500-1000. Same lemma replaces [W, Lemma 7(b)] ([MC 2]).
*Done in Lean* (`WdC`, `WdD`, `WdE`; by ac36…): `Wd.widthUp`, with two more hypotheses, `IsClosed Bn` and `Pt.Cont Ci`; (AL) (i), (iii) for the bushes of a chain: `Wd.al_i`, instance `Wd.al_i_model`.
*Gap in (b) as written:* a curve of the annular cover that escapes to `∂𝕍` crosses a lift of `𝕍∖B'`, but there are infinitely many such lifts, so (W1), (W2) do not bound the width of these curves by `1/h` ((W3) has the wrong direction).
*The proof in Lean:* neither (a) nor (b). `P₁ : S h₁ → 𝕍∖C`, `P₂ : S h₂ → V∖𝔅^n`, and `S m → 𝕍∖C'_i`, which is an annulus. `T : S h₁ → S h₂` lifts `ρ`, `T₃ : S h₁ → S m` lifts the inclusion, both of degree one. (1) `T` is injective over a neighbourhood of `B'`: `Wd.lift_inj`, the part of [Dep, Lemma 1] that is needed; instead of normal forms: a component of `P₂⁻¹(O)`, `O ⊃ B`, has no holes. (2) `Im z/h₁ ≤ Im T/h₂ + Im T₃/m` by the maximum principle: near the upper line `P₁ → ∂𝕍`, and `Im T₃ → m`, or `Im T → h₂` by (1). (3) Mean over a period: `1/h₁ ≤ 1/h₂ + 1/m`. (4) `m ≥ h`, since `𝕍∖B'` turns once around `C'_i` (`Wd.turn_le`).
[W, Lemma 7(b)] is not stated separately.

### K: replaced by the package Count (section 4; by af82…)

### W: the wave part ([W], [Br], [Dep 5])

| | content | proof | size |
|---|---|---|---|
| W1 | `FarArcs`, `QI`/`om`, [W] Lemmas 2, 3 (arcs over an interval, embedded core) | [W 1] | 400-700, on `PwD` (Möbius maps of the strip, `dich`) |
| W2 | `Series` ([W] Lemma 4 with [Br] Lemma 1) | [W 1], [Br 2] | 200-400 |
| W3 | `Crossing` ([W] Lemma 5), with [MC 3.6]; **`E` = one little set**, intervals given by rays (`Side`) | [W 3], `W4-blueprint.md` 1 | 200-400 |
| W4 | **new route** (af50…, `W4-blueprint.md`, statements `tests/BlueW.lean`; under review by af30…): `Remove`, `PullSec`, `Tree`, `Fat`, `Marks`, `Obst`, `WaveSide`, `ObstSide`, `Separ`, `Island`, `Pos`, `Behind`. It replaces (2.0)-(2.8), `T₂ ⊃ P_t`, `Υ`; no prime ends | `W4-blueprint.md` 2 | 1500-2600 |
| W5 | Theorem B (Wave Lemma), Cor. 6, Lemma 7 (a); (b) replaced by D2 ([MC 2]). Input from W4: `Tree`, `WaveSide` | [W 4, 5] | 600-1200 |
| W6 | Theorem A′ in `𝕍` = [Dep, Lemma 5]: `𝕍'` = filled cover of `𝕍∖(𝔅^{n-1}∩B)` at `B'` (A6a again, inside `𝕍`), sections 6-7 of [W], [Br 3]. Input from W4: `ObstSide`, `Separ`, `Island`, `Marks`, `Pos`, `Behind` | [Dep 5], [Br 3], [W 6, 7] | 800-1500 |

**Does the new route fit `Wave` and `Filled`?** Yes, with one reading. `W4-blueprint.md`, section 1, says "`ρ⁻¹(𝒦)` is one copy (`Filled.pre`)". `Filled.pre` says this for `𝒦 = Kk F 𝔅 k`, **not** for `fill c`: `ρ⁻¹(fill c)` is larger than `Y'`, since `fill c` leaves the bush. This is sufficient if the little set `S` and the trees `T*` are in the component `Yk`: then `ρ⁻¹(S)` is one copy of `S`, `ρ` maps `𝕌∖S'` to `ℂ∖S`, and the halves can be pulled back. So W5, W6 must have `S ⊆ Yk`, `T* ⊆ Yk` as hypotheses.

*Pictures replaced:* "the arc over a side" → ends of the strip lift left/right of `(u,v)` (`QI`); "crossing the cut" → connectedness of an interval (`Crossing`); "the base of the rectangle is near `α`" → the real coordinate `c_s` and integer translates; "the sector before the critical one" → angles of rays (W4). These were in the first version; for W4 see the new route.

### G, F

**G `Growth`** ([Fr 2], [MC 3.7]): `E_b` closed (finite unions of closed copies), compactness gives one restriction `Y ⊂ {G < 1}` per level with dilatation `≤ Δ` after straightening; `w_n ≤ W(Y∖K_0) ≤ 2πΔⁿ` by A6c (`Y` meets no other bush). 600-1200; library: copies (`Tun`, `Tuned`), straightening.
**F** `MaxLemma`, `Prop6Core` (150-300; the statements stay, see the note at the start of section 8); the per-level step (section 5, 200-400); `Bounded` (100); `BddWOf` from `PwE` (50-100).

**Total** (without (AL)): A6 2800-5600, D 800-1600, Count 1500-3500, W 3700-7200, G 600-1200, F 500-900: **about 10k-20k lines**.

## 4. The package Count, in place of [KL]

**Decision.** (AL) needs (ii) only on average (`AL-average.md`, confirmed by `AL-average-check.md`). So `KLZ`, `QALaw`, `NoEscape` are dropped, [KL] is not used, and no Galois cover with a new width theory is needed. In their place:

> **Count** (= [Dep, Lemma 4′]). For `T`, `δ₁` there are `p₀`, `K₀` such that for a `Tw.Tower` with `p ≥ p₀`, `K ≥ K₀`, `W_i(𝕍) ≤ 2K`, `W(𝕍∖B) ≤ K`: the leaves of the canonical rectangles of `𝕍∖C` whose lift by `ft is 0 (Tp)` is not complete have total mass `≤ δ₁pK/100`.

*Proof:* the count of `MLC/Walks.lean` for `𝐟^N : 𝕌^N → 𝕍`, `N = Tp`; what changes there: `AL-average.md` 3.2, 3.3. *Size:* 1,500-3,500 (guess of its author). *By:* af82…, after T10.
*From the tower:* `𝐟^N` = `Tw.ft fs 0 N`, proper (`tw_proper_t`), a covering off the islands; one primary island over each `C_i`, as "the component that contains `C_i`" (`isl_eq`, `isl_conn`; for flowers `𝐟⁻¹(C_1) = C_0 ∪ F`, so it is not the whole preimage).
*Why not a planar [KL]:* the first version of this section (constants `c(p) ≍ p`, a network with `Y²/(XZ)` unbounded, the Galois cover of positive genus) is no longer needed.

## 5. Interfaces not yet in Lean

* **(AL) and Lemma 5.** Both speak of a canonical rectangle `R` of `𝕍∖C`, a set `𝒢` of its leaves, full lifts by `Tw.ft is 0 (sp)`, and (H4′): the lift is `α_a # γ'' # α_{a'}`, the components of `α_a ∖ C_a^{(sp)}` are `Triv` (lower line to lower line in the annular cover at `C_a^{(sp)}`), `γ''` in the class of the periodic lift. The rectangle and the class must be those of `canonicalComplete'` (`Canon`, `Quads`, `Arc`), the same objects as in [AB] B8. **I propose to fix one Lean statement of (H1)-(H4′) together with a694 before W6 and B8 are started**; it is the joint of the two halves.
* **The per-level step** for `Prop6Core`: for `c ∈ E_b`, `n ≥ 1`, `K = w_n ≥ K₁` with `w_k ≤ K` (`k < n`), `w_{n+i} ≤ λ^iK`: J3 gives (i), (iii) (`WidthLow`, `WidthUp`, 2.2), Count gives (ii) on average for `n ≥ m`, and `j = 0` with `2^{Tp}·2π` for `n < m`; (AL) gives `R, 𝒢` with `W(R) ≥ K/6`; Lemma 5 gives `C_δ W(R) ≤ max(w_{n-1}+w_j, w_{n+1})`. In Lean this is a theorem with (AL) and Lemma 5 as hypotheses, once their statements exist.

## 6. Order for several agents

1. **Now, in parallel:** (A6 is done); W1-W7: all with af50 now; D2(b)'s several-holes `Ann` after A6c; W1, W2, W3 (strips only, independent of A6); F (`MaxLemma`, `Prop6Core`, `BddWOf`); G; Count (af82…, after T10).
2. **After the (H4′) statement is fixed** (me + a694): W5, W6, B8, B9.
3. W4 can start at once but is the longest; it needs only rays and sectors, not A6.

## 7. Traps

* `class_le`/`le_class`: `pw(class) ∈ [W-2, W]`; the first version claimed equality.
* `p` means `P_n/P_j` in (AL), Lemma 4, `Tw.Tower`, but `P_n/P_{n-1}` in [W], [Br]; `m = s₀p ≤ 4b²+4b` only for the second ([MC 1]).
* `ι` is not injective; `Pre12` is for `Y'_k`, not for `B'` ([MC 3.3]).
* `LiftFilled` for `ι` needs the local lift `g₀` from `LiftDisk`; the "local" argument alone (image near `K`) does not apply, since `π_{k+1}(Y'_{k+1}) = Y_{k+1} ⊄ Y_k`.
* `Filled` at every level, not a tower of double covers: the latter has no `Proj.cover`, which 2.2 and Theorem A′ (i) use.
* `MaxLemma` needs `0 ≤ Δ` in this form; `Prop6Core` needs `1 ≤ m` (so that `n - m < n`).
* Hypothesis structures (`Filled`, `Bush`, `Flowers`) are checked for consistency only by hand (`Bush` holds for `F = z²`, `V = ball 0 2`, `𝔅 = closedBall 0 1`). Each `#check` of their fields should be read before use.

## 7a. A hand test of `Good.left`, `Good.right`, with a critical point

**Result: the two fields can be satisfied, they are not empty here, and they hold for the right reason.** Hand proof, one author, no second reader; the numbers are from a floating-point computation.

*Example.* `c = -1.4011552` (Feigenbaum), `N = 2`: periods `1, 2, 4`. `p = 2`, `𝐟 = f`, `ι = id`, `U k = Om c k`: the tower of `little_chain`. `L_i = f^i(Kn c 2)`, `C_i` = the bush of two sets of period 4 in `L_i`. Real traces:
* `C_1`: `[-1.41319, -1.04601]`, `C_0`: `[-0.30694, 0.59594]`; the meeting point of `L_1`, `L_0` is `α = -0.78497`.
* `c = -1.40116`, `f(c) = 0.56208`: **both outer ends of the traces are outside `[c, f(c)]`**. This is used below.

*Rectangle.* The real leaf is `λ = (-1.04601, -0.30694)`, from `C_1` to `C_0`; `b` = its class, `b.e = 1`, `b.f = 0`. In the strip of `C_1` all is symmetric about `ℝ`, so `λ` is the middle leaf of a rectangle (ends: an interval of the lower line, symmetric about the foot of `λ`, and the ideal interval of `b`). `Rect b W Φ`: the leaves at distance `< W/2` from it, `W` small. `P` is injective on them, since it is so near `λ` and near both ends.
All leaves are in a given neighbourhood `O` of the closure of `λ` if `W` is small. (*Cited, not proved here:* the leaves converge to `λ` also at the two ends, because the filled Julia set of a real polynomial is locally connected.) `Wave.near`: `λ ⊂ L_1 ∪ L_0`. `δ = 0`, `X` = all.

*Times* `t = 2` and `t = 2s₀`. The lift by `ι^t` is `g = c`. The islands are `L_i ∩ f^{-t}(C_i)`; their traces on `λ`:

| `t` | island of `C_1` ends at | island of `C_0` begins at |
|---|---|---|
| 2 | -0.89735 | -0.59588 |
| 4 | -0.83150 | -0.70977 |
| 8 | -0.79273 | -0.77274 |

On `λ` nothing else of `f^{-t}(C)` lies, as `λ ⊂ L_1 ∪ L_0`. So for thin `O`, `O ∩ f^{-t}(C)` is in the two islands, and a leaf has one passage `(u, v)` through the gap. There `f^t` is injective and maps `λ`'s gap onto `λ`; this is `mid`, `at_u`, `at_v`.

*The two fields are not empty.* On `λ` itself they are: `λ` stays in the islands before `u` and after `v`. But take a leaf beside `λ`. The point `x = -0.96693` is in `λ`, before `u`; `f²(x) = -√(-c) = -1.18370`, `f³(x) = 0`, `f⁴(x) = c`. Near `x` the map `f⁴` is `z ↦ c + a(z-x)²`, `a > 0`; `C_1` contains the real points left of `c` down to `-1.41319`. So the island of time 4 contains a vertical piece through `x`.
Every leaf near `λ` crosses it, so it is in the island there. The island has no interior (`J = K`), so in each open set of leaves some leaf leaves the island before `u`. For such a leaf there are parts `(r, r')` as in `left`. The critical point is really used: these pieces come from the fold of `f` at `0`. For `t = 2` the same `x` serves: `f²` is injective near `x`, and `C_1` has such a vertical piece at `f²(x)`.

*They hold.* Let `(r, r')` be such a part of a leaf `g`, before `u`. The curve `β = f^t ∘ g` over `(r, r')` is in `f^t(O)`, avoids `C`, and both ends tend to `C_1`. `f^t(λ) ⊂ [c, f(c)]` for all `t` (critical orbit), so for thin `O` (depending on `t`) `β` is in a thin neighbourhood of `[c, f(c)]`.
The half-line from `0.59594` to `+∞` starts in `C_0` and meets neither `C_1` nor `β`. So the connected set `C_0` is in the unbounded component of the complement of `C_1 ∪ β`. Hence `C_1 ∪ β` with its bounded complementary components is a full continuum in `U 0` that misses `C_0`; by `ann` (A6c) a disk around it, without `C_1`, embeds in the annular cover at `C_1`. So `β` lifts to the strip with both ends at the lower line: this is `Ret` downstairs. `good_left` gives `left`.
For `right`: the same with the half-line from `-1.41319` to `-∞`, which starts in `C_1`. ∎

*What the fields exclude.* If a leaf goes around another component of `f^{-t}(C)` between two visits to the island, then the lift of this part does not end at the lower line, and the leaf is not good. This is what (H4′) should exclude.

*What the test does not cover:* leaves far from `ℝ`; the bound `most` with `W` large; `j ≥ 1`, where `ι ≠ id`. `Pt` exists here directly: `f^t` is a covering off `C`, and the lift is chosen so that the lift of `λ` is the gap; `low`, `far` by `lifted_mk`.

## 8. Statements (compiled)

**The Lean files count, not this list.** `Filled`, `lift_uniq`, `lift_filled`, `lift_disk`: `MLC/FlC.lean`; `ann`: `FlB`; `Uk`, `Kk`, `Yk`, `Bush`, `Flowers`, `Proj`: `FlD`; `FillExists`: `FlF` (statement), `FlM` (proof); `Wave` and its parts: `FlA`; `Hull` = `Unif.Hull`.
Below: the older compiled text (`tests/bounds/bp3.lean`), still current only for what has no Fl file (`TowerExists`, `Pre12`, the widths, the sequence lemma, the arithmetic). Section 8 of it (`KLZ`, `QALaw`, `NoEscape`) is dropped and removed here.
`MaxLemma`, `Prop6Core`: unchanged, since (ii) does not occur in them. Only the choice of the numbers behind them changes: `m` with `2^m ≥ p₀(T,δ₁)` and `K₁ ≥ K₀(T,δ₁)`, both from Count, in the order `Δ → λ → δ → (T,δ₁) → p₀ → m → K₁`.

```lean
import MLC.PwE
import MLC.PwD
import MLC.TwA
import MLC.Canonical
import MLC.WrC
import MLC.Reduction
import MLC.Tun

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal

namespace MLC.BB2
open MLC.Funnel MLC.Pw

/-! ## 0. Small notions -/

/-- the hull condition of `Ident.RiemannMapping`: `U` contains the filled hulls of its compact subsets -/
def Hull (U : Set ℂ) : Prop := ∀ K ⊆ U, IsCompact K → ∀ x ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ x) → x ∈ U

/-- curves in `V \ A` that start at `A` and leave every compact subset of `V` -/
def Esc (V A : Set ℂ) : Set Cv := {c | In c (V \ A) ∧ (∃ x ∈ A, Tendsto c.γ (𝓝[>] c.a) (𝓝 x)) ∧
  ∀ Kc ⊆ V, IsCompact Kc → ∀ᶠ t in 𝓝[<] c.b, c.γ t ∉ Kc}

/-! ## 1. A6a: the filled annular cover -/

/-- `D` is the annular cover of `U \ 𝒦` at `K` (given by `P`, height `h`), with `K` filled in as the copy `K'`; `E` is the strip chart of `D \ K'` -/
structure Filled (U 𝒦 K : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D K' : Set ℂ) (ρ E : ℂ → ℂ) : Prop where
  disk : ∃ ψ a, Unif ψ D a
  bdd : Bornology.IsBounded D
  sub : K' ⊆ D
  cpt : IsCompact K'
  conn : IsConnected K'
  full : IsPreconnected K'ᶜ
  holo : DifferentiableOn ℂ ρ D
  imm : ∀ z ∈ D, deriv ρ z ≠ 0
  maps : MapsTo ρ D U
  near : ∃ O, IsOpen O ∧ K' ⊆ O ∧ O ⊆ D ∧ InjOn ρ O
  img : ρ '' K' = K
  pre : D ∩ ρ ⁻¹' 𝒦 = K'
  e_holo : DifferentiableOn ℂ E (S h)
  e_per : ∀ z ∈ S h, E (z + 1) = E z
  e_img : E '' S h = D \ K'
  e_inj : ∀ z ∈ S h, ∀ w ∈ S h, E z = E w → ∃ n : ℤ, w = z + n
  e_lift : ∀ z ∈ S h, ρ (E z) = P z
  e_low : ∀ O, IsOpen O → K' ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → E z ∈ O

/-- A6a, proved in `FlM` -/
def FillExists : Prop := ∀ (U 𝒦 K : Set ℂ) (h : ℝ) (P : ℂ → ℂ), IsOpen U → IsConnected U → Bornology.IsBounded U → IsCompact 𝒦 → 𝒦 ⊆ U →
  K ⊆ 𝒦 → IsCompact K → IsConnected K → IsPreconnected Kᶜ → K.Nontrivial → IsClosed (𝒦 \ K) →
  Height.AnnularCover U 𝒦 K h P → CoverFacts.AC K (U \ 𝒦) P h → ∃ D K' ρ E, Filled U 𝒦 K h P D K' ρ E

/-! ## 2. A6b: lifts between filled covers -/

/-- a map `G` of a filled disk that has a lift `g₀` near the filled-in set has a global lift; it has a degree `d` in the strip charts -/
def LiftFilled : Prop := ∀ (U 𝒦 K : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D K' : Set ℂ) (ρ E : ℂ → ℂ) (U₁ 𝒦₁ K₁ : Set ℂ) (h₁ : ℝ) (P₁ : ℂ → ℂ)
  (D₁ K₁' : Set ℂ) (ρ₁ E₁ G g₀ : ℂ → ℂ) (N : Set ℂ), Filled U 𝒦 K h P D K' ρ E → Filled U₁ 𝒦₁ K₁ h₁ P₁ D₁ K₁' ρ₁ E₁ →
  DifferentiableOn ℂ G D₁ → MapsTo G (D₁ \ K₁') (U \ 𝒦) → IsOpen N → K₁' ⊆ N → N ⊆ D₁ → DifferentiableOn ℂ g₀ N → MapsTo g₀ N D →
  (∀ z ∈ N, ρ (g₀ z) = G z) →
  ∃ Gl : ℂ → ℂ, DifferentiableOn ℂ Gl D₁ ∧ MapsTo Gl D₁ D ∧ (∀ z ∈ D₁, ρ (Gl z) = G z) ∧ (∃ N', N' ⊆ N ∧ IsOpen N' ∧ K₁' ⊆ N' ∧ EqOn Gl g₀ N') ∧
    ∃ (T : ℂ → ℂ) (d : ℤ), MapsTo T (S h₁) (S h) ∧ (∀ z ∈ S h₁, Gl (E₁ z) = E (T z)) ∧ ∀ z ∈ S h₁, T (z + 1) = T z + d

/-- lifts through a local homeomorphism are unique on connected sets -/
def LiftUniq : Prop := ∀ (D D₁ : Set ℂ) (ρ g₁ g₂ : ℂ → ℂ), IsOpen D → IsOpen D₁ → IsPreconnected D₁ → DifferentiableOn ℂ ρ D →
  (∀ z ∈ D, deriv ρ z ≠ 0) → ContinuousOn g₁ D₁ → ContinuousOn g₂ D₁ → MapsTo g₁ D₁ D → MapsTo g₂ D₁ D →
  (∀ z ∈ D₁, ρ (g₁ z) = ρ (g₂ z)) → ∀ x ∈ D₁, g₁ x = g₂ x → EqOn g₁ g₂ D₁

/-! ## 3. A6c: a disk minus a full continuum is an annulus -/

/-- the annular cover of `O \ K` is injective modulo `1` when `O` is a disk -/
def Ann : Prop := ∀ (O K : Set ℂ) (h : ℝ) (P : ℂ → ℂ), IsOpen O → IsConnected O → Bornology.IsBounded O → Hull O → K ⊆ O → IsCompact K →
  IsConnected K → IsPreconnected Kᶜ → K.Nontrivial → CoverFacts.AC K (O \ K) P h → ∀ z ∈ S h, ∀ w ∈ S h, P z = P w → ∃ n : ℤ, w = z + n

/-- a disk that meets `𝒦` only in `K` lifts injectively to the filled cover -/
def LiftDisk : Prop := ∀ (U 𝒦 K : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D K' : Set ℂ) (ρ E : ℂ → ℂ) (O : Set ℂ), Filled U 𝒦 K h P D K' ρ E →
  IsOpen O → IsConnected O → Bornology.IsBounded O → Hull O → K ⊆ O → O ⊆ U → O ∩ 𝒦 = K →
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g O ∧ MapsTo g O D ∧ InjOn g O ∧ (∀ x ∈ O, ρ (g x) = x) ∧ MapsTo g K K'

/-! ## 4. A6d: the dynamical input -/

def Uk (F : ℂ → ℂ) (V : Set ℂ) (k : ℕ) : Set ℂ := F^[k] ⁻¹' V
def Kk (F : ℂ → ℂ) (𝔅 : Set ℂ) (k : ℕ) : Set ℂ := F^[k] ⁻¹' 𝔅
noncomputable def Yk (F : ℂ → ℂ) (𝔅 : Set ℂ) (b₀ : ℂ) (k : ℕ) : Set ℂ := connectedComponentIn (F^[k] ⁻¹' 𝔅) b₀

/-- `F = f^{P_j}`, `𝔅 = 𝔅^j`, `b₀ ∈ B = Y_0`, `c₀` the critical point of `F` in `B` -/
structure Bush (F : ℂ → ℂ) (V 𝔅 : Set ℂ) (b₀ c₀ : ℂ) : Prop where
  entire : Differentiable ℂ F
  isOpen : IsOpen V
  bdd : Bornology.IsBounded V
  conn : ∀ k, IsConnected (Uk F V k)
  pull : F ⁻¹' V ⊆ V
  cpt : IsCompact 𝔅
  sub : 𝔅 ⊆ F ⁻¹' V
  inv : MapsTo F 𝔅 𝔅
  fin : ∀ k, (connectedComponentIn (Kk F 𝔅 k) '' Kk F 𝔅 k).Finite
  full : ∀ k, ∀ x ∈ Kk F 𝔅 k, IsPreconnected (connectedComponentIn (Kk F 𝔅 k) x)ᶜ
  nontriv : ∀ k, ∀ x ∈ Kk F 𝔅 k, (connectedComponentIn (Kk F 𝔅 k) x).Nontrivial
  critv : ∀ z ∈ F ⁻¹' V, deriv F z = 0 → F z ∈ 𝔅
  mem : b₀ ∈ 𝔅
  binv : F b₀ ∈ Yk F 𝔅 b₀ 0
  c_mem : c₀ ∈ Yk F 𝔅 b₀ 0
  /-- (Y-a) -/
  img : ∀ k, F '' Yk F 𝔅 b₀ (k + 1) = Yk F 𝔅 b₀ k
  /-- (Y-b): `Y_{k+1}` contains no other component of `F^{-k}(𝔅)` -/
  step : ∀ k, Yk F 𝔅 b₀ (k + 1) ∩ Kk F 𝔅 k = Yk F 𝔅 b₀ k
  /-- (Y-c): degree two near `Y_{k+1}`, one critical point -/
  deg : ∀ k, ∃ N, IsOpen N ∧ Yk F 𝔅 b₀ (k + 1) ⊆ N ∧ (∀ w, {z ∈ N | F z = w}.encard ≤ 2) ∧ {z ∈ N | deriv F z = 0} = {c₀}

/-- the flowers of level `n` in `B = Y_0`, numbered along the dynamics -/
structure Flowers (F : ℂ → ℂ) (B : Set ℂ) (c₀ : ℂ) (p : ℕ) [NeZero p] (C : ZMod p → Set ℂ) : Prop where
  two_le : 2 ≤ p
  cpt : ∀ i, IsCompact (C i)
  conn : ∀ i, IsConnected (C i)
  full : ∀ i, IsPreconnected (C i)ᶜ
  nontriv : ∀ i, (C i).Nontrivial
  disj : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  sub : ∀ i, C i ⊆ B
  cyc : ∀ i, F '' C i = C (i + 1)
  crit : c₀ ∈ C 0

/-! ## 5. A6e: the tower (`Tw.Tower`, `MLC/TwA.lean`) with the projections -/

/-- the projections to the plane of the dynamics: what Theorem A′ and Part B use besides `Tower` -/
structure Proj (F : ℂ → ℂ) (V 𝔅 : Set ℂ) (b₀ : ℂ) (U Y' : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ) : Prop where
  cover : ∀ k, ∃ h P E, Filled (Uk F V k) (Kk F 𝔅 k) (Yk F 𝔅 b₀ k) h P (U k) (Y' k) (pr k) E
  pf : ∀ k, ∀ z ∈ U (k + 1), pr k (fs k z) = F (pr (k + 1) z)
  pi : ∀ k, ∀ z ∈ U (k + 1), pr k (is k z) = pr (k + 1) z

/-- **A6**: the tower of filled annular covers for one bush, all levels -/
def TowerExists : Prop := ∀ (F : ℂ → ℂ) (V 𝔅 : Set ℂ) (b₀ c₀ : ℂ) (p : ℕ) [NeZero p] (C : ZMod p → Set ℂ), Bush F V 𝔅 b₀ c₀ →
  Flowers F (Yk F 𝔅 b₀ 0) c₀ p C → ∃ (U Y' : ℕ → Set ℂ) (Cc : ℕ → ZMod p → Set ℂ) (pr fs is : ℕ → ℂ → ℂ),
    Tw.Tower p U Cc fs is ∧ Proj F V 𝔅 b₀ U Y' pr fs is ∧ ∀ k i, Cc k i ⊆ Y' k ∧ pr k '' Cc k i = C i

/-- (1.2) of `AL-proof.md`, one step -/
def Pre12 : Prop := ∀ (F : ℂ → ℂ) (V 𝔅 : Set ℂ) (b₀ : ℂ) (U Y' : ℕ → Set ℂ) (pr fs is : ℕ → ℂ → ℂ), Proj F V 𝔅 b₀ U Y' pr fs is →
  MapsTo F 𝔅 𝔅 → ∀ k, ∀ z ∈ U (k + 1), is k z ∈ Y' k → z ∈ Y' (k + 1)

/-! ## 6. Widths in `𝕍` ([Dep, Lemma 2]); `Bn` = all bushes of level `n`, `Ci ⊆ Bn ∩ B` one of them -/

def WidthLow : Prop := ∀ (V 𝔅 B : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D B' : Set ℂ) (ρ E : ℂ → ℂ) (Bn Ci : Set ℂ) (h₁ h₂ : ℝ) (P₁ P₂ : ℂ → ℂ),
  Filled V 𝔅 B h P D B' ρ E → Bn ⊆ 𝔅 → Ci ⊆ Bn ∩ B →
  Height.AnnularCover D (B' ∩ ρ ⁻¹' Bn) (B' ∩ ρ ⁻¹' Ci) h₁ P₁ → Height.AnnularCover V Bn Ci h₂ P₂ → h₁ ≤ h₂

def WidthUp : Prop := ∀ (V 𝔅 B : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D B' : Set ℂ) (ρ E : ℂ → ℂ) (Bn Ci : Set ℂ) (h₁ h₂ : ℝ) (P₁ P₂ : ℂ → ℂ),
  Filled V 𝔅 B h P D B' ρ E → Bn ⊆ 𝔅 → Ci ⊆ Bn ∩ B →
  Height.AnnularCover D (B' ∩ ρ ⁻¹' Bn) (B' ∩ ρ ⁻¹' Ci) h₁ P₁ → Height.AnnularCover V Bn Ci h₂ P₂ → 1 / h₁ ≤ 1 / h₂ + 1 / h

/-- Schwarz for annuli (Middle-check 3.1, [Dep] Lemma 2 lower half): a holomorphic map of strips of degree one, lower line to lower line -/
def SchwarzAnn : Prop := ∀ (h₁ h₂ : ℝ) (T : ℂ → ℂ), 0 < h₁ → 0 < h₂ → DifferentiableOn ℂ T (S h₁) → MapsTo T (S h₁) (S h₂) →
  (∀ z ∈ S h₁, T (z + 1) = T z + 1) → h₁ ≤ h₂

/-! ## 7. The sequence lemma and the arithmetic of [Dep, Prop. 6] -/

def MaxLemma : Prop := ∀ (w : ℕ → ℝ) (Δ lam K₁ : ℝ), 0 ≤ Δ → (∀ n, 0 ≤ w n) → (∀ ε > 0, ∀ᶠ n in atTop, w n ≤ (Δ + ε) ^ n) → max 1 Δ < lam →
  w 0 < K₁ → (∃ k, K₁ ≤ w k) → ∃ n ≥ 1, K₁ ≤ w n ∧ (∀ k < n, w k ≤ w n) ∧ ∀ i ≥ 1, w (n + i) ≤ lam ^ i * w n

def Prop6Core : Prop := ∀ (w : ℕ → ℝ) (Δ lam C K₁ : ℝ) (m : ℕ), 1 ≤ m → 0 ≤ Δ → (∀ n, 0 ≤ w n) → (∀ ε > 0, ∀ᶠ n in atTop, w n ≤ (Δ + ε) ^ n) →
  max 1 Δ < lam → max 2 lam < C / 6 → 0 < K₁ → w 0 < K₁ →
  (∀ n ≥ 1, K₁ ≤ w n → (∀ k < n, w k ≤ w n) → (∀ i ≥ 1, w (n + i) ≤ lam ^ i * w n) →
    ∃ WR, w n / 6 ≤ WR ∧ C * WR ≤ max (w (n - 1) + w (n - m)) (w (n + 1))) → ∀ n, w n < K₁

/-! ## 9. The wave part ([W]), on strips -/

def FarArcs : Prop := ∀ (h r x₀ : ℝ), 0 < h → 0 < r → pw {c | In c (S h) ∧ ∃ x y : ℝ, x ∈ Icc x₀ (x₀ + r) ∧ (∀ s ∈ Icc x₀ (x₀ + r), r ≤ |y - s|) ∧
  Tendsto c.γ (𝓝[>] c.a) (𝓝 x) ∧ Tendsto c.γ (𝓝[<] c.b) (𝓝 y)} ≤ 3

def QI (h u v : ℝ) : Set Cv := {c | In c (S h) ∧ ∃ x ∈ Icc (v - 1) u, ∃ y ∈ Icc v (u + 1), Tendsto c.γ (𝓝[>] c.a) (𝓝 (x : ℂ)) ∧
  Tendsto c.γ (𝓝[<] c.b) (𝓝 (y : ℂ))}
noncomputable def om (h u v : ℝ) : ℝ≥0∞ := pw (QI h u v)

def Series : Prop := ∀ (K δ : ℝ) (q : ℂ → ℂ), 1 ≤ K → 0 < δ → δ < 1 / 4 → DifferentiableOn ℂ q (Surf.Bx K) → InjOn q (Surf.Bx K) →
  ∀ Γ 𝒢 : Set Cv, ENNReal.ofReal ((1 - δ) * K) ≤ pw 𝒢 →
  (∀ c ∈ 𝒢, ∃ s ∈ Ioo c.a c.b, c.γ s ∉ q '' Surf.Bx K ∧ (∃ l ∈ Γ, Part l c ∧ l.b ≤ s) ∧
    1 ≤ ∫⁻ t in Ioo s c.b, (q '' Surf.Bx K).indicator (fun w => ENNReal.ofReal ‖deriv q (invFunOn q (Surf.Bx K) w)‖⁻¹) (c.γ t) *
      ENNReal.ofReal ‖c.γ' t‖) →
  ENNReal.ofReal (K / (100 * δ)) ≤ pw Γ

def Crossing : Prop := ∀ (h : ℝ) (A B Z : Set ℂ) (g : ℝ → ℂ) (s t : ℝ), s < t → IsOpen A → IsOpen B → Disjoint A B → Z ⊆ A ∪ B →
  IsClosed ((↑) ⁻¹' Z : Set (S h)) → ContinuousOn g (Icc s t) → MapsTo g (Icc s t) (S h) → g s ∈ Z ∩ A → g t ∈ Z ∩ B →
  ∃ s' t', s ≤ s' ∧ s' < t' ∧ t' ≤ t ∧ (∀ r ∈ Ioo s' t', g r ∉ Z) ∧ ((g s' ∈ Z ∩ A ∧ g t' ∈ Z ∩ B) ∨ (g s' ∈ Z ∩ B ∧ g t' ∈ Z ∩ A))

/-! ## 10. The polynomial: levels, widths, the target -/

def Lit (c : ℂ) (p : ℕ) : Set ℂ := ⋃ i ∈ Finset.range p, (f c)^[i] '' Tun.Kn c p
noncomputable def Bu (c : ℂ) (p : ℕ) : Set ℂ := connectedComponentIn (Lit c p) 0
def Vg (c : ℂ) : Set ℂ := {z | FinOrb.Gr c z < 1}
def WidthAt (V 𝒦 B : Set ℂ) (w : ℝ) : Prop := ∃ h P, Height.AnnularCover V 𝒦 B h P ∧ w = 1 / h
def BddW (c : ℂ) : Prop := ∃ K : ℝ, ∀ p ∈ renPeriods c, ∃ w ≤ K, WidthAt (Vg c) (Lit c p) (Bu c p) w

/-- `P_n`: `P_0 = 1`, then the renormalization periods in increasing order -/
noncomputable def Pn (c : ℂ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.nth (· ∈ renPeriods c) n

/-- 2.1 (GR), for every cover -/
def Growth : Prop := ∀ b : ℕ, 2 ≤ b → ∃ Δ : ℝ, 0 < Δ ∧ ∀ c : ℂ, Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b →
  ∀ n w, WidthAt (Vg c) (Lit c (Pn c (n + 1))) (Bu c (Pn c (n + 1))) w → w ≤ 2 * π * Δ ^ n

/-- 2.9 of `Chain.md`, for every cover -/
def Bounded : Prop := ∀ b : ℕ, 2 ≤ b → ∃ K₁ : ℝ, ∀ c : ℂ, Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b →
  ∀ p ∈ renPeriods c, ∀ w, WidthAt (Vg c) (Lit c p) (Bu c p) w → w < K₁

/-- 2.10: with J8 (`Pw.exists_annular`) -/
def BddWOf : Prop := Bounded → ∀ b : ℕ, 2 ≤ b → ∀ c : ℂ, Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b → BddW c

/-- A6d for the polynomial: every point of `𝔅^j` gives a `Bush` for `F = f^{P_j}` -/
noncomputable def BushOf : Prop := ∀ b : ℕ, 2 ≤ b → ∀ c : ℂ, Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b → ∀ j : ℕ,
  ∀ b₀ ∈ Lit c (Pn c (j + 1)), ∃ c₀, Bush (f c)^[Pn c j] (Vg c) (Lit c (Pn c (j + 1))) b₀ c₀

end MLC.BB2
```

# Blueprint: from bounded widths to one point (Part B)

*Owner since 23 Dec, 13:00: a68c47bc22151d65c. Entered: the repairs of `PartB-blueprint-check-2.md` (G1-G5, R1-R6), `PartB-referee.md` (E1-E3, M1-M4) and `Second-readings.md` (P1, P2), and what B4 in Lean changed.*
**State.** B1-B4 are proved in Lean (`MLC/PtA.lean` … `PtK.lean`; the theorem is `MLC.Pt.oneBush`). Statements of B11, B12: `MLC/BuA.lean` (compiled, with an instance of `Pie` and of all hypotheses of `PieceQc`). B12: af3023335605eeae1 (`MLC/Rd*.lean`), then B11. `PcEx`, `OutEx` are proved (`MLC.Rd.pcEx`, `MLC.Rd.outEx`). B6: proved by aaa9c56bfccd25659 (`MLC/PtN.lean` … `PtZA.lean`; `Wd` and `Ptl` together, `Pt.exists_bush_ren`). B8: lines (`Bus.cyc_foll`, `Bus.lines_near`), outer lines (`Bus.outer_near`) and rounds (`Bus.rounds`, `Bus.rounds_arc`) are proved, `MLC/BuB.lean` … `BuG.lean`; their hypotheses **hold for the bush at the critical value** (number 1) of every level: `Bus.true_arcs`, `MLC/BuH.lean` … `BuN.lean`, with `Dsk`, `Link`, `PStep`, `turn` from `MLC/PtZB.lean` … `PtZF.lean`. The marks for **every bush, every hole, every access**: `Bus.all_marks`, `MLC/BuO.lean` … `BuR.lean`. Open in B10: the paths in the pieces.

**The decision on the geometry, the packages, the core statements; lemma by lemma only B4 (section 7) and B12 (section 8).** That a statement compiles means that it is well formed; it says nothing about its truth. `PieceQc` was well formed and wrong three times (section 5).
[W] = `PartB-widths.md`, [B2] = `PartB-proof-2.md`, [BB] = `Bounds-blueprint.md`. `C` = constants from `K`, `b`.

## 0. Hypothesis and goal

* **`BddW c`**: there is `K` such that for every `p ∈ renPeriods c` the complement in `V = {G < 1}` of all little sets of period `p` has width `≤ K` at the component that contains `0`. With `p = P_{n+1}` this is `w_n ≤ K`. The width is asserted to exist ("`∃ w ≤ K, WidthAt …`"); with "for all `w`" the hypothesis would be empty where no cover is known.
* **`PartB'`**: `c, c' ∈ ∂M` with the same copies, satellite, relative periods `≤ b`, `BddW c`, `BddW c'` ⟹ `c' = c`. `K` may depend on `c, c'`.
* **`PartB`**: `BddW c` for all such `c` ⟹ `Wr.DLFib b`. It follows from `PartB'` by [B2, 1.2].

`BddW` is not proved in Lean. By hand it follows from (AL) (`DL-depth.md`, section 4), and (AL) now has a hand proof with several readers (`AL-proof.md`). Everything here is an implication from `BddW`.

## 1. Decision: only the disk

**The hyperbolic distance of the unit disk, Schwarz-Pick, and convexity of complements of half-planes. No lengths of curves on surfaces, closed geodesics, collars, areas or Gauss-Bonnet.** `ArmLoop.dd` and `Cusp.Univ` are the library's objects for this; there is no other hyperbolic metric.

| in [W] | here |
|---|---|
| surface `S`, its metric | `Univ S p`, `p : 𝔻 → S`, and `dd` |
| class of an arc from `α_X` to `Y_j` | which lift `l` of the strip of `Y_j` it ends in: `l : S h → 𝔻`, `p ∘ l = P_j` (`Lfs`). As in [BB], decision 2 |
| funnel | half of the strip, `l(S(h/2))`, a half-plane of `𝔻`; it is embedded: field `collar` of `AnnularCover`, `inj` of `OuterCover` |
| core | `Hull` = the disk without all these half-planes. **Convex**, as an intersection (`HalfConv`, two lines in the half-plane) |
| lift by `h` | one map `G : 𝔻 → 𝔻`, `G(0) = 0`, `0` over `α_X`. `G` lifts `ι ∘ g⁻¹` |
| "the shortest arc stays near the core, there the length decreases" | `G` contracts by `θ` at each point of `Hull`; `Hull` is convex; **so `G` is `θ`-Lipschitz on `Hull`** (`LipConv`). Nothing has to be shown about shortest arcs |
| Lemma L | `CycL`: `d_i ≤ 3C + θ d_{i+1}` around the cycle. **Proved**, 60 lines |
| rounds | the real coordinate of the strip; `Step`: `|x-y|` rounds have length `≤ C|x-y|` |
| 4.3, 4.4: a bounded loop makes few rounds | **winding numbers**: a loop of bounded length turns `≤ C` times about a point of `Y_j`. In the library: `ArmLoop.log_growth` |
| self-intersections of `x(xy)^t` | not needed: this loop winds `t` times about the second group of petals |

*Short `γ_X`.* **Not needed, see "large ring" in section 2.** *The older text:* Step (2) of Lemma L is needed only if `X` is far from the other bushes. Then take a round disk of radius `R diam X`, `R = R(K,b)`, in place of the filled cover. It is mapped into itself by the lift, and it has no short curves. After rescaling both cases are one statement, `OneBush`, in the unit disk with `diam X ≥ 1/C`.

*What is not avoided:* `D` = the filled annular cover ([BB], `Filled`, package A6). In the plane there is no disk `U ⊃ X` that is mapped into itself and has one good outer boundary. I tried the disk `X⟨s₁⟩` and the union of its pull-backs (this can have holes with other bushes in them).

## 2. The proof for one bush, in this form (read by af50c8d5a12442cac, `PartB-blueprint-check.md`; corrections entered)

This replaces [W, 3.3-3.7, 4.2]. **No limits and no normal families.** Data: `g : E → D` of degree 2, `ι : E → D`, both with `D = 𝔻`; `Y'_j = ι⁻¹(Y_j)`, `g(Y'_j) = Y_{j+1}`; the critical point is in one `Y'_k`; `ι` is injective on a ring around `X̃ = g⁻¹(X)`.

(a) **`diam Y_j ≥ 1/C`.** Koebe on the ring: `|ι(x)-ι(y)| ≥ |x-y|/C` on `X̃`. So `diam Y_{j+1} ≤ C diam Y_j`, and `diam Y_{k+1} ≤ C (diam Y_k)²` at the critical one. Once around: `diam Y_k ≤ C (diam Y_k)²`. ∎ (In [W]: a limit with an attracting cycle.)
(b) **`h_j ≤ C`, `h₀ ≤ C`**: the ring in the half strip separates two sets of diameter `≥ 1/C` (`RingDist`).
(c) **`0` is within `C` of `Hull`.** If `0` is in the funnel of `Y_j`, it is not in that of `Y_{j+1}`. So the point `a` over `0` is not in the ring (or disk) `N_j` over it. `ι(N_j)` contains `{Im < η}` in the strip of `Y_j` and not `0`. So the height of `0` is `≥ η`. ∎ (In [W]: filled limits and the maximum principle.)
(d) **Contraction.** `S = D∖⋃Y`, `S' = E∖g⁻¹(⋃Y)`, `T = E∖⋃Y'_j`. `S' ⊂ T`, and `T` contains the second component `Y*` of `g⁻¹(Y_{j+1})`, `j ≠ k`. Any point of the core is joined to the curve of `Y_{j+1}` by a path of length `≤ C`: a segment, and around the curves `∂F_i` where it meets a funnel. Its lift to `S'` ends at `Y*` or at `Y'_j`; in the second case add one turn about the critical value. *(This misses the way from the curve around `Y*` to `Y*`. The proof in 7.12 has no such gap and is shorter.)* So `d_T(z', Y*) ≤ C`, and `Omit` gives `θ`: a self-map of the disk that omits a point at distance `≤ C` contracts, `θ = 2√r/(1+r)`.
(e) **Lines go near lines.** A point of the middle line for `Y_{j+1}` moves by `≤ C` under the translation; so does its image under `G` (Schwarz-Pick); so the image is within `C` of the middle line for `Y_j` *(for the lifts around `Y'_j`, see 7.13)* (`Mid`: `sinh(d/2) = cosh ρ · sinh(π/2h)`). The same for the outer line.

*The case of a large ring is not needed* (`PartB-blueprint-check.md`, section 5; I checked it as its second reader). Let `X` have level `n ≥ 1`. It is one of the `q ≥ 2` bushes in a bush `X⁻` of level `n-1`. (a) for `X⁻`, in the plane, with a ring of bounded height around `X⁻` and `ι` = the inclusion, gives `diam X ≥ diam X⁻/C`, and the same for its siblings, with one `C(K,b)` for all levels.
A sibling is at distance `≤ diam X⁻`. The half funnel at `X` is an embedded ring between `X` and it. So the height of the annular cover at `X` is `≤ C` by **`RingOut`** (M3; section 9): *a ring that separates `A` from `b` and from `∞`, with `diam A ≥ δ`, `dist(b, A) ≤ Cδ`, has height `≤ π(C+1)²`.* (Metric `|dz|` on `ball(a, 2(C+1)δ)`, `a ∈ A` near `b`: each level curve meets `[a,b]` and goes around `A`, so it has length `≥ 2δ` in the ball, whether it leaves the ball or not. 7.2 is only for rings in a bounded disk.) Then `diam X ≥ 1/C` in the filled cover: Grötzsch for `𝔻∖{|z| ≤ diam X} ⊂ 𝔻∖X`, as `0 ∈ X`. For `n = 0` there is one bush, and its height depends on `c` only. So `K` in `oneBush` depends on `K`, `b` and `c`. What follows is the older argument for that case.
*Large ring* (`X` far away): with `δ = diam X` in a disk of radius 1, `|g⁻¹(D_{Rδ})| ≤ C√(Rδ)`, `|X'| ≥ √δ/C`, and `ι(z) ≈ λz`, `|λ| ≤ C√δ`, by Koebe. So `ι(g⁻¹(D_{Rδ})) ⊂ D_{C√R·δ} ⊂ D_{Rδ/2}` for `R ≥ 4C²`.

**Rounds (new, replaces [W, 4.3, 4.4]; `MLC/BuE.lean` … `BuG.lean`).** No marks, no boundary values, no recursion over levels. An arc `δ_j` from `α_X` to `α_{Y_j}` gives two lifts of the annulus around `Y_j`, on one strip: `A` from the side of `X` (`CL`), `B` from the side of `Y_j` (`Side`: the lift that belongs to an access, turned around by `Link`). Both pass within `C` of `0` on the middle line (`lines_near`, `outer_near`), at `x` and `y`. *Rounds* = `Re x - Re y`. One step back under `F` divides it by `d`, up to `C` (`rounds_step`); `d = 2` at the critical petal, else `1`. After one cycle it comes back up to `C`, since `CL` closes up to a shift and the accesses up to a turn (`turn_core`). So it is `≤ C(b,K)` (`rounds_cycle`).
*Why no boundary map `ψ`:* at the critical petal `Y'_k` is smaller than the component of `g⁻¹(Y_{k+1})`, so low points need not go to low points. The middle line avoids this.
*The turn.* In the plane it is the loop `δ_1·(f^m δ_1)⁻¹`: two rays at `α_Y` and an equipotential. Numerically (basilica∗basilica; three parameters of period 9 at which the rays 74, 81, 137 /511 land together) it winds `-1` about the petal of `c` and `0` about the others; so `m = 1`. For abstract accesses this is false: the curves must be simple, disjoint rays.

**`Rnds`: all hypotheses of `rounds_arc` in one structure (`MLC/BuH.lean`; result `Rnds.mark`), checked by hand on basilica∗basilica.** One choice of the data for all fields. *Checked with exact fractions:* angles, `J`, `i'`, `AStep` (also for rabbit∗rabbit and basilica∗rabbit). *By reasoning only:* the rest; this is no instance in Lean.
Level `N = 0`: `p = 1`, `m = 2`, `F = f`, `q = 2`, bush `i = 1`; `X` = the two petals at `α_X` (rays 1/3, 2/3). Holes: `0` = the bush at `c`, base point at the rays 2/5, 3/5; `1 = -1` = the bush at `0`, base point at the rays 4/5, 1/5. Critical petal `-1`. (There must be more levels inside; they do not enter.)

| arc `i` | is | hole `-i` | up, along, down | access used at the end |
|---|---|---|---|---|
| 0 | `F²δ` | 0 | 1/3, +4/15, 3/5 | `κ_1` of `D 0` |
| 1 | `Fδ` | 1 = -1, critical | 2/3, +2/15, 4/5 | `κ_0` of `D 1` |
| 2 = q | `δ` | 0 | 1/3, +1/15, 2/5 | `κ_0` of `D 0` |

Accesses: `D 0`: `κ_0, κ_1` = 2/5, 3/5; `D 1`: 4/5, 1/5; `r = 2`.
| field | check |
|---|---|
| `wd`, `ptl`, `G_eq` | a `Pt.Bush` has `k = -1`; the hole `0 = k+1` contains `v` |
| `Dsk.step` | `f²`: 2/5 → 3/5 → 2/5, 4/5 → 1/5 → 4/5: `F'κ_i = κ_(i+1)` |
| `link`, sign | `P j` and `PX'` are annular covers with the bush at `Im → 0`, so both turn the same way (`ac_log`: `-2πi`). `R z = E(hI - z)`, so `σ(P z) = PX'(hI - ξz)`, and `z ↦ hI - ξz` commutes with `+1`: `ξ(z+1) = ξz - 1` |
| `pstep`, `acc` | `D 1 → D 0`: `i' = i` (4/5 ← 2/5, 1/5 ← 3/5). `D 0 → D 1`: `i' = i-1` (2/5 ← 1/5, 3/5 ← 4/5). The other preimages of 2/5, 3/5 (7/10, 3/10) land at `-α`, and `G' 0 = 0` excludes them |
| `pull` | `F(Y_j) = Y_(j+1)`, and `σ⁻¹(Lit) = X'` (`Filled.pre`) |
| `β_step` | `β 0` on `κ_1` of `D 0`; `β 1 = G'_1(β 0)` on `κ_0` of `D 1` (`i = 1 ↦ 0`); `β 2 = G'_0(β 1)` on `κ_0` of `D 0` (`0 ↦ 0`). As in the table of arcs |
| `γ_step` | `γ i` = the same plane points on the lifts of the arcs from `α_X`. `F` fixes `α_X` and maps the ray 1/3 to 2/3 and back, so arc `i+1` is a lift of arc `i` with the same start |
| `syn` | arc `i+1` is a *true arc*, so it ends at the hole `-(i+1)`, and its end is in the strip `CL`: the union of the arc and the petal has no other `Y_j` inside, since no access of `Y_1` is in [1/3, 3/5] (sector (1/3, 2/3) of the petal of `c`) |
| `start` | the shift of `B₀` is free: choose it so that `B₀ w = β 0` |
| `turn` | `γ 2` and `β 2` are on `δ`, end 2/5; `B₀` belongs to `κ_1`, end 3/5. The loop is up 2/5, along to 3/5, down 3/5: `-1` about the petal of `c`, `0` about the other: `≤ 2π·1` |
No field is false. For rabbit∗rabbit the rows are the same with `i' = i, i, i-1`.
**The end of `δ` (corrected; error found by aaa9c56bfccd25659).** `δ` must not go down the characteristic ray `t(N+2)` in general: for a rotation number above 1/2 the image `F^qδ` then goes round everything (1/2, then 2/3: stretched length 1.08). It goes down a ray `t + x` at `α_Y` with `0 < x < (t'-t)/2^m`, `t = t(N+1)`; there is one for every rotation number (`Bus.halves_idx`), and it is an access of `D 0`. Then `F^qδ` stays in the sector `[t, t')`. `Rnds` names no angles and does not change. Exact test for seven chains of rotation numbers: `tests/rounds/rnds2.py`. The table above is this choice for basilica∗basilica.

**True arcs in Lean (`MLC/BuI.lean` … `BuN.lean`).**
- *Sheets, not arcs.* `F^j` of the rays `t + x`, `0 ≤ x < (t'-t)/2^m`, at potentials `< 2^-m`, `j = 0, …, q`. Every sheet is treated directly, none as a pull-back.
- *`Bus.sheet_w`:* the sheet `j` lies in `WDk j` = the component of `α_X` in the plane less `{G ≥ 1}`, the other bushes of the level and the holes `i ≠ j`, each with one ray. This set is simply connected (`SltD.nd`) and contains the petal `j` (`q_sub_w`).
- *Lift:* the same set without the holes removed lifts injectively to the disk of `X` (`exists_g`); so `cl_arc` applies, and the lifts end in the strips `CL` (`Shl.ends`). `γ_step` is uniqueness of lifts (`Shl.step`, `Shl.uniq`), `β_step` and `start` are uniqueness of germs.
- *`syn`:* both sides are over the same point of the plane, and the map of the disk of `Y_j` is injective near the bush (`Dk.syn`).
- *Result:* `Bus.true_arcs`, statement `Bus.Marks`: one constant for all levels.

**All bushes and all accesses (`MLC/BuO.lean` … `BuR.lean`, result `Bus.all_marks`).**
- *Two sides.* An access of the hole at `y(N+2)` is in the first or in the last part of the sector, of width `(t'-t)/2^m` (`Tn.Deep.arc`). For the last part the arcs go up the ray `t'` and back: `Dir t t' τ e`, `(τ,e) = (t,1)` or `(t',-1)`. The proof of the rounds is the same (`arcs_mk`); the turn is `turn_dir`.
- *Every access has its own cycle of arcs*, so no step from one access to another is needed.
- *Numbers.* The hole `κ = i + p j` of the bush `i`; its access `l` has the angle `2^(κ-1)(τ + e x)` with `τ + e x` an access as above (`acc_split`). The arc is `f^(κ-1)` of the arc `τ → τ + e x`.
- *Other bushes.* The marks of the hole `κ` of the bush `i ≥ 2` are pulled back from bush 1 by the lifts of the inverse branch of `f^(p+1-i)` on both sides (`Mk.pull`), which do not increase `dd`: the same constant.
- *The mark, `Bus.Mk`:* one strip with maps `A`, `B` to the universal coverings on the side of `X` and of `Y`, over the same points of the plane; it contains the end of the arc, and a point `z` with `dd 0 (A z)`, `dd 0 (B z) ≤ C₀`.
- *Consequence for `par`:* the access comes through the ray `2^(κ-1) τ` at the base point of `X`. It is the first or the last ray of the sector of the petal, according to the part in which the access is. This depends on angles only.

## 3. Other decisions
1. **Piece to piece, no standard pieces.** `PieceQc` compares `Π_X` with `Π_{X'}`. So planar types and their finite number are not needed: that *some* map in the right class exists comes from `Ψ̂` for each `N`; compactness only makes the constant uniform.
2. **Maps are `w ↦ w` on the inner halves `1/r < |w| ≤ 1` of the collars, not only on the curves.** Then `Ψ_N` is locally one of finitely many maps, and `MQc` is a local condition: no gluing along curves. The outer halves `1 < |w| < r` are room for the interpolation; on them nothing can be asked (section 5).
3. **The points `a ∈ A` of the last level get small round collars**, `w ↦ a + ρw`. So the last level is not a special case.
4. **The class of a map between pieces** is where its lift sends finitely many points `u_i ↦ v_i` of the disk. No isotopies.
5. *Homotopies* occur once, in 5.1/5.2 of [B2] (`Htp`), as interpolation along hyperbolic segments. I keep them: they lift by `f_c` for free.

## 4. Packages

"free" = does not depend on an open check. "reader" = a hand proof exists, no second reader. *As is / gen / new* = the library's part. No line counts.

| | package | statements | hypotheses → conclusion, place | library | state |
|---|---|---|---|---|---|
| **B1** | disk | `LipConv`, `HalfConv`, `Omit`, `Mid`, `Step`, `CycL` | section 2(d), (e) | as is: `dd_map`, `dd_tri`, `dd_mob_mob`, `norm_deriv_pick`. new: `seg`, `HConv` | **free**, elementary |
| **B2** | rings | `RingDist`: a ring of height `≥ m` between `A`, `B` ⟹ `dist(A,B) ≥ c(m) min(diam A, diam B)`; `RingLow`: a ring of height `m` around `Y` in `S` covers `{Im < η(m)}` of the strip; a ring in `S` around `Y` ⟹ strip height `≥ m`; bounded diameter of a compact set in a disk | [W, 3.1], 2(b), (c) | as is: `exists_ring_metric`, `CoverFacts.grotzsch`, `Koebe`. new: the statements | **free** |
| **B3** | strips in the disk | each `P_j` is `p ∘ l`; lifts are unique up to `z+1` and deck maps; `HullConv` | `Lfs`, `Hull` | as is: `Univ.path_lift`, `Univ.lift_convex`, `lift_eq`, `transfer`; existence of `Univ` from `PlaneUnif` | **free** |
| **B4** | one bush | `Pt.oneBush` | sections 2, 7 | B1-B3; funnels are disjoint: `CoverB.disj_half` | **proved** (`Pt.oneBush`, normal form `Wd`) |
| **B5** | winding | a loop of length `≤ C` at a point with injectivity radius `≥ 1/C` winds `≤ C` times about a point outside `S`; `z+1` winds once | [W, 4.3, 4.4] | as is: `exists_logP`, `log_growth`; `CoreAB.turn_hole` for the sign | bound: **proved**, `Bus.log_bound`, `Bus.turn_core`. The turn of two rays is at most 1: **proved**, `Pt.turn_rays` (aaa9c56bfccd25659) |
| **B6** | pairs for polynomials | `Wd` (MLC/PtF.lean) for **each** bush `X` of each level (`g` over `f^{P_n}`, `d = 2`), and pairs from `X` to `f(X)` (`d = 1, 2`): `Pt.pair_one`, `Pt.pair_two` (M4). Needed for `Wd`: a proper map of degree 2 between disks is `gg v` in a Riemann coordinate; `ring` = the uniformization of all of `𝔻∖X` (`Pw.exists_annular_family` with one hole, R1), of height `≥ 1/K`; `diam X ≥ 1/K` (`RingOut`); **heights `≥ 1/(4K)`** (M2, below) | [Br, (1.1)-(1.4)], section 2, `CutRing` | **shared with [BB], A6** (`Filled`, `PairM` for one step); `Pt.equi_le` compares heights | reader |
| **B7** | bushes and true arcs | components of `Lit c p` = unions of `q` petals; `α_X`; no interior; `δ_r`, accesses, the recursion | [W, 2] | as is: `Pb.co_sets`, `Pb.dense_co`, `Pc.no_interior`, sectors (`SD`, `Ctx`), landing (`Bd.lands_const`). gen: from one level to nested levels | reader; **the largest topological part**. For the *lines* only the petals are needed (`Ptl`, see G2 below); true arcs, accesses and the recursion only for the rounds and for `Ψ̂`. In Lean: bushes as components, `MLC/RgH.lean`; true arcs, `MLC/BuN.lean` |
| **B8** | Lemma L and rounds | the lines `line l_j` of the arcs `δ_j` form a cycle and pass within `C` of `0`: **proved**, `Bus.lines_near`; outer lines `Bus.outer_near`, rounds `Bus.rounds_arc`: **proved**; for all bushes and accesses, `Bus.all_marks`. To derive for B10: the class of `δ_r·(κ^Y)⁻¹` is a point of the disk with `dd 0 u ≤ C`. `κ^Y` ends at `m_Y`, where `R_Y = 1+s` | [W, 4], section 2 | B4, B5, B7 | reader |
| **B9** | nesting | `Nest` (section 9): `c₁ diam X ≤ diam Z ≤ τ diam X`, `l` levels deeper, **and distances `≥ c₁ diam X`** (G4: gives `R` in `Pie`, and the round collars of the last level); `Q⁺_Y ⊂ X⟨s/2⟩` | [B2, 2.4], [W, 3.5]; lower bounds: 7.6 for each level, and `RingDist` | new: packing of points; B2 | reader |
| **B10** | paths into the piece | **Proved in Lean:** `Bus.arms_ex_of : PEx → Rz.ArmsEx` (`MLC/BvC.lean`), `Bus.pex : PEx` (`MLC/RzK.lean`: `y₁`, `P₁`, `P₂`), and `Rz.deliver_of_arms`. Design used: no rotation of the exterior maps; `φ`, `Θ` (periodic), the disks `W` (`exists_tw'`, `Tw.Good`) and the rings `B₀` (`exists_zr`) are chosen before all constants; the arm is `W.up` at the height `log(1+2s)/2π`, moved by an integer `k` only at depth 0. `τ`: `Tw.tau_arm` (`BvB`; one piece for each level, `pieces`, `chain_paths`); `σ`: `sig_side` (`RyB`); `e`, `L`: `exists_arms_e` (`PtZX`). The points of the disk must lie over the ring of the bush in its OWN filled disk (`Tw.OnR`); without this the push is not possible. Earlier plan: radial push in the coordinate of `Y` is Lipschitz off a neighbourhood of `Y`; composition over `l` levels. **Output = the hypothesis of `PieceQc`:** `dd 0 (u i) ≤ C` in `Univ O p`, `p 0 = φ 0 1`, for the ends `u i` of the lifts of the tree paths `τ_i`; the same for `c'`. In Lean: the fields `τ_bdd`, `σ_bdd`, `step`, `loop`, `tail`, `last` of `Re.Side` (`MLC/ReB.lean`) | [W, 5(a)] | new; B2, B8, B9 | reader |
| **B11** | uniform constant | `PieceQc` | [W, 5(b)] | as is: `Identity.montel`, `Identity.hurwitz`, `StrG.extend`. new: maps close to the identity in `C¹` are qc | **free** |
| **B12** | comparison map | `Ψ̂` with `Ψ̂ = B` on rays of `Θ_N` and for `G ≥ δ₀`, `Ψ̂(a) = a'`; from it *some* qc map of `Π_X` to `Π_{X'}` in the class, `w ↦ w` on the collars (`PcEx`); **the outer map (`OutEx`; G3 = M1)** | [B2, 4.2], section 8 | as is: `Pb.transfer` (any index set, so whole rays), `StrG.extend`. gen: `PbEF.exists_H0`. new: `match_loc`, twists | `PcEx`, `OutEx` **proved** (`MLC/RdG.lean`); `PieceQc` in work |
| **B13** | homotopy and lift | `Htp`; then `Ψ^{(k)}` with `Ψ^{(k)}(a) = a'` | [B2, 5.1, 5.2] | as is: `PbFA.qc_lift`. gen: `PbFA.exists_seq`; horoballs of `CuspHoro`, `CuspLift`. new: generators of `π₁` from the tree | reader |
| **B14** | end | `Ψ_N` is `K`-qc with one `K`; limit; `c = c'`. Pieces: B11; rings `w ↦ w`; outer region: `OutEx`, one map for all `N` | [B2, 6.2, 7] | as is: `Ly.sublim`, `Pc.no_interior`, `TnE.disc` | reader |
| **B15** | parameters | `PartB' → PartB`: two points of `∂F` in `∂M` | [B2, 1.2] | as is: `Wr.sameCopies_iff`, `Co` compact; gen: `copyM` open and closed. The hypotheses for `c'` (G5): **proved**, `Rg.same_periods`, `same_satFrom`, `same_feig` (MLC/RgG.lean) | **free** |

*Not used:* `Pb.orient` (the index), `TnE.e1` and `Dh.*` (they need quadratic-like restrictions with one modulus, and widths do not give them), `Displace`, words.

**Order.** B1-B4 done. B11, B12, B15 are free. B7 → B8 (lines, then rounds) → B10; B6 and B9 beside them; B13, B14 last.

**M2, heights in `D`.** `Wd` needs the heights of the annular covers of `D∖⋃Y`, `D` the filled cover at `X`. `BddW` bounds those of `V∖𝔅^{n+1}`, and Schwarz-Pick for `D∖⋃Y → V∖𝔅^{n+1}` goes the wrong way. *Proof:* let `Δ` = `Y_j` with its half collar in `V∖𝔅^{n+1}`, `Δ_X` = `X` with its half collar in `V∖𝔅^n`, `U` = the component of `Δ ∩ Δ_X` that contains `Y_j`. It is a disk and contains no other `Y_i`. A curve in `U` from `Y_j` to `∂U` crosses the ring of `Δ` or that of `Δ_X`, so the width of `U∖Y_j` is `≤ 2K + 2K` (`CutRing`, section 9). As `U ⊂ Δ_X ⊂ D`, `h_j ≥ 1/(4K)`. ∎ The ring `collar` of `Wd` is the lift of `Δ_X` by a map of degree 2, so it has height `≥ 1/(4K)` too. Use `Wd` with `4K`.

**G2, the cycle of lines: proved, without arcs and homotopies** (`MLC/BuB.lean`, `BuC.lean`, namespace `MLC.Bus`). `oneBush` gives for a lift `l` of `P_{j+1}` *some* `l'` that follows it; `cycL` needs lines with `L(i+q) = L(i)`. The observation that closes the cycle:
> Let `Q_j` = the petal that contains `Y_j`, a full continuum through `0` (= `α_X`), and `W ⊇ Q_j` simply connected, without points of the other `Y_i`. **`W∖Y_j` is an annulus and `0` is in it. So all arcs from `0` to `Y_j` in `W∖Y_j` end in one lifted strip, up to `z ↦ z+n`.**

(a) `CL j` = these strips. They do not depend on `W` (`can_two`), there is one (`exists_cl`), all have one middle line (`cl_line`), every arc in such a `W` ends there (`cl_arc`, `arc_end`).
(b) `cyc_foll`: `G` takes `CL(j+1)` to `CL(j)`, with degree 2 for `j = k` and 1 otherwise. *Proof.* `g⁻¹(W₁)`, `W₁ ⊇ Q_{j+1}` small, has a component near `ι⁻¹(Q_j)`, so `ι` takes it into `W_j`. The winding number is computed with logarithms: for `j = k` from `c² = g`-coordinate, `ι(0) ∈ Y_k`; for `j ≠ k` there is a branch of the root on `W₁`.
(c) `lines_near`: with `oneBush` and `cycL` the middle lines pass within `C(b,K)` of `0`. This is Lemma L for the `δ_j`.
**`Ptl`, field by field: which facts of `MLC.Rg` give it.** Notation: `C : Chain c (N+1) n …`, `p = n (N-1)`, `m = n N`, `q = m / p`, `F = f^[p]`, `cₙ = f^[m-1] (y N)` the cusp, `κ j = i % p + p * (j - j₀).val` the index of petal `j`; *plane petal* `A j := f^[κ j] '' Kn c m`; `Q j = X' ∩ ρ⁻¹(A j)`, `Y j` likewise from `Bsh c m (n (N+1)) (κ j)`. `T : Pet c m (y N) K` is from `lvl_facts`.
| field | in the plane | carried over by |
|---|---|---|
| `cont` | `T.cpt_i`, `T.conn_i`, `T.full_i` (needs `κ j < m`); nontrivial: `T.zero`, `bsh_cont`'s argument, or `Y j ⊆ Q j` with `(bsh_cont … (N+1)).nontrivial` | `ρ` injective and open near `X'`; full by `Tn.borsuk` |
| `zero` | `cₙ ∈ Kn` and `f^[κ j] cₙ = α_X` for all `j`: 5th and 7th part of `lvl_facts` (`κ j % p` does not depend on `j`) | `ρ 0 = α_X` |
| `sub` | definition of `Bsh` (`mem_bsh`) | definition |
| `hole` | `bsh_sub` at level `N+1`: `Bsh c m (n (N+1)) i ⊆ f^[i % m] '' Kn c m` | definition |
| `meet` | `lit_meet` at level `N` (`κ i ≠ κ j`, both `< m`) | `ρ` injective on `X'` |
| `step` | `F '' A j = A (j+1)`: `image_mod` with `T.cyc` | `ρ ∘ gg v = F ∘ ρ ∘ ι`; `ι_img`, `ι_inj` on `Xt v X`; `ι_sub` |
| `crit` | `T.neg` (`Kn = -Kn`), brought to `A k` by the univalent `f^[p - i % p]` on it (`T.inj`) | see below |
Also used, but a field of `Wd` or derived: `0 ∉ Y j` is `cusp_off` at level `N+1`.
*`crit` in the model.* Let `gg v x ∈ Q (k+1)`. By `step` there is `x' ∈ Yt ι (Q k)` with `gg v x' = gg v x`, so `x = ±x'` (`gg v` is `mob v (x²)`). Hence `crit` is equivalent to: `Yt ι (Q k)` is symmetric. That is `T.neg`, once one knows that `x ↦ -x` on `Xt v X` corresponds to the deck involution of `F` near the bush. *Second proof, without the involution:* `A = gg v⁻¹(Q (k+1))` is connected (`pre_conn`-argument, since `v ∈ Q (k+1)`), lies in `Xt v X`, and `ι(A)` is a connected subset of `X` that contains `ι 0 ∈ Y k`; a point of `ι(A)` outside `Q k` would be in another `Q i`, and `A ∖ {ι⁻¹ 0}`: here one needs that `0` is no cut point, so the first proof is shorter.
aaa9c56bfccd25659 has read these fields against the real petals, sees none that fails, and proves `crit` first; `Wd` and `Ptl` will come together from B6. **Done:** `Pt.Bush` has the fields `wd` and `ptl`, with `k = -1`; so `cyc_foll` applies to every bush.
*Hypothesis besides `Wd`:* `Ptl`, the petals: `Cont (Q j)`, `0 ∈ Q j`, `Y j ⊆ Q j`, `Q i ∩ Q j ⊆ {0}`, `g(ι⁻¹(Q j)) = Q (j+1)`, and `g(x) ∈ Q (k+1) ⟹ ι(x) ∈ Q k` (the petal with the critical point is a full preimage). B6 supplies it (table above). The instances are the bushes of `Pt.exists_bush_ren` (MLC/PtZA.lean).
*What is not needed any more:* the recursion of the arcs `δ_r` ([W, 2(c)]) for the lines. For the rounds one chain of `q` arcs is enough (all are forward images of one arc), also without recursion over levels.

## 5. Traps found while writing the statements
* `OneBush` was false in my first version: "`g` is a covering over `D∖X`" is not enough. `G` exists only if the critical value is in `⋃Y`. Now two hypotheses say so.
* `Y'_k` is smaller than the component of `g⁻¹(Y_{k+1})` that contains it. So the critical point must be assumed in `Y'_k` itself. It is true, since `0` is in a bush of each level.
* `ι` is not injective on `E`. So "omits a point" is applied to the inclusion `S' ⊂ T` upstairs, not to `ι`.
* A bound for the Euclidean distance to `Y_j` does not say that a point is in the core: it can be deep in a pocket of `Y_j`. The core is defined by heights.
* `Pie`: the curves are oriented so that `|w| < 1` is the side outside the piece. For the outer curve this is `1/w` of the usual coordinate.
* `BddW` speaks of the bush of `0`. For the other bushes of the level the width is in `[w_n/2, w_n]`; this is a lemma, part of B6.
* **`PieceQc` was wrong three times**: false (1, 3) and empty (2). In 1 and 3 the pieces are bounded and some `H` exists for each pair, but there is no common constant.
  1. *(E1, the referee.)* A hole may be filled in: `O` contains the inside of a collar, `H` is prescribed on its boundary, and the inside degenerates. Now excluded by the field `ends`.
  2. *(G1.)* One number `r` for the collars and for the size: `r < 1+s` is forced by conformal collars, and then `big` and `O ⊆ ball 0 r` say that every hole is about as large as the piece. Then no real piece satisfies `Pie`: the statement is not false but empty. Now a second constant `R`. (`exists_pair` in MLC/BuA.lean has a hole of any size `c ≤ r⁻²`.)
  3. *(Found when the repaired statement was attacked again.)* `H = w ↦ w` on the **whole** collars, `|w| < r`. Take `k = 1`, concentric: collars `{c/r < |z| < cr}` and `{d/r < |z| < dr}`, `O = {c/r < |z| < dr}`. Let `d/(cr²) = 1+ε` in `O` and `= 2` in `O'`. Then `H` maps the ring between the collars, of modulus `log(1+ε)/2π`, onto one of modulus `log 2/2π`: `K ≥ log 2/log(1+ε) → ∞`. All fields hold, also `ends` and `big`, and the `u_i` stay bounded. Now `Mp` asks `w ↦ w` only for `|w| ≤ 1`. This also removes the radius problem P1 of 8.6: there `ρ = 1`.

* **"Homotopic in `(ℂ∖A')∪{a'}` with fixed ends" ([B2, 4.7, 5.1]) is not precise enough.** A homotopy could sweep across `a'`; then the paths are compared after `a'` is filled in, and in `ℂ∖A'` they can differ by conjugates of the loop around `a'`, not only by its powers at the end, and section 8, step 5 and [B2, 5.1] fail. Needed: *the homotopy is in `ℂ∖A'` for all times before the end.* All homotopies that are constructed have this property. In `Htp` (section 6) the condition is on lifts, so it is right as it stands.

## 6. Core statements (compiled)
**Disk and one bush:** proved in `MLC/Pt*.lean`, namespace `MLC.Pt`: `seg`, `HConv`, `Ctr`, `Self`, `Sb`, `lipConv`, `halfConv`, `omit_pt`, `mid`, `step`, `cycL`, `Lfs`, `line`, `Hull`, `hullConv`, `Foll`, `oneBush`. The structures `Pr`, `Fr` and the statements `OneBush`, `OneBush'` of the older text are replaced by `Wd` (MLC/PtF.lean) and `oneBush`.

**Hypothesis and goal:**
```lean
/-! ### the hypothesis and the goal. `Lit`, `Bu`: MLC/RgH.lean -/
def Vg (c : ℂ) : Set ℂ := {z | FinOrb.Gr c z < 1}
def WidthAt (V 𝒦 B : Set ℂ) (w : ℝ) : Prop := ∃ h P, Height.AnnularCover V 𝒦 B h P ∧ w = 1 / h
/-- **W**: the widths of all levels of `c` are at most `K` -/
def WidLe (c : ℂ) (K : ℝ) : Prop := ∀ p ∈ renPeriods c, ∃ w ≤ K, WidthAt (Vg c) (Lit c p) (Bu c p) w
def BddW (c : ℂ) : Prop := ∃ K : ℝ, WidLe c K
def PartB : Prop := ∀ b, (∀ c : M, Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b → BddW c) → Wr.DLFib b
def PartB' : Prop := ∀ (b : ℕ) (c c' : M), (c : ℂ) ∈ frontier M → (c' : ℂ) ∈ frontier M → Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b → Wr.SameCopies c c' → BddW c → BddW c' → c' = c
```
**Pieces** (from `MLC/BuA.lean`; that file counts). `r` = radius of the collars, `R` = normalization.
```lean
/-- `k + 1` disjoint collars `φ i {1/r < |w| < r}`, `|w| < 1` on the side outside the piece; `O` = the region between them, with the collars. `R` normalizes: `O` is not large, the curves are not small.
`ends`: for `|w| → 1/r` the collar leaves `O` (so no hole is filled in). -/
structure Pie {k : ℕ} (r R : ℝ) (O : Set ℂ) (φ : Fin (k + 1) → ℂ → ℂ) : Prop where
  opn : IsOpen O ∧ IsConnected O ∧ O ⊆ ball 0 R
  holo : ∀ i, DifferentiableOn ℂ (φ i) {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}
  inj : ∀ i, InjOn (φ i) {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}
  sub : ∀ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r} ⊆ O
  disj : ∀ i j, i ≠ j → Disjoint (φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}) (φ j '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < r})
  big : ∀ i, 1 / R ≤ diam (φ i '' sphere 0 1)
  cpt : IsCompact (O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1})
  ends : ∀ C ⊆ O, IsCompact C → ∃ s > 1 / r, ∀ i w, 1 / r < ‖w‖ → ‖w‖ < s → φ i w ∉ C

/-- `H` maps one region to the other, is `w ↦ w` on the inner halves `|w| ≤ 1` of the collars, and its lift takes `0` to `0` and `u i` to `v i`.
(Not `w ↦ w` on the whole collars: then `PieceQc` is false, since two collars can almost touch in `O` and not in `O'`.) -/
def Mp {k : ℕ} (r : ℝ) (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ) (u v : Fin (k + 1) → ℂ) (H : ℂ → ℂ) : Prop :=
  InjOn H O ∧ H '' O = O' ∧ (∀ i, ∀ w, 1 / r < ‖w‖ → ‖w‖ ≤ 1 → H (φ i w) = φ' i w) ∧
    ∃ T : ℂ → ℂ, ContinuousOn T (ball 0 1) ∧ MapsTo T (ball 0 1) (ball 0 1) ∧ (∀ z, ‖z‖ < 1 → p' (T z) = H (p z)) ∧ T 0 = 0 ∧ ∀ i, T (u i) = v i

/-- the hypotheses of `PieceQc` on the two pieces, without the map -/
def Pair {k : ℕ} (r R C : ℝ) (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ) (u v : Fin (k + 1) → ℂ) : Prop :=
  Pie r R O φ ∧ Pie r R O' φ' ∧ Univ O p ∧ Univ O' p' ∧ p 0 = φ 0 1 ∧ p' 0 = φ' 0 1 ∧
    ∀ i, p (u i) = φ i 1 ∧ p' (v i) = φ' i 1 ∧ ‖u i‖ < 1 ∧ ‖v i‖ < 1 ∧ dd 0 (u i) ≤ C ∧ dd 0 (v i) ≤ C

/-- **B11**: if there is a map in the class, there is one with a constant that depends on `k, r, R, C` only -/
def PieceQc : Prop := ∀ (k : ℕ) (r R C : ℝ), 1 < r → ∃ K₁ : ℝ, ∀ (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ) (u v : Fin (k + 1) → ℂ), Pair r R C O O' φ φ' p p' u v →
  (∃ H K, Gehr.MQc O H K ∧ Mp r O O' φ φ' p p' u v H) → ∃ H, Gehr.MQc O H K₁ ∧ Mp r O O' φ φ' p p' u v H
```
*Proved there:* `Cts.pie` (the pieces of the construction satisfy `Pie`: `inj`, `sub`, `disj`, `cpt`, `ends`, open; to be supplied: connected, `⊆ ball 0 R`, conformal collars, `big`) and `exists_pair` (all hypotheses of `PieceQc`, with a map `H`, hold for the round ring with a hole of any size `c ≤ r⁻²`).

*Proof of `PieceQc`* (by hand; af3023335605eeae1, checked by the coordinator; replaces the proof with a limit region `O_∞` and limits of the covers `p_n`). Suppose there is no constant for `(k, r, R, C)`: for each `j ∈ ℕ` there is a pair `(O_j, O'_j)` with a map `H_j` in the class, but none with constant `j`. Fix `1 < ρ < ρ₂ < r` and a free ultrafilter on `ℕ`; "many" = a set of the ultrafilter. The same is done for `O'`, with the same `m` and the same many `j`.
1. *Collars.* The `φ_{i,j}` are univalent on `1/r < |w| < r`, bounded by `R`, and not small (`big`). Montel, Hurwitz: there are `c, M > 0`, and for each `ε > 0` many `j`, so that for `1/ρ₂ ≤ |w| ≤ ρ₂`: `c ≤ |φ'_{i,j}| ≤ M`, and any two of these `j` have collars `ε`-close with first derivatives. Fix one such `m`. By Koebe there is `δ > 0` with `ball(φ_{i,j}(w), δ) ⊂ φ_{i,j}{1/ρ < |w'| < ρ}` for `|w| = 1`.
2. *The maps `D_j : O_j → O_m`.* Let `h = χ(|w|)(φ_{i,m}(w) - φ_{i,j}(w))` at `z = φ_{i,j}(w)`, `χ = 1` for `1/ρ ≤ |w| ≤ ρ`, `χ = 0` off `1/ρ₂ < |w| < ρ₂`, and `h = 0` elsewhere. `h` is `½`-Lipschitz on `ℂ`, so `D̃ = id + h` is a bi-Lipschitz homeomorphism of `ℂ`. `D_j = φ_{i,m}φ_{i,j}⁻¹` for `|w| < 1`, `D_j = D̃` elsewhere; the two agree for `1/ρ < |w| < ρ`. *Onto `O_m`:* the truncated piece `W` (without `|w| ≤ 1/ρ`) is connected and is a component of the complement of the `k+1` curves `|w| = 1/ρ` (`ends`, `cpt`), and `D̃` takes the curves to the curves and `φ_{0,j}(1)` to `φ_{0,m}(1)`. The inverse is built in the same way from `D̃⁻¹`. So `D_j`, `D_j⁻¹` are qc with constants that do not depend on `j`.
3. *The lifts.* Let `T_j` be the lift of `D_j` with `T_j(0) = 0`. **There are `κ, C₁`, the same for all these `j`, with: `dd y y' ≤ κ` gives `dd (T_j y) (T_j y') ≤ C₁`.** Let `B` = the hyperbolic ball at `y`; `p_j(B)` has diameter `< δ`. If `p_j(y) = φ_{i,j}(w)` with `|w| ≤ 1`, then `p_j(B) ⊂ φ_{i,j}{1/r < |w'| < ρ}`, where `D_j` is holomorphic; so `T_j` is holomorphic on `B`: Schwarz-Pick. Otherwise `p_j(B) ⊂ W`, where `D_j = D̃`, and `T_j = s ∘ D̃ ∘ p_j` on `B` with a holomorphic section `s` of `p_m` over a ball of fixed radius: Schwarz-Pick for `s`. (The cases are divided at `|w| = 1`, and there both formulas hold up to `|w| = ρ`.) A chain of `C/κ` steps gives a bound for `dd 0 (T_j(u_{i,j}))`.
4. *End.* `T_j(u_{i,j})` lies in a bounded part of the fibre of `p_m` over `φ_{i,m}(1)`, which is finite. So many `j` have the same values `T_j(u_{i,j})`, and the same `T'_j(v_{i,j})`. Fix one of them, `n`. Then `D'_j⁻¹ ∘ D'_n ∘ H_n ∘ D_n⁻¹ ∘ D_j` is in the class of `j` (on the collars it is `φ'_{i,j}∘φ_{i,j}⁻¹`; its lift takes `u_{i,j}` to `v_{i,j}`), with a constant that does not depend on `j` (`Pb.comp_unif`). For large `j` this is a contradiction. ∎ Not used: which curve is the outer one; `u 0 = 0`; that the class data fix all turns.

**Homotopy (B13):**
```lean
/-- 5.1 of the proof: two homeomorphisms that agree near infinity and have the same action on paths -/
def Htp : Prop := ∀ (A A' : Set ℂ) (R : ℝ) (Ψ Θ : ℂ ≃ₜ ℂ) (p p' : ℂ → ℂ), A.Finite → A.Nontrivial → A ⊆ ball 0 R → Univ Aᶜ p → Univ A'ᶜ p' → Ψ '' A = A' → (∀ a ∈ A, Θ a = Ψ a) → (∀ z, R ≤ ‖z‖ → Θ z = Ψ z) →
  (∃ T T' : ℂ → ℂ, ContinuousOn T (ball 0 1) ∧ ContinuousOn T' (ball 0 1) ∧ MapsTo T (ball 0 1) (ball 0 1) ∧ MapsTo T' (ball 0 1) (ball 0 1) ∧
    (∀ z, ‖z‖ < 1 → p' (T z) = Ψ (p z) ∧ p' (T' z) = Θ (p z)) ∧ ∀ z, ‖z‖ < 1 → R ≤ ‖p z‖ → T z = T' z) →
  ∃ H : ℝ × ℂ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ univ) ∧ (∀ z, H (0, z) = Ψ z ∧ H (1, z) = Θ z) ∧ (∀ s ∈ Icc (0 : ℝ) 1, (∀ z, R ≤ ‖z‖ → H (s, z) = Ψ z) ∧ (∀ a ∈ A, H (s, a) = Ψ a) ∧ ∀ z ∉ A, H (s, z) ∉ A')
```

## 7. B4, lemma by lemma

Data and hypotheses as in `OneBush`. After a Riemann map `E = 𝔻`, `a = 0`; so `g(0) = ι(0) = 0`. `F_j = P_j(S(h_j/2))`, `F_0 = P_0(S(h₀/2))` the funnels, `S = 𝔻∖⋃Y`, `X̃ = g⁻¹(X)`, `Y'_j = ι⁻¹(Y_j)`. `C`, `c > 0`, `η`, `ρ < 1` depend on `K, b` only. Changed after the reading of section 2 in `PartB-blueprint-check.md`. **All of it is proved in Lean**, in the normal form `Wd` (`g x = mob v (x²)`); this section is the hand proof. Read a second time in `PartB-blueprint-check-2.md` (no error) and by a cold referee (no error).

| | statement | proof | library |
|---|---|---|---|
| 7.1 `RingDist` | a ring of height `m` separates connected `A`, `B` of diameter `≥ δ` ⟹ `dist(A,B) ≥ (δ/4)e^{-2π/m}` | `a ∈ A`, `b ∈ B`, `d = |a-b|`. Let `d < δ/4` and `Λ = log((δ/2-d)/d)`. Each circle `|z-a| = t`, `d < t < δ/2-d`, meets `A` and `B`, so each level curve. Metric `|dz|/|z-a|` on this annulus: length `≥ 2Λ`, area `2πΛ`. So `Λ ≤ π/2m`, better than stated | length-area for level curves as in `CoverFacts.grotzsch` |
| 7.2 `RingUp` | the ring is in `𝔻` and separates `A`, `diam A ≥ δ`, from `∂𝔻` ⟹ `m ≤ π/(4δ²)` | metric `|dz|`: length `≥ 2δ`, area `≤ π` | same |
| 7.3 `CellRing` | such a ring of height `m` around a connected `A ∋ 0` ⟹ `A ⊂ {|z| ≤ ρ(m)}` | 7.1 with `B = ℂ∖𝔻` | 7.1 |
| 7.4 `FunDisj` | the funnels are pairwise disjoint | | **`CoverB.disj_half`**; for `F_0` the same with `Canon.OuterCover` |
| 7.5 `Below` | `Λ : S_{m'} → S_h` holomorphic, `Λ(z+1) = Λ(z)+1`, `Im Λ → 0` for `Im z → 0`, `m' ≥ m`, `h ≤ C`, `ζ ∉ Λ(S_{m'})` ⟹ `Im ζ ≥ η` | The vertical segment from `ζ` down to `Im = 0` meets the curve `Λ(Im z = m'/2)`: otherwise `e^{2πiΛ} - e^{2πiζ}` has winding number 0 on this line and 1 on low lines, so a zero between. At such a point the translation moves by `≤ π/m`; `Mid` bounds its height from below. (Such `Λ` exist only for `h ≥ m'`, so `η` does not depend on `h`) | B1 |
| 7.6 `Sizes` | `diam Y_j ≥ c` | below | `Koebe`, Cauchy |
| 7.7 heights | `h_j ≤ C`, `h₀ ≤ C`, `h₀ ≥ 1/K` | 7.2 for the ring `F_j` (around `Y_j`) and for `F_0` (around `⋃Y ∪ F_j`'s, which contains a `Y_j`). Lower bound: the annulus `𝔻∖X` maps to the outer strip; Schwarz-Pick for the translation | 7.2, 7.6, B1 |
| 7.8 base | `0` is not deep in a funnel: there is `o ∈ Hull`, `dd 0 o ≤ C` (`o = 0` or `o` on a middle line); `ball 0 (1/C) ⊂ S` | below | 7.4, 7.5 |
| 7.9 core | a point `z` in no funnel has `dist(z, ∂S) ≥ c` | 7.1: for `Y_j` with `A = Y_j`, `B = ` complement of `Y_j ∪ F_j`; for `∂𝔻` with `A = 𝔻∖F_0`, `B = ℂ∖𝔻`. Both sets are connected and `B` or `A` contains `z` | 7.1, 7.6 |
| 7.10 paths (not used any more) | `u ∈ Hull`, `t` a point of the middle curve of `F_j` ⟹ there is `u'`, `p(u') = t`, `dd u u' ≤ C` | the segment `[p(u), t] ⊂ 𝔻`. For each of the `≤ b+1` funnels replace the part from the first to the last visit by an arc of its middle curve, of length `≤ πK`. The rest has distance `≥ c` from `∂S`: `≤ C` disks | 7.9, `Univ.path_lift` |
| 7.11 the map `G` | `p' : 𝔻 → S' = 𝔻∖g⁻¹(⋃Y)`, `g∘p' = p`, `p'(0) = 0`; `G`, `p∘G = ι∘p'`, `G(0) = 0` | `g : S' → S` is a covering. `ι(S') ⊂ S`, since `g(ι⁻¹(Y_j)) = Y_{j+1}` | `Univ.lift`, `lift_eq` |
| 7.12 contraction | `Ctr G θ u` for `u ∈ Hull` | below | `Omit`, 7.1, 7.6 |
| 7.13 lines | for each lift `l` of `P_{j+1}` that goes around `Y'_j` there is a lift `l'` of `P_j` with `Foll G l l'` and: `G(line l)` is within `C` of `line l'`; the same for all lifts of `P_0` | below | `Mid`, B3 |

The theorem `Pt.oneBush` = 7.6-7.8, 7.11-7.13.

**7.6.** *(1)* `X̃ ⊂ {|z| ≤ ρ}`: 7.3 for the ring `near`. *(2)* Let `N` = `X̃` with this ring, `ψ : 𝔻 → N` its Riemann map, `ψ(0) = 0`. `ψ⁻¹(X̃) ⊂ {|z| ≤ ρ}`, 7.3 again. `ψ` and `ι∘ψ` are univalent. `|ψ'(0)| ≤ 1`, and `|(ι∘ψ)'(0)| ≥ c`, since `ι∘ψ({|z| ≤ ρ}) ⊃ X` has diameter `≥ 1/K`. By Koebe `|ι(x)-ι(y)| ≥ c|x-y|` on `X̃`.
*(3)* So `diam Y'_j ≤ C diam Y_j`. By Cauchy's estimates `|g(x)-g(y)| ≤ C|x-y|` and `|g(x)-g(ω)| ≤ C|x-ω|²` on `{|z| ≤ ρ}`. *(4)* So `diam Y_{j+1} ≤ C diam Y_j`, and `diam Y_{k+1} ≤ C(diam Y_k)²` for the `k` with `ω ∈ Y'_k`. After `q` steps `diam Y_k ≤ C^q (diam Y_k)²`. As `diam Y_k > 0`, it is `≥ C^{-q}`, and the others are `≥ C^{-2q}`. ∎

**7.8.** If `0` is in no funnel, `o = 0`. *In `F_j`:* let `i = j+1 ≠ j`, so `0 ∉ Y_i ∪ F_i` (7.4). Let `N` be the component of `g⁻¹(Y_i ∪ F_i)` that contains `Y'_j`: a disk, `0 ∉ N`. `N∖Y'_j` is an annulus of height `≥ h_i/4 ≥ 1/(4K)`: it contains the ring over `F_i`, of degree `≤ 2`. `ι` maps it into `S`, since `Y'_l ⊂ g⁻¹(Y_{l+1})` does not meet `N` for `l ≠ j`,
and a loop around `Y'_j` to one around `Y_j`. So `ι` lifts to `Λ` as in 7.5, with values in the strip of `Y_j`. `ζ` := the point over `0` of height `< h_j/2`. It is not a value: `ι(z) = 0` gives `z ∈ ι⁻¹(X)`, where `ι` is injective, so `z = 0 ∉ N`. By 7.5 `Im ζ ≥ η`, and `ζ` has distance `≤ C` from the middle line.
*In `F_0`:* the same with the annulus `𝔻∖X ∌ 0`, of height `≥ 1/K`, and the outer strip. 
*(R1)* Here and in 7.7 the whole annulus `𝔻∖X` is used, not a ring from `ModGE`: such a ring need not reach `∂𝔻`, and then `Im Λ → 0` fails. *(R2)* `Im Λ → 0` holds since the lift of a thin ring around `Y'_j` closes up, so it lies in the collar and not in another component over it. In Lean both are avoided: `Wd.ring` is an `OuterCover`, and `turn_in`, `turn_out`, `ring_lift` work with winding numbers.
*The ball:* as in 7.9, with the curves of height `min(η, h/2)`. ∎

**7.12** (proof of `PartB-blueprint-check.md`, section 3; I checked it as its second reader. It needs no lift and no turn around the critical value, so it replaces the one I had). Let `T = 𝔻∖⋃Y'_i ⊃ S'`, `N_i` = the component of `g⁻¹(F_{i+1} ∪ Y_{i+1})` that contains `Y'_i`. Choose `j` with `ω ∉ Y'_j` (`q ≥ 2`).
Then `g⁻¹(Y_{j+1})` has a second component `Y*`; let `y* ∈ Y*`. `z' = p'(u)`. (1) `z'` and `y*` are in no `N_i` and not in `g⁻¹(F_0)`: for `z'` since `p(u)` is in no funnel; for `y*` and `i ≠ j` since `g(N_i)` does not meet `Y_{j+1}`; for `i = j` since `g : N_j → F_{j+1} ∪ Y_{j+1}` is injective.
(2) Points outside `N_i` have distance `≥ c` from `Y'_i`, points outside `g⁻¹(F_0)` from `∂𝔻`: 7.1, with `diam Y'_i ≥ c·diam Y_{i+1}`. (3) Take the segment `[z', y*]`. For each `N_i` and for `g⁻¹(F_0)` replace the part from the first to the last visit by an arc of the boundary curve, which lies over a middle curve; its length in `S'`, so in `T`, is `≤ 2πK`. The rest is `≥ c` from `∂T`.
So `d_T(z', y*) ≤ C`. The inclusion `S' ⊂ T` lifts to `J : 𝔻 → 𝔻`. `J` omits the points over `y*`, and one of them is within `C` of `J(u)`. `Omit`: `Ctr J θ u`. `G = ι̃∘J`, `ι̃` a lift of `ι : T → S`; `ι̃` does not expand. ∎

**7.13.** Let `l` be a lift for which `p'∘l` maps `S(h_{j+1}/2)` into `N_j`. (There are others: those around `Y*`.) Let `d ∈ {1,2}` be the degree of `g` on `N_j`. `z ↦ z+d` moves the points of the middle line by `≤ 2πK`. The loop `p'∘l([z,z+d])` goes once around `Y'_j`, so its image by `ι` once around `Y_j`.
So `G(l(z+d)) = γ(G(l(z)))`, `γ` = the translation `l'(·+1)∘l'⁻¹` of a lift `l'` of `P_j` (`Foll`). By Schwarz-Pick `γ` moves `G(l(z))` by `≤ 2πK`, and `Mid` puts it within `C` of `line l'`. *Outer line:* the same with `d = 2`; a loop near `∂𝔻` goes around `X̃`, its image around `X` in `𝔻∖X ⊂ S`. ∎

> **`Foll`, and not only "`∃ l'`".** An older statement `OneBush` claimed the statement about lines for all `l`. 7.13 does not prove it for the lifts around `Y*`: there the loop is contractible in `S` and `G∘l` has period 1. By `PartB-blueprint-check.md`, section 4, the claim is still true, but it is not needed: `δ_r` ends at `Y_j`, so its lift ends at `Y'_j`. More important, "`∃ l'`" does not say which line is hit, and `CycL` needs a cycle of lines. `Foll` says it. (Found by the reader and by the author independently.) *(R3)* `Foll` determines the line of `l'` (`Pt.foll_line`), but which line it is has to be shown: section 4, G2. *(R4)* The reduction to `E = 𝔻` uses the Riemann mapping theorem (`ParaJ.riemann`).

## 8. B12, lemma by lemma

**First half: `Ψ̂`.** As in [B2, 4.2].

| | statement | proof | library |
|---|---|---|---|
| 8.1 | for `x` in the wake of level `N` with `G_M(x) < δ₀/2` the points `R_θ(u)`, `θ ∈ Θ_N`, `u > 0`, and all `R_θ(u)`, `u ≥ δ₀`, exist, are different, and are holomorphic in `x`; this set of `x` is open and connected | no `2^iθ`, `i ≥ 1`, is in the wake interval | rays: `Btt.Rb`; as in `PbEF`, `PullBack-proof.md` Lemma 2 |
| 8.2 | `F₀` qc with `F₀(R_θ(u)) = R'_θ(u)` for these points | | **`Pb.transfer`**: the index set is arbitrary |
| 8.3 | `F₀` maps landing points to landing points and `f^k(S'_N)` onto `f_{c'}^k(S̄'_N)`, `k ≤ P_N-2` | continuity; boundary rays | sectors (`SD`, `Sec'`) |
| 8.4 `MovePt` | in a connected open set a point can be moved to another one by a qc homeomorphism that is the identity outside a compact part | chain of disks | `DhG.shift` |
| 8.5 | `Ψ̂` = `F₀`, corrected in each region `f^k(S'_N)`, **inside `{G < δ₀}`** (so that `Ψ̂ = B` on `{G ≥ δ₀}` stays true), so that `f^k(c) ↦ f_{c'}^k(c')`. It maps each true arc to the true arc, and the last legs to homotopic ones | the regions are disjoint, each contains one point of `A`; region `∩ {G < δ₀}` is connected: push down along external rays, which do not cross the boundary | 8.4 |

**Second half.** *(New text. The older route, with maps made conformal and affine near the `a_i` (8.8-8.10), a squeeze and one common path `κ`, is right after the repairs P1, P2, E2, R6: see `Second-readings.md`, `PartB-referee.md`, `PartB-blueprint-check-2.md`. The route below, due to af3023335605eeae1, is shorter and needs none of them.)*
*Data* = `Cts`, `PcEx` (section 9). `X` of level `n`; `Z_1, …, Z_k` the bushes `l` levels deeper in `X`; `a_i ∈ A ∩ Z_i` one point for each (it exists: `Z_i` contains at least two little sets of level `N`, and `A` meets all of these but one). At the last level `Z_i = {a_i}`. `P = ℂ∖{a_1, …, a_k}`. *All other points of `A` are forgotten*, also those outside `X`.
Coordinates: `χ_i = R_{Z_i}/(1+2s)`, continued into `Z_i` by 8.7, `χ_i(a_i) = 0`; at the last level `χ_i = (z-a_i)/ρ_i`; `χ₀ = R_X/(1+s)`, continued into `X`, large at `∞`. (The collar coordinate of section 6 at the outer curve is `1/χ₀`.) `D_i = {|χ_i| < r}`, `D_0 = {|χ₀| > 1/r}`, disjoint, `1 < r < 1+s`. `O = {|χ_i| > 1/r for all i, |χ₀| < r}`; the curves are `|χ| = 1`. 8.7 is used with a radius `ρ < (1+2s)/r`, so that the collars are conformal.
Paths: `τ_i ⊂ O` from `m_X` (`χ₀ = 1`) to `m_i` (`χ_i = 1`) = the path of the tree `T_X`; `rad_i` = the radius of `χ_i` from `m_i` to `a_i`; `ω ⊂ D_0` from a far point `o` to `m_X`, one for all `i`. `γ ≃ γ'` (`Lnd`) = homotopic with fixed ends, *in `P` for all times before the end*.
`F = Ψ̂` has: qc; `F(a_i) = a'_i`; `F(ω·τ_i·rad_i) ≃ ω'·τ'_i·rad'_i` for all `i`, with one `ω' ⊂ D'_0` (8.5).

> **Proposition 8.6 (`PcEx`).** *There is a homeomorphism `H : O → O'`, qc with some constant, `χ'∘H = χ` on all collars for `|w| ≤ 1`, and `H(τ_i) ≃ τ'_i` in `O'` for all `i`.*

This is the hypothesis "`∃ H K, …`" of `PieceQc`; `u_i`, `v_i` are the ends of the lifts of `τ_i`, `τ'_i`, and `u_0 = v_0 = 0`.

| | lemma | proof | library |
|---|---|---|---|
| 8.7 `Chart` | `χ_i` exists | `φ = R_{Z_i}⁻¹` on `|w| > 1`. `m(t) = 1/(φ(1/t) - a_i)`, `m(0) = 0`, is univalent on `|t| < 1`. Take `σ ∈ (1/ρ, 1)`, `R₁ ∈ (1, 1/σ)`: **`StrG.extend`** for `t ↦ m(σt)` on `|t| < R₁` gives a qc `Ω` with `Ω(κ't) = m(σt)` for `|t| < 1` and `Ω = id` far out. With `κ = κ'/σ`, `χ_i⁻¹(w) = a_i + 1/Ω(κ/w)`: it is `φ(w)` for `|w| ≥ ρ` and `a_i + w/κ` near `0` | needs 8.10 |
| 8.8 `match_loc` | `D` a qc homeomorphism of `ℂ`, `D(0) = 0`, `0 < ρ < r` ⟹ qc homeomorphisms `S`, `S'` that fix `0`, are `id` for `|w| ≥ r`, and `S'∘D∘S = id` for `|w| ≤ ρ` | in Lean, by af3023335605eeae1. Here `ρ = 1` | |
| 8.10 inversion | `D` qc, `D(0) = 0` ⟹ `w ↦ 1/D(1/w)` is qc | needed for 8.7 and for `D_0` | |
| 8.11 twist | `w ↦ w·e^{2πi n σ(|w|)}`, `σ = 1` for `|w| ≤ 1`, `σ = 0` for `|w| ≥ r`, `n ∈ ℤ`, is qc | bi-Lipschitz in `log w`. *(The older `Radial` did not see `n` (E2): the class is the only thing it is used for)* | |

*Proof of 8.6.* (1) Apply 8.8 to `D = χ'_i∘F∘χ_i⁻¹` at each `a_i`, and at `∞` after `w ↦ 1/w` (8.10). The maps `S`, `S'` live in the disjoint disks `D_i`, `D'_i`. (`F(D_i)` can meet other `D'_l`. No harm: take all `S_i`, then `F`, then all `S'_i`. For `|w| ≤ 1`, `S'(D(S(w))) = w` is in the ball of radius `r`, which `S'` maps onto itself, so `D(S(w))` is in it, and the other `S'_l` are `id` there.) The product `H₁` is a qc homeomorphism with `χ'∘H₁ = χ` for `|w| ≤ 1` in all `k+1` coordinates.
(2) *Classes.* A homeomorphism that is `id` off a disk and fixes its centre is isotopic to `id` by maps of the same kind (Alexander, `s·S(w/s)`). So `H₁` is isotopic to `F` by maps `h_s` with `h_s(a_i) = a'_i` and `h_s(∞) = ∞`. Move `o` out to a point so near `∞` that `h_s(o) ∈ D'_0` for all `s`; this is allowed, since `F` maps `{|χ₀| ≥ |χ₀(o)|}` into `D'_0` (the far-point hypothesis of `PcEx`), and `ω` can then be taken in `{|χ₀| ≥ 1}`. Note `H₁(rad_i) = rad'_i`. Hence there are integers `n_0, n_1, …, n_k` with `H₁(τ_i) ≃ c_0^{n_0}·τ'_i·c_i^{n_i}` in `P'`, `c_0`, `c_i` = the curves `|χ'| = 1` as loops at `m'_X`, `m'_i`. `n_0` is the same for all `i`: it is the class of the path `H₁(ω)⁻¹·ω'`, continued by the motion of `o`, in the ring `D'_0∖{∞}`. *(If it depended on `i`, one map could not serve all.)* Here "`≃` in `P'` before the end" is used: otherwise conjugates of `c_i` could occur.
(3) Remove the turns by the twists 8.11 in `D'_0` and in the `D'_i`. They are `id` on `|w| ≤ 1` (integer turns) and do not change the other classes. The homotopies are in `P'`, so in `O'`, since `P'` retracts to it. ∎

**The outer region (`OutEx`; G3 = M1).** `Ψ_N` also needs one map from `ℂ∖⋃{|χ_i| < 1}` to the same for `c'`, `i` over the bushes of level `n₀`, `w ↦ w` near the holes, of the right class, and **exactly `B` on `{G ≥ δ₀}`**, which `Htp` uses. It is the same proof without step (1), (3) at `∞`: `F = Ψ̂` for one fixed `N₀` is not changed off the `D_i` and `F⁻¹(D'_i)`, which are in `{G < δ₀}`. Each `τ_i` = the ray `e_X`, moved off the disks, starts at its own point `o_i`, where nothing moves, so there is no `n_0`. The classes of the rays `e_X` do not depend on `N`; the constant depends on `c, c'` only.

*Nothing in 8.6 is uniform in `N`*; that is the job of `PieceQc`. The turns `n_i` can be large; `u_i` and `v_i` are bounded separately (B10).

## 9. Further statements (compiled)
**B12**, from `MLC/BuA.lean` (that file counts):
```lean
/-- **8.7**: the exterior coordinate of a hole, continued into the hole: affine near a chosen point `a` -/
def Chart : Prop := ∀ (φ : ℂ → ℂ) (a : ℂ) (ρ : ℝ), 1 < ρ → DifferentiableOn ℂ φ (closedBall 0 1)ᶜ → InjOn φ (closedBall 0 1)ᶜ → Tendsto φ (cocompact ℂ) (cocompact ℂ) → a ∉ φ '' (closedBall 0 1)ᶜ →
  ∃ χ : ℂ ≃ₜ ℂ, QcH χ ∧ (∀ w, ρ ≤ ‖w‖ → χ (φ w) = w) ∧ ∃ ε > 0, ∃ l : ℂ, l ≠ 0 ∧ ∀ z ∈ ball a ε, χ z = l * (z - a)

/-- first `γ`, then `δ` -/
def cat (γ δ : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 2 then γ (2 * t) else δ (2 * t - 1)
/-- a path from `a` to `b` in `P` -/
def Pth (P : Set ℂ) (a b : ℂ) (γ : ℝ → ℂ) : Prop := ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) P ∧ γ 0 = a ∧ γ 1 = b
/-- homotopic with fixed ends, in `P` for all times before the end (the end point need not be in `P`) -/
def Lnd (P : Set ℂ) (γ γ' : ℝ → ℂ) : Prop := ∃ h : ℝ × ℝ → ℂ, ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, h (0, t) = γ t ∧ h (1, t) = γ' t) ∧
  (∀ s ∈ Icc (0 : ℝ) 1, h (s, 0) = γ 0 ∧ h (s, 1) = γ 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, h (s, t) ∈ P

/-- **The pieces of the construction.** `χ i` = `R_{Z_i} / (1 + 2s)`, continued into `Z_i`, `χ i (a i) = 0`; `χ₀ = R_X / (1 + s)`, continued into `X`, large at `∞`. The outer collar is `w ↦ χ₀⁻¹(1/w)`. -/
structure Cts {k : ℕ} (r : ℝ) (O : Set ℂ) (φ : Fin (k + 1) → ℂ → ℂ) (a : Fin k → ℂ) (χ₀ : ℂ ≃ₜ ℂ) (χ : Fin k → ℂ ≃ₜ ℂ) : Prop where
  qc₀ : QcH χ₀
  qc : ∀ i, QcH (χ i)
  zero : ∀ i, χ i (a i) = 0
  outer : ∀ w, 1 / r < ‖w‖ → ‖w‖ < r → φ 0 w = χ₀.symm (1 / w)
  inner : ∀ i w, 1 / r < ‖w‖ → ‖w‖ < r → φ (Fin.succ i) w = (χ i).symm w
  disj : ∀ i j, i ≠ j → ∀ z, ‖χ i z‖ < r → r ≤ ‖χ j z‖
  disj₀ : ∀ i z, ‖χ i z‖ < r → ‖χ₀ z‖ ≤ 1 / r
  region : O = {z | ‖χ₀ z‖ < r ∧ ∀ i, 1 / r < ‖χ i z‖}

/-- the radius from the curve `χ = 1` to the centre of the hole -/
def rad (χ : ℂ ≃ₜ ℂ) (t : ℝ) : ℂ := χ.symm ((1 - t : ℝ) : ℂ)

/-- **8.6**: a qc map `F` of the plane that maps the paths `ω·τ i·rad i` to paths homotopic to `ω'·τ' i·rad' i` gives a qc map between the pieces that takes `τ i` to `τ' i`. `u i`, `v i` = the ends of the lifts of `τ i`, `τ' i`. -/
def PcEx : Prop := ∀ (k : ℕ) (r : ℝ) (O O' : Set ℂ) (φ φ' : Fin (k + 1) → ℂ → ℂ) (p p' : ℂ → ℂ) (u v : Fin (k + 1) → ℂ) (a a' : Fin k → ℂ) (χ₀ χ₀' : ℂ ≃ₜ ℂ) (χ χ' : Fin k → ℂ ≃ₜ ℂ)
  (F : ℂ ≃ₜ ℂ) (o : ℂ) (ω ω' : ℝ → ℂ) (τ τ' τl τl' : Fin k → ℝ → ℂ),
  1 < r → Cts r O φ a χ₀ χ → Cts r O' φ' a' χ₀' χ' → Univ O p → Univ O' p' → p 0 = φ 0 1 → p' 0 = φ' 0 1 → u 0 = 0 → v 0 = 0 →
  QcH F → (∀ i, F (a i) = a' i) →
  (∀ z, ‖χ₀ o‖ ≤ ‖χ₀ z‖ → 1 / r < ‖χ₀' (F z)‖) → Pth {z | 1 / r < ‖χ₀ z‖} o (φ 0 1) ω → Pth {z | 1 / r < ‖χ₀' z‖} (F o) (φ' 0 1) ω' →
  (∀ i, Pth O (φ 0 1) (φ i.succ 1) (τ i) ∧ Pth O' (φ' 0 1) (φ' i.succ 1) (τ' i)) →
  (∀ i, Pth (ball 0 1) 0 (u i.succ) (τl i) ∧ Pth (ball 0 1) 0 (v i.succ) (τl' i) ∧ ∀ t ∈ Icc (0 : ℝ) 1, p (τl i t) = τ i t ∧ p' (τl' i t) = τ' i t) →
  (∀ i, Lnd (range a')ᶜ (F ∘ cat ω (cat (τ i) (rad (χ i)))) (cat ω' (cat (τ' i) (rad (χ' i))))) →
  ∃ H K, Gehr.MQc O H K ∧ Mp r O O' φ φ' p p' u v H

/-- **The outer region**: the same without a change at `∞`. `H = F` off the holes (so `H = B` where `F = B`), `w ↦ w` in the holes, and `H (τ i)` is homotopic to `τ' i`. -/
def OutEx : Prop := ∀ (k : ℕ) (r : ℝ) (a a' o : Fin k → ℂ) (χ χ' : Fin k → ℂ ≃ₜ ℂ) (F : ℂ ≃ₜ ℂ) (τ τ' : Fin k → ℝ → ℂ),
  1 < r → (∀ i, QcH (χ i) ∧ QcH (χ' i) ∧ χ i (a i) = 0 ∧ χ' i (a' i) = 0) → (∀ i j, i ≠ j → ∀ z, (‖χ i z‖ < r → r ≤ ‖χ j z‖) ∧ (‖χ' i z‖ < r → r ≤ ‖χ' j z‖)) →
  QcH F → (∀ i, F (a i) = a' i) → (∀ i j, r ≤ ‖χ j (o i)‖ ∧ r ≤ ‖χ' j (F (o i))‖) →
  (∀ i, Pth (range a)ᶜ (o i) ((χ i).symm 1) (τ i) ∧ Pth (range a')ᶜ (F (o i)) ((χ' i).symm 1) (τ' i)) →
  (∀ i, Lnd (range a')ᶜ (F ∘ cat (τ i) (rad (χ i))) (cat (τ' i) (rad (χ' i)))) →
  ∃ H : ℂ ≃ₜ ℂ, QcH H ∧ (∀ i z, ‖χ i z‖ ≤ 1 → χ' i (H z) = χ i z) ∧ (∀ z, (∀ i, r ≤ ‖χ i z‖ ∧ r ≤ ‖χ' i (F z)‖) → H z = F z) ∧ ∀ i, Lnd (range a')ᶜ (H ∘ τ i) (τ' i)
```
**B6, B9.** The text below is in `notes-review/tests/BlueBu.lean`, which compiles; that file counts. `Prop`s without proofs.
```lean
/-! ### rings in the plane (B2, B6, B9) -/
/-- **M3**: a ring that separates `A` from `b` and from `∞` is not fat if `b` is near `A` -/
def RingOut : Prop := ∀ (E : ℂ → ℂ) (m δ C : ℝ) (A R : Set ℂ) (b : ℂ), 0 < m → 0 < δ → 0 ≤ C → Emb E m R → Disjoint R A → b ∉ R → IsConnected A →
  (∀ y ∈ Ioo 0 m, ∀ a ∈ A, b ∉ connectedComponentIn (lvl E y)ᶜ a ∧ Bornology.IsBounded (connectedComponentIn (lvl E y)ᶜ a)) →
  (∃ x ∈ A, ∃ y ∈ A, δ ≤ dist x y) → (∃ a ∈ A, dist a b ≤ C * δ) → m ≤ π * (C + 1) ^ 2
/-- **M2**: `Y ⊆ X`, a half collar of `Y` and one of `X`: the part of the intersection of the two disks around `Y` is a disk in which `Y` has width `≤ 2 / h₁ + 2 / h₂` -/
def CutRing : Prop := ∀ (V 𝒦 𝒦' X Y : Set ℂ) (h₁ h₂ : ℝ) (P₁ P₂ : ℂ → ℂ), Height.AnnularCover V 𝒦 Y h₁ P₁ → Height.AnnularCover V 𝒦' X h₂ P₂ → Y ⊆ X → Y.Nontrivial → IsPreconnected Yᶜ → IsPreconnected Xᶜ → ∀ y ∈ Y,
  ModGE (connectedComponentIn (D Y P₁ (h₁ / 2) ∩ D X P₂ (h₂ / 2)) y) Y (1 / (2 / h₁ + 2 / h₂))
/-- **B9 with G4**: `l` levels deeper, bushes are smaller by a factor `≤ τ`, but not smaller than by a factor `c₁`, and have relative distance `≥ c₁`. (`c₁` depends on `c`, through level 0.) -/
def Nest : Prop := ∀ (b : ℕ) (c : M) (K τ : ℝ), Wr.SatFrom 0 c → TuningData.FeigType (renPeriods c) b → WidLe c K → 0 < τ → ∃ l : ℕ, ∃ c₁ > 0, ∀ p ∈ renPeriods c, ∀ p' ∈ renPeriods c, p < p' → (renPeriods c ∩ Ioc p p').ncard = l →
  ∀ x ∈ Lit c p', diam (connectedComponentIn (Lit c p') x) ≤ τ * diam (connectedComponentIn (Lit c p) x) ∧ c₁ * diam (connectedComponentIn (Lit c p) x) ≤ diam (connectedComponentIn (Lit c p') x) ∧
    ∀ z ∈ connectedComponentIn (Lit c p') x, ∀ y ∈ Lit c p' \ connectedComponentIn (Lit c p') x, c₁ * diam (connectedComponentIn (Lit c p) x) ≤ dist y z
```

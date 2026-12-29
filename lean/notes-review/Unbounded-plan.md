# Unbounded types: survey and plan

28 December 2026. **Sections 2, 3 and 4, and steps 1 and 2 of section 5, are formalized (28 December 2026)**; [Lean] marks what is proved, [plan] what is only argued here.

## 1. What is known

* **Satellite levels:** no bound for unbounded relative periods. The moduli tend to 0 as the relative periods tend to infinity (Blokh-Levin-Oversteegen-Timorin, quoted in [Jas26a, §1]), and the Julia set can fail to be locally connected (Milnor, Levin). So a theorem that covers all types with one constant is false.
* **Primitive levels:** one absolute modulus for all primitive levels of quadratic *polynomials*, any periods [Lean, `Mx.prim_ql`; Jas26a, Theorem 1.3].
* **The estimate behind it** [Lean, `Height.Theorem31`; Jas26a, Theorem 3.1]: `W(F) ≥ c₀ p W(RF) - p` for planar pairs `F`, which need not be polynomials.
* **Avila-Lyubich** (IHES 2011): for real maps of any type, beau bounds imply exponential contraction along hybrid classes. The abstract was read, not the proof; section 3 is our own version and has not been compared with it.

## 2. Beau bounds at primitive levels [Lean]

**Claim A.** There is an absolute `ν > 0`, and for each `μ > 0` a `P₀`, such that for every quadratic-like `g` of modulus `≥ μ` with class `x`, and every primitive level of `x` of period `n ≥ P₀`, `g^n` has a quadratic-like restriction of modulus `≥ ν`. The levels between may be satellite, of any periods.

*Why.* `n W(R) c₀ ≤ W(g) + n`, so the local width is at most `2/c₀` once `n ≥ W(g)`. Then `Funnel.lemma_6_4` gives the restriction.

*In Lean* (`MLC/UbA.lean`-`UbF.lean`, final statement `MLC.Ub.prim_beau`). `Height.PlanarPair` asks for a smooth map of the whole plane.
1. Smooth extension: a univalent map of a disk agrees on a smaller disk with a smooth diffeomorphism of the plane (`exists_diffeo`; interpolation of the lift at the circle, `UbA`, `UbB`).
2. The marking of `f_x` is carried to `g` by the straightening; it depends on the map only over the target (`Cnj.marked`, `marked_q`; `UbC`, `UbD`).
3. A lower bound for the modulus of the target minus the filled set, uniform in `μ` (`mrho`), the heights and the restriction (`heights`, `res_q`; `UbE`).
4. Transfer to the map and its class by the Riemann map of the normal form (`UbF`).

## 3. Contraction with an absolute rate [Lean]

**Claim B.** There are absolute `l < 1` and `ρ > 0` such that for `g`, `g'` of one class and of modulus `≥ μ` the normalized renormalizations at the `k`-th primitive level differ by at most `C(μ) l^k` on `|z| ≤ ρ`, for `k ≥ k₀(μ)`.

*Why.* Let `ν` be the constant of Claim A.
1. Two maps `g`, `g'` of one class and of modulus `≥ ν` are `F_0` and `F_1` for a holomorphic family `F_t`, `|t| < r`, of maps of the class, of modulus `≥ ν'`. Here `r > 1` and `ν' > 0` are absolute: the conjugacy between them is quasiconformal on the whole plane with an absolute constant, and conformal almost everywhere on the filled Julia set; `F_t` belongs to `t` times its coefficient. `F_1 = g'` holds as a limit over truncated coefficients.
2. After one primitive level of period `≥ P₀(ν')` all renormalizations of the `F_t` have modulus `≥ ν` again.
3. Let `σ_j` be the largest distance after `j` such levels, over all pairs of maps of modulus `≥ ν` of one class. The distance is holomorphic in `t`, 0 at `t = 0`, and at most `σ_j` for `|t| < r` after the first level. By Schwarz's lemma at `t = 1`: `σ_(j+1) ≤ σ_j / r`.

There are no limits of parameters, no idempotents and no compactness of the set of types, which an earlier plan needed.

*In Lean* (`MLC/UcA.lean`-`UcD.lean`, final statements `MLC.Ub.prim_contr`, `MLC.Ub.prim_exp`). `std`: conjugacies to `f_x` with uniform constants. `paths`: step 1. `contr`: step 3. `rel`, `chn_of`: nested primitive copies are successive renormalizations.

*Limits of the statement.* The distance is measured on a disk of absolute radius around the critical point, not on a neighborhood of the filled Julia set. There is no rate for the satellite levels between.

## 4. The horseshoe of the primitive types [Lean]

**Claim C.** For two-sided sequences `ω` of primitive letters, of any periods, there are maps `F ω` as in the bounded case (`Ar.exists_shoe`): the shift is the renormalization, `F` is continuous and injective on germs, and all maps with only primitive letters are attracted at an absolute exponential rate.

*Why.* The normalized renormalizations of the polynomials with the letters `ω (-n), ω (1-n), …` are Cauchy on a disk by Claim B, and lie in a compact set of maps by Claim A.
1. The limits at all levels of the past, along one diagonal subsequence, form a tower: each is the renormalization of the next, near its whole filled Julia set.
2. The scales of the levels tend to infinity. So the lowest germ determines the tower, with the letters.
3. Continuity: a fixed place `n` is within `C l^n` of the limit for all sequences, and depends continuously on finitely many letters, because nested copies shrink to the parameter (MLC for these parameters). It is not uniform in `ω`: the alphabet is infinite.

*In Lean* (`MLC/UcE.lean`-`UcH.lean`, final statements `MLC.Ub.exists_pshoe`, `exists_prw`). `attr`: the attraction; `Twr`, `tw_ex`, `Twr.esc`, `Twr.ch`: towers; `exists_prim_letter`: there is a primitive letter of every odd prime period, so the theorem is not empty and the periods are not bounded.

*Limits of the statement.* Only sequences with all letters primitive. `attr` holds for sequences with satellite letters between infinitely many primitive ones, with the number of primitive letters in the exponent, and `lim_ex` gives limits there; that the maps form towers is proved for primitive letters only.

## 5. The unstable direction [in Lean]

Proved: `MLC.Ub.exists_pfan` (`MLC/UdJ.lean`). The section says where the proof for bounded types (`CpA`-`CpL`, `ArZN`-`ArZV`) uses the bound `b`, read off from the Lean files.

**What carries over.** The slices and the heights of the classes (`Lg.graphs_all`) need a normalized quadratic-like map whose class is in `∂M`; no periods. Limits of boundary classes are in `∂M`. So a finite cover of the compact set of *maps* (`Box`, with the class) can replace the finite cover of the set of *sequences* (`cover`), which is not compact now. Limits at which the letters leave every finite set are then allowed; their class need not be infinitely renormalizable.

**What does not.**
1. **Disks of definite size [Lean, `MLC.Ub.disk_size`, `MLC/UdB.lean`-`UdE.lean`].** For bounded types (`Cn b`, `pr_deep b`, `base_near b`) nearby parameters are controlled level by level, by at most `b` iterates each time. For a long period this gives no uniform constant, so the proof does not go through the levels.

   *Statement.* There are absolute `ρ, κ > 0` and `L` such that for every primitive copy, of any period, and every `x` in it with class in `∂M`: `‖R_c‖ ≤ L` on `|z| ≤ ρ` for `|c - x| < κ diam(copy)`.

   *Why.*
   1. Let `O` be the component of `x` in the set where one of the equations of the class `y` is `< ε`. It does not come near the boundary of the charts, because small equations are transferred to the inside of another chart. The weighted maximum principle of [Jas26a, Proposition 9.1], for compact sets (`Quot.bound`), gives `|g| ≤ C |Ψ_j|` on `O` for holomorphic `g : O → 𝔻` with `g(x) = 0`, with `C` independent of the copy (`Charts.comp_bound`).
   2. `O` need not be simply connected. It lies in the component `U` of the set where the returns are bounded by `L`; there `f_c^p(0) ≠ 0` in the normalization, so `R_c` depends holomorphically on `c`, and `U` is simply connected by the maximum principle (`bdS_hull`). Step 1 for its Riemann map: a disk of radius `r` around `x` in `U`, and the points of the copy with class near `y` are within `r / N` (`disk_at`).
   3. The radius `r` at `y` is comparable to the size of the part of the copy with classes in any fixed connected set of more than one point near `y` (`part_ge`): otherwise the returns at two different classes would have the same limit in one chart. That the return in the chart has the class of the point is an open and closed condition along the connected set (`slice_cls`).
   4. `∂M` is connected, so the radii at all classes are comparable with each other, and with the diameter.
2. **One zero [Lean, `MLC.Ub.prim_isol`, `MLC/UdA.lean`].** For bounded types this is `om_param`: in the domain the class at the last level determines the parameter, because the maps of all levels before are near too. With the domain of step 1 only the last level is near. This was the gap; it is closed by the argument of [Jas26a, Lemmas 7.1, 7.2, 8.4 and (8.3)], which was in the library already (`One.zero_lemma`, `One.boundary_lemma`) and which we had not connected with this question.

   *Statement.* For `ρ > 0` there is `η > 0` such that for every primitive copy, of any period `p`, every `x` in it with class in `∂M`, and every connected `Ω ∋ x` on which `‖R_c - R_x‖ ≤ η` for `|z| ≤ ρ`: the returns `R_c`, `c ∈ Ω`, have quadratic-like restrictions with one target, and the parameter in `Ω` at which this restriction has a given class is the point of that class of the given copy.

   *Why.* The homotopy class of the paths from `0` to `f_c^p(0)` near the small filled Julia set, in the plane without `f_c(0), …, f_c^(p-1)(0)`, moves continuously with `c` and determines the copy. It is defined as long as `c` is in the open set of a chart, and on the boundary of that set finitely many Taylor coefficients of `R_c` are far from those of the center, uniformly in the copy. So a connected set of near returns does not leave the chart. Compactness of the set of returns gives finitely many charts for all classes in `∂M`.

   An attempt with external rays did not work (no bound for how far a ray leaves the small filled set over a long period) and is not needed.

3. **The curves [Lean, `MLC/UdF.lean`-`UdJ.lean`].**
   1. `prim_geo`: the diameters of the copies of primitive words shrink exponentially with absolute constants.
   2. `atlas`: finitely many charts such that every primitive copy, at every class `y` in `∂M`, has the disk of radius `κ diam(copy)` in the domain of one of them, with all classes `δ`-near `y` in half of the disk.
   3. `stay`: on a smaller disk the orbits of length `period i` that give the last renormalization stay in the source of the return before it, for `|z| < ρ₂`. No constant depends on the periods.
   4. `Lm`: limits of the families `s ↦ R_(x + s diam(copy))`, for any sequence of copies. On a limit each class of `∂M` occurs at most once (`Lm.inj`, Hurwitz), and its derivative at 0 is not 0 (`Lm.deriv_ne`, from the disjointness of the leaves). By compactness the speed of all families is bounded below (`speed`).
   5. `exists_pfan`: a diagonal sequence gives limits at all levels of the backward orbit of `ω` at the same time; the ratios of the diameters converge to the `t m`, and `stay` gives the renormalization relation in the limit.

**Not covered.** Uniqueness of the curves and their continuity in `ω` (for bounded types: `Horseshoe`, `exists_hyp_one`); a single operator on one Banach space.

## 6. Also open

* Satellite letters of bounded period between the primitive ones.
* Runs of satellite levels of unbounded type that never end.

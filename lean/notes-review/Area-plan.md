# Zero area of the boundary of M: state and plan

Target: [Jaswal, Theorem 1.2], second and third statement: `volume (frontier M) = 0`, and `z² + c` is hyperbolic for almost every `c`.

## In Lean (`MLC/ArA`-`ArZY`, `AsA`-`AsH`)
* `adm_null`: an admissible number at each point gives area zero (density theorem).
* `neutral_adm`: neutral cycles, multiplier not 1.
* `prim_null`: [Jaswal, Prop. 5.2], infinitely many primitive levels.
* `rootBd`, `satU_null`: [Jaswal, (3.2), Prop. 5.3(a)], all levels satellite, periods unbounded.
* `push_word` (`ArL`): **tuning maps take subsets of `∂M` of area zero, without `1/4`, to sets of area zero.** Satellite copies included.
* `area_zero`, `ae_hyperbolic`: the target from the structure `Rest`, which has two fields: `feig` (`feig_null`) and `nonren` (`Yoc.nonren_null`, `AsG`; plan in `Nonren-plan2.md`).
* **`frontier_null`, `ae_attracting` (`AsH`): the target, without hypotheses** (27 December 2026).

Differences from the paper: null sets are transported by tuning maps, not admissible numbers. So the density statement near satellite copies ([ALS, Remark 6.1], "adapted puzzle") is not needed.

### How `push_word` is proved
* `Curve`, `Nul` (`ArF`): a curve in a slice that meets each class once; "null" does not depend on the curve (`Curve.nul_iff`, from `Ly.graphs_all` and the λ-lemma).
* `nul_class` (`ArJ`): null depends on the class only: it is locally constant along a Beltrami path (`mate_eq`).
* `pt_near` (`ArK`): near a point of a copy (not the root), a renormalization of its period near the old one belongs to the copy. The little sets can meet only near the old touching points, which are repelling, so they meet only at the continued ones (`rep_stay`, `ren_near`); then `ren_copy`. No difference between primitive and satellite.
* `quad_end`, `ren_end`, Lindelöf (`ArL`).

## `feig` (proof on paper by Claude, 27 December 2026; read critically by a second Claude agent, which found gaps with repairs, below; now DONE in Lean, see the end of this section)
`c` infinitely renormalizable of type `≤ b`, periods `p_0 < p_1 < …`, `R_j(c')` = normalized return of `f_{c'}^{p_j}`, `g_j = R_j(c)`, `y_j` its class. `Mx.thmA`: one modulus for all `g_j`, so they are in a compact set. Claim: `∂M` is porous at `c`, at a sequence of scales.

**(RIG)** Two histories `(g_m)`, `(G_m)`, `m ≥ 0` (`g_m` is a renormalization of `g_{m+1}` with period in `[2, b]`), with bounds, of equal classes, with `‖G_m - g_m‖ ≤ ε` for all `m`, have `G_0 = g_0`.

1. `Ω_n` = component of `c` in `{c' : ‖R_j(c') - g_j‖ < ε for all j ≤ n}`. It is simply connected: `A_{p_j}` is a product of factors `a(R_i)`, `i < j`, each in a small disk without `0`, so it has no zero in a hole; then the maximum principle.
2. `Ω_n` shrinks to `c`: a disk in infinitely many `Ω_n` consists of parameters with bounded critical orbit, but `c ∈ ∂M`.
3. Let `h_n(c')` be the height of `R_n(c')` over the leaf of `y_n` in the slice at `g_n`. Its only zero in `Ω_n` is `c`, and it is simple.
   **There is `κ > 0` with `|h_n| ≥ κ` on `∂Ω_n` for large `n`.** If not, take `c'_n ∈ ∂Ω_n` with `h_n(c'_n) → 0` and `j_n ≤ n` with `‖R_{j_n}(c'_n) - g_{j_n}‖ = ε`.
   (A) `n - j_n` bounded: the limits at the levels `n, n-1, …` are two histories of equal classes; (RIG) contradicts the distance `ε`.
   (B) `n - j_n → ∞`: the limit at the level `j_n` can be renormalized forever near the `g_j`, so it has the itinerary of the limit of `y_{j_n}`, so the same class (MLC); if `j_n → ∞`, (RIG) again; if `j_n = j`, the limit parameter is `c`.
4. With the Riemann map `ψ_n : 𝔻 → Ω_n`, `ψ_n(0) = c`: `|h_n(ψ_n(λ))| ≥ κ |λ|` by the minimum principle. So a limit of `λ ↦ R_n(ψ_n(λ))` leaves the leaf of `y_∞`, so it meets classes of centers near `y_∞` (`Graph`, Hurwitz), so a disk of `λ` has attracting cycles; Koebe gives a hyperbolic disk of radius `≥ κ' |ψ_n'(0)|` at distance `≤ C |ψ_n'(0)|` from `c`.

An earlier version used the scale at which the level `n` leaves its slice. That can fail: the maps can stay almost constant on the smaller disk (think of the iterates of `z + z²`). Step 3 is what replaces it.

### (RIG)
In the coordinate of level 0: scales `s_m → ∞`, filled sets `K_0 ⊆ K_1 ⊆ …`.
1. `MatingF`: conjugacies `φ_m` of `g_m` to `G_m` near `K(g_m)`, with coefficient `≤ C ε`, zero on `K(g_m)`. Scaled to level 0 they conjugate all levels `≤ m`. A limit `Φ` is qc, conjugates all levels, and its coefficient `μ` is invariant and `0` a.e. on every `K_m`.
2. `μ = 0` a.e. off `⋃ K_m`. Let `x` be a Lebesgue point with `μ(x) ≠ 0`. For large `m` let `y_m` be the first exit from the domain of level `m`. The critical orbit of level `m` stays in `K_m`, so the inverse branch along the orbit is univalent on `B(y_m, κ s_m)`; let `δ_m` be the size of its image at `x`.
   * `δ_m → 0` (along a sequence). By lifting hyperbolic balls of `Q_m ∖ K_m` of any fixed radius: a limit `ν` of the scaled `μ` is, on `Q ∖ K(g)`, locally the pull-back of a constant field by a univalent map, not `0`. `Q ∖ K(g)` contains an iterated preimage of `0` for the level above; so `ν` is such a field near `0`; so it is singular at `g(0)` (`g` is 2-to-1 at `0`), so also at `g^n(0)`, `n ≥ 1`; but these come back to `0`. Contradiction.
   * `δ_m ≥ δ` for all `m`. Then `B(y_m, κ' s_m)` misses all `K_j`. In the hyperbolic metric of the complement of the postcritical set `P` each level passed gives a factor `≥ 1 + κ` (the preimage of `P` has a point off `P` at bounded distance from `y_m`; compactness). The derivative of the exit map at `x` is `≍ s_m`, the density at `y_m` is `≍ 1/s_m`, so the density at `x` is `≤ C (1 + κ)^{-m}`. Contradiction.
3. So `Φ` is affine, it fixes `0`, and both maps are normalized: `Φ = id`.

### (RIG), shorter version for Lean (27 December 2026; not yet in Lean)
Histories `G_m`, `m ≥ 0`, scale factors `A_m = a_0 ⋯ a_{m-1}`, `F_m(z) = A_m G_m(z/A_m)`, `K_m = A_m K(G_m)`; the same for the second history. `Φ` = qc conjugacy of all levels, `Φ(0) = 0`, conformal a.e. on every `K_m`.
* **No weak convergence.** Take one point `x ∉ ⋃ K_m` at which `Φ` is real differentiable with derivative `L`, `det L > 0`, `L` not complex linear. If no such `x`: `Φ` is conformal, so linear, so the identity.
* **No second case.** Exit maps: `y_m ∈ V(G_m) ∖ U(G_m)` first exit of `x/A_m`, `H_m` = inverse branch on `B(y_m, κ)`, `δ_m = |A_m H_m'(y_m)|`. Always `δ_m → 0`: work in `Ω_M = V_M ∖ Q_M`, `Q_M = ⋃_j F_M^j(K_0)` instead of the postcritical set. `R_Ω(z) = sup |φ'(0)|` over `φ : 𝔻 → Ω`, `φ(0) = z`. Lifts: `R_Ω(z) ≥ R_Ω(F z)/|F'(z)|`; at each level passed, the lifts omit one more point `v''` = the other preimage of `G_{i+1}²(0)`, at bounded distance; this gives a factor `1 + κ`. `R_Ω(x) ≤ C(x)`, as `Ω` omits two points of `K_0`; `R_Ω(A_M y_M) ≥ κ |A_M|`. So `δ_M ≤ C (1 + κ)^(-M)`.
  Needed: `v''` is not in the cycle `⋃_{j<q} G_{i+1}^j(K(G_i)/a_i)` (for `f_y`: `-y ∉ ⋃ f^j(Kn)`), uniformly by compactness.
* **The limit.** By continuation along chains of disks the same holds at every `ζ ∈ V ∖ K(G_∞)`, so there `Φ_∞ = e ∘ L ∘ h`, `e`, `h` univalent: `Φ_∞` is real differentiable, derivative not complex linear.
* **Contradiction.** Some `ζ ∈ V ∖ K(G_∞)` goes to `0` under the level above without critical points on the way; so the same holds near `0`. Some `G^n(0)`, `n ≥ 1`, is near `0`; so `Φ_∞` is real differentiable at `v = G(0)`, derivative `D`. From `Φ_∞ ∘ G = G' ∘ Φ_∞` at `0`, second order: `D(z²) = (αz + βz̄)²` for all `z`, so `αβ = 0`; `det > 0` gives `β = 0`. Contradiction.

(RIG) is [McMullen, *Renormalization and 3-Manifolds which Fiber over the Circle*, Theorem 6.14] (`ε`-closeness is not needed there); step 2 is Theorem 6.2.

### Repairs from the critical reading (the agent's arguments; to be checked by Lean)
* **R1, nested domains.** A distance `ε` in the sup norm of a slice can be lost in a limit near `∂U`. Take `U_g(n) = {z : g^k(z) ∈ V_g, k ≤ n}`. By compactness there is `n₀` such that the points of `U_g(n₀)/a` have their first `q` iterates under the level above `g⁺` in `V_{g⁺}`; so for `N ≥ 2 n₀ + 3` the set `U_g(N-1)/a` and its first `q` iterates are in `U_{g⁺}(N+1)` (`q ≥ 2`). With domains `U_j = U_{g_j}(N)`, closeness at the level `j - 1` gives closeness at the level `j` on a definitely larger set. This also gives `V_j / a ⊆ U_{j-1}`.
* **R2, Lemma T (uniform `pt_near`).** There is `ε₀`: if `g` in the compact set has class `τ_i(x)`, `x` = class of its renormalization of period `q`, `G` is `ε₀`-close to `g`, and the return `G^q` near that of `g` has connected filled set and class `x'`, then `G` has class `τ_i(x')`. Proof: limits; normalized conjugacies to polynomials converge; they carry the little filled set to `Kn` (`mcM71`); then `pt_near` for the word `[i]`. Roots are excluded by compactness of the parameters of type `≤ b`. Used for: the only zero of `h_n` (from level `n` down to 0), case (A) (upward), case (B) (all future levels).
* **R3, expansion in the second case.** One metric `ρ_M` of `V_M ∖ P`; the source of the covering `g_M` is in `V_M ∖ P`, so no step contracts; the factor at `y_i` is measured in `V_{i+1} ∖ P`. Extra point: `v'_i`, the other preimage of `g_i(g_i(0))`; it is in `K_i`, and `dist(v'_i, P) ≥ κ s_i` by upper semicontinuity of finitely many little sets.
* **R4.** The conjugacy with small coefficient is `Dh.lyClose` (local; take a finite cover), not `MatingF`. `μ = 0` on `K_j`: `∂̄Φ_m → ∂̄Φ` weakly in `L²_loc`.
* **R5, `s_m → ∞`.** Otherwise a neighborhood of `K_0` stays bounded under a limit map, whose filled set has no interior.
* **R6, first case.** The lift of a hyperbolic `R`-ball is injective for large `m`, since the exit time tends to `∞`. The scaled `μ` converge in measure on compact parts of `Q ∖ K(g)`. Preimages of `0` in `Q ∖ K(g)`: otherwise `J(g⁺)` is a finite union of little sets.
* **R7, simple zero of `h_n`.** For centers `x → y_n` the zero of `Λ_x ∘ R_n` is simple (Gleason, `LtB`), then `LtA.simple_lim`; satellite letters are allowed in this argument.
* `ε` is fixed before `n`, below finitely many radii; pass to a subsequence `g_n → g_∞`.

Order: compactness of the set of normalized maps (done); R2 (done); R1 (done); (RIG); steps 1 to 4.

### State in Lean and design (27 December 2026)
* Compactness: DONE, `MLC/ArM.lean`: `box_of` (normalized maps of modulus `≥ μ` have restrictions in one compact `Box`, same filled set), `box_lim` (limits, with limits of classes). `Mx.nf` now also says that the smaller source contains the filled set.
* R2: DONE, `copy_lim` (`MLC/ArO.lean`), as a statement about sequences: `g_k → g_∞` of class `τ_i(x₀)`, `x₀ ≠ 1/4`, and `g_k^q` has restrictions of class `x_k` near that of `g_∞^q` (structure `Lt`); then `g_k` has class `τ_i(x_k)` for large `k`. Tools: `conj_lim` (conjugacies of converging maps converge, on one pair of open sets), `ql_push` (a restriction of `G^q` goes under a conjugacy to a restriction of `f_y^q`), `Cnj.pull` (the classes agree). No difference between primitive and satellite letters.
* Levels: `Lv`, `exists_lv` (`ArS`): the levels of a parameter of type `≤ b` as normalized maps `R L` in one box, `R (L+1) = ren q (R L)`, with classes, letters, `K(R (L+1))/a ⊆ K(R L)`. `hist_lim` (`ArP`): limits of all levels at once.
* R1: DONE, `deep` (`ArS`): one `n₀` such that points which stay `n₀` steps in the source of level `L+1` stay `b` steps (after division by `a`) in that of level `L`. Tools: `fj_lsc`, `ql_lsc` (boundary points of the filled set of a limit are limits; Schottky), `ql_full`, `nest_lim` (nesting in a limit). In `Lv` larger `L` = smaller scale; in the histories below `m` counts the other way.
* (RIG), step 3 (exponential decay of the exit maps): DONE, `exit_exp` (`MLC/ArZA.lean`), in the plane of `f_x` and not in a limit tower. `Q` = the little sets of a much deeper level; disks in `ℂ ∖ Q` are pulled back by `f_x`. Tools: `gain` (`ArT`: one more omitted point gives a factor `< 1`), `expand` (`ArU`), `no_touch`, `neg_out`, `lit_ful` (`ArV`), `lv_lim` (`ArW`: limits of whole sequences of levels, structure `Lw`), `Lw.cyc_conn` (`ArX`), `unbranched` (`ArY`), `chains`, `chain_out` (`ArZ`).
  **A gap in the text above, closed:** the chain from `y_i` to the extra point must avoid ALL little sets in `Q`, also those outside `K(G_i)`. `unbranched`: there is `n₁` such that points which stay `n₁` steps at a level and are in a deeper little set lie in the filled set of the level. By induction from the top level down (`f_x` itself, `base`), one step by compactness (`unbr`).
* (RIG), steps 4 and 5, simpler (not yet in Lean): chains from the exit point `y_M` to a point `p` with `G_M(p) = 0`, `p` outside the cycle (`p = -u`, `u` the zero of `G_M` in `G_M^{q-1}(K₁)`), uniform length `J` and radius `r`. Lift the LAST disk `B(p, r)` along the chain: `H_M`, `G_M^j ∘ H_M = id`; Koebe along the chain: `|H_M(p) - x| ≤ C δ_M`, `|H_M'(p)| ≍ δ_M → 0`. So the scaling limit gives `Φ_∞ = e ∘ L ∘ h` on `B(p, r/2)`, and `G_∞ : p ↦ 0` with `G_∞'(p) ≠ 0` carries it to a neighborhood of `0`. No continuation over all of `V ∖ K(G_∞)`, no preimages by Schottky.
  `Φ`: limit of the (scaled) hybrid conjugacies `Φ_m` of level `m`; `Φ_m` conjugates the levels `≤ m` too, so uniqueness of the conjugacy is not needed for this. Needed: one constant for all `Φ_m`; `Φ` conformal a.e. on every `K_m`.
* (RIG): DONE, `rig` (`MLC/ArZK.lean`), from `rigid` (`ArZI`: a history has no invariant line field; the second history is not needed there). Files `ArZB`-`ArZK`: chains to a zero off the cycle, upward histories `Hi`, exit times in the limit `Lm`, `no_fold`, `blow`, recurrence, `conj_two` (conjugacies as `χ'⁻¹ ∘ Θ_k ∘ χ`, `Θ_k` global with one constant), the limit `Φ` (`Lj`). After `Φ(1) = 1`, `rigid` gives `Φ = id`; the critical orbit at level 0 then fixes the last constant.
* **`feig`: DONE, `feig_null` (`MLC/DkB.lean`, first in `ArZW.lean`), 27 December 2026**, no hypotheses, three standard axioms. The parameter plane part, as proved (no Riemann map, no simple connectivity, no component of the region):
  * `near_ql` (`ArZM`): maps `ε`-near a level (`Nr r ε s R`: on `Stay s r`) are quadratic-like, in one compact `Box`. `pr_near`, `near_nest`, `near_dyn` (`ArZN`, `ArZO`): one `ε` for all pairs of consecutive levels; the class at the coarser level is `τ_i` of the class at the finer one. The filled set of a near map is `Kf R (Stay s r)`: no choice of a domain.
  * `up_cls` (`ArZP`): a chain of near maps through all finer levels has the classes of the tower (this uses MLC). `dn_eq` (`ArZQ`): through all coarser levels, with the right class at level 0, it is the limit of the tower (this uses `rig`).
  * (Since 28 December `Ct`, `Ld`, `Wi` speak about families of parameters, `Copies.md`; what follows is the case of one parameter.)
  * `Om ε n` (`ArZR`): the parameters near `x` with all levels `≤ n` near those of `x`; open. `om_lim`: these regions shrink to `x`. `om_unif`, `om_half` (`ArZS`, `ArZT`): if the class at the last level tends to the right one, the errors at all levels tend to 0, uniformly up to the edge of `Stay` (a point of `Stay r` is deep inside at the coarser level).
  * `Wi` (`ArZU`), `Wi.section` (`ArZV`): the height of the level `n k` over the leaf of its class has a univalent inverse `ψ_k` on one disk `B(0, κ)`.
  * `Wi.center`, `Wi.att` (`ArZW`), `Wi.disk` (`DkB`): in this coordinate a disk of fixed size at distance `≤ κ/4` from `0` has attracting cycles; Koebe at its center gives a disk in the interior of `M` of size comparable with its distance from `x`. `DkC`: uniform in the level and the parameter (`disk_unif`), and at every scale (`disk_scale`).
* Closeness of level `j` is measured on a compact set `C_j` that depends on `j` (points whose `g_j`-orbit stays `N` steps in the closed target); a slice `Tan U` is needed only at the limit `g_∞`, in steps 3 and 4.
* Looked at and dropped: a proof for satellite levels only (enough, by `prim_null` and `push_word`). `RootBd` holds for all satellite words, but with bounded denominators the sizes of the components would have to decay geometrically, which is the hard statement again.

## `nonren`
Current plan: `Nonren-plan2.md` (only divergent sums, after Lyubich 1991). An earlier sketch, `Nonren-plan.md`, was not correct as written.
[ALS] = Avila, Lyubich, Shen, arXiv:0804.2197, Sections 4, 5, 6.2 (read). Principal nest `V^n`:
1. nonrecurrent parameters: null (Theorem 5.1, [RL]);
2. a priori bounds for the principal nest in the dynamical and the parameter plane (Theorem 4.5);
3. density point argument: almost every remaining parameter has moduli that grow linearly (Lemmas 5.2, 5.3, Cor. 5.5);
4. capacity recursion `1 - α_{n+1} ≥ (1 - ε_{n+1})(1 - α_n)`, `ε_n ≤ e^{-δn}`, and the phase-parameter map, whose dilatation tends to 1 (Theorem 6.3).
Not in the library: the principal nest and its moduli. The Yoccoz part (`Yz*`) has divergent sums only.

**Divergent sums are not enough.** McMullen's area inequality has an easy form for the parameter rings of `YzY` (`u` = cutoff of energy `D`, `1` on the inner piece: `|inner| ≤ ∫ u² ≤ ∫|∂_x u| ∫|∂_y u| ≤ D |ring|`), but the rings around different points of one piece overlap, so the areas do not multiply. The recursion in 4 needs `∑ ε_n < ∞`, so moduli that grow.

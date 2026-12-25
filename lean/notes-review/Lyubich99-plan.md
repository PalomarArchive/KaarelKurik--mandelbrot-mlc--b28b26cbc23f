# The hypotheses from [Lyu99]: what they say, what is needed, and a short route

Status, 2026-12-23, evening: **the route of section 3 is proved in Lean.** `mlc₈₁ : (∀ b, Wr.DLSat b) → LocallyConnectedSpace M` (`MLC/LyTop.lean`) uses none of `LyuLeaves`, `LyuCodim`, `DH4`, `Lyu411`, `Lyu53F`. The table of what is proved where is in section 4. Section 3 is the paper text, with P7 rewritten to agree with the Lean proof; sections 1 and 5 are paper only. Labels: [S] = in the source, [P] = proved on paper here (second reader, main session, 2026-12-23: every step of section 3 followed, no gap found; the first DH4 proof had passed the same kind of reading with a gap, so be careful), [L] = in Lean in the project, [G] = guess.
Source read: arXiv math/9903201 (PDF text), sections 3-5. The interface statements of section 4 elaborate (scratch file, not in the project; the text of the main ones is in section 6).

## 0. Main points

1. **`HC.DH4`: Lemma D of `DH4-proof.md` is false as stated** (section 1). The statement `DH4` is not affected, and the repair is shorter than the original: no power series. The Lean files `MLC/DhA`-`DhC` prove a different, correct form (closeness is measured on a larger disk) and stay useful.
2. All four statements `LyuLeaves`, `LyuCodim`, `Lyu411`, `Lyu53F` look true as formalized. No degenerate case makes them false.
3. **None of the four has to be proved, and `DH4` does not have to be proved either.** The chain uses them only to get `HC.Lyu417` and `HC.Transverse T`, and those only at one class `y` at a time. After a small change in `PrimitiveSize.lean`, only `y ∈ ∂M` is needed. For `y ∈ ∂M` both have a direct proof (section 3): no Banach manifolds, no foliation, no hyperbolic or queer components.
4. Rough size [G]: 4200 lines, given `Dh.core` and `Dh.close`.

## 1. The gap in `DH4-proof.md`, and a repair

**The claim.** Lemma D: for `μ ∈ X`, `s` small, `F_s` of class `y`, `d = sup_D |G(μ,s)|` small, there is `ν ∈ X` with `G(ν,s) = 0`, `‖ν - μ‖ ≤ C d`. Here `X` has the fixed support annulus `A₀`, and `D ∩ A₀ = ∅`.

**Where the proof fails.** Step 1 cuts off `F_s⁻¹ ∘ q_μ` inside `A₀'`. There `|F_s - q_μ| ≤ d` is not known (`d` is a supremum over `D`), and `q_μ` is not holomorphic there, since `μ ≠ 0` on `A₀`.

**Counterexample to the statement [P].** Take `F_s = g = z²` for all `s`, `y = 0`, `K(g)` the closed unit disk. Let `n ≥ 3`, `v = zⁿ`.
* `w = Σ_{k≥0} v(g^k z) / (g^{k+1})'(z)` converges on `|z| ≤ 1`, is holomorphic inside, and `g' w - w∘g = v`. Outside, put `w = v/g'` from `∂D'` to the inner edge of `A₀`, cut it off to `0` inside `A₀`, and extend inward by `w = (v + w∘g)/g'`. The two parts fit on `|z| = 1` (the factor `1/(g^k)'` is geometric). So `ω_n = ∂̄w ∈ X`, `w = Cω_n`, `L₀ω_n = zⁿ`.
* Let `D ⊆ {|z| ≤ r}` and let `r₁ > r` be such that `L₀X` is holomorphic on `|z| ≤ r₁`: possible, as `D` is disjoint from `A₀`. There `|L₀ω| ≤ C'‖ω‖` for `ω ∈ X`.
* Apply Lemma D to `μ = εω_n`: `sup_D |G(μ,0)| ≤ ε rⁿ + O_n(ε²)`. So `G(ν,0) = 0` with `‖ν - μ‖ ≤ C(ε rⁿ + O_n(ε²))`. The linear part gives `L₀(μ - ν) = ε zⁿ + O_n(ε²)`, up to `|z| = r₁`. Let `ε → 0`: `r₁ⁿ ≤ C C' rⁿ` for all `n`. False.

In words: the bound would make the unit ball of `L₀X` compact, so `L₀X` would have finite dimension. A loss of domain is unavoidable here. Lemma S and the convergence in section 4 of that note use the bound with a constant independent of `m`, so they fall too.

**What is true, and in Lean.** `Dh.close`: two maps of one class, both close to a fixed one on `|w| < R`, are conjugate with coefficient `≤ d/d₀`, `d` the distance ON `|w| < R`; the tubing sits in `|w| < s < R`. That is the correct form. (Checked 2026-12-23: `Dh.core` and `Dh.close` depend on the standard axioms only.)

**Repair [P]: an explicit coefficient.** Do not solve `G = 0`; write the solution down. `g = F_0`, `W ⋐ Q`, `D' = g⁻¹(W)`.
* `β_s = F_s⁻¹ ∘ g` (branch near the identity) on a collar of `∂D'`; `h₀(s) = z + χ(z)(β_s(z) - z)`, `∇χ` supported in an annulus `A₀` in that collar, outside `D'`.
* `ν_s` := the coefficient of `h₀(s)` on `W \ D'`, pulled back by `g` to `W \ K(g)`, and `0` on `K(g)` and off `W`. It is defined for ALL small `s`, whatever the class of `F_s`; it is holomorphic in `s` with values in `L^∞`; `‖ν_s‖ = O(s)`.
* `φ_s` := its principal solution, `Ξ(s)(z) = F_s(φ_s z) - φ_s(g z)`, `z ∈ D'`. For each `z`, `Ξ(s)(z)` is holomorphic in `s`.
* If `F_s` has class `y`: `Dh.core` with the tubing `h₀(s)` gives a conjugacy with exactly this coefficient, the identity outside `W`. So it is `φ_s`, and `Ξ(s) = 0`.
* If `Ξ(s) = 0`: `φ_s` is a hybrid conjugacy, so `F_s` has class `y`.
* If `s_k → 0` in `E`: `Ξ(·)(z)` has non-isolated zeros, so `Ξ = 0` for all small `s`. This is statement (L) of that note. ∎

New for this repair: `φ_s(z)` is holomorphic in `s` for a holomorphic family of coefficients (the ported theorem has `t μ` only; the Neumann series in `L^p` gives it). 250 lines [G]; the reduction and closedness another 300. Lemma S, the multilinear expansion and the majorant are not needed.

## 2. The four statements

**Uses** (grep). `LyuLeaves`, `LyuCodim`, `DH4`: only in `HC.lyu417`. `Lyu411`, `Lyu53F`: only in `PrimCopy.transverse`, which gives `HC.Transverse T`. `Lyu417` is used in `HybridCharts.lean` (`prop85`, `zero_lemma`, `family`, `transfer_lemma`, `compare`) and `Transverse` in `zero_lemma`; all at the one `y` for which charts are built.

| Statement | Says | Against [Lyu99] | True? |
|---|---|---|---|
| `LyuLeaves` | near `h₀`, in every small slice, the class of `y` is a union of disjoint graphs of analytic functions over one ball of a hyperplane, with bounded slope | the part of Lemma 4.17 about one class; graphs and slopes are in its proof | yes [S] |
| `LyuCodim` | the class has no interior in the slice | weaker than Theorem 4.11 | yes [S] |
| `Lyu411` | the velocity of `c ↦ f_c` at `y` is not a velocity of a holomorphic curve in the class | second sentence of Theorem 4.11 | yes [S] |
| `Lyu53F` | a curve transverse at `x` is transverse after renormalization, any `p ≥ 1` | Lemma 5.3, and the end of its proof | yes [S] |

Degenerate cases checked by hand: `y = 1/4` and other parabolic points; centers; interior points, queer ones included; slices always have infinite dimension (`U` is open, nonempty, bounded); large domains are excluded by `N₀`; `p = 1` in `Lyu53F` is trivial; in `Lyu53F` the little Julia sets are disjoint, so satellite roots, where the statement fails, are excluded and primitive roots are not.

**Weaker statements that are enough** (section 6): `Lyu417B`, `TransverseB T`, `ChartsAtB T Ω`, the old ones with `y ∈ frontier M`.

**Why the boundary is enough (P1) [P].** `hyperbolic_diameter` uses `near` on a compact connected set and then the maximum principle.
* Use `near` on `∂M` only. `∂M` is compact. It is connected: it is the decreasing intersection of the closures of the images of `1 < |w| < 1 + ε` under the exterior map.
* This gives `ρ < 1` such that in every primitive copy `τ(∂M)` is in the disk of radius `ρ` about `τ(y₀)`, `y₀ ∈ ∂M`, in the hyperbolic metric of `Ω`.
* Interior points: let `g : Ω → 𝔻` be the inverse Riemann map, and let `|g ∘ τ|` have its maximum over `M` at `y`. If `y ∈ int M`, then `g ∘ τ` is open near `y` (a continuous injection of a plane disk; from `Tn.borsuk` and `Schoen.schoenflies`), a contradiction. So the maximum is on `∂M`.
* `SizeBase.holo` is not used any more, nor is the special role of `y = 0`.

The reason for the reduction: for `y` in a queer component there may be invariant line fields on `K`, and P2 below is false there.

## 3. The direct proof for `y₀ ∈ ∂M`

Notation: `g` has class `y₀`, normalized; `h₀` is `g` in a slice `B(U)`; `Cμ` is the Cauchy transform; `L_g ω = g'·Cω - (Cω)∘g`. "Invariant" means `ω(g z)·conj g'(z) = ω(z)·g'(z)`.

**P2, no deformation on `K` [P].** *`X` a quasiconformal homeomorphism of the plane, `X∘g = g₁∘X` near `K(g)`, `g₁` holomorphic, `X` conformal off `K(g)`, `X(z) - z → 0` at infinity. Then `X = id` off `K(g)`.*
Let `H` be a global hybrid homeomorphism, `H∘g = f_{y₀}∘H` near `K(g)`. The coefficient `κ` of `X∘H⁻¹` on `K(f_{y₀})` is `f_{y₀}`-invariant. `TnE.disk` gives `c(t) ∈ M`, holomorphic on `|t| < r₀`, `r₀ > 1`, `c(0) = y₀ ∈ ∂M`; so `c` is constant (open mapping). So `k₁` commutes with `f_{y₀}`, is conformal off `K`, and is `id` there (`TnH.boett_uniq`). Now `Y = X∘H⁻¹∘k₁⁻¹∘H` is `X` off `K(g)`, and conformal a.e. on `K(g)`. So `Y` is conformal, `Y = id`. ∎

**P6, mating [P].** *Let `y_j → y₀` in `M`. There are normalized `g_j` of class `y_j`, `g_j → g` uniformly near `K(g)`, and conformal isomorphisms `I_j` of `ℂ \ K(g)` onto `ℂ \ K(g_j)` that conjugate `g` to `g_j` near `K(g)`, with a simple pole at infinity.*
Let `B_y` be the inverse Böttcher map, `σ` the coefficient of `H⁻¹∘B_{y₀}` on `|w| > 1` (bounded support). Transport `σ` by `B_{y_j}` to the complement of `K(f_{y_j})`, put `0` on it, let `E_j` be the solution, `g_j = E_j f_{y_j} E_j⁻¹`, normalized. `R_j = E_j∘B_{y_j}` has the coefficient `σ` for every `j`, so `I_j = R_j∘(H⁻¹∘B_{y₀})⁻¹` is conformal.
Limits: a subsequence `E_j → E`, `g_j → g'`. `X = E∘H` is a homeomorphism of the plane, conjugates `g` to `g'`, and is conformal off `K(g)`, a limit of `I_j`. By P2 it is affine off `K(g)`, and by the normalization `X = id` there; so `g' = g`. (On `K` the limit `E` may have a coefficient, because area can be lost. P2 is what removes it.) ∎

**P7a, the direction [L] (`Ly.direction`, `LyC2.lean`).** *There are `e ∈ B(U)` and `α` holomorphic off `K(g)`, `α ≠ 0`, `|α(z)| ≤ C|z|` near infinity, with `e = α∘g - g'α` on `U \ K(g)`.*
Take `y_j → y₀`, `y_j ≠ y₀`, `g_j`, `I_j` from P6, a quadratic-like restriction `g : A → A₁`, and `d_j = max |I_j - id|` on `∂A`.
* `d_j > 0`: otherwise `I_j = id` off `A` (maximum principle for `I_j(z)/z - 1`), so `g_j = g` on `∂A`, so on `A`, so `y_j = y₀`.
* `|I_j(z) - z| ≤ C d_j |z|` off `A`, and `|g_j - g| ≤ C d_j` on `A`: on `∂A` use `g_j(I_j z) = I_j(g z)`, `g z ∉ closure A`. Going back along orbits, `I_j - id = O(d_j)` locally uniformly off `K(g)`.
* `α = lim (I_j - id)/d_j`, `v = lim (g_j - g)/d_j` along a subsequence. `|α| = 1` somewhere on `∂A`. The equation is the first order part of `I_j∘g = g_j∘I_j`. `v'(0) = v''(0) = 0` by the normalization, so `v` is a direction in `B(U)` (constants are allowed there); `e = v`.
The tubing and the comparison `S_j = I_j⁻¹∘Θ_j` of the first version are not needed; so P3 is not needed.

**P7b, uniqueness on vertical lines [L] (`Ly.uniqLine`, `LyC3.lean`).** *There is `ρ > 0`: if `h, h + λe` are in the ball of radius `ρ` about `h₀` and have the same class `x ∈ M` (ANY `x`), then `λ = 0`.*
0. `α` is not affine off `K(g)` (`fin_aff`). If `α = az + b` there, then `e = a g + b - g'(az + b)` near `K(g)` by the identity theorem; `e'(0) = e''(0) = 0`, `g'(0) = 0`, `g''(0) = 2` give `b = 0`, `a = 0`, against `α ≠ 0`.
1. `e ≠ 0`: if `e = 0`, then `α∘g = g'α` off `K(g)`, and `LinGlue` with `ω = 0` makes `α` affine.
2. Otherwise `h_n → h₀`, `h_n + λ_n e → h₀`, `λ_n ≠ 0`, one class for each pair. Since `e ≠ 0`, `λ_n → 0`. `Close` gives `φ_n h_n = (h_n + λ_n e) φ_n` on a fixed neighborhood `N` of `K(g)`, `φ_n` the principal solution of an `h_n`-invariant `ν_n`, `‖ν_n‖ ≤ C|λ_n|‖e‖`, support in a fixed disk.
3. `WeakLim`: along a subsequence `ν_n/λ_n → ω` weakly, `ω` bounded, `g`-invariant on `N`, and `C(ν_n/λ_n) → Cω` locally uniformly. `FirstOrder`: `φ_n = id + λ_n C(ν_n/λ_n) + O(λ_n²)`. Divide the conjugacy by `λ_n`: `Cω(g z) = g'(z) Cω(z) + e(z)` on `N` (`seq_fo`, `limit_eq`).
4. `ω = κ + ω'`, `κ = ω 1_{K(g)}`. Nothing is known about `κ` directly: `ν_n = 0` on `K(h_n)`, but area can be lost in the limit. `inf_rigid`: `Cκ = 0` off `K(g)`. For small `t > 0` the principal solution of `tκ` is `id` off `K(g)` (P2, in the form `rigid_g`), so by `FirstOrder` `t|Cκ| ≤ C t²` there. This is the place where `y₀ ∈ ∂M` is used.
5. So off `K(g)`: `D = Cω' - α` satisfies `D∘g = g'D`. **`LinGlue`** (`BdJ.lean`): then `|D(z)| ≤ A dist(z, K(g))` near `K(g)` (inverse branches and Koebe), so `Cω' - α`, extended by `0`, has no `∂̄` on `K(g)`; as `ω' = 0` on `K(g)`, `α` extends to an entire function of linear growth. So `α` is affine, against 0. ∎
Two points against the first version: no relation between `ω` and an explicit coefficient `R e` is needed, and no convergence of `K(h_n)`.

**P9, graphs [P].** *There are `ρ₁, r > 0`, centers `y_j → y₀`, analytic `Λ_j, Λ₀` on the ball `B₁` of radius `ρ₁`, such that for `h ∈ B₁`, `|λ| < r`: `h + λe` has class `y_j` exactly if `λ = Λ_j(h)`, and class `y₀` exactly if `λ = Λ₀(h)`. `Λ_j → Λ₀` pointwise.*
* Fix `r`. By `TnE.clsLim` and P7b, for `ρ₁` small and class near `y₀`, `|λ| ≤ r` implies `|λ| < r/2` (otherwise a limit `h₀ + λe`, `|λ| ≥ r/2`, of class `y₀`).
* Let `S_j ⊆ B₁` be the set of `h` for which such a `λ` exists. Nonempty: `g_j` from P6. Closed: `clsLim`. Open: near a map of class `y_j`, period `n`, the class is `Ψ(h) = hⁿ(0) = 0` (zeros of `c ↦ f_c^n(0)` are isolated; `clsLim`). At `m = h + λe` there is a polynomial `v` with `v(0) = 0`, `v = 0` on the critical orbit except at its last point before `0`, so `DΨ_m(v) ≠ 0` (`v = 1` if `n = 1`). So `{Ψ(m + xv + te) = 0}` is a curve `x = ξ(t)`; P7b makes `ξ` injective, so `ξ'(0) ≠ 0`, so `∂_eΨ ≠ 0`. The scalar implicit function theorem gives openness and an analytic `Λ_j`.
* `B₁` is connected, so `S_j = B₁`. `Λ_j(h) → Λ₀(h)` by `clsLim` and P7b. P8 makes `Λ₀` analytic. ∎

**P10, the equation [P].** `Ψ = Λ₀` on `B₁`. `Ψ(h + se) = Ψ(h) - s`, so `DΨ(e) = -1`. This gives `Eqn` (the other fields as in `lyu417`: `exists_slice`, `Collar.continued`, `HC.walsh`), so `Lyu417B`.

**P11, transversality [P].** `x = τ(y₀)`, curve `R_c`. `Λ_j(R_c) → Λ₀(R_c)` uniformly near `x`. `Λ₀(R_c) = 0` only at `x`, since `τ` is injective. If the zero has order `k`, `Λ_j(R_c)` has `k` zeros near `x` with multiplicity (`HC.hurwitz`). Each is a `c` with `R_c` of class `y_j`, so `c = τ(y_j)`: one point. It is simple: `R_cⁿ(0)` is a nonzero factor times `f_c^{pn}(0)`, which has simple zeros (`QchA.gleason`), and `Λ_j(R_c)` vanishes to the same order since `∂_eΨ_j ≠ 0`. So `k = 1`. For any other `Eqn` of the class use `compare`. This is `TransverseB T`; it replaces `Lyu411` and `Lyu53F`. ∎

## 4. Packages: final state

| | Content | Lean | Status |
|---|---|---|---|
| P1 | `near` on `∂M` is enough; `∂M` connected; plane injections are open | `Ly.p1` (`LzC`), `Ly.nearB` (`LyItf`) | proved |
| P2 | `NoDef` | `Ly.noDef`; also `glob`, `rigid`, `rigid_g` (`LyA`) | proved |
| P3 | a conjugacy of the complements extends across `K` | - | **dropped**; `LinGlue` does its work in P7 |
| P4 | `Close`, weakened: conjugacy on a neighborhood of `K`, no explicit tubing | `Dh.lyClose` (`DhE`-`DhH`) | proved |
| P5 | `FirstOrder` | `Dh.firstOrder` (`DhD`) | proved |
| - | `WeakLim` (new) | `Dh.weakLim` (`DhI`-`DhK`) | proved |
| - | `LinGlue` (new) | `Ly.linGlue` (`BdI`, `BdJ`) | proved |
| P6 | `Mating` | `Ly.mating` (`LyB`, `LyB2`-`LyB4`) | proved |
| P7 | `UniqLine` | `Ly.uniqLine` (`LyC`, `LyC2`, `LyC3`) | proved |
| P8 | `BanachLim` | `Ly.banachLim` (`LzC`) | proved |
| P9 | `Graphs` | `Lg.graphs : Mating → UniqLine → Graphs` (`LgA`-`LgD`) | proved |
| P10 | `Lyu417B` | `Ly.lyu417B_graphs` (`BdH`) | proved |
| P11 | `TransverseB` | `Ly.transverseB` (`LtC`) | proved |
| P12 | wiring | `BdG`, `BdTop`, `TrTop2`, `LyTop` | proved |

The valid statements of the interfaces are those in `MLC/LyItf.lean`; section 6 below has the first versions, and `Close`, `Ext`, `Inv`, `Tub`, `Mating` there are out of date.

P8, proof: Cauchy bounds for the homogeneous terms at the center are uniform; they converge pointwise (one-variable Cauchy formula), so by polarization to bounded multilinear maps; sum the series. No ready statement was found in Mathlib (grep only).

**Circularity.** Used: `clsLim`, `strUnique`, `TnE.disk`, `boett_uniq`, `Dh.*`, `McM.mcm511`, `Tn.borsuk`, `schoenflies`, `gleason`, `hurwitz`, the mapping theorem, and the tuning data (`τ` injective, `RenormCopy`) that `transverse` uses already. Centers near a boundary point: from the PROOF of `Tn.dense`; its statement gives attracting parameters only, so restate it. Not used: MLC, the four hypotheses, `DH4`.

## 5. The route through `DH4-proof.md` for a whole slice: judgment

(1) *Is the class an analytic graph, tangent to `L₀X`?* Not by the method of that note: the bounded right inverse of `L₀` on one fixed domain is what section 1 refutes. A slice makes it worse: `L₀X` consists of functions that extend beyond the slice domain. With the explicit coefficient something is left: for `h` near `g` put `Ξ(h) = h∘φ_{ν(h)} - φ_{ν(h)}∘g`. Then **the class near `g` is exactly the zero set of `Ξ`**, for every `y ∈ M`. If `Ξ` is analytic on the slice (likely, not written out), this gives `DH4` and presents the class as an analytic set. It does not give a manifold.
(2) *Codimension one.* `DΞ(h₀)` is, up to sign, the projection to the vertical fields, but that its rank is one is not in the note. "Not everything" follows from mating (P6, P7a) for `y ∈ ∂M`. "At most one" comes from the centers, where the class is one equation `hⁿ(0) = 0`; P9 passes to the limit. The quadratic family alone does not give it: that is the codimension statement again.
(3) *Disjoint leaves with bounded slopes for all nearby classes.* For the centers and for `y₀`: yes, P9, with slopes bounded by Cauchy. The same argument gives the classes in `∂M` near `y₀`. For classes in the interior of `M` it does not (queer components). They are not needed.

So: use sections 1-2 of the `Dh` files (`core`, `close`), and drop sections 3-4 of that note. If the route of section 3 here is taken, `DH4` is not used by anything. If `DH4` is wanted anyway, use the repair of section 1.

## 6. Interfaces (first versions; the valid ones are in `MLC/LyItf.lean`)

These elaborate, with `MLC.HybridLeaf`, `MLC.PrimCopyB`, `MLC.Tun`, `MLC.TnEJ`, `MLC.Inputs` imported and `MLC.HC`, `NoWanderingDomains` open. At the time of writing that was all that was checked; for the present state see section 4. One wiring lemma is proved in Lean, `ChartsAtB T Ω → NearB T Ω` (by `Charts.near`).
`Lyu417B`, `TransverseB T`, `ChartsAtB T Ω`: the definitions in `HybridCharts.lean` and `Inputs.lean` with the assumption `(y : ℂ) ∈ frontier M` (in `ChartsAtB` in place of `y ≠ 0`).

```lean
/-! ### P1: the consumer needs the boundary only -/
def NearB (T : TuningData) (Ω : List T.P → T.P → Set ℂ) : Prop :=
  ∀ y : M, (y : ℂ) ∈ frontier M → ∃ V ∈ 𝓝 y, ∀ w i, ¬ T.satellite i →
    ∀ ω, Unif ω (Ω w i) (T.comp (w ++ [i]) y : M) → ∀ y' ∈ V, ∃ t : ℂ, ‖t‖ ≤ 1 / 2 ∧ ω t = (T.comp (w ++ [i]) y' : M)

def P1 : Prop := ∀ (T : TuningData) (Ω : List T.P → T.P → Set ℂ) (B : List T.P → T.P → ℂ → ℂ) (L : ℝ),
  IsPreconnected M → SizeBase T Ω B L → NearB T Ω → ∃ ρ < 1, 0 ≤ ρ ∧ ∀ x y : M, Within T Ω ρ x y

/-! ### P2: no deformation on `K` over a boundary point -/
def NoDef : Prop :=
  ∀ (y : M) (g g₁ : ℂ → ℂ) (V' V N : Set ℂ) (X : ℂ ≃ₜ ℂ) (K : ℝ), (y : ℂ) ∈ frontier M → QL g V' V → Cls y g V' →
    IsQCGeometric X K → IsOpen N → Kf g V' ⊆ N → N ⊆ V' → DifferentiableOn ℂ g₁ (X '' N) → (∀ z ∈ N, X (g z) = g₁ (X z)) →
    DifferentiableOn ℂ X (Kf g V')ᶜ → Tendsto (fun z => X z - z) (cocompact ℂ) (𝓝 0) → ∀ z ∉ Kf g V', X z = z

/-! ### P3: a conjugacy of the complements extends across the filled Julia sets -/
def Ext : Prop :=
  ∀ (y : M) (q F : ℂ → ℂ) (U' U V' V N : Set ℂ) (Θ : ℂ → ℂ) (H : ℝ), QL q U' U → QL F V' V → Cls y q U' → Cls y F V' →
    IsOpen N → Kf q U' ⊆ N → N ⊆ U' → ContinuousOn Θ (Kf q U')ᶜ → InjOn Θ (Kf q U')ᶜ → Θ '' (Kf q U')ᶜ = (Kf F V')ᶜ →
    (∀ z ∈ N \ Kf q U', Θ z ∈ V' ∧ Θ (q z) = F (Θ z)) →
    (∀ z ∈ (Kf q U')ᶜ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a b, dist a z = r → dist b z = r → dist (Θ a) (Θ z) ≤ H * dist (Θ b) (Θ z)) →
    (∀ᵐ z, z ∉ Kf q U' → 0 < (fderiv ℝ Θ z).det) →
    ∃ (h : ℂ ≃ₜ ℂ) (K : ℝ), IsQCGeometric h K ∧ (∀ z ∉ Kf q U', h z = Θ z) ∧ (∀ z ∈ Kf q U', h (q z) = F (h z)) ∧
      ∀ᵐ z, z ∈ Kf q U' → DifferentiableAt ℂ h z

/-! ### P4: close maps of one class -/
/-- `μ` is bounded, `0` outside `W`, and `g`-invariant on `D` -/
def Inv (g : ℂ → ℂ) (D W : Set ℂ) (μ : ℂ → ℂ) : Prop :=
  Measurable μ ∧ (∃ C, ∀ z, ‖μ z‖ ≤ C) ∧ (∀ z ∉ W, μ z = 0) ∧ ∀ᵐ z, z ∈ D → μ (g z) * conj (deriv g z) = μ z * deriv g z

/-- the annulus of the tubing lies INSIDE the slice domain: `Q ⋐ D ⋐ W ⋐ g(D)`, `W ⊆ U` is not needed, `D ⋐ U` is -/
structure Tub (U Q D W : Set ℂ) (h₀ : Tan U) : Prop where
  openD : IsOpen D
  openW : IsOpen W
  QD : closure Q ⊆ D
  DU : closure D ⊆ U
  DW : closure D ⊆ W
  WD : closure W ⊆ fn h₀ '' D

def Close : Prop :=
  ∀ (y : M) (U Q D W : Set ℂ) (h₀ : Tan U), Slice y U Q h₀ → Tub U Q D W h₀ → ∃ (C d₀ : ℝ) (χ : ℂ → ℂ), 0 < d₀ ∧
      ContDiff ℝ 1 χ ∧ EqOn χ 1 D ∧ tsupport χ ⊆ U ∩ W ∧
    ∀ h ∈ ball h₀ d₀, ∀ h' ∈ ball h₀ d₀, ∀ x : M, Cls x (fn h) (cs (fn h) U Q) → Cls x (fn h') (cs (fn h') U Q) →
      ∃ (b : BeltramiCoeff) (φ : ℂ → ℂ), IsPrincipalSolution b φ ∧ (∀ z, ‖b.μ z‖ ≤ C * ‖h' - h‖) ∧ Inv (fn h) D W b.μ ∧
        (∀ z ∈ Kf (fn h) (cs (fn h) U Q), b.μ z = 0) ∧ (∀ z ∈ D, φ z ∈ U ∧ φ (fn h z) = fn h' (φ z)) ∧
        -- the tubing is explicit: `β = h'⁻¹ ∘ h` on the annulus
        ∀ z ∉ cs (fn h) U W, ∃ β, (χ z ≠ 0 → β ∈ U ∧ fn h' β = fn h z ∧ ‖β - z‖ ≤ C * ‖h' - h‖) ∧ φ z = z + χ z * (β - z)

/-! ### P5: first order of the principal solution -/
def FirstOrder : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C κ : ℝ, 0 < κ ∧ ∀ (b : BeltramiCoeff) (φ : ℂ → ℂ) (k : ℝ), k ≤ κ → (∀ z, ‖b.μ z‖ ≤ k) →
    (∀ z, R < ‖z‖ → b.μ z = 0) → IsPrincipalSolution b φ → ∀ z, ‖φ z - z - cauchyTransform b.μ z‖ ≤ C * k ^ 2

/-! ### P6: mating with nearby parameters -/
def Mating : Prop :=
  ∀ (y₀ : M) (g : ℂ → ℂ) (V' V : Set ℂ) (y : ℕ → M), (y₀ : ℂ) ∈ frontier M → QL g V' V → Nrm g → Cls y₀ g V' →
    Tendsto y atTop (𝓝 y₀) → ∃ (U₀ U₁ : Set ℂ) (G I : ℕ → ℂ → ℂ), IsOpen U₀ ∧ IsOpen U₁ ∧ Kf g V' ⊆ U₁ ∧ U₁ ⊆ U₀ ∧ U₀ ⊆ V' ∧
      TendstoUniformlyOn G g atTop U₀ ∧ ∀ᶠ j in atTop, DifferentiableOn ℂ (G j) U₀ ∧ Nrm (G j) ∧
        (∃ E P, QL (G j) E P ∧ U₁ ⊆ E ∧ E ⊆ U₀ ∧ Cls (y j) (G j) E ∧ I j '' (Kf g V')ᶜ = (Kf (G j) E)ᶜ) ∧
        DifferentiableOn ℂ (I j) (Kf g V')ᶜ ∧ InjOn (I j) (Kf g V')ᶜ ∧ (∃ a, Tendsto (fun z => I j z / z) (cocompact ℂ) (𝓝 a)) ∧
        ∀ z ∈ U₁ \ Kf g V', I j z ∈ U₀ ∧ I j (g z) = G j (I j z)

/-! ### P7: uniqueness on the vertical lines, for all nearby classes -/
def UniqLine : Prop :=
  ∀ (y₀ : M) (g : ℂ → ℂ) (V' V : Set ℂ), (y₀ : ℂ) ∈ frontier M → QL g V' V → Nrm g → Cls y₀ g V' → ∃ N₀ : Set ℂ, IsOpen N₀ ∧ Kf g V' ⊆ N₀ ∧
    ∀ (U Q : Set ℂ) (h₀ : Tan U), U ⊆ N₀ ∩ V' → EqOn (fn h₀) g U → Slice y₀ U Q h₀ →
      ∃ (e : Tan U) (ρ : ℝ), 0 < ρ ∧ ∀ h ∈ ball h₀ ρ, ∀ l : ℂ, h + l • e ∈ ball h₀ ρ → ∀ x : M,
        Cls x (fn h) (cs (fn h) U Q) → Cls x (fn (h + l • e)) (cs (fn (h + l • e)) U Q) → l = 0

/-! ### P8: limits of analytic functions on a Banach ball -/
def BanachLim : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (x : E) (r C : ℝ) (F : ℕ → E → ℂ) (F₀ : E → ℂ),
    (∀ n, AnalyticOnNhd ℂ (F n) (ball x r)) → (∀ n, ∀ h ∈ ball x r, ‖F n h‖ ≤ C) →
    (∀ h ∈ ball x r, Tendsto (fun n => F n h) atTop (𝓝 (F₀ h))) → AnalyticOnNhd ℂ F₀ (ball x r)

/-! ### P9: the graphs of the centers, and their limit -/
def Graphs : Prop :=
  ∀ (y₀ : M) (g : ℂ → ℂ) (V' V : Set ℂ), (y₀ : ℂ) ∈ frontier M → QL g V' V → Nrm g → Cls y₀ g V' → ∃ N₀ : Set ℂ, IsOpen N₀ ∧ Kf g V' ⊆ N₀ ∧
    ∀ (U Q : Set ℂ) (h₀ : Tan U), U ⊆ N₀ ∩ V' → EqOn (fn h₀) g U → Slice y₀ U Q h₀ →
      ∃ (e : Tan U) (ρ r : ℝ) (y : ℕ → M) (n : ℕ → ℕ) (Λ : ℕ → Tan U → ℂ) (Λ₀ : Tan U → ℂ), 0 < ρ ∧ 0 < r ∧
        Tendsto y atTop (𝓝 y₀) ∧ (∀ j, 1 ≤ n j ∧ (f (y j))^[n j] 0 = 0) ∧
        (∀ j, AnalyticOnNhd ℂ (Λ j) (ball h₀ ρ)) ∧ AnalyticOnNhd ℂ Λ₀ (ball h₀ ρ) ∧
        (∀ h ∈ ball h₀ ρ, Tendsto (fun j => Λ j h) atTop (𝓝 (Λ₀ h))) ∧
        (∀ j, ∀ h ∈ ball h₀ ρ, ‖Λ j h‖ < r ∧ ∀ l : ℂ, ‖l‖ < r →
          (Cls (y j) (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λ j h)) ∧
        (∀ h ∈ ball h₀ ρ, ‖Λ₀ h‖ < r ∧ ∀ l : ℂ, ‖l‖ < r →
          (Cls y₀ (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λ₀ h))
```

## 7. What became of the doubts of the plan

1. P7a: replaced by a shorter argument (section 3), without the extension of `S_j` across `K(g)`.
2. P7b: the loss of area was real; `inf_rigid` absorbs it, as hoped.
3. P9, P1: proved as planned.
4. The line counts: 4200 were guessed. The files `Ly*`, `Lg*`, `Dh*`, `Bd*` have about 8300 lines, but part of `Dh*` and `Bd*` belongs to other work.

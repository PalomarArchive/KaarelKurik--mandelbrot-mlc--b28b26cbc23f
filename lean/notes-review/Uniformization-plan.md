# Uniformization: what we use, and a proof

## 1. The uses of `RectF.Uniformization`

It is used in two places only, both for a simply connected surface `Z` with a local homeomorphism `Z -> ℂ` (so never for a compact surface):
1. `Unif.planeUnif` (via `exists_model`): `CoverFacts.PlaneUnif`, "a plane domain that omits two points has a holomorphic universal covering by the disk". This feeds the Riemann mapping, Schottky, the hyperbolic metric, Slodkowski, Bers-Royden, `Cusp`.
2. `RectF.exists_univ` (via `plane_of_simply`): a path connected open subset `Y` of a surface `X` over `ℂ` has a covering map `ℂ -> Y`. Only for `RectF.rectFact`; and `SCov.RectFact` is applied only to `X = R.Sg o` (`SurfaceCoverU`, `SurfaceCoverW`), which is
   a COVERING of `ℂ` minus the finite set `CV` (`cov_GS`, `GS_off`). As stated, `RectFact` is for every surface with a local homeomorphism to the plane; that needs the theorem for abstract surfaces.

**The theorem that implies all uses**: (U) for `Y ⊂ ℂ` open, `ℂ \ Y` with two points, `y ∈ Y`, there is a holomorphic covering `P : 𝔻 -> Y` (onto the component) with `P(0) = y`.
For use 2: let `X -> D` be a covering of a plane domain. By (U), or `exp`, or the identity, there is a covering `ℂ -> D` (topologically `𝔻 = ℂ`); it lifts to a covering `r : ℂ -> X`; a component `O` of `r⁻¹(Y)` is again a plane domain and covers `Y`; compose with `ℂ -> O`.

## 2. What Tau Ceti has at the tag
* No uniformization theorem, no Perron method on surfaces, no Radó, no Green's function on surfaces. It has continuous subharmonic functions with the comparison principle (`Harmonic/Subharmonic`), the planar Poisson integral with boundary values (`Complex/Poisson/Integral`), Riemann surfaces as
  charted spaces (identity theorem, degree), coverings (composition, factorization, sections).
* `Conformal/Montel/Basic` (Montel), `Conformal/Hurwitz`, `Conformal/SquareRoots`.
* `Fuchsian/LevelOne/Sphere`: `j` induces a bijection of `PSL(2,ℤ)\ℍ` with `ℂ` (`jQuotient_bijective`); `LevelOne/Basic`: the stabilizer is trivial outside the orbits of `i`, `ρ`; `GroupAction/FreeLocus`: the projection of the free locus is a covering.

## 3. Comparison
* (A) The full theorem (noncompact simply connected surfaces) by Green's functions: Perron families on surfaces, Harnack, conjugate functions by monodromy, injectivity of `exp(-(g+ig*))`, then the parabolic case (dipole functions, or limits of coverings of relatively compact pieces), countability (Radó). About 2000-3000 lines.
* (B) Statement (U), by section 4: about 500-900 lines, with no surfaces at all. Recommended. All uses follow; the price is a stronger condition on `X` in `SCov.RectFact` (a mechanical change of `∃ π, IsLocalHomeomorph π`).

## 4. Proof of (U)
`P : V -> Y` is called a *disk covering* if `V` is open, `P` is holomorphic on `V` with `P' ≠ 0`, `P(V) ⊂ Y`, and for every holomorphic `f : 𝔻 -> Y` and `P(b) = f(a)` there is a holomorphic `F : 𝔻 -> V` with `P∘F = f`, `F(a) = b`. (For `V = 𝔻` this is `Cusp.Univ`.) Compositions of disk coverings are disk coverings.

**Step 1: `Y ⊂ 𝔻`, `0 ∈ Y`** (Koebe; for coverings: Fisher-Hubbard-Wittner 1988). Let `T_a(z) = (a - z)/(1 - āz)`, an involution of `𝔻`.
Let `U ⊂ 𝔻` be open, `0 ∈ U`, `a ∈ 𝔻 \ U`, `s² = a`. Put `q = T_a ∘ (z -> z²) ∘ T_s`. Then `q(0) = 0`, `|q'(0)| = 2√r/(1+r)`, `r = |a|`, and `q : q⁻¹(U) -> U` is a disk covering: for `f : 𝔻 -> U` the function `T_a∘f` has no zero, so it has a square root `k`, with the right sign at the base
point, and `F = T_s∘k`.
Start with `U_0 = Y`, `P_0 = id`. If `U_n = 𝔻`, stop: `P_n` is the covering. Otherwise let `a_n` be a point of `𝔻 \ U_n` of least modulus `r_n`, `U_{n+1} = q_n⁻¹(U_n)`, `P_{n+1} = P_n∘q_n : 𝔻 -> 𝔻`. The restriction to `U_n` is a disk covering of `Y`.
Let `B(0,δ) ⊂ Y`. The lift `F` of `z -> δz` to `U_n ⊂ 𝔻` has `|F'(0)| <= 1` (Schwarz), so `|P_n'(0)| >= δ`. As `|P_n'(0)|` is the product of the numbers `2√r_k/(1+r_k) < 1`, these tend to `1`, so `r_n -> 1`: every `B(0,r)`, `r < 1`, lies in `U_n` for large `n`.
By Montel a subsequence of `P_n` converges to `P : 𝔻 -> ℂ`, `|P'(0)| >= δ`, so `P` is not constant. By Hurwitz `P` omits every `c ∉ Y`, and `P'` has no zero.
Lifting: let `f : 𝔻 -> Y`, `P(b) = f(a)`. By Hurwitz there are `b_n -> b` with `P_n(b_n) = f(a)`, `b_n ∈ U_n`. Let `F_n : 𝔻 -> U_n ⊂ 𝔻`, `P_n∘F_n = f`, `F_n(a) = b_n`. A subsequence converges to `F`, `|F| <= 1`, `F(a) = b ∈ 𝔻`, so `F(𝔻) ⊂ 𝔻` by the maximum principle, and `P∘F = f`.

**Step 2: `Y` omits two points**, `0` and `1728` after an affine map. `j` is a disk covering of `ℂ \ {0,1728}` by `ℍ` minus the orbits of `i`, `ρ`. So `j : j⁻¹(Y) -> Y` is a disk covering, and `j⁻¹(Y) ⊂ ℍ` is mapped into `𝔻`, with a given point to `0`, by a Möbius map. Compose with step 1.

**Step 3: `Cusp.Univ` gives a covering map in the sense of topology**: lifts of affine maps `𝔻 -> B(y,ε) ⊂ Y` are sections through every point over `y`.

## 5. Status: done in Lean (720 lines, no hypotheses)
* `MLC/UzA.lean` (only Mathlib and Tau Ceti): `DCov`, `koebe_step`, `limit`, `bounded` = step 1.
* `MLC/UzB.lean` (same): `jcov`, `exists_dcov` = (U); `DCov.isCov` = step 3.
* `MLC/UzC.lean` (same): `cov_comp` (compositions of coverings over a locally simply connected base), `cov_plane` (every open `D ⊂ ℂ` has a covering `ℂ -> D` through each point), `PlaneCov X` (`X` covers an open subset of the plane), `exists_univ` = use 2.
* `MLC/UzD.lean`: `planeUnif : CoverFacts.PlaneUnif` = use 1.

## 6. What remains: a change of ten existing files
`SCov.RectFact` must ask `Uz.PlaneCov X` in place of `∃ π : X -> ℂ, IsLocalHomeomorph π`, and `RectF.Uniformization` becomes the (proved) statement (U), so that the files that pass `G.unif` on need no change.
Files: `SurfaceCoverC, D, E, F, L, U, W`, `RectFactC`, `RectFact`, `UnifB`. After that a top theorem with `SurfaceH` = `SurfaceG` without `unif`.
NOT proved: the uniformization theorem for abstract Riemann surfaces (route (A)); nothing in the project needs it.

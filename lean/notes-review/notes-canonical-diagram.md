# The canonical arc diagram: a proof of `CanonicalDiagram Cerr` from textbook facts

Target: `MLC.Surf.CanonicalDiagram Cerr` (`MLC/Surface.lean`, structure `Canon`). The proof below gives `Cerr = 53`, and Section 8 gives `Cerr = 32` from two published identities.
It also gives the extra data of `Canon.Quads` (`MLC/SurfaceTrimA.lean`), because it constructs exactly those quadrilaterals.

What is used: H1 universal/annular covers, H2 the area `2π(p-1)` of the convex core (Gauss-Bonnet), H3 the conformal map of a quadrilateral with its boundary behavior.
What is NOT used: collar lemma, Margulis constant, thick-thin decomposition, measure zero of the limit set, any asymptotic formula for widths.

## 0. Setting and notation

`U` is the image of the disk under a conformal map (`Unif`), so `U ≠ ℂ` by Liouville: the plane is not allowed. `p ≥ 2`. `K_i ⊂ U` are disjoint full nondegenerate continua,
`S = U \ ⋃ K_i`. `U` may be unbounded and `∂U`, `∂K_i` may be arbitrarily bad; only covers of the open set `S` are used.
`St(h) = {0 < Im z < h}` (`Funnel.S h`).

*Ends.* `S` has `p+1` ends: `K_0, …, K_{p-1}` and the outer end `o`. For each end `e` there is an annular cover `P_e : St(h_e) → S`: a holomorphic covering with
`P_e(z+1) = P_e(z)`, such that `P_e(z)` tends to the end `e` as `Im z → 0`, and `P_e(z) = P_e(w)` with `z, w ∈ St(h_e/2)` only for `w - z ∈ ℤ`.
For `e = K_i` this is the hypothesis `Height.AnnularCover`; for `e = o` it is H1.
`St(h_e)` is simply connected, so each `P_e` is a universal covering of `S`. Put `w_e = 1/h_e`.

*Normalization.* `Collar.inj` forces `z ↦ z+1` to be the generator of the stabilizer of the real line. (If it were the `k`-th power of a deck transformation `g`, then `g` commutes with `z+1` and
preserves the end, so `g(z) = z + 1/k`, and `P(z + 1/k) = P(z)` contradicts `inj` unless `k = 1`.) So `1/h_i` really is the local width. Without this field the statement would be false.

*Ideal intervals.* Fix one end `e`. A *lift* of an end `f` is a biholomorphic map `Ψ : St(h_f) → St(h_e)` with `P_e ∘ Ψ = P_f`. In the coordinate `ζ = exp(πz/h)` strips are the upper half-plane and
`Ψ` is a real Möbius map, so it extends to the ideal boundary. `J = Ψ(ℝ)` is an open interval of the ideal boundary of `St(h_e)`, an *ideal interval over `f`*, and
`H_J = Ψ({Im z < h_f/2})` is its *half-plane*; its boundary geodesic `g_J` joins the ends of `J`. The identity gives `I = ℝ`, `H_I = {Im z < h_e/2}`, `g_I = {Im z = h_e/2}`.
The deck group `Γ` permutes the ideal intervals.

(0.1) *Two ideal intervals are equal or disjoint.* Let `x ∈ J ∩ J'`, `J = Ψ(ℝ)`, `J' = Ψ'(ℝ)`. Points `z → x` have `P_e(z)` tending to the ends `f` and `f'`, so `f = f'`. For `z` near `x`,
`Ψ⁻¹(z)` and `Ψ'⁻¹(z)` have small imaginary part and the same image under `P_f`, so they differ by an integer, constant by continuity. So `Ψ' = Ψ(· + n)` and `J = J'`.

(0.2) *Every `J ≠ I` is a bounded interval of the upper line `ℝ + i h_e`, of length `|J| ≤ 1`.* By (0.1) `J` misses `ℝ`, so `J` is an interval of (upper line) ∪ {±∞}, and it cannot contain one of `±∞` because these are
the ends of `I` (a neighborhood of `±∞` in the ideal circle meets `ℝ`). If `J ∩ (J+1) ≠ ∅` then `J = J+1` by (0.1), so `J` is the whole upper line. Then every element of `Γ` maps `ℝ` to `ℝ` or to the upper line
(any ideal interval is one of these two, by (0.1)), so `Γ` acts on the strip by maps `z ↦ z+c` and `z ↦ -z+c+ih_e`; the latter have a fixed point in the strip, so `Γ` consists of
translations, is cyclic, and `π₁(S) = ℤ`. But `π₁(S)` is free of rank `p ≥ 2`. (Elementary version: `S` would be a ring domain, and its complement in the sphere has `p+1 ≥ 3` components.)
So the translates `J+n` are disjoint and `|J| ≤ 1`.
Consequence: *different ideal intervals have disjoint closures* (view the pair from the strip of one of them).

(0.3) *Deck elements.* Elements of `Γ \ {1}` have no fixed point in the strip. If `g ∈ Γ` maps `{I, J}` to itself, `J ≠ I`, then `g = 1`: if `g(I) = I` then `g(z) = z+n` and `J + n = J`, so `n = 0`;
if `g` exchanges them, `g²` fixes both, so `g² = 1`, and an involution of the disk has a fixed point, so `g = 1`, a contradiction.

(0.4) *The half-planes `H_J` are disjoint*, since the intervals are disjoint. The *core* is `S_c = S \ ⋃_e P_e({Im z < h_e/2})`, and `P_e⁻¹(S_c) = St(h_e) \ ⋃_J H_J`.

*Metric normalization.* Let `L_e = π/h_e = π w_e`, and for `J ≠ I` in the strip of `e` let `L_J = π|J|/h_e`. The hyperbolic density of `St(h)` is `(π/h)/sin(π Im z/h)` (curvature `-1`), so the geodesic `g_I` has
length `L_e` modulo `z ↦ z+1`, and `L_J ≤ L_e`.

## 1. Rectangles

An *arc* is a `Γ`-orbit of unordered pairs `{I, J}` of different ideal intervals. For a pair, H3 gives the conformal map `Φ : (-1, X+1) × (0,1) → disk`, with the lower side on `I`, the upper side on `J`;
`W(I,J) = X+2` is the width. The pair is *wide* if `W(I,J) > 2`, that is `X > 0`. Then `R(I,J) = Φ((0,X) × (0,1))` is the *canonical rectangle*. *Leaves* are the images of vertical segments. The two components of
(circle minus the closures of `I`, `J`) are the *gaps*; they correspond to the vertical sides.

**Lemma 1 (crossing).** Let `F = {ℓ_t : t ∈ T}`, `F' = {ℓ'_s : s ∈ T'}` be leaves of two quadrilaterals `Φ`, `Φ'` on the same disk, for intervals `T`, `T'` of lengths `a`, `b`. If every `ℓ_t` meets every `ℓ'_s` then `ab ≤ 1`.
*Proof.* Let `G = Φ⁻¹ ∘ Φ'`, conformal and injective, and `A' = {z ∈ T' × (0,1) : G(z) ∈ T × (0,1)}`. For `s ∈ T'` the function `y ↦ Re G(s+iy)` is continuous and takes every value `t ∈ T`, at a point of `A'`; so
`∫_{y : s+iy ∈ A'} |G'(s+iy)| dy ≥ a`. Integrate over `s` and use Cauchy-Schwarz: `ab ≤ ∫_{A'} |G'| ≤ (area A')^{1/2} (∫_{A'} |G'|²)^{1/2} ≤ b^{1/2} a^{1/2}`. ∎

**Lemma 2 (disjointness).** Canonical rectangles of different wide pairs `{I,J} ≠ {I',J'}` are disjoint.
*Proof.* One of `I', J'` is not in `{I,J}`; by (0.1) it lies in a gap of `Φ`. Likewise one of `I, J` lies in a gap of `Φ'`. Reflecting the names of the sides, let the first be the left gap of `Φ` and the second the right gap of
`Φ'` (the other cases are the same with other signs). Suppose the leaves `ℓ_x` (`0<x<X`) and `ℓ'_{x'}` (`0<x'<X'`) meet. Let `t ∈ (-1, x)`, `s ∈ (x', X'+1)`.
*Claim: `ℓ_t` meets `ℓ'_s`.* Suppose not. Let `A` be the component of `disk \ ℓ_t` on the side of the left gap and `A*` the other, so `ℓ_x ⊂ A*`; let `B` be the component of `disk \ ℓ'_s` on the side of the right gap of `Φ'`, and `B*`
the other, so `ℓ'_{x'} ⊂ B*`. `ℓ'_s` misses `ℓ_t` and one end of it lies in the left gap of `Φ`, so `ℓ'_s ⊂ A`. Likewise `ℓ_t ⊂ B`. The set `ℓ_t ∪ A*` is connected and misses `ℓ'_s`, and it contains `ℓ_t ⊂ B`, so
`A* ⊂ B`. Hence `A* ∩ B* = ∅`, so `ℓ_x ∩ ℓ'_{x'} = ∅`, a contradiction.
So Lemma 1 applies with `a = 1+x > 1` and `b = X'+1-x' > 1`, a contradiction. ∎
(No distinction of linked and unlinked pairs is needed. `I = I'` is allowed. This is [Kah06, Lemma 2.3], with strict inequalities in place of the equality case of [Kah06, Lemma 9.7].)

**Corollary 3.** By (0.3) and Lemma 2 applied to `{I,J}` and `{gI,gJ}`, the covering is injective on `R(I,J)`, and rectangles of different wide arcs have disjoint images in `S`.
This covers arcs with both ends at the same `K_i` (`J = gI`). "Parallel arcs" are the same orbit, so they are one arc.

**Lemma 4 (few wide pairs).** If `W(I,J) > 2` then `L_J ≥ π e^{-π/2}`. So there are finitely many wide arcs.
*Proof.* Scale the strip to height `π`; `J` has length `L = L_J` and center `c` on the upper line. If `L ≥ π` we are done. Every leaf joins `J` to the lower line, so it crosses the half annulus `D = {L < |z-c| < π}` below the upper line. With the
metric `|dz|/|z-c|` on `D` each leaf has length at least `log(π/L)`, and the area is `π log(π/L)`; length-area (as in Lemma 1) gives `W(I,J) ≤ π/log(π/L)`. If this is `> 2`, then `L > π e^{-π/2}`.
In the strip of `e`, disjoint intervals with `L_J ≥ π e^{-π/2}` have total length at most `L_e` modulo 1, so there are finitely many; there are `p+1` ends. ∎

## 2. The structure `Canon`

Choose one representative `(I, J)`, in this order, of every wide arc with at least one end over some `K_i`. *Horizontal*: both ends over `K`'s. *Vertical*: `I` over `K_i`, `J` over `o`. Arcs from `o` to `o` are not listed.
For `I` over `K_i` use the strip of `K_i`, with `I = ℝ`, and put `q = P_i ∘ Φ` on `(0,X) × (0,1)`, `X = W(I,J) - 2 > 0`.

* `rh`, `rv`, `hv`: `q` is holomorphic with values in `S`; injectivity and disjointness are Corollary 3.
* `h_start`, `v_start`: by H3 the leaf tends to a point of `ℝ`, so its imaginary part tends to 0, and `Collar.low` gives `Starts`.
* `h_end`: the leaf tends to a point `x` of `J`. `J = Ψ(ℝ)` with `P_i ∘ Ψ = P_j`, and `Ψ⁻¹` of the leaf tends to the real point `Ψ⁻¹(x)`; use `Collar.low` for `P_j`.
* `v_end`: the same with `P_o`; H1 says that `P_o(z)` leaves every compact subset of `U` as `Im z → 0`. This is `Escapes`.
* `card`: Section 6. `inc`: Section 3. `err`: Sections 4, 5.

## 3. `inc`

Fix `i` and the strip of `K_i`. The oriented arcs that start at `K_i` are the classes modulo `z ↦ z+1` of intervals `J ≠ I`. (An arc with both ends at `K_i` gives two classes, `(I,J)` and `(I, g⁻¹I)` when `J = gI`; they are
different by (0.3). This is the "counted twice" of `inc`.) By Lemma 2 and (0.3) the rectangles `R(I,J)`, over all wide `J` and all translates, are disjoint, so their images in the annulus `St(h_i)/ℤ` are embedded and disjoint. Each leaf
goes from the lower to the upper side. In the metric `|dz|/h_i` leaves have length `≥ 1` and the area is `1/h_i`. Length-area over all these leaves: `(∑X)² ≤ (∑X)(1/h_i)`. So `∑ X ≤ 1/h_i = w_i`. ∎

## 4. Good intervals and bad points

(4.1) `W(I,J) ≥ |J|/h_e = L_J/π`. The vertical segments of `J × (0,h_e)` join `I` to `J`; in the metric `|(Φ⁻¹)'|` each has length `≥ 1` (by the boundary behavior in H3, `Im Φ⁻¹` goes from 0 to 1), and the area is at most `W(I,J)`.
Length-area: `|J|² ≤ (|J| h_e) W(I,J)`. ∎

Let `δ = arsinh 1 = 0.8813…`, so `cosh δ = √2`. Call `J ≠ I` *good* if `L_J ≥ δ`. A point `s` of the upper line is *bad* if it lies in no good `J`. Let `z_s = s + i h_e/2 ∈ g_I`. In the coordinate `πz/h_e`, distances along `g_I` are Euclidean.

**Lemma 5.** If `s` is bad then `dist(z_s, H_J) ≥ δ` for every ideal interval `J ≠ I`.
*Proof.* Scale to height `π`, `s = 0`, and use `ζ = e^z`: the strip is the upper half-plane, `z_s = i`, and the point `x + iπ` of the upper line is `-e^x`. For the geodesic with ends `u, v ∈ ℝ`, `sinh dist(i, uv) = |1+uv|/|u-v|`; with ends `u, ∞` it is `|u|`.
(a) `s ∉ J`: `J ⊂ (0,∞)` or `J ⊂ (-∞,0)` on the upper line. `H_J` is contained in the half-plane over `(-∞,-1)` or over `(-1,0)`, whose boundary geodesic has ends `-1, ∞` or `-1, 0`. Both formulas give `sinh dist = 1`.
(b) `s ∈ J`, `L_J < δ`: `J ⊂ (-δ, δ)`, so `H_J` is contained in the half-plane over `(-e^δ, -e^{-δ})`, which does not contain `i`; `sinh dist = 2/(e^δ - e^{-δ}) = 1/sinh δ = 1`. ∎

**Lemma 6 (area).** For every end `e` with `L_e ≥ δ` let `Σ_e` be a finite set of bad points modulo 1, with pairwise distances at least `δ` in the circle of length `L_e`. Then `∑_e #Σ_e ≤ N₀ (p-1)`, `N₀ = 2/(cosh(δ/2) - 1) = 20.27`.
*Proof.* For `s ∈ Σ_e` let `B_s` be the half `{Im z > h_e/2}` of the open disk of radius `δ/2` about `z_s`. By Lemma 5 `B_s` misses all `H_J`, and it misses `H_I`, so `P_e(B_s) ⊂ S_c`. *`P_e` is injective on `B_s`, and the sets `P_e(B_s)`, over all `e` and `s`,
are disjoint*: otherwise there are a lift `Ψ : St(h_f) → St(h_e)` and `s' ∈ Σ_f` with `B_s ∩ Ψ(B_{s'}) ≠ ∅`, where `Ψ` is not the identity if `(e,s) = (f,s')`. So `dist(z_s, Ψ(z_{s'})) < δ`. The point `Ψ(z_{s'})` lies on the boundary geodesic of `H_J`,
`J = Ψ(ℝ)`. If `J ≠ I`, Lemma 5 gives distance `≥ δ`. If `J = I` then `e = f` and `Ψ(z) = z+n`; the distance of `z_s` and `z_{s'} + n` is at least the circle distance `≥ δ` if `s ≠ s'`, and it is `|n| L_e ≥ δ` if `s = s'`, `n ≠ 0`. A contradiction in all cases.
The area of `B_s` is `π(cosh(δ/2) - 1)`. By H2 the sum of the areas is at most `2π(p-1)`. ∎

This is the place where the outer end matters: vertical arcs count, and `H_J` over `o` must be avoided. If intervals over `o` were not allowed as good intervals, or were ignored in Lemma 5, the count would fail.

## 5. `err`

Fix `i`. The defect is `d_i = w_i - ∑_J (W(I,J) - 2)⁺`, over classes `J` modulo 1 (all `J ≠ I`, horizontal and vertical).

* If `L_i < δ`: `d_i ≤ w_i = L_i/π < δ/π < 0.281`.
* If `L_i ≥ δ`: let `G_i` be the number of good classes, finite because `L_J ≥ δ`. By (4.1) `d_i ≤ w_i - ∑_{J good} (L_J/π - 2) = (1/π)(L_i - ∑_{J good} L_J) + 2G_i`, and `L_i - ∑_{good} L_J` is the measure `b_i` of the bad points modulo 1.
  * *Measure.* Let `Σ_i` be a maximal `δ`-separated set of bad points. The intervals of radius `δ` about it cover the bad points, so `b_i ≤ 2δ #Σ_i`.
  * *Number.* The left end of a good `J` is a bad point: it is not in `J` (open), and not in another good `J'`, since `J ∩ J' = ∅` and both are open. The left ends of different good intervals (translates included) are at distance `≥ δ`, because the interval with the
    smaller left end lies between them and has length `≥ δ`. So the left ends are a `δ`-separated set of bad points with `G_i` elements.

Lemma 6 for the two families: `∑ d_i ≤ 0.281 p + (2δ/π + 2) N₀ (p-1) ≤ 0.281 p + 51.91 (p-1) < 53 p`. ∎

Edge cases. `p = 2`: nothing special. No good interval: `G_i = 0`, all points are bad. `K_i` with very small width: first case. If no point is bad, `Σ_i = ∅` and then `G_i = 0`, so `L_i = 0`, impossible; the formulas do not need this.

## 6. `card`: `m ≤ 3(p-1)`

*Citation.* [KL09, Lemma 2.6]: "Suppose that S is a Riemann surface of finite topological type such that each connected component of S has negative Euler characteristic. Then there can be at most −3χ(S) disjoint non-parallel (rel ∅) proper
paths in S." Ann. of Math. 169 (2009), p. 570. Take one leaf of each rectangle; `χ(S) = 1-p`. Leaves of different arcs are not properly homotopic, since a proper homotopy lifts and preserves the pair of ideal intervals.

*Proof without topology of surfaces, from H2 again.* For an ideal interval `I` let `a(I)` be its left end, for the orientation of the circle; `a(gI) = g a(I)`, and `a` is injective because closures are disjoint. To the wide arcs assign the
geodesics `e = [a(I), a(J)]`; let `𝓔` be the set of all of them, for all pairs in finitely many orbits. `Λ` is the circle minus the union of the ideal intervals.

1. *No two geodesics of `𝓔` cross.* The pairs have disjoint leaves `ℓ`, `ℓ'`, so the ends of `ℓ'` do not separate the ends of `ℓ`. Moving every end inside its interval to `a(·)` keeps the cyclic order of points in different intervals; ends in the same interval become equal.
2. *Every `e ∈ 𝓔` lies in the open core*, that is, it does not meet a boundary geodesic `g_{I'}`: its ends are in `Λ`, so it could only be equal to `g_{I'}`; then `a(I)` and `a(J)` are the ends of `I'`, disjoint closures give `I = I' = J`, a contradiction.
3. *Local finiteness.* Let `e_n` be infinitely many different geodesics of `𝓔 ∪ {g_{I'}}` that converge to a geodesic `e`. Then `e ∉ 𝓔`. Pass to one orbit, `e_n = g_n e_0`, `g_n ∈ Γ` different. Let `e ∈ 𝓔`, `z ∈ e`, `z = lim g_n x_n`, `x_n ∈ e_0`. If `x_n` has a bounded
   subsequence, proper discontinuity is violated. This also excludes boundary geodesics `e_0`, where `x_n` can be made bounded by the stabilizer of `e_0`. Otherwise `x_n` tends to an end `a(I_0)` of `e_0`, and `dist(x_n, g_{I_0}) → 0`, since the two geodesics share this end.
   So `z` is a limit of points of the boundary geodesics `g_n(g_{I_0})`; these are locally finite, so `z` lies on one of them, against 2.
4. *A triangle on each side.* Let `e = [a,b] ∈ 𝓔` and let `(a,b)` be one of the two circle arcs. There is `c ∈ (a,b) ∩ Λ` that does not lie in any open arc `O ⊂ (a,b)`, `O ≠ (a,b)`, under some `e' ∈ 𝓔`, and not in an ideal interval `I' ⊂ (a,b)`. Otherwise these open sets cover `(a,b)`.
   Any two of them are nested or disjoint (by 1). By compactness finitely many cover `[a+1/n, b-1/n]`, and by connectedness one of them, `O_n`, contains it. No fixed `O` occurs for infinitely many `n`, since it would be `(a,b)`. So infinitely many different geodesics converge to `e`, against 3.
   (An ideal interval with ends `a, b` is excluded by 2.) The ideal triangle `T = abc` lies in the hull of `Λ` and is not crossed by any geodesic of `𝓔 ∪ {g_{I'}}`.
5. *Cells.* For `e ∈ 𝓔` and a side of `e`, let `C` be the set of points `z` of the open core on this side with `dist(z,e) < dist(z,e')` for all `e' ≠ e` in `𝓔 ∪ {g_{I'}}`. `C` contains the set `C_T` of points of `T` that are closer to `e` than to the other two sides of `T`: a segment from `z ∈ C_T` to a point of
   `e'` either crosses `e`, or leaves `T` through another side or ends on it. By symmetry `area C_T = π/3`.
6. *Count.* Different `(e, side)` have disjoint cells. No `g ∈ Γ \ {1}` maps `(e, side)` to itself or to `(e, other side)`: in the first case `g` fixes `a(I)` and `a(J)`; elements of `Γ` that fix the end `a(I)` of `I` preserve `I` (a translate of `I` with a common end of closure is equal to `I`), so `g`
   is a translation in the strip of `I`, and then its second fixed point `a(J)` is the other end of `I`, against (0.2). In the second case `g` is a rotation by `π` with a fixed point. So the `2m` cells of `m` arcs give `2m` disjoint sets of area `≥ π/3` in `S_c`, and H2 gives `2mπ/3 ≤ 2π(p-1)`. ∎

Remark. `Walks.Arcs.card_arc` needs `m ≤ 3p` only as an explicit constant. Section 5 with "wide" in place of "good" gives the weaker `m ≤ C p` at once: by Lemma 4 the wide `J` have `L_J ≥ δ' = π e^{-π/2} = 0.653`, their left ends are not in any wide interval, and Lemmas 5, 6 hold
with other constants. If `3 * p` in `Canon.card` and `6 * p` in `card_arc` can be replaced by a constant times `p`, Section 6 is not needed.

## 7. The hypotheses, for Lean

This block was checked with `./check.sh` (imports `MLC.Surface`, `MLC.Cusps`; no errors). Only the statements were checked, no proof was formalized.

```lean
open MLC.Funnel (S)

/-- annular cover of `U \ 𝒦` at the ideal boundary of `U` -/
structure OuterCover (U 𝒦 : Set ℂ) (h : ℝ) (P : ℂ → ℂ) : Prop where
  pos : 0 < h
  holo : DifferentiableOn ℂ P (S h)
  period : ∀ z ∈ S h, P (z + 1) = P z
  cover : ∃ hm : MapsTo P (S h) (U \ 𝒦), IsCoveringMap hm.restrict
  inj : ∀ z ∈ S (h / 2), ∀ w ∈ S (h / 2), P z = P w → ∃ n : ℤ, w = z + n
  low : ∀ C ⊆ U, IsCompact C → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → P z ∉ C

/-- standing hypotheses of `CanonicalDiagram` -/
structure Holes (U : Set ℂ) {p : ℕ} [NeZero p] (K : ZMod p → Set ℂ) : Prop where
  two_le : 2 ≤ p
  unif : ∃ ψ a, Unif ψ U a
  compact : ∀ i, IsCompact (K i)
  conn : ∀ i, IsConnected (K i)
  nontriv : ∀ i, (K i).Nontrivial
  full : ∀ i, IsPreconnected (K i)ᶜ
  sub : ∀ i, K i ⊆ U
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)

/-- H1 -/
def OuterCoverExists : Prop := ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ), Holes U K → ∃ h P, OuterCover U (⋃ i, K i) h P

/-- H2, Gauss-Bonnet for the compact convex core -/
def CoreArea : Prop := ∀ (U : Set ℂ) (p : ℕ) [NeZero p] (K : ZMod p → Set ℂ) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (h₀ : ℝ) (P₀ : ℂ → ℂ),
  Holes U K → (∀ i, Height.AnnularCover U (⋃ i, K i) (K i) (h i) (P i)) → OuterCover U (⋃ i, K i) h₀ P₀ →
  ∫⁻ z in (U \ ⋃ i, K i) \ ((⋃ i, P i '' S (h i / 2)) ∪ P₀ '' S (h₀ / 2)), ENNReal.ofReal (Cusp.lam (U \ ⋃ i, K i) z ^ 2) ≤
    ENNReal.ofReal (2 * π * (p - 1))

/-- H3, conformal map of a quadrilateral with its boundary behavior -/
def QuadMap : Prop := ∀ h a b : ℝ, 0 < h → a < b → ∃ W : ℝ, 0 < W ∧ ∃ Φ Ψ : ℂ → ℂ,
  DifferentiableOn ℂ Φ (Ioo 0 W ×ℂ Ioo 0 1) ∧ DifferentiableOn ℂ Ψ (S h) ∧ MapsTo Φ (Ioo 0 W ×ℂ Ioo 0 1) (S h) ∧ MapsTo Ψ (S h) (Ioo 0 W ×ℂ Ioo 0 1) ∧
  LeftInvOn Ψ Φ (Ioo 0 W ×ℂ Ioo 0 1) ∧ LeftInvOn Φ Ψ (S h) ∧
  (∀ x ∈ Ioo 0 W, ∃ u : ℝ, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[>] 0) (𝓝 (u : ℂ))) ∧
  (∀ x ∈ Ioo 0 W, ∃ u ∈ Ioo a b, Tendsto (fun y : ℝ => Φ (x + y * I)) (𝓝[<] 1) (𝓝 (u + h * I))) ∧
  (∀ u : ℝ, Tendsto (fun z => (Ψ z).im) (𝓝[S h] (u : ℂ)) (𝓝 0)) ∧
  (∀ u ∈ Ioo a b, Tendsto (fun z => (Ψ z).im) (𝓝[S h] (u + h * I)) (𝓝 1)) ∧
  (∀ u < a, Tendsto (fun z => (Ψ z).re) (𝓝[S h] (u + h * I)) (𝓝 0)) ∧
  (∀ u > b, Tendsto (fun z => (Ψ z).re) (𝓝[S h] (u + h * I)) (𝓝 W))
```

H1 should follow from `CoverFacts.PlaneUnif`, `Annul.ExtRiemann` and `CoverFacts.exists_AC` (`MLC/CoverA.lean`), which needs a bounded domain: map `U` to the unit disk by `ψ⁻¹`; let `Θ : ℂ \ K_0' → {|w| > 1}` be the exterior map of the image `K_0'` of `K_0`,
and apply `1/Θ`. The domain becomes a subset of the unit disk, `K_0` becomes the exterior of the disk, and the outer end becomes the end at the full continuum `K = (1/Θ)({|w| ≥ 1} ∪ {∞})`. `exists_AC` applies with this `K`.
(Inversion at a point of `K_0'` is not enough: the domain stays unbounded if `K_0'` has no interior.) `AC.inj_half` (`MLC/CoverB.lean`) gives the field `inj` on the half strip and `AC.disj_half` gives (0.4) for different ends.

H2 is Gauss-Bonnet for a compact surface with geodesic boundary, area `= -2πχ`. `FinOrb.GaussBonnet` and `Cusp.Uniformization.area` are the same fact for finitely punctured planes and do not imply H2 in an evident way (the comparison `S ⊂ ℂ \ {a_0, …, a_{p-1}}` goes in the wrong direction). In the plane,
H2 is Green's formula for `Δ log λ = λ²` on `S_c`: its boundary consists of `p+1` analytic Jordan geodesics, and the geodesic curvature 0 turns `∮ ∂_n log λ` into the total turning of the curves, `2π(p-1)`.

H3 is the Schwarz-Christoffel map (elliptic integral), or the Riemann map with Carathéodory's theorem.

## 8. A second proof of `err` from two published identities

Let `S_c` be the compact core, `LS` the lengths of its oriented orthogeodesics, with multiplicity. [BT, Theorems 2.3, 2.4]: `Length(∂S_c) = ∑_{l ∈ LS} 2 log coth(l/2)` (Basmajian 1993) and `2π Area(S_c) = ∑_{l ∈ LS} 4 𝓡(sech²(l/2))` (Bridgeman 2011), `𝓡` the Rogers dilogarithm.
Oriented orthogeodesics from the end `e` are the classes of `J ≠ I` in the strip of `e`; the orthogonal projection of `g_J` to `g_I` has length `L_J`, so `L_J = 2 log coth(l/2)` and `sech²(l/2) = 1 - e^{-L_J}`. So
`∑_J L_J = L_e` for each `e` (Theorem 2.3 gives the sum over `e`; `∑_J L_J ≤ L_e` for each `e` because the intervals are disjoint, so equality holds for each `e`), and `∑_{e,J} 𝓡(1 - e^{-L_J}) = π²(p-1)`.
`𝓡(x) ≥ Li₂(x) ≥ x`, because `log x · log(1-x) ≥ 0`. For `L_J ≥ 2π`: `𝓡(1-e^{-L_J}) ≥ Li₂(1-e^{-2π}) > 1.631`, so there are at most `6.06(p-1)` such classes. For `L_J < 2π`, by concavity, `1-e^{-L_J} ≥ L_J (1-e^{-2π})/(2π)`, so these `L_J` have sum at most `19.8 π (p-1)`.
With (4.1): `∑_i d_i ≤ (1/π) ∑_{L_J<2π} L_J + 2 #{L_J ≥ 2π} ≤ (19.8 + 12.2)(p-1) ≤ 32 p`. ∎

## 9. Numerical check

Pairs of pants (`p = 2`), exact enumeration of the ideal intervals by reduced words in the reflection group of the three seams, 50 digits, truncated at large distance; `W` by elliptic integrals; the two inner boundaries are the first two lengths. In all 10 cases (4.1) and `inc` hold and `m ≤ 3`.

| boundary lengths | `∑ L_J` for each boundary | Bridgeman sum / `π²` (should be 1) | `∑ d_i` | wide arcs, all ends |
|---|---|---|---|---|
| 3, 4, 5 | 2.998, 3.997, 4.997 | 0.995 | 2.23 | 0 |
| 8, 8, 8 | 8.000, 8.000, 8.000 | 1.000 | 4.50 | 3 |
| 30, 3, 9 | 30.000, 3.000, 9.000 | 1.000 | 5.29 | 2 |
| 60, 70, 65 | 60.000, 70.000, 65.000 | 1.000 | 4.47 | 3 |
| 100, 100, 1 | 100.000, 100.000, 1.000 | 1.000 | 3.16 | 1 |

For 2, 2, 2 the truncation is still visible (sums 1.939, ratio 0.898).

## Sources

* [KL26] Kahn, Lyubich, arXiv:2601.21905, Theorem 3.9. [KKL26] Kahn, Kapiamba, Lyubich, arXiv:2606.27272, Theorem A.3. Preprints.
* [DL26] Dudko, Lyubich, Publ. Math. IHES 143 (2026), Theorem 3.1, p. 119. Refereed; the constant depends on the topological type.
* [Lyu] Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, draft of 2023, Theorem 7.25, p. 143. Error `O(|χ(S)|)`. Not published.
* [Kah06] Kahn, arXiv:math/0609045, 2.2, 2.3, Corollary 2.14. Unpublished; error `O(1; χ(S))`.
* [KL09] Kahn, Lyubich, Ann. of Math. 169 (2009), Lemma 2.6, p. 570.
* [BT] Bridgeman, Tan, Identities on hyperbolic manifolds, arXiv:1309.3578, Theorems 2.3, 2.4, 5.1 and Section 4.1 (survey).
* Basmajian, Amer. J. Math. 115 (1993), 1139-1159. NOT read; quoted from [BT].
* Bridgeman, Geom. Topol. 15 (2011), 707-733; read as arXiv:0903.0683, identity (1).

# Waves and almost periodic rectangles: [DL, Sections 5 and 6] for satellite maps

[DL] = Dudko-Lyubich, arXiv:2309.02107v3. Labels: **[num]** checked by a small script; **[guess]** estimate. Everything else that is not quoted from [DL] is my own hand proof, read by nobody else; nothing is in Lean.
Places where [DL] is silent, or where I do something else, are marked **(S1)** … **(S10)** and collected in section 9.

## 0. Result
Setting: `G` is a ψ•-ql map ([DL, 3.4.2]) whose ql germ is infinitely renormalizable, all renormalizations satellite, relative periods `≤ b`. `F = (f, ι) : U ⇒ V` is `G` (`n = 0`) or `R^{n•}(G)`.
`p = p_1`, `q = p_2/p_1`, `q' = p_3/p_2`, all in `[2, b]`; `p_1, p_2, p_3` are the first periods of `F`, not of `G`. `W•(F) = W(V \ B_F)`.

**Theorem A.** Let `R` be a rectangle of width `K ≥ 1` in the plane of `F` with (H1)-(H4) of section 6 for some `δ < 1/4` (every δ-almost periodic rectangle of [DL, Def. 3.12] has them). Then
`max( W•(F), W•(R^{n+2•}(G)) ) ≥ C_δ K`, `C_δ = 2^{-6b³}/δ - 1`. The constant does not depend on `n`, `F`, `G`.

This is [DL, Theorem 6.1] with both alternatives: (6.1) for `n = 0`, (6.2) in general. No compactness is used. **No step failed.**

**Theorem B (Wave Lemma).** With `T`, `I` as in section 4: `ω(I) ≤ 2^{N+1} W(V \ T) + 24N + 52`, where `ω(I)` is the width of all arcs above the side `I` and `N` = twice the period of the little Julia set of `I`.
The constant depends on the period, so on the number of sides. It has to: by ClaimA-proof.md, 3.0, `ω(I) ≥ (1/2π) log P' - O(1)` for some side if there are `P'` little sets. Here `N ≤ 2b³`, because `F` is already renormalized. In the plane of the polynomial at level `n` the same proof gives `N ≈ 2P_{n+2}`, which is useless.

What differs from [DL]: (1) no shift argument, and no iteration "wider and wider wave"; (2) all figure arguments are cases of one lemma (Lemma 5, crossing); (3) the series law (6.3) is replaced by a version that does not need disjoint supports (Lemma 4);
(4) the waves are taken over *two* trees, one after the other, because one tree is not enough (S3).

## 1. Widths of path families
Paths are locally rectifiable, open or closed. `W(Γ) = inf ∫ρ²` over Borel `ρ ≥ 0` with `∫_γ ρ ≥ 1` for all `γ ∈ Γ`. `W(V \ T)`, `T` a full continuum in the disk `V`: the family that joins `T` to `∂V` in `V \ T`; it is `1/mod`, and `0` if `V = ℂ`.
* (W1) If every `γ ∈ Γ` contains a `γ' ∈ Γ'`, then `W(Γ) ≤ W(Γ')`. (W2) `W(⋃Γ_i) ≤ ΣW(Γ_i)`.
* (W3) Let `P : X' → X` be holomorphic, not constant. If every `γ ∈ Γ` contains some `P∘γ'`, `γ' ∈ Γ'`, then `W(Γ) ≤ W(Γ')`: take `ρ(x)² = Σ_{P(y)=x} ρ'(y)²`. **No bound on the degree is needed.** So lifting under `ι` never loses width.
* (W4) If `P` is at most `d` to one, `W(Γ') ≤ d·W(P∘Γ')`: take `ρ' = (ρ∘P)|P'|`. For a covering of annuli of degree `d`, `W(A') = d·W(A)`.

**Lemma 1 (far arcs).** In the half plane ℍ, or in a strip `{0 < Im < h}`, the paths from a segment of length `≤ 2^t` in ℝ to real points at distance `≥ 2^t` from it have width `≤ 1 + π/2 < 3`.
Take `ρ = 2^{-t}` on the `2^t`-neighborhood of the segment in ℍ. ∎

**Annuli.** Let `T ⊂ V` be a full continuum. `V \ T = Σ/ℤ`, `Σ` a strip or ℍ, the generator is `z ↦ z+1`, and ℝ covers the circle `∂^c T` of prime ends. For an open interval `I ⊂ ∂^c T` with lift `Ĩ = (u,v)`, `v - u < 1` or `= 1`, let `Q_I` be
the disk `Σ` as a conformal rectangle with horizontal sides `[v-1, u]` and `[v, u+1]`, and `ω(I) := W(Q_I)`, the width of all paths in `Σ` between these sides. (If `v - u = 1` the sides are points, `ω(I) = 0`, and Theorem B is trivial for `I`; so I assume `v - u < 1`; the sides used later have this property, see section 2, *Sides*.) Otherwise `0 < ω(I) < ∞`.
*An arc over `I`* in `V \ T`: an arc of which a lift joins `(-∞, u]` to `[v, ∞)`. The sides of `Q_I` lie over the complement of `I`. The ends of an arc over `I` may lie over `I` itself, but then in another turn; such arcs are the far arcs of the next lemma.

**Lemma 2 (arcs over an interval).** Let `S` be a family of simple arcs over `I` in `Σ/2^mℤ`. Then `W(S) ≤ ω(I) + 6m`, and those whose ends are not in `[v-1,u]` and `[v,u+1]` have width `≤ 6m`.
*Proof.* A lift with ends `x ≤ u`, `y ≥ v` and its translate by `2^m` are disjoint, so `y - x ≤ 2^m`. If `x < v-1`, the distance from `x` to `[v,∞)` is between `1` and `2^m`: `m` dyadic segments, `3m` by Lemma 1. The same for `y > u+1`.
The rest is in `Q_I`. Use (W3) for `Σ → Σ/2^mℤ`. ∎ This replaces [DL, Lemma 5.2] and its shift argument **(S5)**. It contains the term `O(log degree)`, which cannot be avoided: arcs that span more than one turn are not mapped injectively.

**Lemma 3 (embedded core).** Let `K = ω(I) ≥ 5`, `φ : Q_I → [0,K]×[0,1]` conformal, `Re φ = 0` the outermost leaf, from `v-1` to `u+1`. The set `Z = {Re φ > 4} ⊂ Σ` is disjoint from `Z + j`, `j ∈ ℤ \ 0`.
*Proof.* The leaf at `s` goes from `x(s)` to `y(s)`; `x` increases, `y` decreases, `y(0)-x(0) = 2-(v-u) > 1`, `y(K)-x(K) = v-u < 1`. Let `y(s*) = x(s*)+1`. The leaves `s ≤ s*` start on a segment of length `≤ 1` and end at distance `≥ 1`
from it, so `s* ≤ 3`. Let `D_s = {Re φ > s}`: connected, its frontier in `Σ` is the leaf `s`, and it touches ℝ in `(x(s),y(s))`. For `s ≥ s*` these intervals are disjoint from their translates. Suppose `D_{s*+1}` meets `D_{s*+1}+j`.
For `σ ∈ (s*,s*+1)` let `μ` be the leaf `σ`, translated by `j`. `D_σ + j` meets `D_{s*+1}` and does not contain it (look near ℝ), so `μ` meets `D_{s*+1}`. Both ends of `μ` are outside `D_{s*}`. So `μ` crosses `{s* < Re φ < s*+1}` twice and
has `|dφ|`-length `≥ 2` there. So these `μ`, a family of width 1, have width `≤ 1/4`. Contradiction. ∎

**Lemma 4 (series law without disjoint supports).** Let `Q` be an embedded rectangle, `W(Q) = K ≥ 1`, `Γ` a family, `𝒢` a family with `W(𝒢) ≥ (1-δ)K`, `δ < 1/4`. Suppose each `γ ∈ 𝒢` has a part `γ''` that joins the base of `Q` to its roof
in `Q` and starts at the base, and an earlier part, ending where `γ''` starts, that contains a `λ ∈ Γ`. Then `W(Γ) ≥ K/(100 δ)`.
*Proof.* Let `φ : Q → [0,K]×[0,1]`, `0 < h ≤ 1/2`, `O ⊂ Q` the points at `φ`-distance `< h` from the boundary of `[0,K]×[0,1]`; its `φ`-area is `≤ 2hK+2h ≤ 4hK`. Let `ρ_Γ` be admissible for `Γ` with area `A`. Put
`ρ = |dφ|` on `Q`, plus `h·ρ_Γ` on `O` and outside `Q`. On `γ''` the length is `≥ 1`. On the earlier part it is `≥ h`: if `λ` does not enter `Q \ O`, by `ρ_Γ`; if it does, the path goes from there to the base and crosses `O`.
So `(1-δ)K(1+h)² ≤ ∫ρ² ≤ K + 2h(4hK·A)^{1/2} + h²A`. Let `A = CK`. If `C ≥ 1/32` take `h = 1/(64C)`: `(1-δ)(1+h)² ≤ 1 + h/2 + h/64`, hence `(9/4)δ ≥ 1.48 h`, `C ≥ 1/(98δ)`. If `C < 1/32`, take `h = 1/2`: the same inequality gives `δ > 1/4`. ∎ [num]
**(S1)** [DL, (6.3)] uses the ordinary series law, for which `G_a` and `R^{(q)}` must have disjoint supports. The arcs before `R^{(q)}` can enter `R^{(q)}` and leave it; "trivial" in Def. 3.12 (II) does not exclude this. Lemma 4 loses only a constant. **The factor `C_δ ~ 1/δ` comes from this lemma and nowhere else.**

## 2. Combinatorics of the flower
All statements are about the ql germ; it is hybrid equivalent to `z²+c`, and all its cycles are repelling. `K_a` (`a ∈ ℤ/p`): the level 1 little Julia sets; they meet at `α`. `g₁ = f^p|K_a`; `α` is its β-fixed point, `a₀` its α-fixed point.
`Q_0, …, Q_{q-1} ⊂ K_a`: the level 2 little Julia sets (petals) at `a₀`; `Q_0` contains the critical point of `g₁`; `g₁(Q_j) = Q_{j+1}`. `B_a = ⋃Q_j` is the level 1 bush, `B_F = ⋃K_a`. In the same way `𝔅` = the cycle of the level 2 bushes. The one in `Q_0`,
`B' = ⋃Q'_i`, is a flower of `q'` level 3 petals at `α₂`, the α-fixed point of `g = f^{p_2}|Q_0`. The β-fixed point of `g` is `a₀`, and `-a₀` is its other preimage. Angles in `K_a`: `∂^c K_a = ℝ/ℤ`, `g₁` is doubling, `α` has angle 0.
**Sectors and limbs.** *(Added later, by the author of `DL-waves-check.md`; no second reader. Limbs were components of `K_a \ {x}` before; whether these are what one wants depends on local connectivity. Now they are cut out by rays.)*
`𝒦` = the filled Julia set of the germ, `O ⊃ 𝒦` a disk bounded by an equipotential. *Rays* are the external rays of the polynomial, carried to `O` by the hybrid conjugacy (for [Br]: the rays of `f_c` itself). In what follows `x` is always in the grand orbit of a touching point of some level (`α`, `a₀`, `α₂`, …). Such an `x` is repelling and preperiodic, finitely many rays
land there, at least two, and no critical orbit meets a ray or `x`. A *sector* at `x` is a region of `O` bounded by two rays that land at `x`. Its boundary meets `𝒦` only at `x`. Two sectors with different vertices `x, x'`, with `x` not in the second and `x'` not in the first, are disjoint: their rays do not meet.
A *limb* of `K_a` at `x` is `K_a ∩ σ`, if not empty, `σ` a sector at `x` between two neighbouring rays; the same for `Q_0`. It is open in `K_a`, its union with `x` is connected, and different limbs at `x` are disjoint. If `σ` contains no critical value, the components of `f^{-1}(σ)` are sectors between neighbouring rays, mapped injectively.

**(2.0) One little set.** *Let `S` be a little set of any level, or a component of `f^{-m}` of one, and let `V_S` be the set of the `x ∈ S` in the grand orbit of the β-fixed point of the little set. For each `x ∈ V_S` `S` is in one closed sector at `x` between neighbouring rays. Let `σ_S(x)` be the complement of this closed sector in `O`. Then the `σ_S(x)`, `x ∈ V_S`, are disjoint from `S` and from each other, and `𝒦 \ S ⊂ ⋃_x σ_S(x)`.* (Only for `V_S`: at `a₀ ∈ K_a` the rays cut `K_a` itself into `q` parts; `a₀` is the β-fixed point of the `Q_j`, not of `K_a`.)
*Proof.* (1) Let `S = K¹` be the one with the critical value, of period `P`, `g = f^P`. Let `S̄` be the closed sector of the two characteristic rays at `y`, `S̄' ⊂ S̄` the closed region of the four rays at `y` and `y'` (`g(y') = y`), so that `S̄ = S̄' ∪ L`, `L` a sector at `y'`; `g : S̄' → S̄` has degree 2, its critical value is in `K¹`, and `K¹` = the points of `𝒦` whose `g`-orbit stays in `S̄'`.
(In Lean: `Sec`, `Sec'`, `Lc`, `clos_dec`.) Let `z ∈ 𝒦 \ K¹`. If `z ∉ S̄`, it is in the sector `O \ S̄` at `y`. If not, let `k` be the first time with `g^k(z) ∉ S̄'`. Then `g^k(z) ∈ L`. Pull `L` back along the orbit in `S̄'`: no critical value is met, since its orbit never reaches `L`. So `z` is in a sector at a point `x`, `g^k(x) = y'`, whose orbit stays in `S̄'`; so `x ∈ K¹`. All points of
this sector reach `L`, so it is disjoint from `K¹`. No ray at `y` is in the interior of `S̄`, since the characteristic rays are neighbours; so none at `y'` is in the interior of `S̄'`, and near `x` the set `K¹` is in one sector between neighbouring rays.
(2) `S = f^i(K¹)`, `0 < i < P`: `f^i` is injective on `S̄'` *(W1: the regions `f^l(S̄')` are the pullbacks of `S̄` along the cycle; the degrees of the `P` steps multiply to 2, and the step with `0 ∈ f^{P-1}(S̄')` has degree 2, so all others have degree 1)*, and `f^i(S̄')` is bounded by four rays at two points of `S`; its complement is two sectors. Inside use (1).
(3) *Preimages.* Let (2.0) hold for `S`, and let `S̃` be a component of `f^{-1}(S)`, `z ∈ 𝒦 \ S̃`. If the critical value `v` is in `S`, then `S̃ = f^{-1}(S)`, `f(z)` is in some `σ_S(x) ∌ v`, and the two components of its preimage are sectors at the two preimages of `x`, both in `S̃`. If `v ∉ S`, then `v ∈ σ_S(x_v)` for one `x_v`. The preimage of the closed complement of `σ_S(x_v)` is two closed sectors `W ⊃ S̃` and `-W`,
at the two preimages of `x_v`. If `z ∉ W`, it is in the sector `O \ W`. If `z ∈ W`, then `f(z) ∉ S`, and `f` is injective on `W`; pull back `σ_S(x) ∋ f(z)`.
*Disjoint:* `x` and `x'` are in `S`, so neither is in the other sector. ∎

**(2.0′) A union of petals; one attaching point.** *Let `E` be a finite connected union of sets as in (2.0), any two of which, `S` and `S'`, meet at most in one point, which is in `V_S ∩ V_{S'}`. (So: a petal, a bush, a component of a preimage of a bush.) Let `E ⊂ A ⊂ 𝒦`. Then each component `Z` of `A \ E` is in a sector `σ` with vertex `e ∈ E` and `σ ∩ E = ∅`. The maximal sectors of this kind are disjoint, each of them defines exactly one prime end of `O \ E`, and different ones define different prime ends.*
**So each component of `A \ E` is attached to `E` at one point and at one prime end.** Below, "piece at `e`" is the part of `A` in the maximal sector.
*Proof.* *Existence, for `z ∈ 𝒦 \ E`.* Let `S₁ ⊂ E` be one of the sets, `z ∈ σ_{S₁}(y₁)`, and let `τ₁ ∋ z` be the sector between neighbouring rays at `y₁`. If `τ₁ ∩ E = ∅`, stop. If not, one of the sets, `S₂ ∋ y₁`, meets `τ₁`: the sets without `y₁` that meet `τ₁` are inside `τ₁`, and `E` is connected. As `y₁ ∈ V_{S₂}`, `S₂ ⊂ τ̄₁`. Let `z ∈ σ_{S₂}(y₂)`. Here `y₂ ≠ y₁`, because `τ̄₁ ⊃ S₂` contains `z`. As `y₁ ∈ S₂` is not in `σ_{S₂}(y₂)`,
this sector is in `τ₁`. It does not contain `S₂`, so it contains fewer of the sets than `τ₁`. Continue; the number of sets is finite.
*One sector for `Z`.* A maximal sector disjoint from `E` has only `e ∈ E` in common with `𝒦` on its boundary, and `Z` is connected and does not contain `e`.
*Disjoint.* For different vertices as in (2.0). For the same vertex join neighbouring sectors that are disjoint from `E`.
*Prime ends.* All arcs in `σ` that land at `e`, with its two boundary rays, define one prime end, since the region between them contains no point of `E`. *(W2)* Two maximal sectors with different vertices define different prime ends: two accesses that define the same prime end land at the same point (Lindelöf). If two maximal sectors at one vertex gave the same prime end, one of the regions between them would be disjoint from `E`, and they would not be maximal. ∎
In the universal cover of `D \ E` a lift of `Z` therefore has exactly one point of the boundary line in its closure. This is what "attached" means in Lemma 5.

**(2.0‴) The same for the trees (W5).** *(2.0′) holds also for `E = T₂` and `E = Υ` (defined below), though these are not finite unions; Lemma 5 is applied to them in Theorem B.* (Repair by the reader a05ce48083d866b65; the existence of maximal removed sectors is added by me, and has no reader.)
*Proof.* Let `T` be the tree and `z ∈ 𝒦 \ T`. *Claim: `z` lies in a sector with vertex in `T` that misses `T`.* First: every removed sector is contained in a maximal one, and this one has its vertex in `T`. The removed sectors that contain `z` are nested or have the same vertex by the argument in (2.0″). A removed limb contains no critical value of the iterates, and *(correction: this alone is not enough; what is needed is that no image before the one at `a₀` contains the critical point. True, since all these images miss `B_a`: `W4-blueprint.md`, section 3)* so an iterate of `g₁` (or `g`) maps it injectively to a limb at `a₀` (or `α₂`), and multiplies its angular width by a power of 2; so only finitely many removed sectors are wider than a given one, and there is a maximal one. Its vertex lies in no other removed sector, so it is in `T`.
If `z ∈ B_F \ T` (for `Υ`: `z ∈ T₂ \ Υ`), take the maximal removed sector at `z`. If `z ∉ B_F` (`z ∉ T₂`), let `σ ∋ z` be the sector of (2.0′) for `B_F` (of this lemma for `T₂`), with vertex `e`. If `e ∈ T`, take `σ`. If not, `e` lies in a maximal removed sector `σ'` with vertex `x' ∈ T`; as `x' ∉ σ`, `σ ⊂ σ'`; take `σ'`.
Two such sectors are disjoint or have the same vertex, because neither contains the vertex of the other. So there are no chains, and the proof of (2.0′) from "one sector for `Z`" on applies. ∎

**(2.0″) Removing limbs.** *Let `A` be a full continuum in `𝒦`, `σ_i` countably many sectors with vertices in `A`, and `A ∩ ⋂_i(O \ σ_i)` contain a point. Then `A \ ⋃σ_i` is a full continuum.*
*Proof.* Let `A₀` be a common point outside all `σ_i`. *(W3)* Replace overlapping sectors with the same vertex by their union, a sector outside of which `A₀` still lies (finitely many rays land there). Of two sectors with different vertices either one is redundant or they are disjoint: if the vertices are in each other's sector, the two cover `O`, against `A₀`. After the redundant sectors are removed, each vertex that is left lies outside all other sectors, so the sectors can be removed one after the other. For one sector: `A \ σ` is connected, since a relatively clopen part without the vertex would be clopen in `A`; and it is full, since `σ` meets the complement of `A`. A decreasing sequence of full continua has a full continuum as intersection. ∎

**(2.1)** *`α` is in the sector at `a₀` that contains `Q_0 \ a₀`.* Every other sector between neighbouring rays at `a₀` is mapped, near `K_a`, injectively onto the next one; one that contained the fixed point `α` would meet the next one. They are disjoint, as `q ≥ 2`. ∎
**(2.2) The chain.** Let `H` be the inverse branch of `g₁` from the limb at `a₀` with `α` to the limb at `-a₀` with `α`. `P_t := H^t(Q_0)`, `w_t := H^t(-a₀)`. Then `P_0 = Q_0`, `P_t ∩ P_{t+1} = {w_t}`, `P_t → α`, `g₁^t(P_t) = Q_0`, `g₁^{t+i}(P_t) = Q_{i mod q}`.
**(2.3)** *The limb at `w_t` with `α` contains the angles `|θ| < 2^{-t-q-1}`.* For `t = 0` it is minus the limb at `a₀` that contains the angle `1/2`; the ends of this one have the form `k/(2^q-1)`, at distance `≥ 1/(2(2^q-1))` from `1/2`. `H` halves angles. ∎ [num: all `r/q`, `q ≤ 10`]

**First tree.** `T₂` = the points of `B_F` that are in no limb `L` of a `K_a` at a point of the grand orbit of `a₀` with `L ∩ (B_a ∪ {α}) = ∅`.
**(2.4)** *`T₂` is a full continuum, `f(T₂) ⊂ T₂`, and `T₂` contains `α`, all `B_a` and all `P_t`.* Limbs are cut out by sectors that do not contain `α`, so `T₂` is a full continuum by (2.0″). (A limb of `K_a` that does not contain `α` is open in `B_F`: the other `K_{a'}` are attached at `α`.) Suppose `z ∈ B_F`, `f(z) ∈ L`, `L` removed. `L` contains no critical value (it is in a bush) and not `α`.
So the component `L' ∋ z` of `f^{-1}(L)` is a limb, and `L'` meets neither `α` nor a bush, because these are forward invariant. So `z ∉ T₂`. ∎
*`P_t ⊂ T₂` (W4).* Let `L = K_a ∩ σ` be a removed limb at `x`, and suppose that it meets `P_t`. `A := ⋃_s P_s ∪ {α}` is a continuum with `Q_0`, `α` outside `σ`. As `σ` touches `𝒦` only at `x`, `x ∈ A`, so `x ∈ P_s` for some `s`. If `P_t ∌ x`, then `P_t ⊂ σ`, and `σ` contains the whole component of `A \ {x}` with `P_t`. If `P_t ∋ x`, then `P_t \ {x} ⊂ σ` by (2.0) for `P_t`, since `x` is in the grand orbit of its β-fixed point; `P_t ≠ Q_0`, and `σ` contains the component of `A \ {x}` behind one of `w_{t-1}, w_t`, namely behind one that is not `x`. In both cases this component contains `Q_0 \ {x}` or `α`, a contradiction. ∎
**Thin part of `Q_0`.** `t₀` = the points of `Q_0` in no limb `L` of `Q_0` at a point of the grand orbit of `α₂` under `g` with `L ∩ (B' ∪ {a₀, -a₀}) = ∅`. As before `g(t₀) ⊂ t₀`.
**Second tree.** Fix `a`. `Υ` = the `z ∈ T₂` such that `g^k(z) ∈ Q_0` implies `g^k(z) ∈ t₀`, for all `k ≥ 0`, `g = f^{p_2}`. *The removed sets are `T₂ ∩` sectors:* let `L = Q_0 ∩ σ` be a removed limb, `σ` a sector at `x ∈ Q_0`. By (2.0′) the rest of `T₂` is in sectors at `±a₀` that miss `Q_0`; as `±a₀ ∉ σ`, they are disjoint from `σ`. So `T₂ ∩ σ = L`. It contains no point of `𝔅` (`𝔅 ∩ Q_0 = B'`), so no critical value of an iterate of `g`, and `g^{-k}(σ)` consists of sectors. None contains `α`. So by (2.0″) `Υ` is a full continuum,
`f^{p_2}(Υ) ⊂ Υ`, `𝔅 ⊂ Υ ⊂ T₂ ⊂ B_F`. **(2.5)** *`P_t` is thin (`P_t ∩ Υ` is a copy of `t₀`) if `q | t`, and `P_t ⊂ Υ` if not.* By (2.2). As `q ≥ 2`, **both neighbors of a thin `P_t` are fat.**

**(2.6) Attaching points.** A level 2 petal `Q ⊂ B_a` meets the rest of `T₂` only at `a₀`, and for `Q = Q_0` also at `-a₀`. In a coordinate of `∂^c Q = ℝ/ℤ` in which `f^{p_2}` is doubling these are `{0}` or `{0, 1/2}`. For the level 3 petals `Q'_i ⊂ Q_0`, `Υ` and
`f^{p_3}`: again `{0}` or `{0,1/2}`; `1/2` occurs on `Q'_0`, at `-α₂`, on the way to `a₀`, and on `Q'_{q'-1}`, at the point `u` with `g(u) = -α₂`, on the way to `-a₀`.
*Proof.* A limb at a petal that is kept contains another petal, or `a₀`, or `-a₀`. The other petals are at angle 0. By (2.1) for `g`, `a₀` is in the limb of `Q'_0` at `α₂`, behind `-α₂`. The limb at `α₂` with `-a₀` is minus the limb at `-α₂` with `a₀`;
its first petal is `-P'_1`, and `g(-P'_1) = g(P'_1) = Q'_0`, so it is `Q'_{q'-1}`. The next one is attached at `-w'_1`, and `g(-w'_1) = w'_0 = -α₂`. ∎
**(2.7)** *`a₀` and `-a₀` are attached to `g^{-k}(B') ∩ Q_0`, `k ≥ 0`, at different points.* For `k = 0` by the proof of (2.6). For larger `k`, `E = g^{-k}(B') ∩ Q_0` is connected, contains `B'` and not `±a₀`. Let `σ₊ ∋ a₀`, `σ₋ ∋ -a₀` be the maximal sectors for `B'` in (2.0′); they are disjoint, by `k = 0`. If one sector `σ` with vertex `e ∈ E`, `σ ∩ E = ∅`, contained both `±a₀`, then `σ ∩ B' = ∅`, the vertices of `σ_±` are in `B' ⊂ E`, so not in `σ`, and `σ` would be in `σ₊` and in `σ₋`. ∎

*Sides.* Let `Q ⊂ T` be a petal as in (2.6). A side of `Q` in `T` is a component `I` of `∂^c Q` minus the attaching points: `(0,1)`, `(0,1/2)` or `(1/2,1)`. It is also an open interval of `∂^c T`. It is not all of `∂^c T` but one point: `T \ Q` has more than one point and is attached at `Q`, so its prime ends fill an interval.
**(2.8)** *`x ↦ 4x` maps two different intervals `X_a, X_b ⊂ I`, whose ends are 4-preimages of attaching points, onto `I`:* `(0,1/4), (1/4,1/2)`; `(0,1/8), (1/4,3/8)`; `(5/8,3/4), (7/8,1)`. [num]

## 3. The crossing lemma
`f^m : U^m → V` has degree `2^m`; `T^{(m)} := f^{-m}(T)`. If the critical values of `f^m` are in `T`, `f^m : U^m \ T^{(m)} → V \ T` is a covering of annuli, so `U^m \ T^{(m)} = Σ/2^mℤ` with the same `Σ`. They are in `𝔅`, so this holds for `T₂` and `Υ`.

**Lemma 5.** Let `E ⊂ T*` be full continua in a disk `D`, `X ⊂ ∂^c E` an open interval to which nothing of `T*` is attached; so `X ⊂ ∂^c T*`. Let `λ` be a path in `D \ E` whose ends are in `T*` or are prime ends of `E`. In the universal cover of `D \ E` let a lift `λ̃` have
its ends on different sides of a lift `X̃`, where a point of `T* \ E` lies on the side on which its component is attached. Then a component of `λ \ T*` is an arc over `X` in `D \ T*`.
*Proof.* Let `τ` be an arc in `D \ T*` from a point of `X` to `∂D`, `τ̃` its lift at `X̃`. It cuts the universal cover into a left and a right half. The lift of `T* \ E` does not meet `τ̃`; let `L`, `R` be its parts in the two halves, each with the boundary line on its side of `τ̃`.
`L` and `R` are closed. Suppose each component of `λ̃ \ (L ∪ R)` has both ends in `L` or both in `R`. Let `A_L` be the times in `L` or in a component with ends in `L`; `A_R` in the same way. They cover `[0,1]` and are disjoint. `A_L` is closed: if `t_i → t`, `t_i ∈ A_L`, and `t` is in no component,
then the `t_i` are in `L` or in components with an end between `t_i` and `t`, so `λ̃(t) ∈ L`. The same for `A_R`. As `[0,1]` is connected, one is empty, a contradiction. So a component has one end in `L` and one in `R`. As `τ` is an arc of `D \ T*` from `X` to `∂D`, this is an arc over `X`. ∎

It is used four times: `(E,T*) = (T, T^{(N)})` (Wave Lemma), `(P_t, T₂^{(m)})` and `(E_q, Υ^{(m)})` (no spiraling), `(B_a, T₂^{(p)})` (spiraling). It contains no homotopy and no minimal position.
*Standard form:* if `λ` avoids `E` and its ends are in components of `T* \ E` attached at different points of `E`, choose one `X` in each of the two arcs of `∂^c E` between these points. Then `λ` contains an arc over one of the two `X`.

## 4. The Wave Lemma
Let `T = T₂`, `Q` a level 2 petal in some `B_a`, `N = 2p_2`; or `T = Υ`, `Q = Q'_i ⊂ Q_0`, `N = 2p_3`. Then `f^N(T) ⊂ T`, `f^N(Q) = Q`, and `f^N` is `x ↦ 4x` on `∂^c Q`. Let `I` be a side of `Q` in `T`.

**Theorem B.** `ω(I) ≤ 2^{N+1} W(V \ T) + 24N + 52`, and `W(V \ T) ≤ W•(F)`.
*Proof.* The second part is (W1), as `T ⊂ B_F`. Let `K = ω(I) ≥ 5`. Let `𝒩` be the family of the leaves `s > 4` of `Q_I`, projected to `V \ T`. By Lemma 3 they are simple and `W(𝒩) = K - 4`.
Lift `γ ∈ 𝒩` by `ι^N : U^N → V`, starting at its left end; `ι^N` is injective near `T`, and `(ι^N)^{-1}(T) = T`, because `B_F` is ι-proper. The maximal lift `γ'` tends to `∂U^N` or ends at `T`.
*Vertical part.* By (W3) and (W1) the `γ` of the first kind have width `≤ W(U^N \ T) ≤ W(U^N \ T^{(N)}) = 2^N W(V \ T)`.
*Horizontal part.* `γ'` is a simple path in `U^N \ T` over `I`. `T^{(N)} ⊃ T` is attached to `Q` exactly at the 4-preimages of the attaching points. Let `X_a, X_b ⊂ I` be as in (2.8). By Lemma 5 with `E = T`, `T* = T^{(N)}`, `γ'` contains arcs `κ_a` over `X_a` and `κ_b` over `X_b` in `U^N \ T^{(N)} = Σ/2^Nℤ`; perhaps `κ_a = κ_b`.
`f^N` maps `X_a`, `X_b` onto `I`, so their lifts are `Ĩ + j_a`, `Ĩ + j_b`, `j_a ≢ j_b mod 2^N`. Call `κ_a` *bad* if its ends are not in the two sides of `Q_I + j_a`, or if one of them has coordinate `Re φ ≤ 5`. By Lemma 2 the first kind has width `≤ 6N`; it contains the arcs with `κ_a = κ_b`
and those with an end over `f^{-N}(I)`. The second kind has width `≤ 6 + 6`: take `|dφ|` on `{Re φ ≤ 6}`. So the `γ` with a bad arc have width `≤ 2(6N + 12)`. If neither is bad, let `ρ_a` be `|dφ|` on `Z_a = Z + j_a`, `Z` from Lemma 3. A path in `Q_I` from the base to the roof
whose ends have `Re φ ≥ 5` has length `≥ 1` in `{Re φ > 4}`: either it stays there, or it leaves through `Re φ = 4`. By Lemma 3 `Z_a` and `Z_b` embed in `Σ/2^Nℤ` and are disjoint there. So `(ρ_a + ρ_b)/2` is admissible, with area `(K-4)/2`.
Together `K - 4 ≤ 2^N W(V \ T) + 12N + 24 + (K-4)/2`. ∎
**(S6)** [DL] passes to a wave of width `4K/3`, iterates "eventually to the contradiction", takes `n ≤ M³` without proof, and treats preperiodic sets separately. Here `K` is compared with itself, `N` is explicit, and preperiodic sets come from Lemma 2:

**Corollary 6.** Let `X` be a side of a component of `f^{-m}(Q)` in `T^{(m)}`, `T ⊂ T^{(m)}`, `f^m(X) = I`. Simple arcs over `X` in `U^m \ T^{(m)}` have width `≤ ω(I) + 6m`. ∎

**The two objections in ClaimA-proof.md, section 3.** (i) Degree `2^m` on `ℂ \ f^{-m}(T)`, not 4: this is the term `6N`, and `N` is bounded here. (ii) The ends of `γ_a` may lie on another component of `f^{-m}(Q)`: `Q_I` allows all ends outside `I` in one turn, also ends on other petals or on the other side of `Q`; ends over `I` in another turn are far arcs.
**(S2)** [DL, 5] needs finitely many sides and names `T = B_F^{(m)}` as the relevant example. For satellite `F` and obstacles of level 2 or 3 this `T` has infinitely many: limbs are attached to `Q'_i` at the dense set of preimages of `α₂`. A thinner invariant tree is needed; `Υ` is my choice.
**(S4)** Section 6 of [DL] applies the lemma to sides of level 2 *bushes*, but the lemma is about little Julia sets that `f^n` maps onto themselves. An arc over a side of the bush is over a side of a level 3 petal in it, and for petals the proof works.

## 5. Nontrivial paths at level 2
Let `𝔅_G` be the cycle of level `n+2` bushes in the plane of `G`, `B_0 ∋ 0` one of them, `w_* := W•(R^{n+2•}(G))`, the width of the annulus `𝔸_0` = covering of `V_G \ 𝔅_G` for `∂B_0`. A proper path is trivial if it can be deformed, with ends sliding, into the boundary.
**Lemma 7.** (a) The nontrivial proper paths in `V_G \ 𝔅_G` that start at a given `B_j ⊂ 𝔅_G` have width `≤ w_*`. (b) The nontrivial proper paths in `V \ 𝔅` that join a given bush of `𝔅` to `𝔅` have width `≤ w_*`.
*Proof.* (a) For `j = 0` a lift to `𝔸_0` joins the two boundary circles; use (W3). In general let `i ≥ 0` be minimal with `f^i(B_j) = B_0`. Lift `γ` by `ι^i` to `γ' ⊂ U^i`; it is nontrivial or tends to `∂U^i`. The component `B̂ ⊃ B_j` of `f^{-i}(𝔅_G)` contains no other bush of `𝔅_G`.
In the covering of `U^i \ 𝔅_G` for `∂B_j`, with `B_j` filled in, the lift of `γ'` ends at the outer circle. The part after its last exit from the lift of `B̂`, up to the next point over `f^{-i}(𝔅_G)`, is a nontrivial path in `U^i \ f^{-i}(𝔅_G)` that starts at `B̂`. The covering annulus for `∂B̂` covers `𝔸_0` with degree
`deg(f^i|∂B̂) = 1`, since `B_j, …, f^{i-1}(B_j)` do not contain the critical point. (b) `V \ B_F` is the covering annulus of `V_G \ B_G^{[n]}` for `∂B^{[n]}_0`. With the identity on `B_F` this is a holomorphic immersion `ρ : V → V_G`, and `ρ^{-1}(𝔅_G) = 𝔅`, because `𝔅_G ⊂ B_G^{[n]}`. `V` retracts to a neighborhood of `B_F` on which `ρ` is
injective, so `ρ_*` is injective on `π_1(V \ 𝔅)`, and nontrivial paths remain nontrivial. Use (W3) and (a). ∎
**(S8)** [DL, Lemma 3.10] says "lifts univalently"; the index `j` and the nontriviality under `ρ` are not mentioned. Vertical curves do not occur here.

## 6. What is needed of the rectangle
`B_a^{(s)}` := the component of `f^{-sp}(⋃B_i)` that contains `B_a`; it is in `K_a`. `Π` := the geodesic continuum from `B_a` through `α` to `B_{a+1}`. `s₀` := the least multiple of `q` that is `≥ 3q+5`; so `s₀ ≤ 4q+4` and `s₀ ≤ 10q`. [num]
* **(H1)** `R` is a rectangle in `V \ ⋃B_i`, embedded, with base on `∂B_a`, roof on `∂B_{a+1}`, `W(R) = K`; its leaves are homotopic, with ends sliding, into every neighborhood of `Π`.
* **(H2)** `𝒢` is a family of leaves of `R`, `W(𝒢) ≥ (1-δ)K`.
* **(H3)** For `s ∈ {1, s₀}` each `γ ∈ 𝒢` has a full lift `γ^s ⊂ U^{sp}` under `ι^{sp}`, from `B_a` to `B_{a+1}`.
* **(H4)** For these `s`, `γ^s` is `α_a # γ'' # α_{a+1}`: `γ''` joins base and roof of `R^{(s)}` in `R^{(s)}`, the periodic lift of `R` under `f^{sp}`; every component of `α_a \ B_a^{(s)}` is trivial in `U^{sp} \ f^{-sp}(⋃B_i)`, and the same for `α_{a+1}` and `B_{a+1}^{(s)}`.

Only `s = 1` and `s = s₀` are used, not all `s ≤ 10b`. `f^{sp} : R^{(s)} → R` is conformal, so `W(R^{(s)}) = K`. By (W3) `W({γ^s}) ≥ (1-δ)K`.

**Position of the base.** Let ℝ cover `∂^c B_a` in the universal cover of `V \ ⋃B_i`; the integers are the lifts of the access at `-a₀`, where `Π` leaves `B_a`. The lift of `Π` at `0` ends at a component `J̃` of the boundary over `∂B_{a+1}`. The lift of `R` with roof on `J̃` has its base in an interval `[x₁,x₂]`. Only the order and the integers matter here.
**(6.1)** `x₂ ≤ x₁ + 1`: else the leaf at `x₁`, translated by 1, starts left of `x₂` and ends on `J̃+1`, right of `J̃`, so it crosses the leaf at `x₂`. This is [DL, (A)].
The same for `B_a^{(s)}` with the coordinate `c_s`, the pullback under `f^{sp}`: the circle `∂^c B_a^{(s)}` has length `2^s`, `c_s = 0` is the access at `w_s`, and `c_s = i` belongs to the angle `i/2^s` of `K_a`. The lift of `R^{(s)}` with roof over `J̃` has its base in `c_s ∈ [x₁,x₂]`.
**(6.2)** *Let `γ ∈ 𝒢` start at `x ∈ [x₁,x₂]`, and let `y` be the point where `γ''` starts. In the lift, `y` is on the lift of `B_a^{(s)}` attached to the same line, and `c_s(y) ∈ [x₁,x₂]`.* By (H4) the lift of `α_a` can be deformed into the lift of `B_a^{(s)}`, and the lift of `γ''` ends over `J̃`. ∎
**(6.3) From integers to all values between them.** *(Added later, no second reader.) Let `s = s₀`, `w = w_{2q+1}`, `σ_w` the sector at `w` that contains `α`. If `c_s(y) ∈ [-6,6]` (modulo `2^s`), then `y ∈ σ_w ∪ {w}`.*
*Proof.* `E := B_a^{(s)}` contains `P_0, …, P_s`, so `w ∈ E`. For `i ∈ ℤ/2^s` the prime end `c_s = i` belongs to a point `z_i ∈ E`, `g₁^s(z_i) = -a₀`, and to a sector `τ_i` at `z_i`, `τ_i ∩ E = ∅`, that contains the angle `i/2^s` of `K_a`.
(1) *If the angle `i/2^s` is in `σ_w`, then `z_i ∈ σ_w`.* First `z_i ≠ w`, since `g₁^s(w) = a₀`. Suppose `z_i ∉ σ_w`. Also `w ∉ τ_i`, as `w ∈ E`. So `σ_w` and `τ_i` are disjoint; but both contain the ray with this angle, or its end. Contradiction.
(2) *If the angle is not in the closure of `σ_w`, then `z_i ∉ σ_w`.* If `z_i ∈ σ_w`, the rays at `w` do not meet `τ_i` (`w ∉ τ_i`), so `τ_i ⊂ σ_w`.
(3) The prime ends of `E` that are reached through `σ_w` form one open interval `J` of the circle `∂^c E`: its ends are the prime ends of the two boundary rays of `σ_w`. By (2.3) and (1) `J` contains the integers `-6, …, 6`. The angle `1/2` is not in the closure of `σ_w`, because `H` halves angles; so by (2) `J` does not contain `2^{s-1}`. The complement of `J` is an interval that contains `2^{s-1}` and none of `-6, …, 6`; so it is in `(6, 2^s-6)`,
and `J ⊃ [-6,6]`. So `γ''` leaves `y` through `σ_w`, and `y` is in the closure of `σ_w`. ∎ [num: the angles in (1)-(3), `q ≤ 7`]

This replaces [DL, (B)] and Remark 6.2 **(S9)**: no mapping class group, no minimal position; `2^{-s}c_s` is the number of turns.

## 7. Proof of Theorem A
`α_a` is a simple path that starts at `B_a`. Its end `y` is in `B_a^{(s)} ⊂ f^{-sp}(T₂)`. Let `M := max(W•(F), w_*)`, and let `ω₂`, `ω₃` be the largest `ω(I)` in Theorem B for `T₂` and for `Υ`. As `p_2 ≤ b²`, `p_3 ≤ b³`: `ω₂ ≤ 2^{2b²+1}M + 48b² + 52`, `ω₃ ≤ 2^{2b³+1}M + 48b³ + 52`.
Case 1: `[x₁,x₂] ⊂ [-6,6]`. Case 2: not; then by (6.1) `x₁ ≥ 5` or `x₂ ≤ -5`. **(S10)** [DL] has the cases "`t_a ≤ 4` for all `γ`" and "`t_a ≥ 4` for all `γ`". They cover everything because of (A); the text does not say so. No gap.

**Case 2 (spiraling), `s = 1`.** Say `x₁ ≥ 5`. Let `X` be a side of `Q_0` in `T₂^{(p)}`; `f^p(X)` is a side of a level 2 petal in `T₂`. Put `k = ⌈(x+1)/2⌉`. The access at `w_1` in this turn, `c_1 = 2k`, is on the piece attached at the integer `k`; as `c_1(y) ≤ x+1 ≤ 2k`, `y` is attached at a point `≤ k`. And `x ≥ k+1`, because `x ≥ 5`.
So the lift of `X` in `(k,k+1)` is between `y` and `x`. Lemma 5 with `E = B_a`, `T* = T₂^{(p)}`: `α_a` contains a simple arc over `X`. By Corollary 6 and Lemma 4 with `Q = R^{(1)}`, `K/(100δ) ≤ ω₂ + 6b`. So here the first alternative `W•(F) ≥ C_δK` holds.

**Case 1 (no spiraling), `s = s₀`, `m = s₀p ≤ 4b²+4b`.** The angle of `y` is in `[-6/2^{s₀}, 6/2^{s₀}]`, and `6/2^{s₀} < 2^{-(2q+1)-q-1}`. By (6.3) **`y` is in the limb of `K_a` at `w_{2q+1}` with `α`, or `y = w_{2q+1}`**, for all `γ ∈ 𝒢`. (In the second case `α_a` hits `P_{2q+1}`; in step 1 this is the first alternative for `t = 2q+1`, and for the smaller `t` nothing changes.)
*Step 1: fat obstacles.* Let `t ∈ {q-1, q+1, 2q-1, 2q+1}`. `P_t` is a component of the preimage under `f^m` of a level 2 petal. In `T₂^{(m)}`, `B_a` belongs to the piece attached to `P_t` at `w_{t-1}`, and `y` to the piece at `w_t`. By Lemma 5, standard form, `α_a` hits `P_t` or contains a simple arc over one of two sides `X_t^±` of `P_t` in `T₂^{(m)}`.
*Step 2: thin obstacles.* Suppose `α_a` hits these four `P_t`. As `q | s₀`, `p_2 | m` and `Υ ⊂ Υ^{(m)}`. Let `E_q ⊂ P_q`, `E_{2q} ⊂ P_{2q}` be the components of `f^{-m}(𝔅)`: `f^m(P_q) = Q_0`, and `E_q` is a copy of some `g^{-k}(B') ∩ Q_0`. By (2.0′), with `A = Υ^{(m)}`, each component of `Υ^{(m)} \ E_q` is attached to `E_q` at one point and one prime end. By (2.7) the components with `w_{q-1}` and with `w_q` are attached at different ones. `P_{q-1} ⊂ Υ^{(m)}` is connected and does not meet `E_q`, since `P_{q-1} ∩ P_q = {w_{q-1}}`; so it is in the first one, and `P_{q+1}` in the second. The part of `α_a` between
a point of `P_{q-1}` and a point of `P_{q+1}` has both ends in `Υ ⊂ Υ^{(m)}` by (2.5), in the pieces of `w_{q-1}` and `w_q`. So it hits `E_q` or contains a simple arc over one of two sides of level 3 petals in `E_q`. The same for `E_{2q}`, with `P_{2q-1}` and `P_{2q+1}`.
*Step 3: crossing.* Suppose `α_a` hits `E_q` and `E_{2q}`. The part from the last point on one of them to the next point on another component of `f^{-m}(𝔅)` is a nontrivial path of `U^m \ f^{-m}(𝔅)`. `f^m` is a covering onto `V \ 𝔅`, so the image is nontrivial and joins a bush of `𝔅` to `𝔅`. By (W4) and Lemma 7 these paths have width `≤ 2·2^m w_*`.
*Sum.* Lemma 4 with `Γ` = all arcs of steps 1-3, `Q = R^{(s₀)}`: `K/(100δ) ≤ 8(ω₂+6m) + 4(ω₃+6m) + 2^{m+1} w_*`.

**Constants.** `S := 8·2^{2b²+1} + 4·2^{2b³+1} + 2^{4b²+4b+1} ≤ 2^{5b³}` and `100 ≤ 2^{b³}` for `b ≥ 2`. The additive terms `8(48b²+52+6m) + 4(48b³+52+6m)` are `< S` (for `b = 2`: `5424 < 2^{25}`). So in both cases `M ≥ 2^{-6b³}K/δ - 1 ≥ C_δ K`, as `K ≥ 1`. ∎

**(S3)** This is the main point that [DL] does not mention. The arcs of a wave must end on the tree. The ends of `α_a` are arbitrary points of level 2 petals. With the thin tree alone they can lie in removed limbs, and then the first and the last arc are not arcs of the Wave Lemma. With the fat tree alone
an arc can pass through `P_q` beside the bush `E_q`, and nothing follows. Step 1 uses the fat tree, where the ends are on `T₂^{(m)}`. It forces `α_a` to hit fat petals on both sides of a thin one, and these hits are the ends for step 2. For this the tree must be thin only in every `q`-th petal of the chain; so `Υ` is invariant under `f^{p_2}`, not under `f`.
**(S7)** That the base of `R^{(q)}` is behind the obstacles is stated in [DL] from (B); the proof is (2.3) with (6.2). The continua `ℓ₁, ℓ₂` of [DL, Lemma 2.1] are not used.

**Test: period doubling** (`p = q = q' = 2`). `K_a` real, `Q_0 = [a₀, -a₀]`, then `P_1, P_2, …` in a row up to `α`. `s₀ = 12`, `m = 24`. Fat obstacles `P_1, P_3, P_5`, thin ones `P_2, P_4`, crossing between the bushes in `P_2` and `P_4`. `y` is behind `P_5`: its angle is `≤ 6/2^{12}`, the limb at `w_5` has all angles `< 2^{-8}`.
Each `Q'_i` has two sides in `Υ`. The first two alternatives of steps 1, 2 give `W•(F)`, step 3 gives `W•(R^{2•}F)`. I see no way to exclude the wave alternatives, and none is claimed.

## 8. Interfaces
**From section 4 of [DL] (Theorem 4.1, case (S)).** For each `δ`, a rectangle with (H1)-(H4) in the plane of `F_{n-1}`, `W(R) ≥ K/20`, if `W•(F_n) = K` is large and `W•(F) < 2K`. Less than Def. 3.12 is enough: two values of `s`; a family `𝒢` instead of a lamination; in (H1) the class of `Π`, which is [DL, Lemma 2.3].
That `R` is embedded with simple leaves is used in (6.1) and Lemma 2 only. The rectangle in section 6 of ClaimA-proof.md (conditional there on its hypothesis (W)) is of this kind: its return time `P_n` is `p` here.
**To section 7.** If `F_{n-1} = R^{(n-1)•}(G)` has such an `R` of width `≥ K/20 ≥ 1`, then `W•(F_{n-1}) ≥ C_δK/20` or `W•(R^{(n+1)•}(G)) ≥ C_δK/20`, uniformly in `n` and `G`, and `C_δ → ∞` as `δ → 0`. To beat the growth `Δ^n` of [DL, Prop. 2.7] one can take `δ = 2^{-7b³}/(40Δ)`.
**Class of maps.** `G` must be allowed to be a ψ•-ql map, not only a polynomial. (3.21) of [DL] compares `R^{n₁•}R^{n₂•}` with `R^{(n₁+n₂)•}` in one direction only, and section 7 works with the base `G = (R^{n•})^{m-1}(F)`. The restriction to polynomials enters through the germ only. All constants are for the plane of `F`, where the periods are `≤ b, b², b³`.
**For (7.2) of [DL]** (`K_0` in place of `B_{a+1}`, `a ≠ 0`): the proof uses of `B_{a+1}` only the component `J̃` in (6.1), (6.2), and of the curves only the part `α_a`. So it should apply; I did not write out (H1)-(H4) for that case.

## 9. Where [DL] is silent, and what is here
| | place in [DL] | what is missing | here |
|---|---|---|---|
| S1 | (6.3) | disjoint supports in the series law | Lemma 4 |
| S2 | 5, "relevant example `T = B_F^{(m)}`" | the sides are not finitely many for the obstacles used in 6.1.2 | trees `T₂`, `Υ`, (2.4)-(2.6) |
| S3 | end of 6.1.2 | the ends of the first and last arc are not on the tree | steps 1, 2 in section 7 |
| S4 | end of 6.1.2 | waves over bushes instead of little Julia sets | level 3 petals |
| S5 | Lemma 5.2 | shift argument, cited from another preprint | Lemmas 1, 2 |
| S6 | proof of Lemma 5.1 | choice of `n`, the iteration, injectivity after push-forward | Lemma 3, (2.8), Theorem B |
| S7 | 6.1.2 | position of the base of `R^{(q)}` | (2.3), (6.2) |
| S8 | Lemma 3.10, (6.2) | index of the bush, nontriviality | Lemma 7 |
| S9 | 6.1.1 | spiraling numbers are defined by minimal position with a continuum | coordinate `c_s` |
| S10 | 6.1.2, 6.1.3 | why the two cases cover all rectangles (it follows from (A)) | (6.1), cases of section 7 |

S2 and S3 are gaps in the argument as it is written there; I do not claim that the authors have no other way to fill them. The others are omitted details.

## 10. Comparison with Lean
* Widths. I found no general `W(Γ)` in the library. It has the extremal metric of a ring (`exists_ring_metric`, `MLC/Surface.lean`), length-area arguments (`MLC/CanonC.lean`), and the width of a pair of ideal intervals, `wid h a b` (`MLC/CanonH.lean`). Section 1 needs (W1)-(W4) for families of paths.
  All upper bounds here are given by explicit metrics. Lower bounds are used for leaves of rectangles only (`W(𝒩)`, `W(𝒢)`).
* `Q_I`: the uniformization of a pair of intervals is in the package `Canon*` (`QuadMap`). Lemma 3 is of the kind of `MLC/CanonC.lean`, `MLC/CanonD.lean` ("length-area and crossing", "the canonical rectangles"), for one interval and its translates. `Canonical.canonicalComplete` (constant 53) is a tool for Theorem 4.1, not for this note.
* Annular covers: `Height.AnnularCover`, `Canon.OuterCover` give the strip `Σ` for `U \ 𝒦`. For ψ•-ql maps `V` is an abstract disk; after uniformization it is a subset of ℂ, but `ι` is then not an inclusion. The library works with inclusions `U_n ⊂ U` (`MLC/Surface.lean`, header). This is the largest mismatch.
* Lemma 5 needs prime ends as points of ℝ over the strip, one arc `τ`, and the connectedness of `[0,1]`. No Jordan curve theorem, no homotopy.
* Section 2 needs limbs, angles and petals for a satellite tower. Tuning and rays are present for polynomials; the trees `T₂`, `Υ` and (2.6) are new.
* Levels and degrees: `Surf.level`, `Surf.card_fiber` are for a double cover of the plane and disjoint sets in one cycle. The bushes of one level are disjoint, but the class of maps is different.
I read headers and signatures of these files, not the proofs.

## 11. Sizes, all [guess]
Section 1: 1500-3000 lines. Section 2: 2500-5000. Section 3: 500-1000. Section 4: 800-1500. Section 5: 1000-2000. Sections 6, 7: 1500-3000. Together 8-15 thousand, without the definition of ψ•-ql maps and their renormalization, and without Theorem 4.1. This is not less than the 6-15 thousand of the assessment.

## 12. Not checked
* Theorem 4.1 of [DL], and whether its proof gives (H1)-(H4). In [DL] its constants depend on `n`, but `n` is fixed there, so this is enough for section 7.
* Nobody else has read sections 1-7. I would check first: (2.6); the invariance of `Υ`; step 2 of section 7; Lemma 3; Lemma 7 (b).
* Used without proof: standard facts on prime ends (arcs that land at a full continuum define prime ends, lifts to the strip have limits, accesses are dense), external angles of the ql germ, the density in `J` of the points where limbs are attached (only for the remark S2), and [DL, Lemma 3.6] (`B_F` is ι-proper for the restrictions).
* **Added later; read in `Second-readings.md`, whose repairs W1-W5 are entered (W5 = (2.0‴)):** (2.0), (2.0′), (2.0″), the new proofs of (2.4), (2.7) and of the connectedness of `Υ`, (6.3), and the lines in Case 1 and step 2 that use them. They answer two doubts of a reader: that a component of `Υ^{(m)} \ E_q` is attached at one point only, and that `c_s(y) ∈ [-6,6]` puts `y` behind `w_{2q+1}` also between the integers. (Sections 1-7 without these have been read: `DL-waves-check.md`.)
* The scripts checked (2.3), the bound for `s₀`, (2.8), and the constant of Lemma 4 for five values of `δ`; nothing else.

## 13. The rectangle in the plane of the polynomial
See `DL-bridge.md`. If the rectangle lies in the plane of the polynomial, between flowers of level `n`, it need not lift to the plane of `F_{n-1}`. Theorem A still holds, as `max(w_{n-1}, w_{n+1}) ≥ C_δ K`: only `α_a` is lifted, and the `α_a` that do not lift count for `w_{n-1}`. There `F_{n-1}` is an annular cover, and no iterated ψ•-renormalization is needed.

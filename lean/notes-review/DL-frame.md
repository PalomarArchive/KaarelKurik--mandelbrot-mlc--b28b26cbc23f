# The frame of [DL, Theorem A] for satellite polynomials of bounded type

[DL] = Dudko–Lyubich, arXiv:2309.02107v3. **[source]** = read in [DL]. Everything else is my argument on paper: read by nobody else, nothing in Lean. The one machine check is a random test of the letter count in 3.4.

`E_b` = parameters `c ∈ M` that are infinitely renormalizable, all levels satellite, relative periods `≤ b` (the hypothesis of `Bounds b`, `PartB-proof.md` 1.1).

## 0. Result

| | statement | status |
|---|---|---|
| (1) | `w_n ≤ 2πΔⁿ`, `Δ = Δ(b)`, for all `c ∈ E_b`, `n ≥ 0`; the same for iterated ψ•-renormalizations | proof in §2, no hypothesis |
| (1') | the one-step form `w_{n+1} ≤ Δw_n + O_b(1)` | **not proved**; not needed |
| (3) | `w_k, w_{k+1} ≤ K` ⇒ `f_c^{P_{k+1}}` has a quadratic-like restriction of modulus `≥ μ(b,K)` | hand proof in §3, one reader; needs the additions A1-A7 of `DL-frame-check.md` |
| (2) | `w_n < K(b)` for ALL `n` and all `c ∈ E_b` | §4: **from two hypotheses**, Claim A and [DL, Theorem 6.1]. §5, fallback: from [DL, Theorem 4.1] (constant depending on `n`) and Theorem 6.1 |

(2) alone suffices for Part B: `PartB-widths.md`. (2) + (3) ⇒ `Bounds b`, in a stronger form: `μ = μ(b)`, all `n ≥ 1`, uniformly in `c`, and the restriction `X → Y` is unbranched (`Y` meets no other bush of its level). "For `m` large" is not needed, since the polynomial has width `≤ 2π`.
**The hypotheses of §4 and §5 are not proved here**, so this note alone does not give bounds.

Differences from [DL]:
* **Theorem 7.1 has a gap in the text** (§5): the alternative `W•(F_{n-1}) ≥ C_δK` of Theorem 6.1 is not discussed. The repair needs an addition to Theorem 4.1 for small `n`, which I read off from its proof.
* **Theorem 7.2**: [DL] repeats §§4, 6 for the inhomogeneous set `B^{[1]} ∪ K_0^{[1]}`. §3 replaces this by hyperbolic geometry.
* **Proposition 2.7**: only a product of `n` dilatations.

**Where compactness is used:** 2.1 (once, over the compact set `E_b`); 3.1 and 3.2 (normal family of the maps `f^{P_k}` near a bush: the constants `C(K,b)`, `θ(K,b)` are not explicit); 3.6 (`ε`). Not in §4 and §5.

## 1. Notation and the width

`f = f_c`, `c ∈ E_b`; periods `P_k`; `K_i^{[k]}` little sets, `0 ∈ K_0^{[k]}`; `c_k = R^k(c) ∈ E_b`. `B_i^{[k]}` = bush of level `k`. As level `k+1` is satellite, `B_0^{[k]} = ⋃_{j<q} K_j^{[k+1]}`, `q = P_{k+1}/P_k ≤ b`, a flower: its petals meet pairwise
exactly in one point `α = α_k`, and `f^{P_k}` permutes them [source, 2.3.3]. Bushes of one level are pairwise disjoint. The bush `B_j` in the petal `K_j` misses `α`: `α` is the `β`-fixed point of the petal, and a satellite little set does not contain it.

`V = {G_c < 1}`. `w_k` := width (1/modulus) of the annular cover of `V∖⋃_i B_i^{[k]}` at `B_0^{[k]}`.
* This **is** `W•(F_k)`, `F_k = R^{k•}(f)`, of [DL] and `DL-waves.md` section 0: `V_k∖B` is this annular cover by definition [source, 3.4.3]. It is `w_0` in the notation of `ClaimA-proof.md` 1 and `ClaimA-second.md` 1. So the three notes have the same quantity.
* The other bushes of level `k` have local widths in `[w_k/2, w_k]` [source, (3.24)].
* `w_0 = W(V∖B^{[0]}) ≤ W(V∖K(f)) = 2π`. With `V = {G < t₀}` it is `≤ 2π/t₀`. The choice of `t₀` changes the `w_k`; I keep `t₀ = 1`; the hypotheses below must be read with the same `V`.

For a word `σ = (n_1,…,n_s)`: `W(σ) = W•(R^{n_s•}∘…∘R^{n_1•}f)`; `w_k = W((k))`. Sup-Chain Rule [source, (3.21)]: `W(…,a,b,…) ≥ W(…,a+b,…)`. Words with more than one letter occur only in (1) and §5.

## 2. Growth: `w_n ≤ 2πΔⁿ`

**2.1. One step.** `E_b` is compact, and no `y ∈ E_b` is the root of a copy of any level (`PartB-proof.md`, 2.1). For `y ∈ E_b` let `q` be the first period. `f_y^q` has a ql restriction `X ⋐ Y` around `K_0^{[1]}`; this set is disjoint from the
other bushes `B_i^{[1]}`, so we can take `Ȳ ⊂ {G_y < 1}` disjoint from them. For `y' ∈ E_b` near `y` the same `Y` works: the ql map persists, and the level-2 little sets, so the `B_i^{[1]}(y')`, are upper semicontinuous at `y`,
as level 2 is not at a root. **By compactness of `E_b`** there is one lower bound `μ'(b)` for the modulus, with
(II) `Y ⊂ {G_y < 1}`, `Y ∩ B_i^{[1]} = ∅` for `i ≠ 0`.
Straightening, with a tubing of the fundamental annulus onto `{1/2 ≤ G < 1}`: a hybrid conjugacy `h_y` from `Y_{1,y} ⊂ Y` onto `{G_{R(y)} < 1}` with dilatation `≤ Δ = Δ(b)`.
([DL] removes from each satellite copy a neighbourhood of the cusp. That covers level 1 at its root; that level 2 is not at a root either is needed for (II) and is not mentioned.)

**2.2. `n` steps.** `H = h_{c_{n-1}}∘…∘h_c`, `Y_n = H⁻¹{G_{c_n} < 1}`. Then `Y_n ⊂ … ⊂ Y_1 ⊂ V`, and `mod(Y_n∖K_0^{[n]}) ≥ (2π)⁻¹Δ⁻ⁿ`.
`Y_n ∩ B_i^{[m]} = ∅` for `i ≠ 0`, `m ≤ n`. Induction: for `m ≥ 2` each `B_i^{[m]}` is in some `B_l^{[1]}`; if it meets `Y_1`, then `l = 0` by (II), so it is in `K_0^{[1]}`, and `h_c` maps it to a bush of level `m-1` of `f_{c_1}`; apply the statement for `n-1`.
So `Y_n∖B_0^{[n]}` lifts to the annular cover, as an essential ring next to `B_0^{[n]}`: `w_n ≤ W(Y_n∖B_0^{[n]}) ≤ W(Y_n∖K_0^{[n]}) ≤ 2πΔⁿ`. In the same way `W(σ) ≤ 2πΔ^{|σ|}` for each word. ∎ **(1)**

*On (1').* The dilatations multiply off the Julia set. To get `w_{n+1} ≤ Δw_n + O(1)` one would have to compare level `n+1` with level `n` in the plane of `f`, where only `B^{[n]}`, not `K^{[n]}`, has space around it, and the straightening of level `n` has no bound. I have no argument, also not for
"`w_n ≤ K` ⇒ `w_{n+1} ≤ K'(K,b)`". §§4, 5 use only (1).

## 3. Bounded width ⇒ quadratic-like restriction

> **Status.** For some hours this place said that 3.3-3.5 have a gap, because geodesics could run deep into funnels where `θ` does not apply. **That was my mistake.** A geodesic that enters a funnel never leaves it. So a geodesic between points of the core, or from the core to a funnel boundary, stays in the convex core, and winding around a `B_j` runs along `γ_j`, at linear cost. There 3.2(b) applies: in (R), in `σ_j ≤ θσ_{j+1} + C`, and to the core part in 3.5(a).
> `DL-frame-check.md` (ac36608…) names seven places that need an added line (A1-A7 there). They are not worked into the text below. Theorem 3 is not needed for Part B (`PartB-widths.md`).

**Theorem 3.** Let `c ∈ E_b`, `k ≥ 0`, `w_k ≤ K`, `w_{k+1} ≤ K`. Then `g = f^{P_{k+1}}` has a ql restriction `X → Y` with filled Julia set `K_0^{[k+1]}`, `mod(Y∖X) ≥ μ(K,b)`, and `Y` meets no bush of level `k+1` except the one of `0`.

Everything happens in the plane of `f`. `C` = constants depending on `K, b`. For `k = 0` use 2.1. Let `k ≥ 1`.

### 3.1. Geometry of one flower
`h = f^{P_k}`, `g = h^q`; `B = B_0^{[k]} = ⋃_{j<q}K_j`, `K_j = K_j^{[k+1]}`, `h(K_j) = K_{j+1}`; `B_j ⊂ K_j` the bushes of level `k+1`, `h(B_j) = B_{j+1}`, `0 ∈ B_0`. `h, g` are even. Normalize `diam B = 1`.

(a) All bushes of levels `k, k+1` have width `≤ K`. The part of the annular cover between a bush and its peripheral geodesic is embedded. So each bush of these levels has a ring of modulus `≥ 1/(2K)` that separates it from *the union of the others of its level and `∞`*. By Teichmüller's theorem its distance to them is
`≥ C⁻¹` times its diameter.

(b) *Small width.* As `w_k → 0`, the normalized `h` converge to quadratic polynomials `az² + b'`, `1/C ≤ |a| ≤ C`. So for `w_k ≤ ε₀(b)` `h` has a ql restriction with modulus `≥ 1`; it is conjugate to `f_{c_k}`, `c_k ∈ E_b`, with bounded dilatation, and 2.1 for `f_{c_k}` gives the theorem. In (b), and only here, `w_k` may be taken for `ℂ` in place of `V` (this is smaller); from now on this width is `≥ ε₀`.

(c) `h` is holomorphic and bounded by `C` on the `1/C`-neighbourhood of `B`: pull back the ring of `B` by the branched covering `h` of degree 2. **The `h` form a normal family**; limits are not constant, as `h(B) = B`.

(d) `diam B_j ≥ 1/C`. If not, in a limit one `B_j`, so all of them, shrink to points. `0 ∈ B_0`, so the limit of `h` has a superattracting cycle, and `f_c` has an attracting cycle: false for `c ∈ E_b`. With (a): `dist(B_i,B_j) ≥ 1/C` for `i ≠ j`.

(e) `dist(±α, B_j) ≥ 1/C`, and in a limit `±α` is not enclosed by `B_j` (not in a bounded component of the complement of `lim B_j`). *Distance:* `α ∈ lim B_j` gives `α = h(α) ∈ lim B_{j+1}`, against (d); `-α ∈ lim B_j` gives `α ∈ lim B_{j+1}`. *Enclosed:* if `lim B_j` encloses `α`, then by the maximum principle `lim B_{j+1}` encloses or contains
`h(α) = α`; so all of them enclose `α`, and being disjoint one encloses another, against the ring in (a). For `-α` apply `h` once.
(No information on the multiplier of `α` is used.)

### 3.2. The hyperbolic surface
`S = ℂ ∖ ⋃_{all i} B_i^{[k+1]}`. The removed set is forward invariant and contains `0`. So `f⁻¹(S) ⊂ S`, and `f : f⁻¹(S) → S` is a covering: **lifting a path by `f` does not increase its `S`-length.**
`γ` = geodesic around `B`, `D` = its inside; `γ_j` = geodesic around `B_j`; `𝔉_j` = funnel between `γ_j` and `B_j`; *depth* = distance to `γ_j` in `𝔉_j`; `Δ_j = 𝔉_j ∪ B_j`; core = `D∖⋃Δ_j`. By 3.1 the lengths of `γ, γ_j` are in `[1/C, C]`, the core has no short closed geodesic (rings that separate two groups of the `B_j` have bounded
modulus by (d)), so its diameter is `≤ C`. By (e) `±α` have depth `≤ C`.
(`V` or `ℂ`: with `ℂ` in place of `V` the local widths do not increase, so 3.1(a) holds.)

(a) The component `Δ_l¹` of `h⁻¹(Δ_{l+1})` around `B_l` contains all points of depth `≥ C` in `𝔉_l` (a ring of definite modulus). The other components of `h⁻¹(⋃Δ_j)` are disjoint from it. So points of `h⁻¹(core)` and of `h⁻¹(γ_j)` have depth `≤ C`. The same for `g`.

(b) *Contraction.* Fix `j ≠ 0`. `-B_j` is a component of `h⁻¹(B_{j+1})`, different from `B_j`, since `h` has degree 1 on `B_j`. It is in `S`, in `-B`, has diameter `≥ 1/C`, and depth `≤ C` by (a). It is not in `h⁻¹(S)`. So the inclusion `h⁻¹(S) ⊂ S` contracts at each point within distance `C` of the core by a factor `≤ θ = θ(K,b) < 1`:
the `h`-lift, so also the `g`-lift, of a path in the core is shorter by the factor `θ`.

### 3.3. Can `K_0` come close to another bush?
`V₁∖B_0` = annular cover of `S` at `B_0`, `V₁` a disk. A neighbourhood of `K_0` minus `B_0` lifts, so `K_0 ⊂ V₁`. `γ̃_0` = core curve. `x ∈ K_0` *dives* if in `V₁` it is in a lift `Ẽ` of some `𝔉_j` other than the funnel at `B_0`. Then `u(x)` = depth, `z_x` = foot of `x` on `∂Ẽ`, `c(x) = d(γ̃_0, z_x)`. For `x` over the core `u = 0`, `z_x = x`.

**(R)** Let `x ∈ K_0` dive, `u(x) > C`, `y = g(x)`. Then `y` dives in a lift of the same `𝔉_j`, and for some `m ≥ 0`: `u(x) ≤ u(y) - m + C`, `c(x) ≤ θc(y) + m + C`.
*Proof.* Lift `γ̃_0 → z_y → y` by `g` so that it ends in `x`. It starts within `C` of `γ̃_0`. The first part gets length `≤ θc(y)` and ends in `z'` of depth `≤ C`. So `d(z',x) ≤ u(y)`, while `d(z',x) ≥ d(z',z_x) + u(x) - C`; put `m = d(z',z_x)`. If `y` is over the core or in the funnel at `B_0`, 3.2(a) gives `u(x) ≤ C`. ∎
In every case `c(x) ≤ θc(y) + u(y) + C`.

`U := max u` on `K_0` is finite, as `K_0` is compact in `V₁` and disjoint from the `B_j`, `j ≠ 0`; so `max c ≤ C(1+U)`. **Claim: `U ≤ C`.**
Let `u(x_0) = U`, `x_i = gⁱ(x_0)`, with `u_i, c_i, m_i`. `u_i ≥ U - iC` as long as this is `> C`. As `u_l ≤ U`: `Σ_{i≤r<l} m_r ≤ u_l - u_i + (l-i)C ≤ lC`. Insert this in `c_i ≤ θc_{i+1} + m_i + C` and sum by parts:

(1*) for each `N`, if `U ≥ U(N)`: `c_i ≤ C(1+i)` for `0 ≤ i ≤ N`. (The last term is `≤ θ^{U/C-i}·C(1+U) ≤ 1`.)

The foot also records winding around `B_j`; so winding is included.

### 3.4. The homotopy class of the dive
*Stems.* `s_j` = path from `α` to `B_j` along `K_j`; `σ_j` = its least length up to `γ_j`, winding around `B_j` free. The `h`-lift from `α` of `s_{j+1}` is `s_j`; so `σ_j ≤ θσ_{j+1} + C`, and `σ_j ≤ C`.
`π₁(D∩S, α)` is free on the loops `x_j` along `s_j` around `B_j`, `j ∈ ℤ/q`; they have length `≤ C`, and since the core has bounded geometry a path of length `ℓ` in the core has a word of length `≤ C(1+ℓ)`.
*Arcs* from `B_a` to `B_{a'}`: double cosets `⟨x_a⟩w⟨x_{a'}⟩`; `|w|` = number of letters after removing `x_a^{±}` at the start and `x_{a'}^{±}` at the end. The path `γ̃_0 → z_{x_i}` gives `w_i`, with `(a,a') = (0,j)`, and `w_i` comes from `w_{i+1}` by a `g`-lift.

**Halving lemma.** `|w_i| ≤ ½|w_{i+1}|`, for each letter separately.
*Proof.* One `h`-lift, `(a,a') → (a-1,a'-1)`. The lift is at `α` or at `-α` (the *state*); the state changes exactly at letters `x_1^{±}`, as `h : B_0 → B_1` has degree 2. A letter `x_{l+1}`, `l ≠ 0`, gives `x_l` in the state `α`, and nothing in the state `-α`, where the lift goes around `-B_l ⊂ S`. Join `-α` to `α` by the lift of `x_1`; then `x_1` gives `1`
in the state `α` and `x_0` in the state `-α`. The lift that comes from `B_{a-1}` starts in the state `α`, except for `a = 1`, where both states occur; the same at the end with `a'`.
State `α` at both ends: the `x_1^{±}` come in pairs; a pair gives at most one `x_0^{±}`, and all between is erased. Start state `-α`, so `a = 1`: all before the first `x_1^{±}` is erased, and what this letter gives is a power of `x_0` at the start, not counted since `a-1 = 0`; then as before. The same at the end. So when the letters `x_1`
become `x_0`, their number is at least halved; the numbers of the other letters do not increase; free reduction only removes. In `q` lifts each letter is `x_1` exactly once. ∎
(Test: about 100000 lifts of random words, `q ≤ 5`, no violation. This tests the count, not the topology of the rule.)

(1*) for `N' = N + C log N` gives `|w_i| ≤ 2^{-(N'-N)}C(1+N') < 1` for `i ≤ N`: **the class is trivial.** For `j = 0` it is the funnel at `B_0`, excluded. So `j ≠ 0`, and the path is `B_0 → α → B_j` along the stems. The state `-α` does not occur (it needs `a = 1 = a'`). So `x_0` is the end of the `gᴺ`-lift, starting in the fixed point `α`, of the path
`α → z → x_N` along the stem.
Here `z` = the point of depth `C₀` on the perpendicular to `x_N`, with `C₀` larger than the depth of `α` by 1. (This replaces Lemmas 2.2-2.6 of [DL] in this place.)

### 3.5. Contradiction at `α`
Let `λ^i z` be the end of the `gⁱ`-lift from `α` of the path `α → z`; this path has length `≤ C(1+N)²`.
(a) `d_S(α, λᴺz) ≤ θ^{N/2}` for `N ≥ C`. Split the geodesic from `α` to `λ^i z` in a core part `a_i` and a depth part `d_i`; as in (R) `d_{i+1} ≤ d_i - m + C`, `a_{i+1} ≤ θa_i + m + C`. So after `C log N` steps the length is `≤ C log N`. Each step decreases the length by at least `(1-θ)min(length, 1/C)`, since the path starts exactly in `α`, where 3.2(b) holds.
After `C log N` further steps it is `≤ 1/C`, and then it decreases by the factor `θ` in each step.
(b) `S° = S ∖ {fⁱ(α)}`; again `f⁻¹(S°) ⊂ S°`. By (a) `λᴺz` is in the cusp of `S°` at `α` with depth `≥ log N - C`.
(c) The perpendicular from `z` to `x_N` has `S`-length `≤ u_N ≤ U`, and `S°`-length `≤ U + C`, since it moves away from `α` with unit speed. Its `gᴺ`-lift goes from `λᴺz` to `x_0` and has `S°`-length `≤ U + C`. But it has to leave the cusp and then to reach depth `U` in `𝔉_j`: length `≥ (log N - C) + U`. So `log N ≤ C`.
Fix `N` larger than that. Then `U < U(N')`, a constant. ∎ **(Claim)** So also `c ≤ C` on `K_0`, and `dist(K_0, B_j) ≥ 1/C` for `j ≠ 0`; by 3.1(a) the same for the bushes outside `B`.

### 3.6. The restriction
*No narrow gaps.* A distance `≥ 1/C` alone does not give a ring: `K_0` could be an almost closed arc around `B_j`. Let `x, x' ∈ K_0`, `|x-x'| ≤ ε`, `s` the segment. `g` is `L`-Lipschitz near `K_0`, so for `i ≤ N` and `ε = ε(N)` the curves `gⁱ(s)` stay near `K_0`, away from the other bushes. The arc from `B_0` along `K_0` to `gⁱ(x)`, along `gⁱ(s)`, and back to `B_0` has a word of
length `≤ C`, as `c, U ≤ C`. By the halving lemma with `a = a' = 0` the word for `i = 0` is trivial if `N ≥ C`. So `s` is homotopic into `K_0` in the complement of the other bushes. Hence the `ε/4`-neighbourhood of `K_0` with its holes filled contains no other bush: a loop around one could be replaced by a chain of such segments.
By length and area this gives a ring of modulus `≥ 1/C` around `K_0` that separates it from the other bushes of level `k+1`. This is [DL, (7.2)].

*Nested disks.* `Q = ℂ∖(K_0 ∪ other bushes of level k+1)`; `g⁻¹(Q) ⊂ Q`. The annular covers of `Q` and `g⁻¹(Q)` at `K_0` are `{1<|w|<R}` and `{1<|w|<√R}`, `log R ≥ 1/C`; `g` becomes `w ↦ w²`, the inclusion a map `ι` from the second to the first, of degree 1 on the circle. Reflect in the circle. Schwarz's lemma for `{1/√R<|w|<√R} → {1/R<|w|<R}`, whose
densities on `|w| = 1` are constant with quotient 2, gives `|ι'| ≤ 2` there. Equality at one point would make `ι` an isometric covering, and then its degree would be 2 (compare the core curves). **By compactness** (`R → ∞` included, where `ι` tends to a rotation) `|ι'| ≤ 2 - ε`, `ε = ε(K,b)`. For small `τ = τ(ε,R)` let `Y = K_0 ∪ {|w| < 1+τ}`,
`X = K_0 ∪ ι{|w| < √(1+τ)} ⊂ K_0 ∪ {|w| < 1+τ(1-ε/4)}`. This part of the cover embeds in the plane. So `g : X → Y` is quadratic-like with modulus `≥ μ(K,b)` and filled Julia set `K_0`. ∎ **(3)**
([DL] quotes [K, Lemma 2.4] here; I did not read [K].)

## 4. Bounded widths, short form

**Hypotheses**, with their status in the other notes:
* **(A)** *Claim A.* For `δ > 0` there is `K₀(δ,b)`, independent of `c` and `n`: if `n ≥ 1`, `w_n ≥ K₀`, then a flower of level `n-1` carries a `δ`-almost periodic rectangle of width `≥ w_n/20` between neighbouring bushes of level `n`. *Status: **OPEN**. `ClaimA-proof.md` says NOT PROVED; `ClaimA-second.md` has a gap in its alignment step, also for `b = 2` (`ClaimA-check.md`, R4). So this section is conditional on an open claim, and §5 is the route that counts at present.*
  To apply (Six) the rectangle must be lifted to the plane of `F_{n-1}` ([source, 4.3.1, Remark 3.13]): I count this step as a part of (A).
* **(Six)** *[DL, Theorem 6.1], both alternatives, with a constant independent of `n`.* A `δ`-almost periodic rectangle of width `L ≥ 1` in the plane of `F_{n-1} = R^{(n-1)•}f`, `n ≥ 1`, gives `max(w_{n-1}, w_{n+1}) ≥ C_δL`, `C_δ → ∞` as `δ → 0`. *Status: hand proof in `DL-waves.md` (Theorem A there, with `G = f`).*

**Theorem 4.** (A) and (Six) imply: there is `K*(b)` with `w_n < K*` for all `n ≥ 0` and all `c ∈ E_b`.
*Proof.* Choose `δ = δ(b) < 1/4` with `C' := C_δ/20 > max(Δ, 1)`, `Δ` from §2; `K* := max(K₀(δ,b), 20, 7)`. Let `w_n ≥ K*`. `w_0 ≤ 2π < K*`, so `n ≥ 1`, and
(↑) `w_{n+1} ≥ C'w_n` or (↓) `w_{n-1} ≥ C'w_n`.
In both cases the new width is `≥ K*`, so the same holds there. After (↑) at `n`, (↓) at `n+1` would give `w_n ≥ C'w_{n+1} > w_n`: so (↑) for ever, `w_{n+i} ≥ C'ⁱK*`, against `w_{n+i} ≤ 2πΔⁿΔⁱ`. After (↓) at `n`, (↑) at `n-1` is impossible in the same way: so (↓) down to `w_0 ≥ K*`, false. ∎
No iterated ψ•-map, no return to a bounded level. Only `F_{n-1} = R^{(n-1)•}f` occurs.

**Corollary.** (A) + (Six) ⇒ `Bounds b`, with `μ(b) = μ(K*(b), b)` from Theorem 3 and `n₀ = 1`. If `c` is satellite only from level `N` on, apply this to `R^N(c)`; the constants for `c` then depend also on the straightening of level `N`.

## 5. Fallback: section 7 of [DL] as published

> **Superseded by `DL-depth.md`:** go back `m(b)` levels in annular covers of `V∖𝔅^{n-m}`; no iterated renormalization, no blocks, no clause for `n < n₀`.

In place of (A):

**(H4)** ([DL, Theorem 4.1] with an addition). For all `δ > 0` there are `n₀(b,δ)`, `η(b,δ) ∈ (0,1]`, and for every `n ≥ 1` a `K₀(b,δ,n)`, such that for every `F = R^σf`: if `K := W•(R^{n•}F) ≥ K₀(b,δ,n)`, then
* (P) `W•(F) ≥ 2K` if `n ≥ n₀`, and `W•(F) ≥ ηK` if `n < n₀`; or
* (S) `R^{(n-1)•}F` has a `δ`-almost periodic rectangle of width `≥ K/20` between neighbouring level-1 bushes.

*The clause `n < n₀` is not stated in [DL].* It is in the proof [source, 4.2]: the Covering Lemma gives `W(V,B_j) ≥ ηK` for each single `j`, and `W•(F) ≥ W(V,B_j)`. Only the step from `ηK` to `2K` uses the Quasi-Additivity Law and `n ≥ n₀`. An `η` that depends also on `n` would do.

**(H6)** = (Six) for `G = R^σf` in place of `f`: a `δ`-almost periodic rectangle of width `L ≥ K₁(b,δ)` in the plane of `R^{(n-1)•}G` gives `W•(R^{(n+1)•}G) ≥ C_δL` or `W•(R^{(n-1)•}G) ≥ C_δL`. (`DL-waves.md` proves this for ψ•-ql `G`.)

Choose in this order: `δ` with `C' := C_δ/20 > max(Δ,1)`; `n₀, η`; `n > n₀` with `ηC'^{n-n₀} ≥ 2`; `K* ≥ max(K₀(1),…,K₀(2n), 20K₁, 7)`. All depend on `b` only.
`G_m = (R^{n•})^m f`; `a_j = a_j(m) = W•(R^{j•}G_m)`, `0 ≤ j ≤ 2n`; `A_m = a_0(m) = a_n(m-1)`.

**(i) One step.** If `1 ≤ j < 2n`, `a_j ≥ K*`, one of these holds: (P) `a_0 ≥ 2a_j` (`j ≥ n₀`) or `a_0 ≥ ηa_j` (`j < n₀`); (↑) `a_{j+1} ≥ C'a_j`; (↓) `a_{j-1} ≥ C'a_j`. As in §4, (↑) excludes (↓) at the next index and conversely.

**(ii) A block.** *If `a_n ≥ K*`, then `a_0 ≥ 2a_n` or `a_{2n} ≥ C'ⁿa_n`.* (P) at `n` is the first. After (↑) at `n` we go up; if (P) occurs at some `j > n`, then `a_0 ≥ 2a_j ≥ 2a_n`; otherwise we reach `2n`.
After (↓) at `n` we go down until (P) occurs at some `j ≥ 1` or `j = 0`; there `a_j ≥ C'^{n-j}a_n`. For `j ≥ n₀`: `a_0 ≥ 2a_n`. For `1 ≤ j < n₀`: `a_0 ≥ ηC'^{n-n₀}a_n ≥ 2a_n`. For `j = 0`: `a_0 ≥ C'ⁿa_n ≥ 2a_n`.
**This is where [DL] is silent.** Its (II) lists only `a_{n+1} ≥ C_δK`. The case (↓) can be iterated with Theorem 4.1 as stated only down to `n₀`, and there nothing leads back to `a_0`. The clause `ηK` does. No circle: `η, n₀` are chosen before `n`.

**(iii) Return to a bounded level.** The constants of (H4) are needed only up to `2n`, because each block starts anew at `G_m`. The link is (3.21): `a_{2n}(m-1) = W•(R^{2n•}G_{m-1}) ≤ W•(R^{n•}R^{n•}G_{m-1}) = A_{m+1}`. This is why the ψ•-renormalizations are iterated, and why (H4) is needed for `F = G_m`, not only for the polynomial.
So `A_m ≥ K*`, `m ≥ 1`, implies `A_{m-1} ≥ 2A_m` or `A_{m+1} ≥ C'ⁿA_m`. The first persists down to `A_0 ≤ 2π < K*`, false. The second persists upwards, against `A_{m+i} ≤ 2πΔ^{n(m+i)}` (§2). **So `A_m < K*` for all `m ≥ 0`.**

**(iv) All levels.** Let `k = nm + j`, `1 ≤ j ≤ n`; `w_k ≤ a_j(m)`. If `a_j(m) ≥ K*`: either (↑) goes on up to `2n`, and `A_{m+2} ≥ a_{2n}(m) ≥ K*`, false; or (P) or (↓) leads to `A_m ≥ ηa_j(m)`. **So `w_k ≤ K*/η` for all `k ≥ 0` and all `c ∈ E_b`**, and Theorem 3 gives `Bounds b` as in §4. ∎
([DL, 7.1] states the bound for multiples of `n` only.)

## 6. What to check first, most doubtful first

1. The hypotheses: (A), (Six); for §5 the clause for `n < n₀` in (H4), and that Theorem 4.1 holds for all `F = G_m` with constants depending on `b, δ, n` only.
2. **3.4**, that the rule for lifts of the `x_l` is right for the stems along `K_j`, including `j = 0` and the ends `a = 1`, `a' = 1`. The count is tested, the rule is not.
3. **3.3 (R)**, and the summation that leads to (1*).
4. **3.1(b), (c)**: the limits of the domains of `h`. 3.1(e), the enclosing argument, in the limit.
5. **3.6**, the filling of the neighbourhood of `K_0`.

For Lean: §2 and §4 are short once the width and the hypotheses are defined. §3 needs hyperbolic surfaces with funnels and cusps, homotopy classes in a disk with `q ≤ b` holes, and compactness of normal families; it is the expensive part.

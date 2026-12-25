> **Newer version: `PartB-proof-2.md`** (bouquets in the little sets, arcs instead of isotopy classes, no interior without bounds). This file is kept as it was, for comparison and for section 8.

# Part B: a priori bounds give one common point (paper proof)

**Theorem B.** Let `b ≥ 2` and suppose `Bounds b` (section 1). Then `Wr.DLFib b`: if all small copies around `c₀` are satellite, `FeigType (renPeriods c₀) b`, and `c'` lies in all small copies around `c₀`, then `c' = c₀`. With `Wr.mlc_fib` this gives MLC from `∀ b, Bounds b` and the other hypotheses of the top theorem.

Status. Hand proof; nothing in this file is checked in Lean, except the statements marked *Lean*. The scheme (compare two maps level by level, pull back, take the limit) is that of [L1] = Lyubich, *Dynamics of quadratic polynomials II: rigidity* (math/9512229), sections 2-3, which I read. The proof below is written for the satellite case only and differs from [L1] in four places: no topological conjugacy and no local connectivity of the Julia sets is used (4.1); nesting comes from a packing argument with an explicit number of levels (2.4); no theorem on wandering domains (6.1); no theorem on invariant line fields (section 7). Sections 2, 4, 6, 7 are complete at the level of `PullBack-proof.md`. **The least detailed part is 5.2-5.3 (isotopy classes of the pieces).**

**What is NOT proved here.** The first plan said "bounds at infinitely many levels". This proof needs them at all levels `n ≥ n₀` (or on a set of levels with bounded gaps, see 1.2). For the citation nothing is lost, since [DL] gives all large levels. See section 9.

## 0. The two difficulties

1. *Touching points.* The little sets of level `n+1` in one little set of level `n` all touch at one point `α_n`. So no annulus around one little set avoids the others, and one cannot glue around little sets. Remedy: glue only around **bouquets**, the unions of all little sets with a common touching point. Different bouquets of one level are disjoint, and at a definite distance (2.3). The touching points stay inside the disks where nothing is glued.
2. *The dilatation.* A map that is right up to level `N` is built from about `N` pieces. Remedy: the pieces live on **disjoint** sets, and each is qc with one constant. So the constant of the whole map is the maximum, not the product.

A third point, which [L1] also stresses (remark after his Lemma 3.1): the map must be in the right isotopy class, otherwise it cannot be pulled back. This is where most of the work is.

## 1. The hypothesis

**1.1.** For `c` with all copies satellite let `1 = P_0 < P_1 < …` be `renPeriods c` with `1` added, `q_n = P_{n+1}/P_n ∈ [2,b]`.

> `Bounds b`: for every `c ∈ M` with `SatFrom 0 c`, `renPeriods c` infinite and `FeigType (renPeriods c) b` there are `μ > 0` and `n₀` such that for all `n ≥ n₀` the map `f_c^{P_n}` has a quadratic-like restriction `U → V` with `0 ∈ K(U)`, `K(U)` connected and `mod(V∖U) ≥ μ`.

`μ` and `n₀` may depend on `c`. It is used for the two parameters `c, c'` in question and, only for "no interior", for all parameters `y` of the same kind (2.5).

**1.2.** *Bounds at level `n` give bounds at level `n+1`, with a smaller constant depending on `μ, b`.* The class `y_n` of the restriction is in a compact set of polynomials with a satellite renormalization, away from the root (2.1), so the renormalization of `f_{y_n}` has modulus `≥ m(b)`; transport it by the `K(μ)`-qc straightening. So bounded gaps are enough. For gaps of unbounded length the constants degenerate.

**1.3. Standing notation.** `F` = the intersection of all copies around `c₀`. Each copy has its root in `∂M`, and the roots converge along a subsequence to a point of `F ∩ ∂M` (the copies are compact and decreasing). **Let `c` be such a point, `c ∈ F ∩ ∂M`, and `c' ∈ F` arbitrary. We show `c' = c`.** So `F = {c}`, and `c₀ = c`. Both parameters have the same copies, so the same periods `P_n`, and `Bounds b` applies to both. Take `μ`, `n₀` for both. Objects for `c'` carry a prime.

`G` = Green's function; `B : ℂ∖K(f_c) → ℂ∖K(f_{c'})` the Böttcher conjugacy. `K_n ∋ 0` the little set of level `n`, `K_{n,j} = f^j(K_n)`, `g_n = f^{P_n}`. `h_n : ℂ → ℂ` a `K(μ)`-qc map, conjugating `g_n` near `K_n` to `f_{y_n}` near `K(f_{y_n})`, `h_n(0) = 0`. *One constant `K(μ)` for all `n ≥ n₀`* is `TnE.e1` (*Lean*).

## 2. Geometry of the bouquets

**2.1. The compact set of classes.** Let `E` be the set of `y ∈ M` all of whose small copies are satellite, infinitely many, with relative periods `≤ b`. `E = ⋂_l E_l`, `E_l` the union of the finitely many copies `τ₁*…*τ_l*M` of this type; so `E` is compact. `y_n ∈ E` for all `n`. `E` does not contain the root of any copy `τ₁*…*τ_l*M`: the root has class `1/4`, which is in no copy `τ*M`. Hence for `y ∈ E` the points at which the rays of the portraits of depth `≤ l` land are repelling (or preimages of repelling points), and these rays with their landing points depend continuously on `y ∈ E`. `K(f_y)` is upper semicontinuous in `y`.

**2.2. Bouquets.** In the plane of `f_y`, `y ∈ E`, let `S̄'` be the closed region of `PullBack-proof.md`, section 1, for the portrait of depth 1 (period `q`), `D_i = f_y^i(S̄')`, `0 ≤ i < q`. The `D_i` have disjoint interiors, contain the little sets, and all contain the fixed point `α`. For depth 2 (period `qq₂`) let `Σ_i ⊂ D_i` be the union of the `q₂` regions `f_y^{i+kq}(S̄'_{(2)})`. Put
  `B^♯(y) = K(f_y) ∩ ⋃_i D_i`, `B^♯_{(2),i}(y) = K_{1,i}(y) ∩ Σ_i`, `0 ≤ i < q`, with `K_{1,i}(y)` the little sets of level 1.
(*Corrected.* The first version had `K(f_y) ∩ Σ_i`. That set also contains the decorations of `K(f_y)` attached to `K_{1,i}` at the preimages of its `-β`-point, and then the statement on `h_n` below is false. Found by the second reader.)
These are full continua (`B^♯(y)` is connected since each `K ∩ D_i` is connected and contains `α`). `Σ_i` contains no point of the orbit of `α`, nor `-α`, nor `β`. So the `q` sets `B^♯_{(2),i}` are pairwise disjoint and contain neither `α`, `-α` nor `β`; and `β ∉ B^♯(y)`.
In the same way for depth `k`: `B^♯_{(k)}`, intersected with the little sets of depth `k-1`, with pairwise disjoint pieces. They are upper semicontinuous in `y ∈ E`, which is all that 2.3-2.5 use.

*Intrinsic description.* `B^♯(y)` is obtained from `K(f_y)` by removing the branches at `±α`-type points that do not contain little sets. So it depends only on the dynamics near `K`, not on which rays are used to cut. Hence the level `n` bouquets
  `B_n := h_n⁻¹(B^♯(y_n)) ⊂ K_n`, `B_{n,j} := f^j(B_n)`, `0 ≤ j < P_n`,
satisfy: `h_n` maps the bouquets of level `n+1` in `K_n` onto the sets `B^♯_{(2),i}(y_n)`; each `B_{n+1,j}` is contained in one `B_{n,j'}`; the bouquets of one level are pairwise disjoint; `K_{n+1} ⊂ B_n`.
The critical orbit and its closure `O` lie in `⋃_j B_{n,j}` for every `n`.

**2.3. Lemma (space).** There is `ε = ε(b, μ, c, c') > 0` with `dist(B_n, B_{n,j}) ≥ ε diam B_n` for `n ≥ n₀`, `0 < j < P_n`.
*Proof.* Induction, as in [L1, 2.2]. For `n = n₀` finitely many disjoint compact sets. Step: let `j ≠ 0` be of level `n+1`. (a) `B_{n+1,j} ⊂ B_n`: in the plane of `f_{y_n}` the sets `B^♯_{(2),i}(y)` are pairwise disjoint and depend upper semicontinuously on `y ∈ E`, compact; so the distances are bounded below by `κ(b)`, the diameters bounded above, and `h_n⁻¹` is quasisymmetric with a constant depending on `μ`. (b) `B_{n+1,j} ⊂ B_{n,j'}`, `j' ≠ 0`: then the distance is `≥ dist(B_n, B_{n,j'}) ≥ ε diam B_n ≥ ε diam B_{n+1}`. So `ε` = the minimum of the value at `n₀` and the value of (a). ∎
*The other bouquets.* `f^{P_n - j}` maps a neighbourhood of `B_{n,j}` univalently onto the ring neighbourhood `{dist(·,B_n) < ε₁ diam B_n}` (inverse of `f^{P_n-j}` on `V_n`). This ring neighbourhood minus `B_n` contains no point of `O`, so neither does its preimage. By Koebe `dist(B_{n,j}, O∖B_{n,j}) ≥ ε₂ diam B_{n,j}`, `ε₂ = ε₂(ε, μ)`. Decrease `ε` to `ε₂`.

**2.4. Lemma (nesting, explicit).** If `B_{n+l,j} ⊂ B_{n,j'}`, then `diam B_{n+l,j} ≤ τ diam B_{n,j'}` as soon as `l > 16/(ετ)²`, for `0 < τ ≤ 1`.
*Proof.* Let `d = diam B_{n,j'}`, and suppose `diam B_{n+l,j} > τd`. For `n < m ≤ n+l` let `X_m ⊃ B_{n+l,j}` be the bouquet of level `m`, and choose a sibling `X'_m ≠ X_m` in the same bouquet of level `m-1` (exists as `q ≥ 2`) and a point `p_m ∈ X'_m ∩ O`. For `m < m'` we have `p_{m'} ∈ X_{m'-1} ⊂ X_m`, so `|p_m - p_{m'}| ≥ dist(X_m, O∖X_m) ≥ ε diam X_m ≥ ετd`. So the `l` disks of radius `ετd/2` about the `p_m` are disjoint and lie in a disk of radius `2d`: `l (ετ/2)² ≤ 4`. ∎
*Consequences.* `max_j diam B_{n,j} → 0`, and `max_j diam K_{n+1,j} → 0`. `O` is totally disconnected.

**2.5. The disks.** For a bouquet `X` let `R_X : ℂ∖X → {|w| > 1}` be the Riemann map, `R_X(∞) = ∞`, and `X⟨s⟩ = X ∪ {|R_X| ≤ 1+s}`, a closed Jordan disk. For `s ≤ 1` (Koebe): `{dist(·,X) ≤ c₁ s² diam X} ⊂ X⟨s⟩`.

**Lemma.** For each `η > 0` there is `s > 0`, independent of the level `n ≥ n₀` and of `X`, with `X⟨s⟩ ⊂ {dist(·,X) ≤ η diam X}`.
*This is false for arbitrary full continua*: for an almost closed arc `X⟨s⟩` contains the whole inside. It is true here because the Julia sets have no interior, also in the limit.
*Proof.* If not, there are `X_k` (levels `n_k`), `s_k → 0` and `z_k ∈ X_k⟨s_k⟩` with `dist(z_k, X_k) ≥ η diam X_k`. Normalize affinely, `diam X_k = 1`. First let the `X_k` be central. For a subsequence `X_k → L`, `z_k → z ∉ L`, `y_{n_k} → y ∈ E`, `h_{n_k} → h` (after an affine normalization). If `z` were in the unbounded component of `ℂ∖L`, `log|R_{X_k}(z_k)|` would converge to the value at `z` of Green's function of this component, which is `> 0`. So `z` is in a bounded component `D` of `ℂ∖L`. `h(L) ⊂ K(f_y)` by upper semicontinuity, and `K(f_y)` is full, so `h(D) ⊂ K(f_y)`: `K(f_y)` has interior. But `y ∈ E`, so `Bounds b` holds for `y`, and `int K(f_y) = ∅` by **6.1, which uses only 2.1-2.4**. For the other `X_k`: they are images of central ones under univalent maps with bounded distortion (2.3); pass to a limit of these maps too. ∎
(Here `Bounds b` is used for all `y ∈ E`, but without uniformity. With the short proof in 6.1' it is not needed here at all.)

Choose, in this order, depending on `ε, μ, b` only: `s` with `X⟨2s⟩ ⊂ {dist(·,X) ≤ (ε/4) diam X}`; `τ` with `(1+ε)τ ≤ c₁ s²/2`; `l` from 2.4. Use only the levels `n ∈ 𝓛 = {n₀, n₀+l, n₀+2l, …}`. For a bouquet of such a level put `Q = X⟨s⟩ ⊂ Q⁺ = X⟨2s⟩`. Then:
* the disks `Q⁺` of one level are pairwise disjoint; `Q⁺∖X` contains no point of `O`;
* `Q⁺_{n+l,j} ⊂ int Q_{n,j'}` if `B_{n+l,j} ⊂ B_{n,j'}`, with a definite distance;
* `Q⁺∖Q` is `{1+s < |w| < 1+2s}` in the coordinate `w = R_X`.

**There is no circle in the choice of constants**: the disks are defined by the bouquets, not by potentials or by the maps constructed later. (My first version cut out disks by rays and potentials; then the size needed depended on the dilatation of the maps, which depended on the size.)

*Marking.* The rays of the portrait that land at the touching point `α_X ∈ X` give accesses to `α_X` from `ℂ∖X`. Choose the one next to the critical value sector (the same rule for `c` and `c'`), and normalize `R_X` so that this access ends at `w = 1`. The arc `r_X = {R_X ∈ (1, 1+2s]}` is the *marking arc*; it ends at `α_X`.

## 3. The pieces

For `n ∈ 𝓛` and a bouquet `X` of level `n`: `Π_X = Q_X ∖ ⋃ int Q⁺_Y`, `Y` the bouquets of level `n+l` in `X`; there are at most `b^l` of them. The plane is the disjoint union (up to boundaries) of the outer region `Π_∞ = ℂ∖⋃_j int Q⁺_{n₀,j}`, the pieces, the rings `Q⁺∖Q`, and for a given last level the disks `Q` of this level.

**Lemma 3 (bounded geometry).** After an affine normalization `diam X = 1`, the pieces `Π_X` and the coordinates `R_X, R_Y` near their boundary curves form a precompact family, and the limits are again disks minus disjoint closed disks.
*Proof.* First central `X = B_n`. The `B_{n+l,j}` have diameters bounded below: `h_n` is `K(μ)`-qc, and in the plane of `f_y`, `y ∈ E`, the sets `B^♯_{(l+1),i}(y)` contain two points (a periodic point of the portrait and its non-periodic companion) with a distance bounded below. Distances are bounded below by 2.3. Hausdorff limits of full continua `X_k` with `diam = 1` are continua, and `R_{X_k}⁻¹` converges on `|w| > 1` to the Riemann map of the unbounded complementary component (Carathéodory). The other `X`: univalent image with bounded distortion (Koebe on `Q⁺`). ∎

## 4. The right class: a comparison map and the lift

**4.1. The comparison map.** Let `N ≥ n₀`, `Θ_N` the finite set of all angles of the portraits of all levels `≤ N` around `c`, closed under doubling, and `A_N = {f^k(c) : 0 ≤ k ≤ P_N - 2}`. **There are arbitrarily small `ε_N > 0` and a homeomorphism `Ψ̂_N` of `ℂ` with**
 (i) `Ψ̂_N = B` on `{G ≥ ε_N}` and on all rays with angles in `Θ_N`;
 (ii) `Ψ̂_N(f_c^k(c)) = f_{c'}^k(c')` for `0 ≤ k ≤ P_N - 2`.
*Proof.* (i) is Lemma 2 of `PullBack-proof.md` (`Pb.transfer`, *Lean*), over the wake of the level `N` copy intersected with `{G_M < ε_N}`; this is open and connected minus finitely many points and contains `c, c'`. The angles of the lower levels satisfy the same condition, since the wakes are nested. (Its dilatation is not controlled. That does not matter.) (ii) `f^k(c)` is in the open region `f^k(S'_N)`, bounded by rays with angles in `Θ_N`; these regions are disjoint for `k < P_N`; `c` is not preperiodic, so it is not on their boundary. `Ψ̂_N` maps this region onto the one for `c'`; change it inside a compact part of the region so that (ii) holds. ∎

*Addition (needed in 5.2(a)).* Let `Φ` be a finite set of angles `φ` whose rays land at points of the cycle of little sets of a level `m ≤ N`, some `2^i φ ∈ Θ_m`. **(i) can be had for the rays in `Φ` too.** The ray `φ` moves holomorphically as long as the parameter is on no parameter ray `ψ = 2^k φ`, `k ≥ 1`. Such `ψ` can lie in the wakes of *all* levels: for the real Feigenbaum point `φ = 5/24`, `ψ = 5/12`. So passing to a deeper wake is not enough. But if `ψ` is strictly preperiodic, its parameter ray lands at a Misiurewicz point `p_ψ`, which is not infinitely renormalizable, so `p_ψ ∉ M_{N'}` for the level `N'` copy, `N'` large. `M_{N'} ∋ c, c'` is connected and meets neither these finitely many parameter rays nor their landing points; so `c, c'` are in one component of the wake minus these closed rays. Use `Pb.transfer` over this component. If `ψ` is periodic, then `ψ ∈ Θ_m`, which was treated before. (*Not checked: that the Lean form of `Pb.transfer` admits this domain.*)

**4.2. Lemma (lift).** Let `Ψ` be a homeomorphism of `ℂ`, isotopic to `Ψ̂_N` through homeomorphisms that are constant on `A_N` and equal to `B` on `{G ≥ δ₀}`. Then for `0 ≤ k ≤ P_N - 2` there is a homeomorphism `Ψ^{(k)}` with `f_{c'}^k Ψ^{(k)} = Ψ f_c^k` and `Ψ^{(k)} = B` on `{G ≥ δ₀/2^k}`.
*Proof.* Write `A_{N,k}` for `{f^i(c) : 0 ≤ i ≤ P_N - 2 - k}`. By induction there are lifts `Ψ^{(k)}`, `Ψ̂^{(k)}`, an isotopy between them that is constant on `A_{N,k}` and equal to `B` on `{G ≥ δ₀/2^k}`, and `Ψ̂^{(k)}` satisfies (i) and (ii) on `A_{N,k}`. Step: let `H_s`, `0 ≤ s ≤ 1`, be the isotopy. `H_s(c) = c'` for all `s`, so `H_s` lifts to a homeomorphism `L_s` with `L_s(z)² + c' = H_s(z² + c)`, unique if we ask `L_s = B` near `∞`, and continuous in `s`. For `a ∈ A_{N,k+1}`: `L_s(a)² + c' = H_s(f_c(a))` is independent of `s`, so `L_s(a)` is, by continuity.
It remains that `Ψ̂^{(k+1)} := L_1` (say) satisfies (i), (ii). (i): on a ray `f_{c'}L_1 = Bf_c = f_{c'}B`, so `L_1 = ±B`, with a constant sign on the connected ray, `+` near `∞`. (ii): let `a = f^i(c)`, `i < P_N - 1`. `f_{c'}(L_1(a)) = f_{c'}^{i+1}(c')`, so `L_1(a) = ±a'`, `a' = f_{c'}^i(c')`. By (i) `L_1` maps the region `f_c^i(S̄'_N)` onto `f_{c'}^i(S̄'_N)`, on which `f_{c'}` is injective; this region contains `a'`, so not `-a'` (`a' ≠ 0`). So `L_1(a) = a'`. ∎
*Weaker form, better for Lean (second reader; I checked it).* Instead of an isotopy a homotopy `H_s` of continuous maps is enough, with `H_s = B` on `{G ≥ δ₀}`, `H_s(a) = a'` for `a ∈ A_N`, `H_s(z) ∉ A'_N` for `z ∉ A_N`. The lift keeps these properties: `L_s(z) = a'` gives `f_c(z) = f_c(a)`, so `z = ±a`, and `L_s(-a) = -a'`. Such a homotopy exists if `Ψ(e_a)` and `Ψ̂_N(e_a)` are homotopic with fixed ends in `ℂ∖A'_N`, for disjoint tails `e_a` from `{G ≥ δ₀}` to the points `a ∈ A_N`: lift to the universal covering and move along geodesics. So isotopy extension and the Alexander trick are not needed; twists become homotopy classes of arcs.
No homotopy between `Ψ` and its own lift is needed, and no conjugacy on the Julia set.

## 5. The map `Ψ_N` with one dilatation bound

**Proposition 5.** There are `K` and `δ₀ > 0`, *independent of `N`*, such that for infinitely many `N` there is a `K`-qc homeomorphism `Ψ_N` as in 4.2.

**5.1. The dilatation.** Let `n ∈ 𝓛` be the last level, `N = n + 2`, and choose `δ₀` with `Q⁺_{n₀,j} ⊂ {G < δ₀}` for all `j`. `Ψ_N` is
* on `Π_∞`: one fixed qc map, the same for all `N`, equal to `B` on `{G ≥ δ₀}`; dilatation `K_∞(c,c')`;
* on each ring `Q⁺∖Q`: `w ↦ w` in the coordinates `R_X, R_{X'}`. **Dilatation 1**;
* on each piece `Π_X → Π_{X'}`: a map with boundary values `w ↦ w` in the class given by 5.2; dilatation `≤ K_Π`;
* on each last disk `Q_X → Q_{X'}`: boundary values `w ↦ w`, and the at most `b²` points of `A_N` in it go to the right points, in the class given by 5.2; dilatation `≤ K_Π`.
All boundary curves are analytic, so the pieces fit to a qc map with
  **`K = max(K_∞(c,c'), K_Π(b, μ, ε))`**,
a maximum over disjoint pieces, not a product over levels. The straightenings `h_n` are not part of the map; they enter only in the compactness proof of 5.3. How explicit it is: `l` is explicit in `ε` (2.4). `ε` and `K_Π` come from compactness (2.3, 5.3); I have no formula for them. This is enough, as `c, c'` are fixed.

**5.2. The class.** *Claim: `Ψ̂_N` is isotopic, rel `A_N ∪ {G ≥ δ₀}`, to a homeomorphism that is `w ↦ w` on all rings `Q⁺∖Q` of the levels in `𝓛` up to `n`, and maps marking arcs to marking arcs.* The classes for `Ψ_N` are those of its restrictions to the pieces.
*Proof.* (a) *Curves.* Let `X` be a bouquet of level `m ≤ n`, `Σ^ε_X` the union of the regions of level `m+1` that belong to `X` (the true rays of `f_c`), cut off at `{G ≤ ε}`, **and restricted to the points whose first `J` iterates under the return map of level `m` stay in the closed regions of level `m`**; take the component that contains `X`. (*Corrected*: without `J` the set contains the decorations of `K_m`, for every `ε`, if `m ≥ 1`.) For `ε → 0`, `J → ∞` these continua decrease to `X`. `N` is fixed, so there are `ε, J` such that `Σ^ε_X ⊂ int Q_X` for all `X` of level `≤ N`; and `Σ^ε_X` contains `A_N ∩ Q_X`. Its boundary uses finitely many more rays; `Ψ̂_N = B` on them by the addition in 4.1. By (i), with `ε_N ≤ ε`, `Ψ̂_N(Σ^ε_X) = Σ^ε_{X'}` exactly. So the curves `Ψ̂_N(∂Q_X)` and `∂Q_{X'}` both surround the continuum `Σ^ε_{X'}`. Choose a Jordan curve `γ` around `Σ^ε_{X'}` so close that it is inside both curves. The annulus between `γ` and `∂Q_{X'}` contains no point of `A'_N`; the one between `γ` and `Ψ̂_N(∂Q_X)` is the image of an annulus in `Q_X∖Σ^ε_X`, so neither. So both curves are isotopic to `γ` rel `A'_N`. Do this for all curves, from the outside to the inside; the same for `∂Q⁺_X`, which bounds with `∂Q_X` a ring without points of `A_N`.
(b) *Twist.* After (a) the map on the ring `Q⁺∖Q` is `w ↦ w` up to a rotation by a multiple of `2π` from one side to the other, and such a rotation can be moved into the inner piece. The number is fixed by the marking arc: `Ψ̂_N` maps the access of the true ray to `α_X` to the corresponding access to `α_{X'}`, so it maps a germ of `r_X` at `α_X` to an arc homotopic to a germ of `r_{X'}` (in the complement of `Σ^ε`, up to `ε → 0`). Choose the isotopy so that the whole arc `r_X` goes to `r_{X'}`. Since the germ is the same for the inner and the outer side of the ring, the two sides are normalized by one rule. ∎

**5.3. The bound `K_Π`.** *Claim: the class on a piece `Π_X`, with its boundary values, contains a map with dilatation `≤ K_Π(b, μ, ε)`.*
*Proof.* (a) *The class in the plane of `f_{y_n}`.* Let `X = B_n` (the others follow by the univalent maps `f^{P_n - j}`, which commute with `Ψ̂_N` on the relevant regions up to isotopy, by (i)). Let `y = y_n`, `y' = y'_n ∈ E`. Let `M = M_{y,y'}` be the map of Lemma 2 of `PullBack-proof.md` for all portraits of depth `≤ l+1`, equal to `B_{y,y'}` on their rays and on `{G_y ≥ η}`. **Its dilatation is at most `K₂(b, l, η)`**: `E` is a compact subset of the finite union of the wakes of the copies `τ₁*…*τ_{l+1}*M`, `y` and `y'` are in the same wake, so their hyperbolic distance in the (truncated) wake is bounded, and the λ-lemma applies. (*Here compactness replaces the uncontrolled `Ψ̂_N`.*)
Put `χ = h_n'⁻¹ ∘ M ∘ h_n` near `B_n`. **`χ` and `Ψ̂_N` define the same class on `Π_X`.** Both map a system of regions exactly: `Ψ̂_N` the regions bounded by true rays (thin, `{G ≤ ε}`), `χ` the regions bounded by the `h_n`-preimages of the rays of `f_y` (thin, `{G_y h_n ≤ η}`). The two systems cut `K_n` at the same points, through the same accesses, in the same parts (2.2, intrinsic description). Two arcs outside `K_n` that land at one point of `K_n` through one access are homotopic near this point in the complement of `K_n`: in the coordinate `s` of `ℂ∖K_n` (section 4 of `PullBack-proof.md`) they are `σ₁(u), σ₂(u)`, invariant under the same power of `s ↦ 2s` up to the same translation, so both stay in one cone at the same point of `2πiℚ`, and the segment between them stays in the cone. By 2.3 there are no points of `A_N` in this neighbourhood outside `K_n`. So there is an isotopy that carries the first system to the second and does not move the bouquets of level `n+l`; the same for `c'`. After it both maps send each region to the same region. The complementary regions are disks without marked sets, or contain exactly one bouquet of level `n+l` with its marked access on the boundary; by the Alexander trick the maps are isotopic, with the same markings.
(b) *Compactness.* Suppose that there are pieces (levels `n_k`, for possibly different `c`'s with the same `b, μ, ε`) whose classes have no map with dilatation `≤ k`. Normalize affinely; pass to a subsequence such that `Π_X, Π_{X'}` and their boundary coordinates converge (Lemma 3), `y_k → y`, `y'_k → y'` in `E`, `h_{n_k}, h'_{n_k}, M_k` converge uniformly on compact sets to qc maps (all have bounded dilatation and are normalized), and so `χ_k → χ_∞`. The regions of (a) for `f_{y_k}` converge to those for `f_y`, as the landing points are repelling. So for large `k` the class of `χ_k` corresponds, under diffeomorphisms `Π_{X_k} → Π_{X_∞}` close to the identity that are `w ↦ w` near the boundary, to the class of `χ_∞` *with the same twists*, as the marking arcs and the rays converge. The class of `χ_∞` contains a diffeomorphism with the given analytic boundary values, with some finite dilatation. Transport it back: bounded dilatation for all large `k`, a contradiction. ∎
The last disks: the same with the `≤ b²` points of `A_N` in place of the bouquets of level `n+l`. They lie in different little sets of level `n+2`, at distances bounded below (2.3 at levels `n+1`, `n+2`, and inside one bouquet of level `n+1` because the points `f^k(c)` stay away from the touching point, by compactness of `E`).
*The outer region.* `Π_∞` does not depend on `N`; by 5.2 and the argument of (a) the class of `Ψ̂_N` on it is that of `Ψ̂_{n₀+1}`, for all `N > n₀`. Take one qc map in this class. ∎

**Shorter way for 5.3 (second reader; plan, not written out).** (a) compare only arcs: marking arcs in the rings, rays of `f_{y_n}` in the pieces, against true rays through the same access. What is left is an index: the turns between two true rays, seen from `K_n`, are the same for `c` and `c'`. (b) take `h_n'⁻¹ M h_n` in the piece and interpolate to `w ↦ w` in rings of definite modulus; one lemma on extending two quasisymmetric boundary maps at bounded distance. Then compactness bounds only numbers, and no classes need to be eventually constant.

## 6. The limit; `K(f_c)` has no interior

By 4.2 and 5 there are for infinitely many `N` homeomorphisms `Ψ_N^{(P_N - 2)}`, all `K`-qc (they are lifts under holomorphic maps), equal to `B` on `{G ≥ δ₀ 2^{-(P_N-2)}}`. A subsequence converges to a `K`-qc homeomorphism `H` with
  `H = B` on `ℂ∖K(f_c)`, so `H f_c = f_{c'} H` on the closure of `ℂ∖K(f_c)`.

**6.1'. Short proof of `int K(f_c) = ∅`, without bounds** (second reader; checked by me). By Sullivan's theorem some image `W` of a component is periodic; let `f^p(W) = W`, `P_n > p`. By `Pb.dense_co` a component of the cycle lies in some `K_{n,j}`, so also in `K_{n,j+p} ≠ K_{n,j}`; these meet in at most one point. ∎ The proof below avoids Sullivan's theorem.

**6.1. `int K(f_c) = ∅`.** *Proof.* Let `W` be a component, `W_k = f^k(W)`, `z ∈ W`, `x_k = f^k(z)`.
(1) `W` meets a preimage of the level `n` cycle of little sets, for each `n` (`Pb.dense_co`, *Lean*). The boundary of a little set is in `∂K(f_c)`, so a component that meets a little set is contained in it. So for each `n` there is `k` with `W_k ⊂ ⋃_j K_{n,j}`; let `k_n` be the first. No `W_k` meets `O`: otherwise it would be contained in a little set of each level, whose diameters tend to 0 (2.4).
(2) `k_n` is not eventually constant, by the same reason. So `k_n < k_{n+1}` for infinitely many `n`. For such `n` let `k = k_{n+1} - 1`. `W_k` is in a little set of level `n` and in none of level `n+1`, but `W_{k+1}` is in `K_{n+1,i}` for some `i`. `f` is injective on `K_{n,j}`, `j ≠ 0`, so `W_k ⊂ K_n`, and `W_k ⊂ -K_{n+1,i'}`, `i' ≠ 0`, `i'` a multiple of `P_n`.
(3) The set `Z = -K_{n+1,i'}` is a continuum in `K_n` with points of `∂K(f_c)`, and `dist(Z, O) ≥ κ diam Z` with `κ` independent of `n`: `O ∩ K_n` lies in the bouquets of level `n+1`; in the plane of `f_{y_n}` they are in the `Σ_i`, and `Z` is beyond `-α`; disjoint compact sets, `y_n ∈ E`. `O ∩ K_{n-1}∖K_n` lies in the bouquets of level `n` other than `B_n`, which are disjoint from `K_n` (they do not contain the touching point); compactness of `E` at level `n-1`. `O∖K_{n-1}` has distance `≥ ε diam B_{n-1}` from `B_{n-1} ⊃ K_n`, by 2.3.
So the hyperbolic distance in `ℂ∖O` from `x_k ∈ Z` to a point of `∂K(f_c)` is at most a constant `C`, for infinitely many `k`.
(4) Let `π_k` be the universal covering of `ℂ∖O` by the unit disk, `π_k(0) = x_k`. No `f^i(z)` is in `O`, and `O` contains the critical orbit, so there is a holomorphic `T_k` on the disk with `f^k T_k = π_k`, `T_k(0) = z`. The `T_k` are locally bounded (a point with a bounded image under `f^k` is bounded). By (3) there is `|s_k| ≤ r(C) < 1` with `T_k(s_k) ∈ ∂K(f_c)`, so `|T_k(s_k) - z| ≥ dist(z, ∂K(f_c)) > 0`. So a subsequence converges to a non-constant `T`, `s_k → s`, and by Hurwitz the images `T_k(B(0,r'))`, `r' ∈ (r(C),1)`, contain a fixed neighbourhood `D` of `T(s) ∈ ∂K(f_c)` for large `k`. On `D` the maps `f^k` take values in `π_k(B(0,r'))`, which is bounded independently of `k` (hyperbolic balls of fixed radius about points of a bounded set, in `ℂ∖O`). But `D` contains points outside `K(f_c)`, where `f^k → ∞`. Contradiction. ∎

So `H` is a `K`-qc conjugacy of `f_c` to `f_{c'}` on the whole plane.

## 7. The end

Suppose `c' ≠ c`. `TnE.disc` (*Lean*) for `T = H` gives `r₀ > 1` and a holomorphic `c(t) ∈ M`, `|t| < r₀`, with `c(0) = c`, `c(1) = c'`. It is not constant, so open, and `c = c(0) ∈ int M`. But `c ∈ ∂M`. So `c' = c`. ∎
(The invariant line field of `H` may a priori exist on `K(f_c)`; it is excluded by this argument at the boundary point `c`, not by McMullen's theorem.)

## 8. The remaining citation, and [DL, Theorem A] word for word

The only thing not proved is `Bounds b` (1.1). [DL] = Dudko, Lyubich, *MLC at Feigenbaum points*:

> **Theorem A.** Any Feigenbaum quadratic-like map has a priori beau bounds.

with the definitions of the same paper (1.2):

> A Feigenbaum map is an infinitely renormalizable quadratic-like map f : U → V with bounded combinatorics, i.e., all renormalization periods of f are bounded by some p̄ (see §2.2.5 for precise definitions). One says that such an f has a priori bounds if its quadratic-like renormalizations Rⁿf : Uⁿ → Vⁿ can be selected so that mod(Vⁿ∖Uⁿ) ≥ µ > 0. The bounds are called beau if µ depends only on the combinatorial bound p̄ as long as n is big enough (depending on mod(V∖U)).

| | `Bounds b` | [DL, Theorem A] |
|---|---|---|
| maps | polynomials `z²+c`, `c ∈ M` | all quadratic-like maps; a polynomial restricted to a large disk is one (their 2.2) |
| combinatorics | all renormalizations satellite, `P_{n+1} ≤ b P_n` | relative periods `q_n = p_n/p_{n-1} ≤ p̄` (2.2.5), satellite and primitive mixed |
| "periods bounded" | relative periods | 1.2 says "all renormalization periods", 2.2.5 says relative periods; the second is meant |
| the periods | `renPeriods c`: all `p` with `Renorm c p` | `p_n` "is the smallest renormalization period after `p_{n-1}`": the same sequence |
| the restriction | `U → V` of `f_c^{P_n}`, `0 ∈ K(U)` connected | (2.3), (O): the same; `mod f` is the supremum over all restrictions with the same germ (2.1) |
| levels | all `n ≥ n₀`, `n₀` depends on `c` | "as long as n is big enough" |
| constant | `μ > 0` depends on `c` | `μ` depends on `p̄` only ("beau") |

So Theorem A with `p̄ = b` implies `Bounds b`, and `Bounds b` is weaker in three respects: polynomials only, satellite only, no uniformity. The implication needs one fact about definitions: a DH renormalization of `f_c` with period `p` (2.3)-(2.4) is `MLC.Renorm c p`. I compared the texts, not in Lean.
Their Theorem 7.2 states the bound as `W(Yₙ∖Xₙ) ≤ K_p` with `W` the width; `mod = 1/W`.

*Which form to cite.* `Wr.DLSat b` is implied by their Theorem B directly. `Bounds b` is implied by Theorem A and avoids the citation of the Rigidity Theorem of [L1]; Theorem B above replaces it. The gain of Part B is this replacement, no more.

## 9. Bounds at infinitely many levels only: open

Where all levels are used: (a) 2.3, the induction (also used in 6.1): a point of `O` outside `K_{n-1}` could come close to `B_n` if there are no bounds at the levels before; (b) 5.3: `K₂(b, l, η)` depends on the number `l` of levels between two levels with bounds.
For (b) there is a way: between two levels with bounds use the conjugacy `X` of `PullBack-proof.md`, section 3, outside the little sets, and the straightenings only *on* the little sets, where they are conformal almost everywhere; then intermediate levels cost nothing. For (a) I have no argument. Even the weaker condition "the sum over `n` of the moduli of the rings around `B_n` in `ℂ∖O` is infinite" may be enough by this way. **This is a guess, and the second reader found no way past the difficulty** (the little sets of the last level must be filled in, so the filled map lifts only finitely often, and in the shell in between the constants multiply); the difficulty is that the set where the map is not yet known to be qc contains all preimages of `O`, which are dense in the Julia set.

## 10. Lean: sizes (guesses), and what is thin

| part | content | lines |
|---|---|---|
| 2 | bouquets, space, packing, disks | 1500 |
| 3, 5.3(b) | compactness of the pieces (Carathéodory convergence, qc limits) | 1500-2500 |
| 4 | comparison map, lift of an isotopy | 700 |
| 5.2, 5.3(a) | isotopy classes of planar pieces | 2500-4500 |
| 6, 7 | limit, no interior, end | 700 |

In all about 7-10 thousand lines; my earlier guess (4-10) was too low at the lower end.

Least certain, in this order:
1. 5.2 and 5.3(a). The statements are standard (they replace "homotopic, since all complementary regions are simply connected" in [L1, 3.6]), but the bookkeeping of the markings is the only place where I would expect an error. There is no planar surface topology of this kind in the library (isotopy of curves rel points, Alexander trick, twists).
2. 5.3(b): that the classes are eventually constant along a convergent sequence, with twists.
3. 2.5, the lemma on `X⟨s⟩` (my first version claimed a universal bound, which is false), and that 6.1 does not depend on it.
4. 2.2, the intrinsic description, for the parts of `K` cut at `-α`-type points of depth `≥ 2`.
The second reader checked 2.3, 2.4, 4.1, 4.2, 5.1, 6, 7 by hand and found no other error. The replacements in 4.2 and 5.3 would shorten 1 and 2.
**Status of the hypothesis:** `Bounds b` is only quoted ([DL, Theorem A]). The attempt to prove it with polynomials alone stopped at a gap; see `ClaimA-proof.md`.
A way to avoid 1 and 2 in Lean would be worth a search before anything is formalized.

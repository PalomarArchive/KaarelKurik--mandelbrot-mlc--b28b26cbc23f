# Part B from bounded widths, without quadratic-like restrictions

**Question.** Can `PartB-proof-2.md` (= [B2]) take "`w_n ≤ K` at all levels" as its hypothesis in place of `Bounds b`?

**Answer: yes.** Sections 3.3-3.6 of `DL-frame.md` (= [F]) are then not needed, nor `E` and its compactness, nor uniform straightenings. What has to be proved anew is listed in section 1. The one new estimate is Lemma L (section 4): the arcs of the tree have bounded length.

Status: hand proof, second version. Read by a68c… as an opponent (`PartB-widths-check.md`: holds after repairs, worked in here). Section 4 is their repair, checked by me. No Lean.

> **Hypothesis `W(c)`.** `c` has all levels satellite with relative periods `≤ b`, and there is `K` with `w_n ≤ K` for all `n ≥ 1`.
> **Theorem B'.** Let `c ≠ c'` be as in [B2, 1.2] (two points of `∂F ⊂ ∂M`, same copies). `W(c)` and `W(c')` give a contradiction. So `W` for all `c ∈ E_b` implies `Wr.DLFib b`.

`K` may depend on `c, c'`. `W` itself is still conditional: [F, §4] needs Claim A, which is **open** (`ClaimA-check.md`, R4); [F, §5] needs [DL, Theorem 4.1] with the extra clause.

*(An earlier version said here that [F, 3.3-3.5] has a gap. That was wrong; see the status note in [F, §3].)*

## 1. What changes in [B2]

| [B2] | with `W` |
|---|---|
| 1.2, 4.1, 4.2, 5.1, 5.2, 7, Lemma 3 (for `c, c'`) | unchanged; no bounds are used there |
| 1.3, 1.4 (`E`, `K(μ)`-qc `h_n`) | dropped |
| 2.1, 2.2 bouquets | **replaced by the bushes**; (i)-(iv) are then known facts |
| 2.3 space | **new proof**, 3.1-3.4 |
| 2.4 nesting | proof unchanged |
| 3.1 disks `X⟨s⟩` | **new proof**, 3.5. "Limits of bouquets are full" is not needed |
| 4.3, 4.4, arc lemma, 4.6 (index, fake rays) | **dropped**; arcs are made of true rays, section 2 |
| 4.7, 4.8 tree, "into the piece" | **replaced**, sections 2 and 5 |
| Lemma 6 | same statement, **new proof**, section 5, from Lemma L |
| 6.2 the map | unchanged |

## 2. Bushes and arcs (topology, no bounds)

`X` = a bush of level `n` = the union of the `q ≤ b` little sets of level `n+1` in one little set of level `n`: petals `P_j`, common point `α_X`. `Y_j ⊂ P_j` = the bush of level `n+1`. `h = f^{P_n}` near `X`; `h(P_j) = P_{j+1}`, `h(Y_j) = Y_{j+1}`, `h(α_X) = α_X`. Bushes are full continua without interior, disjoint within a level; `α_X ∉ Y_j`; `O` is in the union of the bushes of each level.

*Arcs.* The petals of level `n+1` are `f^{r-1}(K¹_{n+1})`, `1 ≤ r ≤ P_{n+1}`. Let `t,t'`, `S'`, `C_0, C_1` be as in [B2, 4.5] for the level `n+1`, `y` = landing point of `t, t'`, `Y¹ ⊂ K¹_{n+1}` the bush of level `n+1`. Choose a ray `ϑ` at `α_{Y¹}` by a rule that uses angles only, for example the smallest angle in `(t,t')`; `i` = its first digit. 
`δ_1` := from `y` up the ray `t` (`i=0`) or `t'` (`i=1`) to potential `δ₀`, through the angles of `I_i`, down the ray `ϑ` to `α_{Y¹}`. `δ_r := f^{r-1}(δ_1)`.
So `δ_r` goes from `α_X` to `α_Y`, for the petal number `r`. It is pushed into `f^{r-1}(C_i)`, which is simply connected and meets no bush of level `n+1`. The access of `f^{r-1}(ϑ)` at `α_Y` is **the marked access of `Y`**. (The normalization of `R_Y` is in 4.3.)

(a) *`Ψ̂` maps `δ_r` to `δ'_r`*, exactly: it is `B` on the rays of `Θ_N` and on `{G ≥ δ₀}`. This replaces [B2, 4.3-4.6]. The index was needed there to compare true rays with the combs in the `s`-plane; there are no combs here.

(b) *`δ_r` can be taken close to its petal `P`*: in the coordinate `R_P` the domain `f^{r-1}(C_i)` is bounded by an arc of the circle and two curves that land at its ends.

(c) *Recursion.* For `r + P_n ≤ P_{n+1}`, `δ_r` is the `h`-lift of `δ_{r+P_n}` that starts at `α_X`. For `r + P_n > P_{n+1}`, put `r' = r+P_n-P_{n+1}`: **`δ_r` is the `h`-lift of `δ_{r'}`, followed by a turn around `Y` of at most one round.**
*Proof.* `f^{r'-1}` lifts `δ_{r'}` to `δ_1`. Let `g = f^{P_{n+1}}`. `g(δ_1)` starts at `y` along the same ray and ends at `α_{Y¹}` along the ray `2^{P_{n+1}}ϑ`, another ray at this point. The sector `S` contains no bush of level `n+1` except `Y¹` (`f^i(S') ∩ S = ∅`, `0 < i < P_{n+1}`). So in the complement of these bushes `g(δ_1)` is `δ_1` followed by less than one round about `Y¹`. This homotopy is in the complement of the bushes, so it lifts by `f`, and then by the univalent `f^{P_{n+1}-r}`. ∎

*The tree.* `δ_{X,Y}` arrives at `α_Y` in the marked access; the arcs `δ_{Y,·}` leave from `α_Y` into the petals of `Y`. The regions of the petals are disjoint and bounded by true rays. So the union over all levels between `n₀` and `N`, with the rays `e_X` at the level `n₀`, is an embedded forest after a small push. For the last petals (level `N`, region `U = f^k(S'_N)`) take any path from `α` in `U` to the point `a = f^k(c)`: `U` contains no other point of `A`, so its class is unique, and `Ψ̂(U) = U'`. **Tails proposition of [B2, 4.6]: immediate from (a).** The planar type is given by the cyclic order of rays, so it is the same for `c` and `c'`, and there are finitely many types for given `b, l`.

## 3. Geometry of one bush

`C` = constants that depend on `K, b`. `S_n = ℂ∖⋃(bushes of level n)`; the widths for `ℂ` are `≤` those for `V`. Normalize `diam X = 1`, `n ≥ 1`.

**3.1. Rings.** In `S_n` the funnel at `X` has modulus `≥ 1/(2K)`, and funnels are disjoint. By Grötzsch there is `s₁(K)` with `X⟨s₁⟩` inside the funnel. So the disks `X⟨s₁⟩` of one level are disjoint and contain no point of the other bushes. This also gives `dist(X, other bushes) ≥ 1/C`. **It holds even if `X` is an almost closed arc:** the pocket is in the disk, but it contains no other bush.

**3.2. Normal family.** `E_X` := component of `h⁻¹(X⟨s₁⟩)` that contains `X`; `X̃` := that of `h⁻¹(X)`. `h : E_X → X⟨s₁⟩` has degree 2, `E_X` meets no other bush of level `n`, `mod(E_X∖X̃) ≥ 1/C`. So `h` is bounded by `C` on the `1/C`-neighbourhood of `X`; limits are not constant. By Grötzsch `X⟨ε⟩ ⊂ h⁻¹(X⟨s₁/2⟩)`, `ε = 1/C`. The same for the `Y_j`.

**3.3. `diam Y_j ≥ 1/C`** ([F, 3.1(d)]): otherwise a limit of `h` has a superattracting cycle, so `f_c` has an attracting cycle.

**3.4. `|R_{Y_j}(α_X)| ≥ 1 + 1/C`.** Otherwise in a limit `α ∈ Ŷ_j` = the limit of `Y_j` with its holes filled. By the maximum principle `h(Ŷ_j) ⊂ Ŷ_{j+1}`. So `α ∈ Ŷ_j ∩ Ŷ_{j+1}`, which is empty by the rings. ∎ (The holes are in the domain of `h`: the complement of `E_X` is connected, contains `∞` and has distance `≥ 1/C` from `X`.)
In the same way the second component `Y*_j` of `h⁻¹(Y_{j+1})`, for `Y_j` without the critical point, has distance `≥ 1/C` from all `Y_i` and is in no hole of them in a limit.

**[B2, 2.3]** follows from 3.1, 3.3, 3.4, for deeper `Y` through the bush of level `n+1` that contains it.

**3.5. The disks.** Choose `s ≤ s₁/3`; then `τ`; then `l` from 2.4. For `Y ⊂ X`, `l` levels deeper: `Y⟨2s⟩` has diameter `≤ Cτ`, and `{dist(·,X) ≤ c s²} ⊂ X⟨s/2⟩` (Koebe). So `Q⁺_Y = Y⟨2s⟩ ⊂ X⟨s/2⟩`. The other properties in [B2, 3.1] are 3.1 and 3.4. **No limit of bushes has to be full**, and Lemma 3 is needed only at the end, for `K(f_c)`.

**3.6. The core.** In `S = S_{n+1}` let `γ_X`, `γ_j` be the geodesics around `X`, `Y_j`; `D^X` = the inside of `γ_X`; `F_j` = the funnel at `Y_j`. `|γ_X|, |γ_j| ≤ C` by the rings; `|γ_j| ≥ 1/C`, and other simple closed geodesics in `D^X∖⋃F_j` have length `≥ 1/C`, since all `Y_j` have diameter `≥ 1/C` and lie in `X`. `γ_X` may be short; then remove its thin collar. The rest, the *core*, has diameter `≤ C`. The depth of `α_X` in `F_j` and in the collar is `≤ C` (3.4; in the coordinate `w` of the annular cover `|R_Y| - 1 ≤ C(|w| - 1)`, by reflection).

`X` is not removed from `S`, so `γ_X` may cut through `X`, and `α_X` may be outside `D^X`, at distance `≤ C`. Where a disk is needed, take `U_X` := `D^X ∪ X⟨s₁⟩` with its holes filled; its bushes of level `n+1` are the `Y_j`.

**3.7. Contraction.** `f⁻¹(S) ⊂ S`, so `h`-lifts do not increase `S`-length. If `h(z)` is in the core, `z` is within `C` of the core (3.2; if `h(z) ∉ X⟨s₁⟩`, first lift a path of length `≤ C` in the core from `h(z)` to `X⟨s₁/2⟩`; it ends in `E_X`, since the component of `h⁻¹(U_X)` at `X` has degree 2, as `E_X`), and within `C` of a point of `Y*_j ⊂ S∖h⁻¹(S)`. So there the length decreases by a factor `≤ θ = θ(K,b) < 1`. In funnels and collars only "does not increase" is used.

## 4. Lemma L: bounded arcs

*(Second version. In the first one 4.1 was false: for `Z ⊂ Z̃` the radial arcs to a common accessible point can differ by any number of rounds, for example if `Z̃∖Z` is an arc that winds around `Z`. Found by a68c…, `PartB-widths-check.md`, whose repair this is. I checked it as its second reader. Steps 2, 3 there = 4.3, 4.4 here.)*

**4.1. Free ends.** Two families of classes of arcs in `S = S_{n+1}`, the far end *free*:
`δ_r` from `α_X` to the curve `∂Y⟨ε⟩`, the end sliding on it (`r` in a class mod `P_n`); `κ_a`, `a ∈ ℤ/q`, from `α_X` in the access number `a`, outside `X`, to the outer boundary of the core, the end sliding there. (Not to `Y` itself: the length would be infinite.)
Both are cycles of `q` classes, and **the class `i` is exactly the `h`-lift from `α_X` of the class `i+1`**, up to a path of length `≤ C` at the far end: for `δ` by 2(c), since the turn around `Y` slides away; for `κ` since a path outside `X̃` is outside `X`. A curve around `Ỹ` or `X̃` is homotopic in `S` to one around `Y` or `X`.

> **4.2. Lemma L.** *Each class in such a cycle contains an arc near the core of length `≤ C`.*

*Proof.* `g_i` = the shortest arc of the class `i`; it stays in the `C`-neighbourhood of `D^X`. A geodesic that crosses `γ_j` into the funnel `F_j` does not come back. So there are no excursions into funnels; winding around `Y_j` runs along `γ_j` and costs length in the core, at least `1/C` for each round.
(1) *Core length.* By 3.7 `|g_i| ≤ |g_{i+1}| - (1-θ)a_{i+1} + C`, `a_i` = the length in the core. Sum over the cycle: `a_i ≤ C`. If `|γ_X| ≥ 1/C`, this is all.
(2) *`ε' = |γ_X|` small.* In the collar of `γ_X`, of width about `log(1/ε')`, a winding `m` may cost only `2 log m`. There are `≤ C` excursions into the collar, by (1). `W(i)` = the sum of their `|windings|` in rounds. `h` has degree 2 on `X̃`, so a round lifts to half a round, up to `O(1)`. Tightening: the projection to a lift of `γ_X` contracts by `≤ Cε'` outside the lifted collar, and other lifted collars have projections of length `≤ Cε'`; so all this changes the winding by `≤ C` *rounds*, uniformly in `ε'`. Hence `W(i) ≤ ½W(i+1) + C`, and `W ≤ C`. ∎

**4.3. Marks.** For each bush `X` choose, by Lemma L, a point `m_X ∈ ∂X⟨s⟩` and an arc `κ^X` from `m_X` to `α_X`, outside `X`, in the marked access, whose class has length `≤ C`. **It need not be radial.** `R_X` is normalized by `R_X(m_X) > 0`. This is done for `c` and for `c'` separately. Nothing else is needed of a mark: [B2, 6.2] maps marks to marks, and [B2, 5.1] sees only the classes of the paths in the whole tree, in which `κ^X` cancels.
For another access `a` let `κ_a^X` be the arc to `m_X` that differs from `κ^X` by the true turn at `α_X`, less than one round. *Its class has length `≤ C`.* By Lemma L there is a bounded arc `β` of the same free class, so `κ_a^X` = `β` followed by `t` rounds. The loop made of `κ^X` and `β` is then of the form `x(xy)^t`, `x`, `y` the simple loops around the two groups of petals between the access `a` and the marked one; both groups are nonempty. Such a loop has at least `|t| - 2` self-intersections; a loop of length `≤ C` near the core has at most `C`. So `|t| ≤ C`.

**4.4. Rounds.** *The true arc `δ_r`, from `α_X` to `α_{Y_j}` in the marked access, is `β·(r_j rounds about Y_j)·κ^{Y_j}`, `β` a bounded arc of the free class, with `|r_j| ≤ C`.*
*Proof.* Lift the decomposition for `j+1` by `h`. `β` lifts to a bounded arc of the free class, which differs from the chosen one by `≤ C` rounds, as `|γ_j| ≥ 1/C`. `κ^{Y_{j+1}}` lifts to an arc outside `Y_j` of length `≤ C` in `S_{n+2}`; it differs from `κ_a^{Y_j}` (`a` = its access) by `k` rounds. `k` rounds have length `≥ 2 log k - C`, so `k ≤ C`; the change of access is bounded by 4.3. A round lifts to a round, or to half a round if `Y_j` contains the critical point. With 2(c): `|r_j| ≤ λ_j|r_{j+1}| + C`, `λ_j = 1/2` once in the cycle and `1` otherwise. So `|r_j| ≤ ½|r_j| + C` after `q` steps. ∎

**4.5.** So the class of `δ_r` followed by `κ^Y` backwards, from `α_X` to `m_Y`, contains an arc of length `≤ C` near the core. This is what section 5 uses.

## 5. The pieces (new proof of Lemma 6)

`Π_X = X⟨s⟩ ∖ ⋃ int Z⟨2s⟩`, `Z` the bushes `l` levels deeper; root `m_X`, leaves `m_Z`. `T_X` = the trunk of `X`, then for each `Z` the arcs `δ` through the intermediate bushes `X ⊃ Y ⊃ … ⊃ Z`; at each intermediate `Y` the arc goes to `m_Y`, then along `κ^Y` to `α_Y`. The trunk of `X` is `κ^X`.

(a) *Bounded length.* By 4.3-4.5 at the levels `n, …, n+l-1`, and since diameters decrease by a bounded factor per level (3.3), each path in `T_X` from the root to a leaf is homotopic, in `U_X∖⋃Z`, to a path of length `≤ C(l)` with distance `≥ 1/C(l)` from the `Z`. The homotopies for a bush `Y` are in the complement of the next bushes, so in the complement of the `Z`. The part of the path near `Y` is in `U_Y`; push it radially, in the coordinate `R_Y`, into `Y⟨ε⟩ ⊂ X⟨s/2⟩`, `ε = 1/C` (Grötzsch), the deepest `Y` first. Finally push radially, in the coordinate `R_X`, from `U_X` into `X⟨s⟩`; nothing moves in `X⟨s/2⟩ ⊃ ⋃Z⟨2s⟩`. **Outside `X⟨s/2⟩` there is no point of `A` in `U_X`. This is the step "into the piece" of [B2, 4.7].**

(b) *Compactness.* Let `X_k` be bushes, of any levels, `diam = 1`. For a subsequence `X_k → X_∞`, `Z_k → Z_∞`, one type, and `m_{X_k}, m_{Z_k}` converge. By Carathéodory's kernel theorem `R_{X_k}⁻¹` converges on `|w| > 1` to the Riemann map of the *unbounded* component of `ℂ∖X_∞`, up to a rotation that also converges. So `Π_{X_k}` converges, with its parametrized boundary curves, to a piece `Π_∞`; the curves keep definite distances by 3.1, 3.5. There are 2-qc maps `D_k : Π_{X_k} → Π_∞` with the right boundary values, as in [B2, Lemma 6]. By (a) the images of the paths have bounded length, so they are in finitely many classes; for a subsequence the classes are constant. For one `k` there is a qc map to the standard piece in the right class, since the tree is embedded and has the type of `T_*`. So the constants are bounded. ∎
No convergence of combs, no straightening, and no proof that the rotations converge "to the right one" (length and area): the classes are carried by the paths of bounded length.

(c) *Last level.* `N = n+2`, `Π_X = X⟨s⟩` with the points `a ∈ A ∩ X`. Each `a` is in its own bush `Z` of level `n+2`, so distances are `≥ 1/C`. `Z⟨s₁⟩` contains no other point of `A`; so the path to `Z` from (a), continued in this disk to `a`, has the right class.

With [B2, 6.2, 5.1, 5.2, 7] the proof of Theorem B' is complete.

## 6. Question (b)

Not needed any more: section 3 of [F] is not used. I see no plain limit argument over all levels that would shorten it.

If `Bounds b` is *cited* ([DL, Theorem A]), [B2] as it stands is the shorter way to Lean: Lemma L needs geodesics, collars and annular covers. The present version is of use if [DL, Theorem A] itself is to be proved: then "widths bounded" is the last thing needed from it.

## 7. Second reading of PartB-proof-2.md

**I found no error. Under `Bounds b` I consider it proved**, with the remarks below. Read line by line; the quoted statements `Pb.dense_co`, `Pb.transfer`, `Pb.orient`, `TnE.disk`, `TnE.disc`, `TnE.e1` have the form that is used. (`disk` does not state `c(t) ∈ M`; the note proves it. `StrE.X_chain` fits the segments of 4.4, on which `Re s` is constant. `Ly.noDef` is stated for another situation; only its argument is used, as the note says.)

* **Lemma 6.** Holds. (i) `h_k` must be normalized on both sides, to `diam X_k = 1` and to the plane of `f_{y_k}`; then the `K(μ)`-qc maps are precompact. (ii) `E_{y_k} → E_y` on `Re s > 0` is the continuity of the inverse Böttcher map in `y ∈ M`; at the landing points one needs "repelling, uniformly near `y`", true as `E` contains no root. (iii) The rotations: the length-area estimate is right, and it is needed there. (iv) In (a) the disk after cutting has corners; the boundary map must be bi-Lipschitz there. Harmless.
* **4.7, into the piece.** Holds, but one condition is missing: **`Q_X ⊂ V`**, used in "`V∖⋃Y` retracts to it". It follows from `mod ≥ μ` for small `η`; `s` must be chosen with it. That `D` is simply connected: a component of the intersection of two simply connected plane domains.
* **Lemma 3.** Correct. In (3): `d` is determined since `f^k z = f^j d`, `f^{k'}z = f^{j'}d'` give `f^{j+k'}d = f^{j'+k}d'`, so equal indices by (1) and `d = d'` by (2).
* **4.3.** Correct; `2^{-J} ≤ (2/ε₁) Re s_0` is the point. **4.5(b).** Say that the path is in `S'_m`, so it does not cross the rays `t, t⁺` on its boundary.
* **5.1, 5.2.** Correct. The square root of `H_s(z²+c) - c'` exists since this function has winding number 2 about `0`.
* **2.4.** The count `16/(ετ)²` is right.
* *Simplification, also under `Bounds b`:* use the bushes for the bouquets and section 2 above for the arcs. Then 2.2(ii) needs no 4.4, and 4.3-4.6 are needed only for the bound on the length of the arcs.

## 8. What to check first here

1. 4.3, the bound for the change of access (self-intersections of `x(xy)^t`; `PartB-widths-check.md` counts intersections of two arcs instead).
2. 4.4, the lift at the `Y_j` that contains the critical point.
3. 4.2 (2), tightening in rounds, for short `γ_X`.

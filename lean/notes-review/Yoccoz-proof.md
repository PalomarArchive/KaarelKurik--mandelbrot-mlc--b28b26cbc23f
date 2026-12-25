# Yoccoz's theorem: paper proofs of the packages

Plan: `Yoccoz-plan.md`. Interfaces: `MLC/YzItf.lean`. In Lean: `MLC/YzA.lean` (1), `YzB.lean` (2), `YzC.lean` (3.1, 3.3, 3.4), `YzD.lean` (3.2, `star`), `YzE.lean` (4), `YzF.lean` (5, `perRen`), `YzG.lean` (6), `YzH.lean` (7.1), `YzI.lean` (7.2 to 7.4, `exTimes`), `YzJ.lean`, `YzK.lean` (8, `shrink`), `YzL.lean` (9.1), `YzM.lean` (the base, `exists_base`), `YzN.lean` (11, `hdown`),
`YzO.lean`, `YzP.lean` (9.0 and 10.1: the motion and transport), `YzR.lean` (10.6), `YzS.lean` (10.2), `YzT.lean`, `YzU.lean`, `YzV.lean` (10.3 to 10.5), `YzW.lean` (9.2 to 9.6, `exh`). `RootOff` (9.5): `MLC/SepA.lean`, `SepB.lean`.
`YzX.lean`, `YzY.lean`, `YzZ.lean` (10.7, `transfer`), `YzCo.lean` (12, `traps`, `core_lc`), `YzCp.lean` (`core : Bd.Core`). All sections are in Lean.

**Where the Lean proof differs from the text below.**
* 9.0, 10.1: one construction for both. Over a simply connected `U ⊆ W` with `c ∉ E_j(c)`, `j < s`, the set `E_s = G_s ∪ {g ≥ 2^{-s}}` moves; `U` is a disk (depth 0), `W` (depth 0) or `Q_n` (depth `n + 1`). As `Q_n` is simply connected (10.6, which uses only depth 0), transport is done over all of `Q_n` at once, not locally.
* 10.6: the Hurwitz homotopy is `persist`, along the arc `ray ∪ {α}` carried by the motion over `W`.
* 10.3 (b), (c): the point `y₀` is taken at level `≥ ¾ 2^{-(n+k)}`, so `Y_c(y₀) = [c, ψ₀, ℓ]` for all `c ∈ V` by uniqueness of lifts; the way down from `t₁` to `ℓ` is not needed. The zero is simple by differentiating `Y_z(Φ(z)) = Φ(z)` (`own_ray_deriv`), without Koebe.
* 10.5: `∂_z f^k · (1 - Y') ≠ 0` in place of the product formula.
* 10.7: no inverse map and no `transv`; see the text there.
* 9.5: `Sep d r` is replaced by `RootOff W r` (Yoccoz's inequality on the cycle born at `r`).

## 1. The transversal lemma (`transv`; in Lean, `MLC/YzA.lean`)

**Statement.** Let `ρ < 1`. There is `H`, depending only on `ρ`, such that: if `m` is a holomorphic motion of `ℂ` over the unit disk, `v` is holomorphic there, `O` is open, and `g : O → {|s| < ρ}` is continuous and injective with
`m_{g(x)}(x) = v(g(x))` and `∂_s (m_s(x) - v(s)) ≠ 0` at `s = g(x)`, then `g` is metrically quasiconformal with constant `H` at each point. (Surjectivity of `m_s` is not needed.)

Let `S = S(ρ) ≥ 1` be the constant of quasisymmetry (`IsMot.qs`): `|a - z| ≤ |b - z|` implies `|m_s(a) - m_s(z)| ≤ S |m_s(b) - m_s(z)|` for `|s| ≤ ρ`. The result is `H = 8 S`.

Fix `z ∈ O`, `s₀ = g(z)`, `h(s) = m_s(z) - v(s)`, `κ = h'(s₀) ≠ 0`, and `D(x, s) = m_s(x) - m_s(z)`.

**1.1 The parameter against the space.** For `x` near `z` and `s = g(x)`: `D(x, s) = v(s) - m_s(z) = -h(s)`. As `h(s₀) = 0`, for `s` near `s₀`

    |κ|/2 · |s - s₀| ≤ |D(x, g(x))| ≤ 2|κ| · |s - s₀|.          (1)

The constant `κ` depends on `z`, but it occurs on both sides and cancels at the end.

**1.2 The change of the parameter.** Let `|a - z| = |b - z| = r` be small, `s = g(a)`, `s' = g(b)`; we want `|s - s₀| ≤ 8S |s' - s₀|`. If `|s - s₀| ≤ |s' - s₀|` there is nothing to prove; otherwise `|s - s'| ≤ 2|s - s₀|`.
The function `φ(σ) = D(b, σ)` is holomorphic and has no zero, and `|φ| < B` on the disk `|σ - s| < R = (1 - ρ)/2`, with `B` independent of `a`, `b` (the motion is continuous in both variables). `log(φ/B)` has negative real part, so by the Schwarz-Pick lemma for the half plane, for `|s' - s| ≤ R/2`

    |φ(s)| ≤ exp( (4|s - s'|/R) · log(B/|φ(s)|) ) · |φ(s')|.       (2)

This is the claim "the logarithm changes by at most `C|s - s'| log(1/|b - z|)`", with `|φ(s)|` in place of `|b - z|`. **So no Hölder estimate for `m_s` is needed:** by quasisymmetry at the parameter `s` and (1), `|φ(s)| ≥ |D(a, s)|/S ≥ |κ||s - s₀|/(2S)`, so the exponent in (2) is at most

    (8|s - s₀|/R) · log(2SB / (|κ||s - s₀|)) → 0   as s → s₀,

because `x log(C/x) → 0`. For `r` small it is at most `log 2`, and `|φ(s)| ≤ 2|φ(s')|`.

**1.3 End.** `(|κ|/2)|s - s₀| ≤ |D(a, s)| ≤ S|φ(s)| ≤ 2S|D(b, s')| ≤ 4S|κ||s' - s₀|`. ∎

"Small" depends on `z`, `κ`, `B`, but not the constant `8S`; this is what the metric definition asks.

## 2. The puzzle of one map (Y4)

Setting (`Pz Θ c α`): `c ∈ M`, `α` a repelling fixed point, `Θ ⊂ [0,1)` finite, at least two angles, invariant under doubling mod 1, all rays of `Θ` land at `α`. `f = f_c`, `K = K(f)`, `g` = Green function. `[φ]` = the closed ray of angle `φ` with its landing point.
`Θ_n` = the angles `φ` with `2^n φ ∈ Θ` mod 1.

**2.1 Rays pull back.** If `f(w) ∈ [φ]`, the ray `φ` landing at `u`, there are `φ'` with `2φ' = φ` mod 1 and `u'` with `f(u') = u`, such that `φ'` lands at `u'` and `w ∈ [φ']`.
The ray `φ/2` lands at some `u₁`, `f(u₁) = u`, and `φ/2 + 1/2` at `-u₁`. If `w ∈ K`, then `f(w) = u`, `w = ±u₁`. Otherwise `w` is on a ray `ψ` with `2ψ = φ` mod 1.
By induction: **every point of `f^{-n}(α)` is the landing point of a ray of `Θ_n`**, and `f^{-n}(⋃_Θ [θ]) = ⋃_{Θ_n} [φ]`. No assumption on the critical orbit is needed.

**2.2 The skeletons.** For a set `D` of base points let `H_n(D) = {g ≥ 2^{-n}} ∪ ⋃ {[φ] : φ ∈ Θ_n, landing in D}`. It is closed (finitely many closed rays), connected (each `[φ]` meets `{g ≥ 2^{-n}}`, which is connected) and unbounded. `G_n ∪ {g ≥ 2^{-n}} = H_n(ℂ)`.
So for `x ∈ K` off `G_n` the piece `P_n(x)` is the component of `x` in the complement of `H_n(ℂ)`: it is in `{g < 2^{-n}}`.

**2.3 No holes.** Let `F` be closed, connected, unbounded and `x ∉ F`. Then the component `U` of `x` in `ℂ ∖ F` is simply connected. For `a ∉ U` the component of `a` in `ℂ ∖ U` contains `F`: this is clear for `a ∈ F`; otherwise the component `V` of `a` in `ℂ ∖ F` has a boundary point in `F`, and `closure V ⊆ ℂ ∖ U` is connected.
So `ℂ ∖ U` has no bounded component. **All pieces are simply connected.**

**2.4 Maps.** `P_{n+1}(x) ⊆ P_n(x)` for `x ∈ K`. `f(P_{n+1}(x)) = P_n(f(x))`: the image is open, and it is closed in `P_n(f(x))`, since a limit of points of the bounded set `P_{n+1}(x)` whose image is off `G_n` is off `G_{n+1}`.
`0 ∈ P_{n+1}(x)` iff `c ∈ P_n(f(x))`. If not, there is a holomorphic `h = √(w - c)` on `P_n(f(x))`, `h(f(x)) = x`; the sign in `h(f(w)) = ± w` is constant on `P_{n+1}(x)`, so `f` is injective there.

**2.5 Closures.** A point of `K` in `closure P_n(x) ∖ P_n(x)` is in `f^{-n}(α)`.

## 3. The star lemma (Y5)

**3.1 The star.** `S_k` = the component of `α` in the complement of `H_k(ℂ ∖ {α})`. It is open, bounded, simply connected; `S_{k+1} ⊆ S_k`, `f(S_{k+1}) ⊆ S_k`; a piece of depth `k` with `α` in its closure is in `S_k`. (This replaces "the pieces at `α` fill a neighborhood": no order of rays, no sectors.)

**3.2 If `c ∈ S_k` for all `k`, then `c` is renormalizable.** Let `t, t'` bound the critical value sector `Sec` at `α`, `q` the period of the angles, `Sec'` the region between `t, t'` and the pair `a = t + ℓ/2^q`, `b = t' - ℓ/2^q`, which lands at `y'`, `f^q(y') = α`, `y' ≠ α` (`LitRen.Crit`, `Pull`; `Tn.exists_data`). `f^q` maps `Sec'` into `Sec`.
Let `x ∈ Sec` be in all `S_k`. Then `x ∈ Sec'`: `x` is not on the four rays, and it is not in the sector of `(a, b)` at `y'`, since `S_q` is connected, contains `α`, and does not meet `[a] ∪ [b]`. By induction `f^{qj}(c) ∈ Sec'` for all `j`. So `c` is in the filled Julia set of the restriction at the critical value (`Data.Kf`), and `Tn.Zero` gives the renormalization of period `q`.

**3.3 Otherwise the stars shrink.** Let `c ∉ S_k`, `S = S_k`, `h : S → ℂ` the branch of `√(w - c)` with `h(α) = α`.
* `h(f(w)) = w` for `w ∈ S_{k+1}`: the sign is constant.
* `h(S) ⊆ S`. The set `h(S)` is connected and contains `α`. Let `h(w)` be on `[φ]`, `φ ∈ Θ_k`, landing at `u ≠ α`. Then `w = f(h(w)) ∈ [2φ]`, which lands at `f(u)`; as `w ∈ S`, `f(u) = α`, `u = -α`. Along the ray `2φ`, from `α` to `w`, `h` is a lift that starts at `α`; so it runs on the ray `φ + 1/2`, which lands at `α`, and not on `φ`. Contradiction.
* `-α ∉ closure S_{k+1}`: if `w_j → -α`, then `f(w_j) → α`, `w_j = h(f(w_j)) → h(α) = α`.
* Let `E = ⋂ closure S_n`, compact, in `K`, `f(E) ⊆ E`. `E ⊆ S`: a point `x ∈ E ∖ S` is on some `[φ]` and in `K`, so it is the landing point, `f^k(x) = α ≠ x`; then some iterate of `x` is `-α`, and it is in `E`, against the third item.
* So `h(f(x)) = x` for `x ∈ E` (continuity). Let `χ : S → 𝔻` be conformal, `χ(α) = 0`, and let `|χ|` have its maximum over `E` at `x`. `χ h χ⁻¹` fixes `0` with derivative `1/f'(α)`, of modulus `< 1`; so by Schwarz's lemma `|χ(x)| = |χ(h(f(x)))| < |χ(f(x))|` unless `f(x) = α`. As `f(x) ∈ E`, `f(x) = α`, `x = h(α) = α`, and `E = {α}`.
So `closure S_n` is in any given neighborhood of `α` for large `n`. (This is shorter than plan 4.4: the injectivity of `f` on `S_{k+1}` gives the third item at once, no iteration and no limit set are needed.)

**3.4 Preimages.** Let `f^s(z) = α`, `O` a neighborhood of `z`. Take a closed disk `B ⊆ O` around `z` whose boundary does not meet the finite set `f^{-s}(α)`, and `δ > 0` with `|f^s - α| > δ` on `∂B`. Let `closure S_{n-s} ⊆ {|w - α| < δ}`. If `z ∈ closure P_n(x)`, then `f^s(P_n(x))` is connected, off `G_{n-s}`, with `α` in its closure, so it is in `S_{n-s}`; so the connected set `closure P_n(x)` contains `z` and does not meet `∂B`. ∎

## 4. The capacity lemma (`Cap`)

`F` connected, `a, b ∈ F`, `Re a < Re b`, `u ≥ 1` on `F`, `u = 0` for `|z| ≥ R`. Let `Re a < x < Re b`. The line `Re = x` meets `F`, since `Re F` is an interval; say in `x + iy₁`. There `u ≥ 1`, so `|y₁| < R`, and `u(x - iR) = 0`. For almost all `x`, `u` is absolutely continuous on the line, so
`1 ≤ ∫_{-R}^{R} |∂_y u| dy ≤ ∫_{-R}^{R} v dy ≤ (2R)^{1/2} (∫ v² dy)^{1/2}`, that is `∫ v(x + iy)² dy ≥ 1/(2R)`. Integrate over `x ∈ (Re a, Re b)` (Tonelli). ∎

## 5. A periodic critical nest gives a renormalization (`perRen`)

`P_n = P_n(0)`, `f^n(0) ≠ α` for all `n`, `q ≥ 1` and `f^q(0) ∈ P_n` for all `n`. Claim: `c` is renormalizable.

**5.1 The nest is at an iterated preimage `z` of `α`**, that is `f^s(z) = α` and `z ∈ closure P_n` for all `n`. Then `f^{qk}(0) ∈ P_n` for all `k`, `n`. Apply `f^{qs+1}` to `P_{k+qs+1}`: `α = f^{qs+1}(z)` is in the closure of `P_k(c)`. So `c ∈ S_k` for all `k`, and 3.2 applies. No minimality of `q` and no order of the pieces at `α` is needed.

**5.2 Otherwise.** Let `q` be minimal. By compactness each `P_m` contains the closure of a later `P_N` (the points of `closure P_N ∖ P_m` in all closures would be iterated preimages of `α`). Take `m` with `f^i(0) ∉ P_m` for `0 < i < q`, `V_k = P_{m+qk}`, `g = f^q`. `f : V_1 → P_{m+q-1}(c)` is the quadratic map, and `f^{q-1}` is injective on `P_{m+q-1}(c)`; so `V_{k+1} = V_1 ∩ g^{-1}(V_k)`.
`closure V_1 ⊆ V_0` can fail, but `closure V_j ⊆ V_0` for some `j`.

**5.3 Interpolation.** Let `T(X) = V_1 ∩ g^{-1}(X)`, so `T^j(V_0) = V_j`. Take simply connected `V_j ⋐ O_0 ⋐ O_1 ⋐ ... ⋐ O_{j-1} ⋐ V_0` (images of round disks under a Riemann map of `V_0`), and `V` = the component of `0` in `⋂_{i<j} T^i(O_i)`. Then `closure T(V) ⊆ V`: for `i ≥ 1`, `T(V) ⊆ T^i(O_{i-1})`, whose closure is in `T^i(O_i)`; for `i = 0`, `T(V) ⊆ T^j(V_0) ⊆ O_0`.
A component of an intersection of two simply connected plane domains is simply connected. So `g : T(V) → V` is quadratic-like. The small Julia sets `f^i(E)`, `i < q`, are in the different pieces `P_m(f^i(0))`.

## 6. Pieces that touch (`star_lift`, `exists_ring`)

**6.1** Let `k ≥ 1`. If `closure P_{N+k}(x) ⊄ P_N(x)`, then `f^N(x) ∈ S_k`. By `f^N` this is the case `N = 0`: `closure P_k(x)` meets `G_0` in a point `u`. `u` has level `≤ 2^{-k} < 1`, so it is on a ray `[θ]`, `θ ∈ Θ`. If `u` has a level `< 2^{-k}`, or `u = α`, then `u ∈ S_k` and `S_k` is open, so it meets `P_k(x)` and contains it. If `u` is the corner (level `2^{-k}` on the ray `θ`), the points near `u` of level `< 2^{-k}` are on rays with angles near `θ`; these are joined to the ray `θ` by an arc of an equipotential that meets no other angle of `Θ_k`.

**6.2** If the whole critical orbit is in `S_1`, then `c ∈ S_k` for all `k`. One step: let `c ∈ S_k`, `y ∈ S_1`, `f(y) ∈ S_k`; then `y ∈ S_{k+1}`. `B = f^{-1}(S_k)` is connected (it contains `0`), and contains `α` and `y`. The closed sets `ℂ ∖ B` and `H_1 = H_1(ℂ ∖ {α})` do not separate `α` from `y`, and their intersection is connected: it consists of `{g ≥ 1/2}` and the parts of level `≥ 2^{-k-1}` of the rays at `-α`. By Janiszewski's theorem (`MilS.jan_closed`) the union does not separate them. The component of `α` in its complement does not meet `H_{k+1}(ℂ ∖ {α})`: a ray of `Θ_{k+1}` in it would be on a ray of `f^{-1}`(ray at `α`), that is at `-α`.

**6.3** If `c` is not renormalizable, `closure P_{n+1}(0) ⊆ P_n(0)` for some `n`. Otherwise `f^n(0) ∈ S_1` for all `n` by 6.1, and 6.2, 3.2 apply.

## 7. The times (`exTimes`)

**7.1 Tableaux.** `a i n` = "`f^i(0) ∈ P_n(0)`". Rules (`Tab`): `a 0 n`; monotone in `n`; `a i (n+j)` implies `a (i+j) n ↔ a j n`; Milnor's third rule `semi`; recurrent; not periodic. The ring of depth `n + k` is a child of the ring of depth `n` if `a k (n+1)` and `¬ a j (n+k-j)` for `0 < j < k`. Milnor's Lemma 1: parent and child determine each other's time; an excellent ring has two children, and they are excellent; an only child is excellent.
So in the tree of descendants of `n₀` there is a ring all of whose descendants have at least two children, hence `≥ 2^i` in generation `i` after it, and `∑ 2^{-generation} = ∞`.

**7.2 Recurrent case.** Not periodic by 5. Take `n₀` from 6.3, `r = 1`, `w = w' = 0`, `S` = the `k` for which the ring of depth `n₀ + k + 1` around `0` is a descendant of generation `g + 1`, `N_k = 2^g`. On the ring `P_{n₀+k}(c) ∖ P_{n₀+k+1}(c)` no iterate meets `0`, and `f^k` has degree at most `2^g` there.

**7.3 Nonrecurrent case.** `f^i(0) ∉ P_N(0)` for `i > 0`; so all `f^k : P_{N+k}(c) → P_N(f^k(c))` are injective, `N_k = 1`. There is `r > 0` such that `closure P_{N+r}(f^i(0)) ⊆ P_N(f^i(0))` for infinitely many `i`: otherwise, by 6.1, for each `k` almost all `f^i(0)` are in `S_k`, so `f^i(0) → α`; an orbit that converges to a repelling fixed point reaches it. There are finitely many pieces of depth `N + r`, so one of them is hit for infinitely many `i`; take a subsequence with gaps `≥ r`, from `k ≥ r` on. This is simpler than plan 4.6: no limit set, no `-α`.

**7.4 A new field of `Times`.** `tame`: `0 ∉ f^i(P_{n+k}(c))` for `i + 1 < r`. It is empty in 7.2 (`r = 1`) and true for all `i < k` in 7.3. It is needed in 10.2 and I do not see that it follows from the other fields.

## 8. The critical value nest shrinks (`shrink`)

**8.1 Sum of capacities (`cap_sum`).** Let `F` be connected, `a, b ∈ F`, `Re a < Re b`, and for `k ∈ S` let `u_k`, `v_k` be as in 4 with `∫ v_k² ≤ C N_k`, the `v_k` with disjoint supports. Then `∑ 1/N_k < ∞`. For a finite `A ⊆ S` apply 4 to `u = ∑_A t_k u_k`, `t_k = N_k^{-1}/∑_A N_j^{-1}`: `u ≥ 1` on `F`, and `∫ v² = ∑ t_k² ∫ v_k² ≤ C/∑_A N_j^{-1}`. The left side in 4 does not depend on `A`. **This replaces the moduli of annuli and Grötzsch's inequality.**

**8.2 Area formula (`area_le`).** If `F` is differentiable and locally injective on `A` with at most `N` preimages for each point, `∫_A |det F'| g(F) ≤ N ∫ g`.

**8.3** Let `x ≠ c` be in all `P_n(c)`; after a rotation `Re x < Re c`. Let `h` be a Lipschitz function, `1` on `closure P_{n+r}(w')`, `0` off `P_n(w)`; `u_k = h ∘ f^k` on `P_{n+k}(c)` and `0` elsewhere, `F = ⋂ closure P_m(c)`. `u_k` is locally Lipschitz (a segment that leaves `P_{n+k}(c)` crosses the graph, where `h ∘ f^k = 0`). `v_k = Lip(h) |(f^k)'|` where `u_k ≠ 0, 1`. The supports are disjoint by `sep`, and 8.2 gives `∫ v_k² ≤ Lip(h)² N_k area(P_n(w))`. By 8.1 the sum converges, against `div`. ∎

## 9. Exhaustion (`Exh`; plan 4.7)

Setting: `Base Θ W α`, `d ∈ W ∩ Mrep` not renormalizable, `r` with `M ∩ closure W ⊆ W ∪ {r}` and `RootOff W r` (first version: `Sep d r`). `v = c` is the critical value of `f_c`, `z_i(c) = f_c^i(0)`. `𝒢_n = {c ∈ W | c ∈ G_n(c)}`, closed in `W`, `Q_n` = the component of `d` in `W ∖ 𝒢_n`. Note

    z_i(c) ∈ G_s(c)  iff  c ∈ 𝒢_{i+s-1}     (i ≥ 1; for i = 0, s ≥ 1 the same),   𝒢_n ∩ {level < 2^{-n-1}} ⊆ 𝒢_{n+1}.          (1)

**9.0 Local motion** (from Y3). Let `c₀ ∈ W ∖ 𝒢_{s-1}`. For `c` in a disk around `c₀` there are homeomorphisms `h_c` of `ℂ`, continuous in `(c, z)`, `h_{c₀} = id`, with `h_c(G_s(c₀)) = G_s(c)`, `h_c(α(c₀)) = α(c)`, and `h_c` takes the point of level `t ≤ 1` on the ray `θ ∈ Θ` to the point of the same name.
**Consequence (transport).** Let `X(c)`, `Y(c)` be continuous on `Q_m`, `m ≥ s - 1`, never on `G_s(c)`. Then "`X(c) ∈ P_s(c; Y(c))`" is constant on `Q_m`: it is locally constant, because `h_c^{-1}(X(c))` stays in one component of `ℂ ∖ G_s(c₀)`, and `Q_m` is connected. Only small disks are used here; that `Q_m` is simply connected is not needed.

**9.1 Nonrepelling cycles (`Pz.nonrep`, in Lean).** Let `f^p(x) = x`, `|(f^p)'(x)| ≤ 1`. Then `f^p(0) ∈ P_s(0)` for all `s`.
`x` is not on the graphs, since `α` repels. If `0 ∈ P_{s+2p-j}(f^j(x))` for some `j < p`, then `0 ∈ P_{s+p}(f^j x)` and `f^p(0) ∈ P_s(f^{j+p}(x)) = P_s(f^j(x)) = P_s(0)`. Otherwise `f^p : X = P_{s+2p}(x) → Y = P_{s+p}(x)` is conformal, `X ⊆ Y`; the inverse maps `Y` into itself with derivative of modulus `≥ 1` at the fixed point `x`, so by Schwarz's lemma it is onto, `X = Y`. But then `f^p` maps `Y` to itself and multiplies levels by `2^p`, while `Y` contains points of positive level and is in `{g < 2^{-s-p}}`.
**With this, no hyperbolic parameters, no `clo` and no immediate basins are needed**, against the plan.

**9.2 The compact set `K = ⋂ closure Q_m`.** On `Q_m` the level `G_M` is `< 2^{-m}` (it is continuous, `0` at `d`, and never `2^{-m}`). So `K ⊆ M`, `K` is a continuum, `d ∈ K ⊆ closure W`, hence `K ⊆ W ∪ {r}`.

**9.3 `K ∩ W` does not meet any `𝒢_m`.** Suppose `u ∈ K ∩ W ∩ 𝒢_m`. Then `u ∈ M` and `f_u^m(u) = α(u)` (`own_mis`). Let `K₁ ≥ 1` be arbitrary. Let

    T(c) = G_{K₁}(c) minus α(c) and the points of level < 2^{-K₁} on the rays θ ∈ Θ.

(a) *There are `ρ > 0` and a neighborhood of `u` in which `T(c)` does not meet the ball of radius `ρ` around `α(c)`.* `f_c^{K₁}` is injective on a ball `B_c` around `α(c)` of fixed radius, for `c` near `u`, because `(f_u^{K₁})'(α(u)) ≠ 0`. Doubling is a permutation of `Θ` (`θ` and `θ + 1/2` cannot both land at `α`, because `α ≠ -α`). Let `w ∈ G_{K₁}(c)` be near `α(c)`. Then `f_c^{K₁}(w)` is `α(c)` or the point of level `t` on a ray `θ ∈ Θ`, `t` small; let `θ' ∈ Θ`, `2^{K₁}θ' = θ`. The point of level `t/2^{K₁}` on the ray `θ'` has the same image, and is in `B_c` if `t` is small, because the rays land uniformly near `u` (`DynR.stab`). So it is `w`, and `w ∉ T(c)`.
(b) For `c → u`, `z_{m+1}(c) - α(c) = f_c^m(c) - α(c) → 0`. Choose `c ∈ Q_{m+K₁}` so near `u` that `z_{m+1}(c)` is in the ball of (a). So for this `c`, `z_{m+1}(c)` is in the component of `α(c)` in `ℂ ∖ T(c)`.
(c) By (1) `z_{m+1}` is never on `G_{K₁}(c)` for `c ∈ Q_{m+K₁}`. The `h_c` of 9.0 respect `T`, so as in 9.0 the statement of (b) is constant on `Q_{m+K₁}`, and holds for `d`. For `d` the component of `α(d)` in `ℂ ∖ T(d)` is in the star `S_{K₁}`. So `z_{m+1}(d) ∈ S_{K₁}(d)` for all `K₁`.
(d) `d` is not renormalizable, so the stars shrink to `α(d)` (3.2, 3.3): `z_{m+1}(d) = α(d)`, and the critical orbit of `d` is finite. Contradiction. ∎
This is the point that the plan passed over ("or it is on the graph"). It needs no parameter rays that land at `u`.

**9.4 `K ∩ W ⊆ Mrep`.** Let `u ∈ K ∩ W`. By 9.3 `u ∈ Q_m` for all `m`: `u ∈ closure Q_m`, `u ∈ W ∖ 𝒢_m`, and `Q_m` is closed in `W ∖ 𝒢_m`.
(a) *Nonrepelling cycle of period `p`.* By 9.1 `z_p(u) ∈ P_s(u; 0)` for all `s`. By 9.0 with `X = z_p`, `Y = 0` on `Q_{s+p}`: `z_p(d) ∈ P_s(d; 0)` for all `s`, so `d` is renormalizable by 5. Contradiction.
(b) *Finite critical orbit*, `z_{l+k}(u) = z_l(u)`, `k ≥ 1`, and we may take `l ≥ 1`. By 9.0 `z_{l+k}(d) ∈ P_s(d; z_l(d))` for all `s`. The nest of `z_l(d)` is a point: if `y` is in all `P_s(z_l)`, choose `x_s ∈ P_{s+l-1}(d; d)` with `f_d^{l-1}(x_s) = y`; there are finitely many preimages of `y`, so one `x` occurs infinitely often, it is in all pieces of the nest of `d`, `x = d` by 8, `y = z_l(d)`. So `z_{l+k}(d) = z_l(d)`, against `d ∈ Mrep`. ∎

**9.5 `r ∉ K`.** In Lean this is `RootOff W r`, applied to `K` with 9.4. First version, with `Sep d r`: let the rational rays `θ, θ'` land at `v` and separate `d` from `r`; `d`, `r` are not on `L = cut θ θ' v`, and `M ∩ L = {v}` (`line_cut`). If `r ∈ K`, then the connected set `K ∋ d, r` meets `L`, and `K ⊆ M`, so `v ∈ K`. `v ≠ r`, so `v ∈ K ∩ W`, and `v ∈ Mrep` by 9.4. But rational parameter rays do not land in `Mrep` (`hland`). Contradiction. ∎
So only the assumption `Sep d r` was used.

**9.6 End.** `K ⊆ W ∖ 𝒢_n` is connected and contains `d`, so `K ⊆ Q_n`, for each `n`. `Q_n` is open and the compact sets `closure Q_m` decrease to `K`; so `closure Q_m ⊆ Q_n` for some `m`. And `⋂ Q_n ⊆ K ∩ W ⊆ Mrep`. ∎

## 10. Transfer: the zeros (plan 4.8, steps 1 to 3)

**Steps 2 and 3 of the plan are done together:** the lifted motion of step 3 gives the count of step 2, with simple zeros, and only one zero has to be counted.

**10.1 Setting.** `Times` with `n, r, w, w', S, N`; `s₀ = n + r`, `U = Q_{s₀}`; `k ∈ S` so large that `closure V ⊆ U` for `V = Q_{n+k}`. `U`, `V` are simply connected (10.6). Let `P = P_n(d; w)`, `P' = P_{n+r}(d; w')`, `A = P ∖ closure P'`, `D = P_{n+k}(d; d)`, `Ã = {y ∈ D | f_d^k(y) ∈ A}`. `[c, φ, t]` = the point of level `t` on the ray `φ` of `f_c`; it exists, and depends holomorphically on `c`, for `t > g_c(c)/2`. Levels in `U` are `< 2^{-s₀}`.
**The motion.** `H_c(z)`, `c ∈ U`, `z ∈ ℂ`, holomorphic in `c`, homeomorphisms in `z`, `H_d = id`, with `H_c(G_j(d)) = G_j(c)` for `j ≤ s₀`, and

    H_c([d, φ, t]) = [c, φ, t]   for all φ and all t ≥ 2^{-s₀}.          (2)

So one moves `G_{s₀} ∪ {g ≥ 2^{-s₀}}`, not only the graph (the two parts meet in the equipotential `2^{-s₀}`, where they agree by uniqueness of lifts), and extends by Slodkowski's theorem over `U`.
As `c ∈ V` is not in `𝒢_{n+k}`: `f_c^k(c) ∉ G_n(c)` on `V`, and `f_c^k(c) ∈ G_n(c)` on `∂V`. By (1), and constancy as in 9.0, `f_c^k(c) ∈ H_c(P)` on `V`, and `f_c^k(c) ∈ H_c(P')` on `Q_{n+r+k}`. (Step 1.)

**10.2 The lift.** *Let `x_k ∈ A`, and let `X_k(c) = H_c(x_k)`. Suppose that for some `c₁ ∈ V` a point `x_0` with `f_{c₁}^k(x_0) = X_k(c₁)`, `x_0 ∈ P_{n+k}(c₁; c₁)` is given. Then there are unique holomorphic `X_j` on `V`, `0 ≤ j ≤ k`, with `X_{j+1} = X_j² + c`, `X_0(c₁) = x_0`; and `X_j(c) ∈ P_{n+k-j}(c; f_c^j(c))`, `X_{j}(c) ≠ c` for `j ≥ 1`.*
Going down from `j = k`: `X_{j-1} = √(X_j(c) - c)` exists on the simply connected `V` if `X_j` never has the value `c`.
`X_j(c)` is not on `G_{n+k-j}(c)`, because `f_c^{k-j}(X_j(c)) = H_c(x_k) ∉ G_n(c)`. So "`X_j(c) ∈ P_{n+k-j}(c; f_c^j(c))`" is constant on `V`, and true at `c₁`. Let `1 ≤ j ≤ k`. "`c ∈ P_{n+k-j}(c; f_c^j(c))`" is also constant on `V`.
* *If it is false*, then `X_j(c) ≠ c`.
* *If it is true*, then at `d`: `0 ∈ f_d^{j-1}(D)`. By `tame`, `j ≥ r`. By `unb`, `0 ∈ f_d^{j-1}(P_{n+r+k}(d; d))`, so `d ∈ P_{n+r+k-j}(d; f_d^j(d))` and `f_d^{k-j}(d) ∈ P'`. Now "`f_c^{k-j}(c) ∈ H_c(P')`" is constant on `V`, because `f_c^{k-j}(c) ∈ G_{n+r}(c)` would mean `c ∈ 𝒢_{n+r+k-j}`, and `n + r + k - j ≤ n + k`. So it is true on `V`. If `X_j(c) = c`, then `f_c^{k-j}(c) = H_c(x_k) ∈ H_c(A)`, which is disjoint from `H_c(P')`. ∎

**This is where `tame` is needed.** For `j < r` the critical value could enter the moving ring `A_j` for some `c ∈ V`, although it is not in it at `d`.

For `y ∈ Ã` take `c₁ = d`, `x_0 = y`, and write `Y_c(y) = X_0(c)`. It is continuous in `(c, y)`, and `f_c^k(Y_c(y)) = H_c(f_d^k(y))`.

**10.3 Claim: for each `y ∈ Ã` the function `F_y(c) = c - Y_c(y)` has at most one zero in `V`, counted with multiplicity.**
*(a) The number is locally constant in `y ∈ Ã`.* If `c_i` are zeros of `F_{y_i}`, `y_i → y ∈ Ã`, `c_i → c* ∈ ∂V`, then `f_{c_i}^k(c_i) = H_{c_i}(f_d^k(y_i))`; in the limit (here `closure V ⊆ U`) `H_{c*}(f_d^k(y)) = f_{c*}^k(c*) ∈ G_n(c*)`, so `f_d^k(y) ∈ G_n(d)`, a contradiction. So near `y` all zeros are in a compact part of `V`. The zeros of `F_y` are isolated (else `F_y = 0` on `V`, and the zeros would reach `∂V`). Cover them by small disks and apply Rouché's theorem on each disk (`rouche`, Tau Ceti, prebuilt); on the rest of the compact part `|F_y|` has a positive minimum.
*(b) Each component `Ω` of `Ã` contains a point `y₀` with `2^{-s₀} < g(f_d^k(y₀)) < 2^{-n}`.* `Ω` contains a point of positive level: otherwise `Ω ⊆ K(f_d)`, and `∂Ω ⊆ K(f_d) ∩ (G_{n+k} ∪ G_{s₀+k})` is finite, impossible for a bounded open set (`Tn.no_finite`). From a point `[d, ψ, τ] ∈ Ω` move up on its ray while the level of the image is `< 2^{-n}`. It stays in `D`, since `ψ ∉ Θ_{n+k}`. Its image stays off `closure P'`: above level `2^{-s₀}` this is clear. If `[d, φ, t] ∈ closure P'`, then `[d, φ_i, t_i] ∈ P'` with `φ_i → φ`, `t_i → t`; the part of the ray `φ_i` of level `< 2^{-s₀}` is in one piece; so `[d, φ, t']` is in `closure P'` for all `t' < t` too, and the image point where we started would be in it.
(Neither "`A` is connected" nor "`Ã` is an annulus" is needed.)
*(c) The count at `y₀ = [d, ψ₀, ℓ]`*, `φ₀ = 2^k ψ₀`, `2^{-s₀} < 2^k ℓ < 2^{-n}`. Let `L = 2^{-(n+k)}`, and `t₁ < L`, `t₁ > L/2`, `t₁ ≥ ℓ`. The points `[d, ψ₀, t]`, `ℓ ≤ t ≤ t₁`, are in `Ã` by (b).
On `V` levels are `< L < 2t₁`, so `[c, ψ₀, t₁]` is defined on `V`, and by (2) it is a lift of `H_c([d, φ₀, 2^k t₁]) = [c, φ₀, 2^k t₁]` with the right value at `d`. By uniqueness

    Y_c([d, ψ₀, t₁]) = [c, ψ₀, t₁]   for all c ∈ V.

Now fix `c ∈ V` of level `< 2ℓ`. For `t` from `t₁` down to `ℓ`, `Y_c([d, ψ₀, t])` and `[c, ψ₀, t]` are both lifts of `[c, φ₀, 2^k t]` by `f_c^k` without critical points on the way, equal at `t₁`. So

    Y_c(y₀) = [c, ψ₀, ℓ]   for c ∈ V of level < 2ℓ.          (3)

Let `c` be a zero, `c = Y_c(y₀)`. Its level is `g_c(Y_c(y₀)) = 2^{-k} g_c(H_c(f_d^k(y₀))) = ℓ`. By (3) `c = [c, ψ₀, ℓ]`, that is, `c` is the point of level `ℓ` on the parameter ray `ψ₀`. So there is at most one (`ExtMap.inj`).
*It is simple.* Let `b(c, ξ)` be the inverse of the Böttcher coordinate of `f_c`, `Ξ(c)` the coordinate of `c` in the parameter plane, `ξ₀ = exp(ℓ + 2πiψ₀)`. Near the zero, `F_{y₀}(c) = b(c, Ξ(c)) - b(c, ξ₀)`. `b(c, ·)` is univalent on a disk of fixed radius around `ξ₀`, so by Koebe `|b(c, ξ) - b(c, ξ₀)| ≥ κ|ξ - ξ₀|`, and `|Ξ(c) - ξ₀| ≥ κ'|c - c₀|`, because `Ξ` is conformal. So `F_{y₀}'(c₀) ≠ 0`. (No derivative of `b` in the parameter is needed.) ∎

**10.4 The count (step 2).** *For `x ∈ A` there are at most `N_k` points `c ∈ V` with `f_c^k(c) = H_c(x)`.*
Let `c₁` be one. Apply 10.2 to `x_k = x`, this `c₁`, and `x_0 = c₁`: we get `X_0` on `V`, `X_0(c₁) = c₁`. Let `y = X_0(d)`. Then `y ∈ P_{n+k}(d; d) = D` and `f_d^k(y) = x`, so `y ∈ Ã`, and `X_0(c) = Y_c(y)` by uniqueness. So `c₁` is the zero of `F_y`, and `c₁ ↦ y` is injective by 10.3. By `deg` there are at most `N_k` such `y`. ∎

**10.5 Simple zeros (step 3).** In 10.4, `∂_c (f_c^k(c) - H_c(x)) ≠ 0` at `c₁`: from `f^{j+1}(a) - f^{j+1}(b) = (f^j(a) - f^j(b))(f^j(a) + f^j(b))`

    f_c^k(c) - H_c(x) = f_c^k(c) - f_c^k(X_0(c)) = F_y(c) · ∏_{0 ≤ j < k} (f_c^j(c) + X_j(c)).

At `c₁` the factors are `2 X_j(c₁) ≠ 0`, because `X_{j+1}(c₁) ≠ c₁`, and `F_y` has a simple zero. ∎ This is the hypothesis of the transversal lemma (1), with `x ↦ c` replaced locally by the inverse of `Z_k(c) = H_c^{-1}(f_c^k(c))`.

**10.6 `Q_n` is simply connected.** It is enough that a bounded open `B` with `∂B ⊆ Q_n` is in `Q_n`. As `W` is simply connected, `B ⊆ W`. Suppose `c₁ ∈ B ∩ 𝒢_n`. If `c₁` has level `2^{-n}`, let `c₂ = c₁`. Otherwise `f_{c₁}^n(c₁) = [c₁, θ, t₁]` with `θ ∈ Θ`, `0 ≤ t₁ ≤ 1`, where `[c, θ, 0] = α(c)`. The functions `E_t(c) = f_c^n(c) - [c, θ, t]`, `0 ≤ t ≤ 1`, are holomorphic in `c ∈ W`, continuous in `(c, t)`, and have no zero on `∂B`, since `∂B` does not meet `𝒢_n`. By Hurwitz's theorem the set of `t` for which `E_t` has a zero in `B` is open and closed; so `E_1` has a zero `c₂ ∈ B`, and `c₂` has level `2^{-n}`.
But `{G_M ≥ 2^{-n}}` is connected and unbounded, and does not meet `∂B ⊆ Q_n`, so it does not meet `B`. Contradiction. So `B ∪ Q_n` is in `W ∖ 𝒢_n` and connected, `B ⊆ Q_n`. ∎ No winding numbers, and no landing of parameter rays.

**10.7 What is left of 4.8** (steps 4 and 5). `u_k = h ∘ Z_k` on `V_k = Q_{n+k}`, `0` elsewhere, `h` as in 8.3. The supports of the `v_k` are in `{c ∈ V_k | Z_k(c) ∈ A}`, and are disjoint because `Z_k ∈ P'` on `Q_{n+r+k} ⊇ V_{k'}`, `k' ≥ k + r`. `Z_k` is locally the inverse of a map as in 1, metrically quasiconformal with a constant that does not depend on `k` (all `V_k`, `k ≥ k₀`, are in a part of `U` of hyperbolic radius `< ρ`). 10.4 and `area_le` in the form for quasiconformal maps give `∫ v_k² ≤ C N_k`; `cap_sum` gives the contradiction. The finitely many `k < k₀` of `S` are dropped; `div` is not changed.
*The regularity of `Z_k`, directly* (`near_cond`, `exists_mqc`). In the coordinate `s` of the disk `Z_k` is `X(s) = m_s⁻¹(v(s))`. Let `x₀ = X(s₀)`, `F(s) = m_s(x₀) - v(s)`, `κ = F'(s₀) ≠ 0` (10.5). For `a`, `b` near `s₀` with `|a - s₀|`, `|b - s₀|` comparable up to `2`: `m_a(X(a)) - m_a(x₀) = -F(a)`, of size `|κ| |a - s₀| (1 + o(1))`, the same for `b`.
The function `s ↦ m_s(X(a)) - m_s(x₀)` has no zero; by Harnack (`harnack`, as in 1) it changes between `s = a` and `s = b` by a factor at most `exp(C |a - s₀| log(C / |a - s₀|)) ≤ 2`. So `|m_b(X(a)) - m_b(x₀)| ≤ 16 |m_b(X(b)) - m_b(x₀)|`. Now `m_b⁻¹` is quasisymmetric: `σ ↦ m_{μ(σ)} ∘ m_b⁻¹`, `μ` the automorphism of the disk with `μ(0) = b`, is a holomorphic motion, and `m_b⁻¹` is its time `-b`; so the constant is that of `IsMot.qs` for `|s| ≤ ρ`.
This gives `|X(a) - x₀| ≤ S |X(b) - x₀|`, `S = S(ρ)`. `X` is injective near `s₀` because `∂_s (m_s(x) - v(s))` is near `κ` for `(s, x)` near `(s₀, x₀)` (`near_inj`). ∎
*The sum* (`ring_sum`) is a general theorem: a continuum `F`, rings `(Z_k)⁻¹(O ∖ K)` around it, disjoint, `Z_k` locally metrically quasiconformal there with one constant and at most `N_k` points in each fiber; if `∑ 1/N_k = ∞`, then `F` is a point.

## 11. Down a copy (`hdown`)

Let `ψ` be a hybrid conjugacy from `g = f_b^n` on `K(g|U)` to `f_y`, `b ∈ Mrep`. Then `y ∈ Mrep`.
*Cycles.* Let `f_y^k(w) = w`, `|(f_y^k)'(w)| ≤ 1`. `w = ψ(ζ)`, `g^k(ζ) = ζ`, and `(g^k)'(ζ) = (f_y^k)'(w)`: this is `TnF.mult_same` for `k = 1`; for `k > 1` the same proof on the open set of the points near `ζ` whose first `k` iterates are in the domain of `ψ` (`mult_per`; the metric condition of `HybVia` is inherited, and in the attracting cases `ζ` is an interior point of the filled Julia set). So `b` has a nonrepelling cycle.
*Critical orbit.* `ψ(0) = 0`, because `g` is even; `ψ` is injective; so if `f_y^i(0) = f_y^j(0)`, then `f_b^{ni}(0) = f_b^{nj}(0)`.
For a single `Tun.Tuned n t t' r τ` and `y ≠ 1/4` this is the field `cls`. For `y = 1/4`, `τ(y) = r` has a cycle of multiplier `1` (`Tn.root_data`), so `r ∉ Mrep`; this is so for satellites and for primitive copies.

## 12. Local connectivity at `d` (`MLC/YzCo.lean`)

`⋂ Q_n = {d}` by 9 and 10, so for `δ > 0` there is `m` with `closure Q_m` a compact part of `W ∩ B(d, δ)`. Let `c ∈ M ∩ ∂Q_m`. Then `c ∈ W`, and `c` is on its own graph of depth `m` (else `c ∈ Q_m`), so `f_c^m(c) = α(c)` (`own_mis`). The function `c ↦ f_c^m(c) - α(c)` is holomorphic on the connected set `W` and not `0` at `d`,
so it has finitely many zeros in `closure Q_m`: `M ∩ ∂Q_m` is finite (`trap_fin`, `traps`). By `Bd.lcAt_of_traps` (`Bdry-proof.md`, section 1) `M` is locally connected at `d`. ∎ `SchFacts`, `hmis` and rational fibers are not used.

## 13. The base (`exists_base`, Y2; in Lean, `MLC/YzM.lean`)

**Statement.** For `d ∈ Mrep` there are `Θ`, `W`, `α` with `Base Θ W α`, `d ∈ W`, and a root `r` with `Root Θ W α n t t' r`; in particular `M ∩ closure W ⊆ W ∪ {r}`.

*The angles.* `f_d` has no attracting or indifferent fixed point (`AllRep`), so `d ∉` the closed main cardioid (`not_Cb`). Then the fixed point `α` of `f_d` that is not the landing point of the ray `0` is the landing point of a cycle of rays of
period `n ≥ 2` (`exists_fix_ray`, from the landing of periodic rays, `McL.landing_per`). Among these rays the two `t < t'` that bound the sector containing the critical value `d` are found by `sector_orb`. `Θ` is the doubling orbit of `t`
(`orbT`, `n` elements, invariant under doubling: `orbT_card`, `orbT_dbl`).

*The parameter wake.* By `WakeD.core` the parameter rays `t`, `t'` land at one point `r ∈ M`, and `d` is in the wake `WP(t, t', r)`; the pair is a portrait (`Tun.Po n t t' r`). Over the parameters `c` of the set `To n t t'`
(both dynamic rays defined, and landing together at a repelling point) the common landing point `v(c)` is holomorphic (`land_fn`).

*The base.* Let `F = cut(t, t', r) ∪ {c | G(c, c) ≥ 1}`: the two closed parameter rays and the outside of the equipotential `1`. `F` is closed. It is connected: `{G(c, c) ≥ s}` is connected (`param_up`; it is the image of
`{|z| ≥ e^s}` under the inverse of `Φ`, together with the rays), and each ray meets it. It is unbounded. So the component `W` of `d` in `ℂ ∖ F` is simply connected (`sc_comp`: a component of the complement of a closed,
connected, unbounded set). `W ⊆ WP(t, t', r) ⊆ To n t t'`.

*The fields.* `G(c, c) < 1` on `W` by definition. `α(c) := v(c)` is holomorphic on `W`; it is a fixed point of `f_c` on all of `W` by the identity theorem, since near `d` the continuation of the fixed point `α(d)` is the
landing point (`near_fix`, using that `α(d)` is repelling). It is repelling at all `c ∈ W`: `|(f_c^n)'(α(c))| > 1` holds on `To n t t'`, and `(f_c^n)'(α(c)) = (f_c'(α(c)))^n`. The rays `2^i t` land at `α(c)` by iteration (`lands_iter`).
*Closure.* Let `x ∈ M ∩ closure W`, `x ∉ W`. Then `x ∈ ∂W ⊆ F` (`Near.frontier_comp`). `x` is not on the open parameter rays (they do not meet `M`, `rayG_notMem`) and `G(x, x) = 0 < 1`. So `x = r`. ∎

What is NOT proved about `r`: that `r` is on the boundary of the main cardioid, the rotation number, that the landing point of `t` at `r` is fixed. `Root.par` records only that the dynamic ray `t` of `f_r` lands at a point `w` with `f_r^n(w) = w`, `(f_r^n)'(w) = 1`; this and the fields `po`, `lan`, `wp` are all that `rootOff` (`MLC/SepB.lean`) uses.

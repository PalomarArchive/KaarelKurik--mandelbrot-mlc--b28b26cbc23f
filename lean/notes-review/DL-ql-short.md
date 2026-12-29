# Widths ⇒ quadratic-like restriction: a shorter proof of `DL-frame.md` 3.4 and 3.5

24 Dec 2026. **My argument on paper. State in Lean: 3.5; the result (step L4) is proved there.** Notation of `DL-frame.md`, section 3, with the additions of `DL-frame-check.md`. Unchanged: 3.1, 3.2, the recursion (R), (1*), 3.6 "nested disks".
Replaced: the words in the free group and the halving lemma (3.4), the cusp at `α` (3.5), the use of the halving lemma in 3.6.

## 1. Winding numbers instead of words

Let `K = K_0 ∪ K_j` (or `K = K_0`); `K` is full and connected, `g(K) = K`. Let `σ : [0,1] → ℂ` be a path with both ends in `K` that meets no bush `B_m`, `m ≠ 0, j`. For `a ∉ K ∪ σ` the function `z - a` has a continuous logarithm on `K` and one along `σ`;
`J_σ(a) ∈ ℤ` = the difference of the two increments between the ends of `σ`, divided by `2πi`. So `J_σ(a)` is the winding number around `a` of "`σ`, then back through `K`".

(a) `J_{gσ}(w) = Σ_{g(a) = w} J_σ(a)`, with multiplicities, if `w ∉ K ∪ gσ`: compose logarithms with `g`, and `g(K) = K`. **Which of the two preimages of a point of `K_0` is met does not matter**, since the logarithm lives on all of `K`.
(b) `J_σ` is constant on each `B_m`, `m ≠ 0, j`. Each `B_m` contains a critical point `b_m` of `g = f^p` (the orbit of `B_m` passes through `0`), and `g(b_m) ∈ B_m`.
(c) If `σ` is a simple arc whose interior misses `K`, then `J_σ` takes only the values `0` and one of `±1`: `ℂ ∖ (K ∪ σ)` has two components.

So with `σ_0` as in (c), sign `+`, and `σ_i = gⁱσ_0`: all `J_{σ_i} ≥ 0`, and **`J_{σ_{i+1}}(B_m) ≥ 2 J_{σ_i}(B_m)`**. If `σ_0 ∪ K` encloses `B_m`, then `J_{σ_N}(B_m) ≥ 2^N`.
On the other side `|J_{σ_N}(B_m)| ≤ C(1+N)` from (1*) and the stems (a path of length `ℓ` in the core winds at most `C(1+ℓ)` times around `B_m`). For `N ≥ N(K,b)` this is a contradiction. **So `σ_0 ∪ K` encloses no bush**, and `σ_0` is homotopic into `K` in the complement of the `B_m`, `m ≠ 0, j`.
This is used for `K = K_0 ∪ K_j` in 3.4 and for `K = K_0` in 3.6 ("no narrow gaps").

## 2. Schwarz's lemma at `α` instead of the cusp

Universal cover `π : (𝔻, 0) → (S, α)`; `Λ : 𝔻 → 𝔻`, `Λ(0) = 0`, the lift of the branch of `g⁻¹` that fixes `α`. By 3.2(b) `|Λ'(0)| ≤ θ < 1`, so by Schwarz `1 - |Λ(z)| ≥ λ(1 - |z|)` for `|z| ≥ r₀`, with `λ, r₀` depending on `θ`, `λ > 1`:
**every lift that fixes `α` saves a fixed amount `log λ` of distance from `0`.**

Let `x_0 ∈ K_0` have the least distance `s` to the bushes `B_j`, `j ≠ 0`, and `x_i = gⁱ(x_0)`. Then `s ≤ dist(x_i, B_j) ≤ Lⁱ s`. By section 1 the path from `α` to `x_0` is that along `K_j`, so `Λᴺ` takes the point `X_N` over `x_N` to `X_0` over `x_0`, for the class of the image path.
* `d(0, X_0) ≥ log 1/s - C`, since `S ⊂ ℂ ∖ B_j`;
* `d(0, X_N) ≤ log 1/s + c_N + C`, by the stems, with `c_N` the core part of the path (winding around `B_j` included).

So `N log λ ≤ c_N + 2C`. From (R): `Σ_{i ≤ 2N} c_i ≤ CN` if `s` is small in terms of `N`, so `c_i ≤ 3C` for some `i ∈ [N, 2N]`. Take this `i` for `N`: a bound for `N`. For larger `N` it is a contradiction, hence `s ≥ 1/C`. ∎

**Was to be checked first (done in Lean):** that the class of the image path at time `i` is the one measured by `c_i` (in (R) the paths start at `γ̃_0`, here at `α`); the bound `|J| ≤ C(1+N)`, which needs the stems for `K_j` *and* (1*) for `K_0`.

## 3. A third version, in the normal form that is in Lean

**This replaces sections 1 and 2** (no winding numbers, no words, no averaging). Also mine, read by nobody. It is the version to be formalized.

**Data.** `PtF.Wd`, `BuC.Ptl`, `PtJ.oneBush`, `PtZ.Bush`: holes `Y_j ⊂ Q_j` (bush in petal), `Q_i ∩ Q_j = {0}` for `i ≠ j`, `Ω = 𝔻 ∖ ⋃Y_j`, universal cover `p : 𝔻 → Ω`, `p(0) = 0`; `G : 𝔻 → 𝔻` the lift of the inverse branch, `G(0) = 0`; `G` contracts by `θ < 1` on `Hull` and takes lines near lines.
`k` = index of the critical petal. `P_j : S(h_j) → Ω` = annular cover at `Y_j`; a *lift* `l` of type `j` is `l : S(h_j) ≅ 𝔻` with `p l = P_j`; `line(l)` = image of the middle line, `H(l)` = the half-plane below it (the side of `Y_j`). `C` = constants from `b, K`.

**3.1. Lifted petals.** The filled cover at `Y_j` has a section `s_j` over a neighbourhood of `Q_j`. For a lift `l` of type `j`: `Q̃[l] = {l(ζ) : P_j(ζ) ∈ Q_j, ζ lies over s_j(P_j ζ)}`.
* (a) `Q̃[l]` is closed in `𝔻`, invariant under `T_l = l ∘ (+1) ∘ l⁻¹`, and maps onto `Q_j ∖ Y_j`; its points over one `x` are one orbit of `T_l`.
* (b) If `l, l'` have the same type and `Q̃[l]`, `Q̃[l']` meet, then `l' = l(· + m)`.
* (c) If `G` takes `l` (type `j+1`) to `l'` (type `j`) as in `Foll`, then `G(Q̃[l]) ⊂ Q̃[l']`. (Connected neighbourhoods; no homotopy.)
* `l_j` := the lift of type `j` with `0 ∈ Q̃[l_j]`. By (b), (c): `G` takes `l_{j+1}` to `l_j`, so `line(l_j)` is within `C` of `0`.

**3.2. The quantity.** `D(X) = dist(X, H(l_i))` for `X ∈ Q̃[l_i]`: a function of the height of `l_i⁻¹(X)`. `D* = sup`, over all `i`; finite, as `Q_i` is compact. **Claim: `D* ≤ C`.**
Take `X_0 ∈ Q̃[l_i]` with `D(X_0) ≥ D* - 1`, and `X_n ∈ Q̃[l_{i+n}]` with `G(X_{n+1}) = X_n` up to a power of `T`.
Let `[w, X_{n+1}]` be the shortest segment from `line(l_{i+n+1})`. It is in `Hull`, for a length `c_{n+1}`, and then in one half-plane `H(l⁽ⁿ⁺¹⁾)`. So `D(X_n) ≤ D(X_{n+1}) - (1-θ) c_{n+1} + C`, and as `D(X_{n+1}) ≤ D*`:
  `D(X_n) ≥ D* - 1 - Cn` and `c_{n+1} ≤ C(n+1)`. For `n ≤ N` and `D* ≥ D(N)`, every `X_n` is as deep as we like in `H(l⁽ⁿ⁾)`.
* `l⁽ⁿ⁾` is not of outer type (`X` is far from `∂𝔻`).
* `G` takes `l⁽ⁿ⁺¹⁾` to `l⁽ⁿ⁾`: otherwise `G` of `H(l⁽ⁿ⁺¹⁾)` goes around `-Y`, so it has diameter `≤ C`, and `D(X_n) ≤ C(n+1)`.
* `e_n := dist(line(l_{i+n}), line(l⁽ⁿ⁾)) ≤ θ e_{n+1} + C`. So `e_n ≤ C'` for `n ≤ N - C log N`, with `C'` independent of `N`.

**3.3. The class is trivial.** Modulo `T_{l_i}` there are at most `M = M(C', b, K)` lifts `l` with `e ≤ C'` (packing). So among `M b² + 1` consecutive times there are `n < n'` with the same types and `l⁽ⁿ'⁾ = Tᵃ l⁽ⁿ⁾`. Composing the `G`'s: a holomorphic `Φ : 𝔻 → 𝔻` with `Φ(Q̃[l_i]) ⊂ Q̃[l_i]` and `Φ(Q̃[l]) ⊂ Q̃[l]`, `l = l⁽ⁿ⁾`.
Orbits of `Φ` are bounded: for `v` in the first set and `w` in the second, `Φᵐv` stays within `D*` of `H(l_i)` and within `D* + d(v,w)` of `H(l)`, and these half-planes are disjoint. (No uniformity is needed here, only `D* < ∞`.) So `Φ` has an attracting fixed point `e`, in both sets, and `p(e) ∈ Q_i ∩ Q_j`.
* `i = j`: by (b) `l = l_i` up to a shift; but `X_n ∉ H(l_i)`. Contradiction.
* `i ≠ j`: `p(e) = 0`. So `e = Tᵐ(0)`, and by (b) **`l⁽ⁿ⁾ = Tᵐ l_j`**. This passes from `n` to all smaller times.

**3.4. The end.** Normalized by `T`: `X_n ∈ Q̃[l_{i+n}] ∩ H(l_{j+n})` and `X_n = G(X_{n+1})` *exactly*, `n < N₂`. (The other branch, if `i+n = k`, goes around `-Y_{j+n}`, so it is excluded as before.) `G(0) = 0` and `G` contracts at `0`, so by Schwarz `d(0, X_n) ≤ d(0, X_{n+1}) - κ`.
`H(l_j)` is disjoint from its translates by `T_{l_i}` and is within `C` of `0`; so `d(0, X) ≤ D(X) + C` for `X` in it. Therefore
  `D* - 1 - C ≤ d(0, X_0) ≤ d(0, X_{N₂}) - κN₂ ≤ D* + C - κN₂`,
false for `N₂ > (2C+1)/κ`. Order of the choices: `C, θ, κ`; `N₂`; `C'`, `M`; `N`; then `D(N)` bounds `D*`. ∎

**3.5. State in Lean.** (24 Dec 2026)
*Proved*, no hypotheses, axioms `propext, Classical.choice, Quot.sound` only: 3.1-3.4. `Mx.top_of` (`MxS`): for `q ≤ b` and `Wd K …`, `Ptl …` the height of the lifted petals over their lines is `≤ D(b,K)`. Parts: `MxJ` lifted petals; `MxK`, `MxL` low points stay low; `MxM`, `MxN` half-planes, deck maps; `MxO` the system `Sy`, the backward orbit; `MxP`, `MxQ` width, pigeonhole, fixed point, trivial class; `MxR` `bound`; `MxS` `exists_sy`.
The Lean proof differs from the text above: other lifts are `γ ∘ l_j` with a deck map `γ`; the pigeonhole is on the points `γ(0)`; two half-planes in one strip have width `≤ 1` (`half_width`, `Sy.width`).

*Wrong in the earlier version of this paragraph:* "`Q_k` is a full preimage", so that nested disks follow at once from the bound. In the filled cover this is false. For `j ≠ k` the loop around `-Y_j` gives a deck map `γ ≠ 1` with `G ∘ γ = G`, as `ι(-Y_j)` meets no hole. So `G` also takes points of other lifts `γ(Q̃)` into `Q̃[l_j]`, and the bound says nothing on how near two lifts of one petal are. This is "no narrow gaps" in 3.6 of `DL-frame.md`.

*L4 is now proved* (24 Dec 2026, later), same axioms. For `q ≤ b` and `Wd K …`, `Ptl …`:
(a) **No narrow gaps:** `Mx.gap_of` (`MxT`, `MxU`). Points of `Q_j` in different lifts of the petal have hyperbolic distance `> ε(b,K)`.
  *The case that was open* (points over `ι(-Y_k)`, where the backward orbit stops): a point over the petal that is deep in the cusp of `l_j` is in `Q̃[l_j]` (`Sy.low_lp`). So two near points in different lifts are not near the hole, and `ι` has an inverse branch on a disk of definite size (`chart`); the points over `ι(-Y_k)` are treated with the critical disk (`Sy.in_disk`, `Sy.low_pts`). Then the pigeonhole and the trivial class (`cells`, `Sy.core`).
(b) **A definite height at every petal:** `Mx.petal_height` (`MxV`-`MxY`): the annular cover of `𝔻 ∖ (Q_j ∪ ⋃_{i≠j} Y_i)` at `Q_j` has height `≥ s(b,K)`.
  *Proof:* in the filled disk at `Y_j` the lifted petal is a full continuum (`Pet.cont`). From a point of another lift a bounded number of steps `< ε` leads to a high point (`climb`: the petal is connected, and the other lifts have no low points). Each step costs a bounded amount in the ring around the lifted petal, so the other lifts are high in this ring (`Rg.high`), and its lower part embeds.
(c), (d) **The quadratic-like map:** `Mx.ql_of_ring` (`MxZ`), from `Funnel.lemma_6_4` with `F = f^m`, `p = 1` and `U = V ∖ (the other bushes)`, and `jql_mod`. For this the two lifting steps in `FunnelFactsB` now allow different domains before and after `f`.
**Together: `Mx.ql_sat` (`MxZA`):** at level `N+1` of a chain with the satellite levels `1, …, N+2`, relative periods `≤ b`, widths `≤ K`, height at level 0 `≤ M₁`: a quadratic-like restriction with modulus `≥ μ(b, K, M₁)`. `N = 0` is allowed, so also level 1 is covered if levels 1 and 2 are satellite.

*Not covered by `ql_sat`:* a satellite level `l` whose next level is primitive. For it (C) and (T) of `DL-mixed-short.md` 1 are needed.

**Was to be checked first (done in Lean):** the segment in 3.2 enters only one half-plane, and not `H(l_i)` again; 3.1(c) for `j = k`, where `T²` goes to `T`; that low points of `l` go to low points of `l'`.

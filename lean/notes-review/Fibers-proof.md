# The fields `mcMullen`, `mis`, `hyp` of `LiteratureB`

Status. Everything that is used is in Lean, without hypotheses besides those of Section 3: Section 2 in `MLC/FbrA.lean` (not used by the rest), Sections 3 to 8 in `MLC/FbrB.lean` to `MLC/FbrK.lean`, main theorem `Fbr.itin_fiber`. Lemma 7 was also tested numerically (Section 7).
**This is NOT a proof of [Sch04] or of all of [McM94, Theorem 8.1]: see Section 10.**

Notation: `f = f_x` for the parameter `x` in question; "the ray `θ` of `x`" is a dynamic ray, "the parameter ray `θ`" is `rayG Φ θ`. Angles are in `ℝ/ℤ`.

## 1. The statements, tests, uses

* `Fib.McMullen81`: for `c ∈ M` with infinitely many renormalization periods, all cycles repel, and no point of the CLOSURE of the critical orbit is periodic.
* `Fib.Sep Φ c y`: two rational parameter rays land at one point `v ∈ M`; `c`, `y` are not on the cut and are in different components of its complement.
* `mis`: `Sep v y` for `v` Misiurewicz and every `y ∈ M`, `y ≠ v`.  `hyp`: `Sep c y` for `c ∈ M` outside, `y ∈ M` inside the union of the closures of the hyperbolic components.

Tests (by hand).
* `mis`, `v = -2`: the pairs `(2^(n-1) - 1)/(2^n - 1)`, `2^(n-1)/(2^n - 1)` shrink to the angle `1/2`. `v = i`: one ray, `1/6`; the statement is not trivial there, the pairs must come from the vein to `i`.
* `hyp`, `y = 1/4` or `y` on the cardioid with irrational angle: `c` is in a limb `p/q`, whose root is not `y`; its two rays separate. `y` the root of a satellite component `H`, `c` behind `H`: `c` is in a sublimb of `H`, whose root is not `y`.
  `y` the root of a PRIMITIVE component, `c` outside its wake: the pair at `y` does not count, as `y` is on the cut. Pairs that approach from outside are needed. This is the hard case of [Sch04].
So I found no counterexample, and the statements agree with [Sch04].

Uses. All three are used on the way to the last top theorem only in `Fib.itin_rfiber`:
`McMullen81` in `itin_mem_Mrep`, and there only for points `z c i` of the critical orbit itself, not for its closure; `hyp` and `mis` in `rfiber_sub`, and there only for `c` in infinitely many nested copies. `lemma_B_16` and `fiber_tuning_subset` use `mis` for Misiurewicz `v`, but they are not in the chain.
`itin_rfiber` says: if `c` is the only point in all the copies `T.copy (T.pre l k)`, then `RFiber Φ c ⊆ {c}`. **Sections 3 to 9 prove this from `Copies`, without `mcMullen`, `mis`, `hyp`.**

## 2. [McM94, Theorem 8.1], the parts that are used (in Lean)

`Fbr.mcM81 : (renPeriods c).Infinite → AllRep c ∧ ∀ i n, 0 < n → f^n (z c i) ≠ z c i`.

**2.1 `repelling_off`.** Let `B` be compact, with more than one point, `ℂ ∖ B` connected, `f^i(0) ∈ B` for `i ≥ 1`. A periodic point `x ∉ B` is repelling. Let `P : 𝔻 → ℂ ∖ B` be the universal covering, `P(0) = x`, `f^p(x) = x`. `P` avoids the critical orbit, so there are `G_j` with `f^(pj) ∘ G_j = P`, `G_j(0) = x` (square roots on the disk).
The orbits of `G_j(t)` up to the time `pj` are bounded by `max(2 + |c|, |P(t)|)`, so the `G_j` are a normal family. If the multiplier has modulus `≤ 1`, then `|G_j'(0)| ≥ |P'(0)|`, so a limit `g` is open, and `g(𝔻)` consists of points with bounded orbit. Take `s` with `|P(s)| > 2 + |c|`. `G_j(s)` is in `g(𝔻)` for some `j`, but `f^(pj)(G_j(s)) = P(s)` escapes.

**2.2.** Let `p` be a renormalization period, `K` the small filled Julia set, `B = ⋃ f^i(K)`, `1 ≤ i ≤ p`. Each `f^i(K)` is a full continuum, and `f^k(K)` meets the others only in the one point `f^k(β)`. By Janiszewski's theorem, applied `p - 1` times, `ℂ ∖ B` is connected.

**2.3.** Let `f^n(x) = x`, `0 < n < p`. If `x ∉ B`, use 2.1. If `x ∈ f^i(K)`, then `x ∈ f^i(K) ∩ f^(i+n)(K)`, two different sets, so `x` is repelling by `McL.almost`.

**2.4.** Let `f^i(0)` have period `n`, `i ≤ p`, `n < p`. Then `f^p(0) ∈ K ∩ f^n(K)`, so `f^p(0) = β = f^p(β)`, so `β = 0` (`0` is the only preimage of the critical value in the domain). Then `0` is periodic, against 2.3.

NOT proved: the statement for the closure of the critical orbit. It is not used.

## 3. Setting

`c ∈ C_k := T.copy w_k`, `w_k = T.pre l k`, `k ≥ 1`, and `⋂ C_k = {c}`. By `Copies` and `Hyps.word'`: `C_k = copyM P_k` for a portrait `P_k` with angles `t_k < t_k'`, root `r_k = T.root w_k`, ray period `n_k = T.wordPeriod w_k`; `n_k` is strictly increasing. Let `W_k` be the wake: the component of `ℂ ∖ cut_k` without `0` (`WP Φ t_k t_k' r_k`).

(3.1) `c` has no parabolic cycle. Otherwise `c = T.root u` (`Words.word_of_par`); for `|w_k| > |u|` the words are comparable, and `1/4` would be in a small copy (`Words.small`). In particular `c ≠ r_k`, and `c ∈ W_k`.
(3.2) For `l > k`: `r_l ∈ C_l ⊂ C_k`, `r_l ≠ r_k`, so `r_l ∈ W_k`, so `t_k < t_l < t_l' < t_k'` (`inner`), and `r_k ∉ W_l` (`cross`).
(3.3) `N := RFiber Φ c` is connected (`rfiber_conn`), and `N ⊂ W_k` for all `k`: a point of `N` is in `W_k ∪ {r_k}`, and `r_k ∉ W_(k+1) ∪ {r_(k+1)}`.

Suppose `N ⊄ C_j` for some `j`. We derive a contradiction. Then `N ⊂ ⋂ C_j = {c}`.

## 4. Lemma A: in the wake the portrait is there

(In Lean: `Tn.wp_sub`, `Tn.sector`, `MLC/TnAA.lean`. There `Pb ∩ W = ∅` is not proved with the family `RootP.fam` as below, but with the maximum principle for the multiplier.)

**For `x ∈ M ∩ W_k` the rays `t_k, t_k'` of `x` land at one repelling point `z_k(x)`, and `Crit … n_k x (z_k x) t_k t_k'` holds** (this is `WakeConv`, up to now an unproved definition).
Write `n, t, t', r, W` for the data of level `k`.
* By `rootConv` and `gate_WP`, `To` is not empty, so `W ⊂ To ∪ Pb` (`mem_WP`).
* Let `x ∈ To`. A shortest pair `(a, b)` of angles at the orbit of `z(x)` gives a critical value sector (`crit_of_orb`), so `x ∈ W(a, b)` (`wake_of`). Neither `(a, b)` nor `(t, t')` contains an angle of the orbit, so they are equal or disjoint. If they are disjoint, then the root of `(a, b)` is not in `W`, as the ray `a` is outside.
  (It is not `r`, since the root determines the pair.) So `W` does not meet the cut of `(a, b)`; it contains `x ∈ W(a, b)`, so `W ⊂ W(a, b)`. But `W` contains parameter rays with angles in `(t, t')`. Contradiction.
* `Pb ∩ W = ∅`. Let `x ∈ W ∩ Pb`; say the ray `t` lands at a parabolic point `z` of `x`. `Pb` is finite, so `x' ∈ To` for all `x' ≠ x` near `x`. Take `x' → x` in the family `RootP.fam` at `(x, z)`. By `gate` the ray `t` of `x'` lands near `z`. The ray `t'` of `x` lands at `z'`; by `stab` (if `z'` is repelling) or `gate` (if it is on the cycle of `z`; there is no other parabolic cycle, `oneCycle`) the ray `t'` of `x'` lands near `z'`. So `z = z'`.
  As before a shortest pair `(a, b)` of the orbit of `z` is `(t, t')` or disjoint from it. By `root_of` the parameter rays `a, b` land at `x`. If the pairs are disjoint, this contradicts `x ∈ W`; if they are equal, `x = r ∉ W`.

## 5. Lemma E: the angles of the deeper levels

`F = f^n`, `n = n_j`, `t = t_j`, `t' = t_j'`, `ℓ = t' - t`, `ε = ℓ/2^n`; `I₀ = [t, t+ε]`, `I₁ = [t'-ε, t']`, `E_j = I₀ ∪ I₁`. `2^n` maps `I₀` and `I₁` onto `[t, t']`.
**For `k > j`: `2^(i n) t_k ∈ E_j` for all `i ≥ 0`, in particular `2^(n_j) t_k ∈ [t_j, t_j']`; the same for `t_k'`.**
Work at the parameter `c`. By (3.1) `Hyps.data` applies: `F : U' → U` is quadratic-like with the critical value `c`, and its filled Julia set `K` is the set of `z ∈ K(f)` with `F^i(z) ∈ closure S'_j` for all `i`. As `c ∈ C_j`, `c ∈ K`; so the critical point is in `K`, and `K` is connected.
`c` is in the sector `S_k` of level `k`, and `z_j ∈ K` is not: its ray `t_j` would be in `S_k`, but `t_j ∉ (t_k, t_k')`. So `K` meets the boundary of `S_k`, which has the one point `z_k` in `K(f)`. So `z_k ∈ K`, `F^i(z_k) ∈ closure S'_j`. These points are not `z_j` or the point `y'_j` at which `t+ε, t'-ε` land (`n_k ≠ n_j`). So `F^i(z_k) ∈ S'_j`, with its rays, and `angle_sec'` gives the claim.

## 6. A special point of `N`

**There is `y ∈ N ∩ C_j`, an `m ≥ 0`, with `F^m(y) = y'_j(y)`, `F^i(y) ∈ S'_j(y)` for `i < m`, and a ray `a` landing at `y` with `2^(in) a ∈ E_j`, `2^(mn) a = t + ε`.**
On `N` the four rays of level `j` land at the repelling point `z_j` and its preimage `y'_j` (Lemma A and the field `pull`, which needs only that `z_j` is repelling), and `f^i(y'_j) ≠ 0` (for `i < n - 1` because `f^(i+1)(S'_j)` is disjoint from `S_j ∋ x`; for `i = n - 1` because `z_j ≠ x`). So by `DynR.stab_cont` the graph of level `j` moves continuously over `N`, as in `Fib.graph_motion`; here `N ⊂ Mrep` is not needed.
Let `Z` be the set of `x ∈ N` such that some `F^i(x)`, `i ≥ 0`, is `z_j` or `y'_j`. If `Z = ∅`, then for each `i` the condition `F^i(x) ∈ closure piece` holds on all of `N` or nowhere (`separated_const`, as in `Fib.stay`); it holds at `c`; so `N ⊂ C_j`, against the assumption.
More precisely, take the least `i` for which the condition does not hold on all of `N`; then some `y ∈ N` has `F^i(y) ∈ {z_j, y'_j}`. So `F^l(y) = z_j` for `l > i`, and all conditions hold at `y`: `y ∈ C_j`. Let `m` be the first time at which `F^m(y) ∈ {z_j, y'_j}`. It is not `z_j`: `y ∈ S_j`, and `F(S'_j) ⊂ S_j`.
The critical orbit of `y` does not contain `0`, so the ray `t + ε` can be pulled back to a ray `a` at `y`; its angles are in `E_j`, as `F^i(y) ∈ S'_j`.

`y` is strictly preperiodic, its critical orbit ends in the repelling cycle of `z_j`; so `y` has no parabolic cycle (it would attract the critical point; `no_hit`).

**Lemma M. The parameter ray `a` lands at `y`.** By `stab` the ray `a` of `x` near `y` lands at `v(x)`, `v` analytic, `v(y) = y`, uniformly. `v(x) - x` is not constant `0` (`f_x^i(x) = …` would be a polynomial identity in `x`). By Hurwitz, for small `g > 0` the equation `x = (point of potential g of the ray a of x)` has a solution `x_g → y`. The critical value of `x_g` has the Böttcher coordinate `exp(g + 2πia)`, so `x_g = rayG Φ a g`.

## 7. The explicit ray pairs

`φ₀ : [t, t'] → I₀`, `φ₁ : [t, t'] → I₁` the inverse branches of `2^n`. Then `a = φ_q (t + ε)` for a word `q` of length `m`, `φ_q = φ_(q₁) ∘ … ∘ φ_(q_m)`. Let `a⁺ = φ_q (t' - ε) > a`, and let
 `s_N` be the fixed point of `φ_q φ₀ φ₁^N`, `s_N'` the fixed point of `φ_q φ₁ φ₀^N`.
They are fixed by `2^P`, `P = n (m + 1 + N)`; `t < s_N < a < a⁺ < s_N' < t'`; `s_N → a`, `s_N' → a⁺`. (`a = φ_q φ₀(t')`, `a⁺ = φ_q φ₁(t)`.) Example: `(t, t') = (1/3, 2/3)`, `m = 0`, `a = 5/12`, `N = 2`: `26/63, 37/63`, the airplane tuned by the basilica.

**Lemma 7. For large `N`, `2^i s_N` and `2^i s_N'` are for every `i` on the same side of the diameter `{a/2, (a+1)/2}`; and no `2^i s_N, 2^i s_N'` is in `(s_N, s_N')`.**
* Times `rn + i'`, `0 ≤ i' < n - 1`: the arcs `2^(i')I₀`, `2^(i')I₁` do not contain an end of the diameter, because their doubles `2^(i'+1)I₀`, `2^(i'+1)I₁` do not meet `(t, t') ∋ a` (`off₃`, `off₄`, as `0 < i' + 1 < n`); and `2^(i') t`, `2^(i') t'` are on the same side by `same_side`, as they land together for exterior parameters near `y`.
* Times `rn - 1`, `r ≥ 1`: the side is decided by the position of `x = 2^((r-1)n) s_N ∈ E_j`, resp. `x = 2^((r-1)n) s_N'`, with respect to the two points `φ₀(a), φ₁(a)` of `E_j` that `2^(n-1)` maps to the ends of the diameter; "inside" means between these two points.
  * `r ≤ m`: `x` is `φ_(q_r)` of `2^(rn) s_N`, resp. of `2^(rn) s_N'`, the same branch. These two points converge to `2^(rn) a`, `2^(rn) a⁺`, the ends of a gap of the Cantor set `A = {x : 2^(in) x ∈ E_j for all i}`. `a ∈ A` is not in the gap, and not an end: `a` reaches `{t, t'}` after exactly `m + 1` steps, the ends of the gap after `m + 1 - r` steps. So both points are on one side of `a`.
  * `r = m + 1`: `φ₀ φ₁^N(s_N)` and `φ₁ φ₀^N(s_N')` are both inside, as `φ₁^N(s_N) → t' > a` and `φ₀^N(s_N') → t < a`.
  * `r = m + 1 + i`: `φ₁^h(s_N)` and `φ₀^h(s_N')`, `h = N - i + 1`. For `h = 1` both are inside (`s_N < a < s_N'`). For `h ≥ 2` both are outside: `φ₁^(h-1)(s_N) ≥ φ₁(s_N) → φ₁(a) > a` and `φ₀^(h-1)(s_N') ≤ φ₀(s_N') → φ₀(a⁺) < a` (`φ₀(a⁺) ∈ A` is below `a⁺`, so `≤ a`, and not `a` by the number of steps).
* The second assertion: the same positions, compared with `[a, a⁺]`.

Numerical test (exact rational arithmetic): 10 portraits of period 2 to 6 (satellite and primitive), all words with `m ≤ 4`, `1 ≤ N ≤ 11`, and `a`, `a⁺` or the middle as the angle of the diameter: 10230 cases. Both assertions hold in all tested cases with `N ≥ max(m, 1)`; all failures have `N < m`. So "large `N`" cannot be dropped.

**Lemma 8. Let `x ∉ M` have the angle `a`, and let `s, s'` be periodic angles, `2^i s ≠ a ≠ 2^i s'`, with `2^i s, 2^i s'` on one side of the diameter for all `i`. Then the rays `s, s'` of `x` land together.** Let `O = {G < 2 G(0)}`, where `G` is the Green function of `x`: a simply connected domain without the critical value `x`. `f⁻¹(O) = {G < G(0)}` has two components, on which `f` is injective, separated by the rays `a/2`, `(a+1)/2` and `0`. The landing points are fixed by the SAME composition of inverse branches `O → O`, whose image is relatively compact in `O`. By Schwarz it has one fixed point.
(In Lean, `Fbr.one_land`: with `T`, `G(0) < T < 2 G(0)`, instead of `2 G(0)`, and the component of `{G < T}` that contains the rays instead of `O`, so that simple connectivity is not needed. The branch of `√(z - x)` comes from a logarithm of `(z - x)/(z - b)`, as the ray `a` joins `x` to `b` near `∞`.
Instead of Schwarz' lemma: the iterates of the composition are a normal family and tend to the first fixed point near it, so everywhere.)

So `x = rayG Φ a g` is in `To` for the pair `s_N, s_N'` (`Pair`: Lemma 7; the condition `2^(P-1)(s' - s) ≠ (s' - s)/2` holds because `s/2`, `s'/2` are on different sides and `2^(P-1) s`, `2^(P-1) s'` on the same). By `WakeD.core` the parameter rays `s_N, s_N'` land at one parabolic point `ρ_N`, and the ray `a` is in the wake `V_N`. By Lemma M `y ∈ closure V_N`, `y ∈ M`, `y ≠ ρ_N`: **`y ∈ V_N` for all large `N`.**

## 8. The contradiction

`y ∈ N`, so no rational pair separates `c` and `y`; `c ≠ ρ_N` by (3.1); so `c ∈ V_N`. If `ρ_N ∈ C_k` for all `k`, then `ρ_N = c`, which is false. So there is `k = k_N` with `ρ_N ∉ C_k`. `C_k ⊂ M` is connected, contains `c`, and does not meet the cut of `V_N`. So `r_k ∈ V_N`, hence `s_N < t_k < t_k' < s_N'`. On the other hand `y ∈ W_k`, so by Lemma A `y` is in its sector of level `k`, and so is its ray `a`: `t_k < a`. So `s_N < t_(k_N) < a`.
As `s_N → a` and `t_k` is increasing: **`t_k → a`.**
Let `M₀ = (m+1) n_j`, so `2^(M₀) a = t_j'`. Fix `i > j` with `n_i ≥ M₀`. By Lemma E (level `i`), `2^(n_i) t_k ∈ [t_i, t_i']` for `k > i`; in the limit `2^(n_i) a ∈ [t_i, t_i']`. But `2^(n_i) a = 2^(n_i - M₀) t_j'` is an angle of the orbit of `t_j'`, which has no point in `(t_j, t_j') ⊃ [t_i, t_i']` (`crit_angle`). Contradiction. ∎

Check of the logic with `c` the Feigenbaum point, `y = -2`: here `y ∈ W_k` for all `k`, and the pairs `(t_k, t_k')` do not separate. `y ∉ C_1`, and the proof does not treat `y` itself; it finds the tip `-1.5436…` of `C_1` (`a = 5/12`), if this is in `N`, and separates it from `c` by `26/63, 37/63`. (`t_3 = 7/17 = 0.4118 < 26/63 = 0.4127 < 5/12 = 0.4167`.)

## 9. The Lean files

| file | content | lines |
|---|---|---|
| `FbrA` | Section 2: `mcM81` (not used by the rest) | 298 |
| `FbrB`, `FbrC` | small lemmas; Section 3: levels, nested wakes, no parabolic cycle (`Cx`, `Lv`) | 168 |
| `FbrD` | Lemma E (`deep`) | 145 |
| `FbrE`, `FbrF` | Section 6: motion of the graph over `N`, the special point (`special`) | 393 |
| `FbrG`, `FbrH` | Lemma 7 (`lemma7`, `Pt.sides`, `Pt.pair`) | 653 |
| `FbrI` | Lemma 8 (`one_land`) | 266 |
| `FbrJ` | Lemma M (`param_land`) | 113 |
| `FbrK` | the ray `a`, the pairs `s_N, s_N'` (`pair_at`), Section 8, `itin_fiber` | 325 |

Top theorem: `mlc₇₂` (`MLC/FbrTop.lean`, in the patch). In the structures `Literature`, `LiteratureS`, `LiteratureP`, `LiteratureL`, `LiteratureB` the fields `mcMullen` and `schleicher` (`hyp`, `mis`) are replaced by one field
`rfiber : ∀ c l, T.Itin c l → (∀ c', T.Itin c' l → c' = c) → Fib.RFiber Φ c ⊆ {(c : ℂ)}`, and `LiteratureC` has only `dudkoLyubich` and `copies`.

## 10. What is weaker than the citations

`Fbr.itin_fiber` is the part of the two sources that the chain uses. It does not imply their theorems.

* **It is conditional on `⋂ C_k = {c}`.** `T.Itin c l` and `∀ c', T.Itin c' l → c' = c` are hypotheses. The theorem says that rational ray pairs separate `c` from every other point of `M`, once the nested copies shrink to `c`. That the copies shrink is not proved here; it is what the rest of the project is about.
* **[Sch04], first statement (`hyp`): NOT proved.** The source separates EVERY `c ∈ M` outside the closures of the hyperbolic components from every point of these closures. Proved is only the case of a `c` that is alone in infinitely many nested copies.
  Nothing is said about finitely renormalizable `c`, or about `c` in infinitely many copies whose intersection is larger than `{c}`. In the proof the hypothesis `⋂ C_k = {c}` is used at the start (`N ⊄ C_j` for some `j`) and for `ρ_N ∉ C_k`.
* **[Sch04], second statement (`mis`): NOT proved.** The fiber of a Misiurewicz parameter is not shown to be trivial. In Section 6 a postcritically finite `y` occurs, but only one that is assumed to be in `RFiber Φ c`, and the ray pairs found near `y` separate it from `c` only; no other point is separated from `y`.
* **Fibers.** `RFiber` uses rational ray pairs only, not Schleicher's second kind of separation line (`Fib.Sep₂`). It contains the fiber of [Sch04, Definition 3.2], so for the parameters treated the conclusion is not weaker. For parameters with a parabolic cycle, or on the boundary of a hyperbolic component, nothing is proved.
* **[McM94, Theorem 8.1]: a part, and it is not needed any more.** `Fbr.mcM81` proves that all cycles repel and that no point `f^i(0)` of the critical orbit is periodic. The source has this for the CLOSURE of the critical orbit (the postcritical set contains no periodic point); that is not proved.
  `itin_fiber` does not use `mcM81`. It needs only that `c` has no parabolic cycle, which follows from the copies (3.1).
* **The tuning maps.** The hypotheses `Words T`, `first`, `Copies T Phi Rb` (structure `Fbr.Cx`) are about the family of copies. `Copies` is [Mil00b, Theorem 8.2], ACCEPTED (`LiteratureC.copies`); the other two are derived in `Fbr.cx` from hypotheses of the top theorem.
* **Other users.** `Fib.SchFacts` and `Fib.McMullen81` stay as definitions. `MLC/YzItf.lean` (Yoccoz' theorem) has `SchFacts Phi` as a hypothesis, for finitely renormalizable parameters. `itin_fiber` does not provide it.

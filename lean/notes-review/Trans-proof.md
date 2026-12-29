# Finitely renormalizable parameters: from `d` to `τ(d)`, without `SchFacts`

**Theorem.** Let `d ∈ Mrep`, `Base Θ W α`, `d ∈ W`, `W` the component of `d` off the two closed parameter rays `t₀, t₀'` at the root `r₀` and off `{G_M ≥ 1}`, and `⋂ Q_m(d) = {d}`. Then `LCAt d`. If moreover `τ` is the tuning map of a portrait `(n, t, t', r)` (`Tun.Tuned`) and `c = τ(d) ∈ Mrep`, then `LCAt c`.
A word is one portrait by `Tun.Comp`. Not used: `hyp`, `mis`, fibers, `SepFact`, the decoration theorem.

## 1. Separation by finite sets
`X` compact, connected. *`c`, `y` are cut in `X`* if there are a finite `F` and neighborhoods `U` of `c`, `V` of `y` such that no connected `N ⊆ X ∖ F` meets both `U` and `V`.
**Lemma 1.** If `E` is countable and `c` is cut from every `y ∈ X ∖ E`, `y ≠ c`, then `X` is locally connected at `c`.
Otherwise (`Bd.bad_seq`) there are different components `C_k` of `X ∩ closedBall(c, ε)`, `C_k ∋ x_k → c`, that reach the sphere, and each point is in only finitely many of them. The limit `L` along an ultrafilter is a continuum with more than one point, `c ∈ L`, so uncountable; take `y ∈ L ∖ E`, `y ≠ c`.
For almost all `k`, `C_k` meets `U`, `V` and not `F`. Contradiction. ∎
A pair of parameter rays that land at one point `v` and separate `c`, `y` cuts them, with `F = {v}`.

## 2. Points outside the copy
`T = Co(n, t, t', r)`, `c ∈ T`, `c ≠ r`, the critical orbit of `c` infinite. Let `y ∈ M ∖ T` have infinite critical orbit, `y ≠ r`. If `y` is not in the wake, the rays `t, t'` cut. If it is, `f_y^{kn}(y) ∉ closure S'(y)` for some `k` (`co_iff`). Let `F` be `r` and the parameters with `f_x^{kn+2n}(x) = f_x^{kn+n}(x)`, a finite set.
A connected `N ⊆ M ∖ F` that comes near `c` is in the wake. "`f_x^{kn}(x) ∈ S'(x)`" and "`∉ closure S'(x)`" are open conditions on `M` (`Tn.inn`, `Tn.far`), and one of them holds at each `x ∈ N`, since a point of `K(f_x)` on the boundary of `S'` is `y(x)` or `y'(x)`. The first holds near `c`, the second near `y`. ∎

## 3. Separation of `d` from other points, by one pair
**Lemma 2 (landing).** Let `t₀ < φ < t₀'`, `2^m φ ∈ Θ` mod 1. Then the parameter ray `φ` lands at a `v ∈ M ∩ W` with `f_v^m(v) = α(v)`, and the dynamic ray `φ` of `f_v` lands at `v`.
The accumulation set `A` of the ray is a continuum in `M ∩ closure W ⊆ W ∪ {r₀}`. Let `v ∈ A ∩ W`; the dynamic ray `φ` of `f_v` lands at `w`, `f_v^m(w) = α(v)`. If the orbit of `w` avoids `0`, the ray is stable: a parameter `x` near `v` of small level on the parameter ray `φ` is on its own dynamic ray `φ`, so near `w`; so `v = w`.
If `f_v^i(w) = 0`, take the last such `i`; then the ray `2^{i+1}φ` lands at `v` and is stable, and the same argument gives `f_v^{i+1}(v) = v`; so `v = α(v)`, `f_v(v) = v = f_v(0)`, `v = 0`, which is not repelling. So `A ∩ W` is in the finite set of the `v` with `f_v^{m+1}(v) = f_v^m(v)`; `A` is a point. It is not `r₀`: only the rays `t₀`, `t₀'` land there (`only_rat`). ∎

**Lemma 3 (one pair is enough).** Let finitely many parameter rays with angles in `[0, 1)` land at points `v_φ`, and let `a, b ∈ M` be none of these points. If no two rays with a common landing point separate `a` and `b`, then `a`, `b` are in one component of the complement of `{G_M ≥ s}` and all the rays.
*One pair:* let `O` be the component of `a, b` off the pair at `v`. `(M ∩ O) ∪ {v}` is connected (`conn_piece`), so each component of `O ∖ {G_M ≥ s}` that meets `M` comes near `v`; near `v` all points of `O` are joined at small level (`near_conn`). *Induction:* add a ray `φ`: `F` = the old rays and `{G_M ≥ s}`; `G` = `{G_M ≥ s}`, the ray `φ`, and an old ray `φ'` with the same landing point, if there is one.
`F ∩ G` is `{G_M ≥ s}`, perhaps with the ray `φ'`: connected. Janiszewski (`jan_closed`). ∎

**Proposition 4.** Let `e ∈ M`, `e ≠ d`, with infinite critical orbit, `e ≠ r₀`. Then two rays with one landing point `v` separate `d` and `e`; they are `t₀, t₀'` at `r₀`, or as in Lemma 2.
Choose `m` with `e ∉ Q_m(d)`, take the rays `t₀, t₀'` and all rays of Lemma 2, `s = 2^{-m}`. If no pair separates, there is a connected `J ∋ d, e` of level `< s` off all these rays. `J ⊆ W`. If `x ∈ J ∩ 𝒢_m`, then `x` is on a parameter ray `φ` of the list, or `f_x^m(x) = α(x)`, `x ∈ M`; then a ray at `α(x)` is pulled back to a dynamic ray `φ` that lands at `x`, and the parameter ray `φ` lands at `x` (`Fbr.param_land`).
Both are impossible. So `J ⊆ Q_m(d)`, a contradiction. ∎

## 4. Tuning of the pair
For a sequence `a` of digits let `S(a) = Σ D(a_i) 2^{-n(i+1)}`, `D(0) = A = (2^n - 1)t`, `D(1) = B = (2^n - 1)t'`; for `n = 1`, `A = 0`, `B = 1` this is the binary number `u(a)`. `u(a) < u(b)` implies `S(a) < S(b)` (first different digit; `n ≥ 2`).
**Lemma 5.** Let `φ = u(a)` be as in Lemma 2, landing at `v`, or `t₀`, `t₀'` with `v = r₀`. Then the parameter ray `S(a)` lands at `τ(v)`.
For `t₀, t₀'` this is `TnI.tune_seq`. Let `f_v^m(v) = α(v)`, `v̂ = τ(v)`, `ψ` the hybrid conjugacy of the restriction of `f_v̂^n` to `f_v`, `ψ(v̂) = v`. The dynamic ray `S(a)` of `f_v̂` lands at some `ẑ`; its orbit under `2^n` is in the two arcs of `S'`, so `ẑ` is in the little set. *Formula for the angle, preperiodic case:* the ray `u(a)` of `f_v` lands at `ψ(ẑ)`.
(`TnI.angle` is the periodic case. The lift `ζ` of the ray to the coordinate of the strip satisfies `2^M ζ = ζ' + 2πi (a_0…a_{M-1})_2`, `ζ'` a lift of the periodic ray `2^{nM}S(a)`, for which `ζ' = e^w + 2πi u'` with `|Im w| < α < π/2`.) So `ψ(ẑ) = v = ψ(v̂)`, `ẑ = v̂`. By `param_land` the parameter ray `S(a)` lands at `v̂`. ∎

**Proposition 6.** Let the rays `φ₁ < φ₂` land at `v` and `S₁ < S₂` at `τ(v)`. For `x ∈ M ∖ {v}`: `x` is between `φ₁` and `φ₂` iff `τ(x)` is between `S₁` and `S₂`.
If `x ≠ 1/4` is parabolic, it is the landing point of a periodic ray `u(a)`, and `τ(x)` of the ray `S(a)` (`tune_seq`); use the order. `x = 1/4`: the angles `0` and `t ≤ S₁`. For `x ∈ ∂M`: parabolic parameters are dense (`TnL.dense_par`), both sides are open, and `τ(x) ≠ τ(v)`. For `x` in a component `Ω` of the interior: `Ω ∪ {b}` is connected for `b ∈ ∂Ω`, `b ≠ v`. ∎

## 5. End
`E` = `r`, and the images under `τ` of `r₀` and of the parameters with finite critical orbit: countable. `y ∈ M ∖ E`, `y ≠ c`. If `y ∉ T`: section 2. If `y = τ(e)`: a pair separates `d` and `e` by Proposition 4, the tuned pair separates `c` and `y` by Proposition 6. Lemma 1. ∎

## 6. In Lean
| Section | File | Main statements |
|---|---|---|
| 1, Lemma 3 | `MLC/TrA.lean` | `cik_of_cuts`, `cut_pair`, `low_join`, `join_all` |
| 2 | `MLC/TrB.lean` | `cut_out` |
| 4, sequences | `MLC/TrC.lean` | `S_mono`, `exists_pre` |
| Lemma 5 | `MLC/TrD.lean` | `angle_pre`, `tune_pre` |
| Lemma 2 | `MLC/TrE.lean` | `away`, `land2` |
| Proposition 4 | `MLC/TrF.lean` | `exists_base_eq`, `own_graph`, `sep_pair` |
| Proposition 6 | `MLC/TrG.lean` | `tune_per`, `sides` |
| 5 | `MLC/TrH.lean` | `cuts_tuned`, `word_cuts`, `ren_words`, `ren` |

Differences. Lemma 2 is proved in the whole wake `W_P(t₀, t₀')`, with the period `n₀` of the rays, not with the fixed point `α`. The rays of a pair may be equal in Lemma 3; one ray does not separate, because a component of its complement without a point outside `M` would be bounded and open with at most one boundary point (`single`).
The same argument (an open bounded set with at most one boundary point is empty) replaces the components of the interior in Proposition 6. The equation `W` = component of `d` is needed for Proposition 4; it is not a field of `Yoc.Root`.

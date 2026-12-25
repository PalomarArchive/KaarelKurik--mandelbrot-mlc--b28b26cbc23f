# Hostile reading of `PartB-blueprint.md`, section 2 (one bush, disk only)

Reader: af50c8d5a12442cac. By hand, one reading; the repairs are mine and have no second reader. Nothing in Lean. Read: section 2 and the statements of `OneBush`, `Pr`, `Fr`, `Hull`, `CycL` in section 6; [W] 3, 4; the library's `dd`, `AnnularCover`, `OuterCover`, `Univ`, `log_growth`. Not checked: sections 3-5 beyond what section 2 uses, B7-B15, [BB]. Everything stays conditional on `BddW`, which is open.

## Verdict

**The method holds. I found no false claim that the proof needs, but one case is missing in (e), one step in (d), and "Rounds" is worded wrongly.** All can be repaired. Two simplifications: (d) has a shorter proof, and the case "large ring" can, I think, be dropped.

| place | result |
|---|---|
| Hull convex + contraction ⟹ `θ`-Lipschitz | **holds**, section 1 |
| (a) `diam Y_j ≥ 1/C` | holds |
| (b) `h_j, h₀ ≤ C` | holds; `RingDist` must have `c(m) → ∞` |
| (c) depth of `0` | holds; the outer funnel is missing; `ι` need not be injective on `N_j` |
| (d) contraction | **holds**; the last step (from the curve around `Y*` to `Y*`) is missing; shorter proof in section 3 |
| `Omit`, `θ = 2√r/(1+r)` | holds |
| (e) lines go near lines | **a case is missing**: lifts that go around `Y*`. The statement stays true, section 4 |
| large ring | holds with three additions, but seems not needed, section 5 |
| Rounds | conclusion holds, **wrong loop** in the text, section 6 |

Notation: `F_j` = funnel of `Y_j` in `S = D∖⋃Y`, `F₀` = outer funnel, `γ_j`, `γ₀` their boundary curves. I normalize `E = 𝔻`, `a = 0`, so `g`, `ι` are self-maps of the disk with `g(0) = ι(0) = 0`; `X̃ = g⁻¹(X)`.

## 1. Convexity and the distance

`dd` is the hyperbolic distance of curvature `-1`, `log((1+pd)/(1-pd))`, so `seg a b` is the geodesic segment, and `Ctr` is the derivative in the same metric. For `a, b ∈ Hull` the segment is in `Hull`; its image has length `≤ θ·dd a b`; so `dd (G a) (G b) ≤ θ·dd a b`. `G(Hull) ⊂ Hull` is not needed, and `CycL` does not use it. `Hull` is an intersection of closed half-planes, and the lines lie in it, since the lifted open funnels are disjoint half-planes. (With the pseudo-distance `pd` the argument would fail; it is not used.)

`CycL`: `d_i ≤ dd 0 (G o) + dd (G o) (G e) + C ≤ C + θ(C + d_{i+1}) + C`. Correct.

## 2. (a), (b), (c)

**(a)** Correct. Used: `0 ∈ X̃` and the ring around `X̃` has height `≥ 1/(2K)`, so `X̃ ⊂ D_{1-1/C}` and `|g'|, |g''| ≤ C` there; `ι(X̃) ⊃ X`, so Koebe gives the lower bound for `ι`; `Y'_k` contains the critical point itself (trap 2). `diam Y_k > 0` since the cover has finite height.

**(b)** Correct. The ring is the half strip, height `h/2`; it separates `Y_j` from another `Y_i`, or `⋃Y` from `ℂ∖𝔻`. One needs: large height forces a large ratio distance/diameter. *For B2:* `RingDist` with `c(m) → ∞` for `m → ∞` (true, Teichmüller), or a separate lemma.

**(c)** Two additions.
1. *`0` can be in `F₀`* (`X` is not removed from `S`; [W, 3.6] says so). The ring `D∖X` has height `≥ 1/K` and surrounds all `Y_j`, so by `RingLow` at the outer end `X` has height `≥ η` in the outer strip.
2. *"`ι(N_j)` contains `{Im < η}`"* is `RingLow` for an embedded ring. But `N_j` may be larger than `X̃ ∪` ring, where `ι` is injective. Use the form for maps: `ι` lifts to a map of degree 1 from the ring `N_j∖Y'_j` to the annular cover at `Y_j`. If it omits a point of height `y₀`, then the ring has height `≤ ε(y₀) → 0` (Schwarz for the cover of the annulus minus this point).
   That `0 ∉ ι(N_j)` is right: `ι⁻¹(0) ⊂ ι⁻¹(X) ⊂ X̃`, there `ι` is injective, so `ι⁻¹(0) = {a}`, and `a ∉ N_j`. That `ι(N_j∖Y'_j)` misses all `Y_i` is right: `g(Y'_i) = Y_{i+1}` is not in `F_{j+1} ∪ Y_{j+1}` for `i ≠ j`.

The distance from `0` to the line is then `log cot(π y₀/2h_j) ≤ C`; this uses (b).

## 3. (d)

**The author's proof.**
* *Paths of length `≤ C` in the core:* correct. A core point has Euclidean distance `≥ 1/C` from all `Y_i` (`RingDist` for the ring `F_i`) and from `∂D` (the ring `F₀`), so the density is `≤ C` on a segment outside the funnels. A detour along `γ_i` costs at most `π/h_i ≤ πK`, once for each `i`. (Trap 4 is the other direction.)
* *"In the second case add one turn about the critical value":* correct. The path is changed downstairs before lifting: from `γ_{j+1}` to `γ_{k+1}`, once around, and back. `Y_{k+1}` contains the only critical value, so this turn exchanges the two sheets of `S' → S`; the other `Y_i` give no exchange. As `j ≠ k`, the lift ends at the other component. Length `≤ C`.
* *Gap:* the lift ends on the curve **around** `Y*`, not at a point of `Y*`. In `S'` the distance to `Y*` is infinite; in `T` it is bounded, but this has to be shown.
* *Composition:* `G = ι̂ ∘ J`, `J` the lift of `S' ⊂ T`; `Omit` for `J`, Schwarz-Pick for `ι̂`. Correct, also trap 3.

**Shorter proof, without lifting and without the turn.** Let `u ∈ Hull`, `z' = p'(u)`, so `g(z') = p(u)` is in the core. Let `N_i` be the component of `g⁻¹(F_{i+1} ∪ Y_{i+1})` that contains `Y'_i`. Fix `j ≠ k` and `y* ∈ Y*`.
1. `z'` and `y*` are in no `N_i`: `g(z')` is in no funnel; `g(y*) ∈ Y_{j+1}`, and `N_j ∩ g⁻¹(Y_{j+1}) = Y'_j`. Both are outside `g⁻¹(F₀)`.
2. `N_i∖Y'_i` contains a ring of height `≥ 1/(4K)` around `Y'_i`, and `diam Y'_i ≥ diam Y_{i+1}/C ≥ 1/C`. So points outside `N_i` have distance `≥ 1/C` from `Y'_i` (`RingDist`). In the same way points outside `g⁻¹(F₀)` have distance `≥ 1/C` from `∂E`.
3. Take the Euclidean segment from `z'` to `y*` in the disk `E`. Where it meets `N_i` or `g⁻¹(F₀)`, go along the boundary curve instead: this lies over `γ_{i+1}` or `γ₀`, so its length in `S'`, and hence in `T`, is `≤ 2πK`. The rest is at distance `≥ 1/C` from `∂T`, so its length in `T` is `≤ C`.

So `d_T(z', Y*) ≤ C`. ∎ This also closes the gap. It needs only `RingDist` and "density `≤ 2/distance`". I propose it for B4.

**`Omit`.** `J` omits `w`; move `w` to `0`; `J = s²` with a self-map `s`; the derivative of `z²` at `s`, in the hyperbolic metric, is `2|s|/(1+|s|²) = 2√r/(1+r)`, `r = |J(u)| ≤ tanh(C/2)`, increasing in `r`. Consistent with the exact constant `2r log(1/r)/(1-r²)` of the punctured disk, which is smaller (tested on a grid of 999 values of `r`).

## 4. (e)

`T` = the deck map of a lift `l` of the strip at `Y_{j+1}`. The text assumes `G∘T = T'∘G` with one turn `T'` about `Y_j`. There are three cases, by where `p' ∘ l` goes.

| | `p' ∘ l` goes around | relation |
|---|---|---|
| 1 | `Y'_j`, `j ≠ k` | `G∘T = T'∘G` |
| 2 | `Y'_k`, `j = k`; also the outer curve | `G∘T² = T'∘G` |
| 3 | **`Y*`**, `j ≠ k` | **`G∘T = G`** |

* Cases 1, 2: the argument is right; in case 2 a point moves by `≤ 2C`. `Mid` needs `h_j ≤ C`, `h₀ ≤ C`: (b). `Mid` is correct (formula tested numerically at 20000 random points).
* **Case 3 is missing.** `ι(Y*)` is disjoint from `⋃Y`, so the loop is contractible in `S`, and there is no `T'`. Both cases 1 and 3 occur among the lifts `l` of the strip at `Y_{j+1}`, as `p'` is onto `S'`. `OneBush` claims the conclusion for all `l`.
* *The claim is still true.* `G(line l)` has diameter `≤ C`, since `G∘T = G` and one period has length `≤ πK`. For a point `e` of the line take the path of section 3 (from `γ_{j+1}` to `γ_{k+1}`, around, and back). Its lift goes from the curve around `Y*` to `∂N_j`, its image under `ι` has length `≤ C`, and by case 1 its end is within `C` of a line `l'` for `Y_j`. So all of `G(line l)` is within `C` of one point of `line l'`. ∎
* *But the statement is too weak for B8.* `∃ l'` does not say which `l'`. In case 3 it is not unique, and `CycL` needs `L (i+n) = L i`. Add the relation to the conclusion: for `l` there are `l'` and `m ∈ {1, 2}` with `G (l (z + m)) = T'(G (l z))`, `T'(l' z) = l'(z+1)`; this only for the `l` in cases 1, 2. Then `l'` is unique up to translation (its line has the same ends), and it is the class of the lifted arc. B8 only needs these `l`: `δ_j` ends at `Y_j`, so its lift ends at `Y'_j`. Case 3 can then be left out altogether.

## 5. Large ring

**The computation is right**, with three additions.
1. `|g⁻¹(D_{Rδ})| ≤ C√(Rδ)`: true (in 400 random degree-2 Blaschke products the constant stayed below 2.5). It uses that the critical value is in `D_δ`, so that the preimage is connected.
2. `ι(z) ≈ λz` is needed on all of `D_{C√(Rδ)}`, so `ι` must be injective there; a ring of height `m = m(K)` does not give this. It holds since `ι` is injective on the half collar of `E`, which contains a disk of radius `δ^{1/4}/C`. So first `R`, then `δ ≤ δ₀(R)`; for `δ ≥ δ₀` it is the first case.
3. After changing to `D_{Rδ}` the heights `h_j` belong to a smaller surface. They are still `≥ 1/C`, since by (a) `diam Y_j ≥ δ/C`, so `Y_j` has distance `≥ δ/C` from the boundary of `(F_j ∪ Y_j) ∩ D_{Rδ}`. This has to be said.

**The case seems not needed.** Let `X` have level `n ≥ 1`. Then `X` is itself one of the `q ≥ 2` bushes in a bush `X⁻` of level `n-1`.
* (a) for `X⁻` needs no filled cover and no self-map: only a ring of height `≥ 1/C(K)` around `X⁻` and `X̃⁻` and Koebe. Use it in the plane, with `D = X⁻⟨s₁⟩`, `g = h`, `ι` = the inclusion ([W, 3.1, 3.2]). There the ring is bounded in both directions. So `X` and its siblings have diameter `≥ diam X⁻/C`, with `C = C(K,b)`, the same for all levels.
* Their distance is `≤ diam X⁻`. So by (b) every ring between `X` and a sibling has height `≤ C`. The height of the annular cover of `V∖⋃(level n)` at `X` is therefore `≤ C`, and `diam X ≥ 1/C` in the filled cover.

There is no induction over levels, so the constants do not get worse. Only `n = 0` is left: one bush and one height, which depends on `c` alone; `K` may depend on `c`. So the case distinction, "large ring" in B6, and [W, 4.2 (2)] (short `γ_X`) could all be dropped.

## 6. Rounds

*Text:* "if `κ_a^X` = (bounded arc)·(`t` rounds), the loop `κ_a^X·(κ^X)⁻¹` is, up to `C`, bounded and winds `t` times about a petal on one side". **Not this loop.** `κ_a^X·(κ^X)⁻¹` is the true turn: it winds once about the petals on one side and `0` times about the others, for every `t`, and that it is bounded is what has to be shown.

*Repair.* Let `β` be the bounded arc, so `κ_a^X = β·(t rounds)`. Take the loop `β·(κ^X)⁻¹`, closed along the outer curve (less than one round, length `≤ C`). It is bounded. It winds `±1 - t` times about the bushes on one side and `-t` times about those on the other. Both sides contain a petal, since the two accesses are different. So `|t| ≤ C`. For `a` = the marked access it winds `-t` times about all. ∎

*A bounded loop winds `≤ C` times:* correct. It starts at `α_X`, where the injectivity radius is `≥ 1/C` (`OneBush`: `ball 0 (1/C) ⊂ S`), so `log_growth` applies, with a point of `Y_j` for `w`.

*[W, 4.4], `k` rounds about `Y_j`:* correct with the loop (lifted `κ^{Y_{j+1}}`)·`(κ_a^{Y_j})⁻¹` at `α_{Y_j}`; it winds `k` times about every bush in `Y_j`, up to `±1`. It lives in the disk of `Y_j`, one level deeper, so `OneBush` for `Y_j` and a pair `Pr` from `Y_j` to `Y_{j+1}` are used. Lifts do not get longer, by Schwarz-Pick. That `β` for `j+1` lifts to the chosen `β` for `j` up to `C` rounds: the same argument at `α_X`.

*Recursion:* `|r_j| ≤ λ_j|r_{j+1}| + C` with one `λ = 1/2` in the cycle gives `|r_j| ≤ 2qC`. Correct.

The gain over [W, 4.3] is real: no self-intersections are counted.

## 7. What to change

1. B2: `RingDist` with `c(m) → ∞`; `RingLow` for maps of degree 1, and at the outer end.
2. B4: (d) by section 3; (c) with `F₀`; the conclusion of `OneBush` about lines with the deck relation, for the lifts at `Y'_j` only.
3. B6 and section 1: if section 5 survives a second reading, drop the large ring and add the lemma "height at `X` is `≤ C` for `n ≥ 1`", from (a) in the plane and (b). Otherwise keep it with the three additions.
4. Rounds: the loop `β·(κ^X)⁻¹`.

*What to check first here:* section 5 (that every bush of level `≥ 1` has a bounded ring, with one constant), and section 3, step 2.

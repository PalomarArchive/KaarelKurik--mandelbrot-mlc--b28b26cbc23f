# Opponent's reading of `DL-frame.md`: section 3, and quickly sections 2 and 4

Read: `DL-frame.md` in the version of 23 Dec, 11:06. By hand, one reader, nothing in Lean; one numerical test (3.4). Section 5 was not checked. I did not open `DL-waves.md` or `DL-bridge.md` for this.
**holds** = I redid the step and it is right as written. **holds, add** = right, but a line is missing; I give it.

## Verdict

**I tried to break Theorem 3 and could not. I found no step that fails.** Six places in section 3 need an added line (A1-A6). Section 2 holds. Section 4 holds as an implication from its two hypotheses, with one constant to correct (A7).
*History (23 Dec):* the author first objected that `θ` is used deep in the funnels. I accepted this and marked (R), the stems and 3.5(a) as gaps. He then withdrew the objection, and I agree. A geodesic that enters a funnel never leaves it. So geodesics between points of the core, or from the core to a funnel boundary, stay in `(D ∩ S) ∖ ⋃𝔉_j`. This region is convex, being bounded by the closed geodesics `γ` and `γ_j`. Winding around `B_j` runs along `γ_j`, at linear cost. The marks have been undone.
This is one hostile reading of a hand proof. It says nothing on whether the widths are bounded: Claim A is open again (`ClaimA-check.md`, R4).

**Is it credible that no information on the multiplier of `α` is needed? Yes, because the hypotheses contain it.** `α` lies in `S`, `h(α) = α`, `h : h⁻¹(S) → S` is a local isometry, and by 3.2(b) the inclusion `h⁻¹(S) ⊂ S` contracts at `α` by `θ`. So
  **`|h'(α)| ≥ 1/θ(K,b) > 1`.**
My obstruction in `Satellite-ideas.md` was that the moduli of thickened rings are of order `log|λ_n|`, controlled only by bounds. Here bounds on `w_k` *and* `w_{k+1}` are assumed, and they give the lower bound for `log|λ_k|`. No contradiction. Bounded `w_k` alone would not do: 3.1(e) and 3.2(b) use the rings around the `B_j`, so level `k+1`.
The proof uses this at one place: 3.5(a), "decreases by at least `(1-θ)min(length, 1/C)`, since the path starts exactly in `α`". I suggest to state the displayed inequality there.

## Table

| step | result |
|---|---|
| 2.1, 2.2 | hold |
| 3.1(a), (b), (d) | hold |
| 3.1(c) | holds, add A1 |
| 3.1(e) | holds, add A1 |
| 3.2, lengths and core | holds, add A2 |
| 3.2(a), (b) | hold, add A3 |
| 3.3 (R) | holds, add A4 |
| 3.3 (1*) | holds |
| 3.4 stems, lifting rule | holds, add A5; rule tested |
| 3.4 halving lemma, trivial class | hold |
| 3.5(a), (b) | hold |
| 3.5(c) | holds, add A6 |
| 3.6 no narrow gaps, nested disks | hold |
| 4 | holds from (A) and (Six), add A7 |

## Section 3

**3.1(b).** Rings of modulus `→ ∞` around `B` pull back to such rings around `B ∪ (-B)`, so the limits are defined on `ℂ`, proper of degree 2. `h(B) = B` and `diam(B ∪ -B) ≤ 2` bound the leading coefficient on both sides. With the plane in place of `V` the width is smaller, so the bounds `≤ K` stay. Holds.

**3.1(c), A1.** Let `D'` be the disk around `B` with `mod(D'∖B)` *equal* to `min(1, 1/(2K))`, inside the collar, so `D'` is bounded. Let `W'` be the component of `h⁻¹(D')` that contains `B`. `h : W' → D'` has degree 2: `f^i(W') ∋ 0` with `0 < i < P_k` would give a point `f^{P_k-i}(0) ∈ B_{P_k-i}^{[k]} ∩ D'`, which is empty. So `W'` is a **disk**, and it has a ring of definite modulus around `B ∪ (-B)`.
In a limit `W'` then contains every bounded component of the complement of `lim B_j`, so `h` is defined there. 3.1(e) needs this and does not say it.

**3.1(d).** The limit of `h^q` has the fixed critical point 0 and is not constant, so nearby `h^q` map a small disk around 0 into itself. Holds.

**3.1(e).** *Enclosed:* let `Ω` be the bounded component that contains `α`. `h(Ω)` is open and bounded, with `∂h(Ω) ⊂ lim B_{j+1}`, and contains `α`. If `α` were in the unbounded component of `ℂ∖lim B_{j+1}`, this component would be contained in `h(Ω)`. So `α` is enclosed or on the set; "on" is excluded by the distance part. Then two disjoint continua are nested, and the ring of 3.1(a), which passes to the limit, separates the outer one from the inner one *and* `∞`: impossible. For `-α` the same. Holds.

**3.2, A2: lower bound for the length of `γ`.** It is not a consequence of 3.1 as written. A short `γ` gives a wide ring in `S`, but another level-`k` flower `B'` could cross this ring with its petals, as only the `B'_j` are removed from `S`.
*Repair.* `w_k ≥ ε₀` gives some `B'` at distance `≤ C` from `B`. `f^{P_k - i}` maps a neighbourhood of `B'` with a ring of definite modulus univalently to one of `B`, so 3.1 holds for `B'` up to distortion: `diam B'_j ≥ diam B'/C`. If all `B'_j` were at distance `≥ R` from `B`, `R` large, then `diam B' ≥ R/2`, and the ring of 3.1(a) for `B'` gives `dist(B,B') ≥ R/C`: false for large `R`. So some `B'_j` of size `≥ 1/C` is at distance `≤ C`. ∎
The lengths of the `γ_j` are bounded below because `q ≥ 2` and the `B_i` have size and distance of order 1.

**3.2, A3.**
* `±α` have bounded depth, *and are within `C` of the core*, also if they are outside `γ`: they are at distance `≥ 1/C` from all bushes of level `k+1`. For `-α` and the bushes outside `B` use that `W'` meets no other level-`k` bush.
* (a), `l = 0`: the component of `h⁻¹(B_1)` is `Y = B_0 ∪ (-B_0)`, not `B_0`. The component `Δ_0¹` is a disk around `Y` that meets no other bush, so `Δ_0¹∖B_0` has definite modulus, and the statement holds.
* (b): `dist(-B_j, B_i) ≥ 1/C`: for `i ≠ j` apply `h` in a limit; for `i = j ≠ 0` the disk of `B_{j+1}` has two disjoint univalent preimages. Holds.
* The geodesics in 3.3-3.5 stay in the region where `θ` applies. *Precisely:* `(D ∩ S) ∖ ⋃𝔉_j` is bounded by closed geodesics, so it is convex, and a geodesic that enters a funnel does not leave it. (Convexity of `D` alone would not be enough.) For points outside `γ` within distance `C` of it, use the `C`-neighbourhood.

**3.3 (R).** *If `y` is in the funnel at `B_0` itself:* then `x` is in the primary disk `Δ_0¹`, which embeds in the plane. A point of it over depth `> C` in `𝔉_0` is in the primary funnel, so `x` does not dive with `u > C`. Holds.
*Distance:* `Ẽ` is a half plane, `x` lies on the perpendicular at `z_x`; `cosh c = cosh a cosh b` gives `d ≥ a + b - log 2`. Holds. *Start:* the lift of `γ̃_0` is a closed curve of length `≤ C` in the annulus, and the core length is `≥ 1/C` (uses A2). Holds.
**A4.** "In every case `c(x) ≤ θc(y) + u(y) + C`" needs a convention if `y` is in the primary funnel or in `B_0`: put `c(y) = u(y) = 0`. Then `x ∈ Δ_0¹`, and the part of `Δ_0¹` of depth `≤ C` has bounded diameter in `S`, so `c(x) ≤ C`.

**(1\*).** `m_i ≥ 0` gives `u_i ≥ U - iC`. Then `Σ_{i≤r<l} m_r ≤ u_l - u_i + (l-i)C ≤ lC`. Summation by parts: `Σ_s θ^s m_{i+s} ≤ (1-θ)Σ_s θ^s (i+s+1)C ≤ C'(1+i)`. The recursion runs for about `U/C` steps, and the last term is `θ^{U/C-i}·C(1+U)`. Holds.

**3.4, A5.** The `h`-lift of `s_1` from `α` ends on `Y`, perhaps on `-B_0` and not on `B_0`. Continue it inside `Δ_0¹` to `B_0`: length `≤ C`, and the choice is only a winding around `B_0`, which is free. The same for arcs with `a = 1` or `a' = 1`.

**The lifting rule**, the author's doubt 2.
*By hand:* with `τ` = the lift of `x_1` from `α` to `-α`: `x_1` at `-α` lifts to `τ⁻¹x_0`, `x_1⁻¹` at `α` to `x_0⁻¹τ`, `x_1⁻¹` at `-α` to `τ⁻¹`; `x_{l+1}`, `l ≠ 0`, gives `x_l` at `α` and a loop around `-B_l` at `-α`, trivial in `S`, since `-K_l` meets no `B_i`. This is the rule of the note, with the sign for inverse letters made explicit.
*Test of the rule itself, not only of the count:* for the centers of the satellites `1/2, 1/3, 1/4, 1/5, 2/5` I traced the lifts under `z² + c` of random loops of up to 14 letters, starting at `α` and at `-α`, and read the words from crossings with cuts. All single letters agree; 15000 lifts of words, no mismatch; no violation of the halving. (There the `B_j` are points; `q ≤ 5`.)

**Halving, trivial class.** Two consecutive `x_1^{±}` starting in the state `α` give `x_0`, `1`, `1`, `x_0⁻¹`. The index of each letter passes from 1 to 0 exactly once in `q` lifts. If the word is trivial and `a ≠ a'`, the state is constant; it is `α`, as `-α` would need `a = 1 = a'`. Holds.

**3.5(a).** The step from `C(1+N)` to `1/C` in `C log N` lifts: core part by `θ` in each step; depth part `≤ C log N`, sum of the `m` as in (1*); then the decrease at `α`; then the factor `θ`. Holds, with the inequality for `|h'(α)|` above.

**3.5(b).** The other points `fⁱ(α)` are in other level-`k` bushes, so not near `α`. Depth in the cusp = `log log(1/|z-α|) - C ≥ log N - C`. Holds.

**3.5(c), A6.** The text compares the metrics of `S°` and `S` only near `α`. `S°` misses `P_k` points, a number that is not bounded, so one line is needed: the part of `𝔉_j` of depth `≥ C₀ - 1` contains none of them, if `C₀` is large. On it the density of `S°` is at most that of this annulus, which is `(1 + O(e^{-t}))` times that of `S` at depth `C₀ + t`. The sum is `≤ C`. So length `≤ U + C`, independent of `P_k`.
The way back: leave the cusp, `≥ log N - C`; then from its boundary to depth `U`, `≥ U - C` already in `S`. These parts are disjoint. So `log N ≤ C`. Order of choice: `N`, then `N' = N + C log N`, then `U(N')`. No circle. **This is the heart of the proof, and it holds.**

**3.6.** *No narrow gaps:* the curves `gⁱ(s)`, `i ≤ N`, stay near `K_0` for `ε = ε(N)`. The word at time `N` has length `≤ C`, so at time 0 it is trivial for `2^N > C`; `N` depends on `K, b` only. A loop in the `ε/4`-neighbourhood is then homotopic to a power of `x_0`, so it winds around no other bush. Holds. *Ring:* width `≤ area/(ε/4)²`. Holds.
*Nested disks:* `K_0` is a full component of `g⁻¹(K_0)`: `h⁻¹(K_1) = K_0`, and the other components of `h⁻¹(K_{l+1})` are `-K_l`. (For the flowers `B_0` this would be false.) So the cover has degree 2 at `K_0`. The quotient of the densities on `|w| = 1` is `log R / log √R = 2`. Equality is excluded by the degree, and compactness in `R ∈ [e^{1/C}, ∞]` gives `2 - ε`; second derivatives are bounded for the same reason. Holds.

## Section 2

2.1: `E_b` is compact and contains no root of a copy, `R(E_b) ⊂ E_b`, and `Y` can be taken in any neighbourhood of `K_0^{[1]}` by pulling back. Holds. 2.2: a level-`m` bush with `m ≥ 2` is in one level-1 bush, and the induction is right. `w_0 ≤ 2π` as `B^{[0]} ⊂ K(f)`. So `w_n ≤ 2πΔⁿ`, with `Δ` depending on `b` only. **Holds.** (1') is not needed.

## Section 4

The argument (up for ever against `Δⁿ`, or down to `w_0 ≤ 2π`) is right.
**A7.** (Six) is stated for rectangles of width `L ≥ 1`. [DL, Theorem 6.1] has `W(R) ≫_{δ,p} 1`, and section 5 has `L ≥ K₁(b,δ)`. Use this here too, with `K* ≥ max(K₀, 20K₁, 7)`. Nothing else changes.
**The two hypotheses remain.** (A) is open; for its replacement (H4) see `DL-width.md`, section 5.

## What I would still have checked by somebody else

1. 3.5(c), and 3.3 (R) for `j = 0`.
2. A2, which is mine.
3. The convexity remark in A3, before Lean: all lengths are in classes in `D ∩ S`.

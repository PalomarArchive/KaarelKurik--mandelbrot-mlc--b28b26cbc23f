# The Böttcher map in two variables, the exterior map of M, external rays

Files: `MLC/BoettA.lean`, `BoettB.lean`, `BoettP.lean`, `BoettC.lean`, `BoettS.lean`, `BoettR.lean`, `BoettTop.lean`. Notation: `G_c` = `FinOrb.Gr c`, `f = f_c = z^2 + c`.

## Inventory: hypotheses of the top theorem that mention Y, Φ, R

| hypothesis | with `Y = Btt.Yb`, `Φ = Btt.Phi`, `R = Btt.Rb` |
|---|---|
| `RayLit'.boe` (`RecordWire.Boe Y`) | theorem `Btt.boe` |
| `RayLit'.dh` | theorem `Btt.dh` |
| `hRY` | true by definition, `Btt.hRY` |
| `LiteratureL.conn` | theorem `Btt.conn_M` |
| `LiteratureL.ext` (`Crossing.ExtMap Φ`) | theorem `Btt.extMap` |
| `LiteratureL.rays` (`Pseudo.Rays R`) | theorem `Btt.rays` |
| `LiteratureL.hyp`, `mis`, `copies` | hypotheses, about `Phi`, `Rb` |
| `LitRen.Mil00bT Φ R`, `LitRen.McM94P R` | hypotheses, about `Phi`, `Rb` |
| `PrimCopyM.sep`, `SatTuning.simple` | hypotheses, about `Rb` |
| `Orbit.Mil00bL Φ R`, `ParamFacts.Mil00bOrbit Φ R`, `ParamFacts.AngleTuning T rot Φ R` | hypotheses, about `Phi`, `Rb` |

## 1. The Böttcher map (BoettA, BoettB)

Write `Y(w) = w v(1/w)`. The equation `f_c(Y(w)) = Y(w^2)` is `v(s)^2 = v(s^2) - c s^2`, `v(0) = 1`.
Near `s = 0` (`8|s|(1+|c|) < 1`) the iteration `v -> sqrt(v(s^2) - c s^2)` converges uniformly; the limit is continuous in `(s, c)` and holomorphic in each variable, hence analytic in both (Osgood; Tau Ceti, Cauchy integral on polydiscs).
If `v` is a solution on `|s| < r^2`, and `v(s^2) - c s^2` has no zero for `|s| < r`, its square root continues `v` to `|s| < r`. A zero means that `0` is `Y(w)` with `G_c(0) = log|w|`; so the continuation reaches `|s| < exp(-G_c(0))`.
Uniqueness of solutions gives one function `vb s c`. Joint analyticity passes from `s^2` to `s` in the same way. Injectivity: far out from `v` near `1`; in general, if `Y(w) = Y(w')`, then `|w| = |w'|` and `Y(w^(2^n)) = Y(w'^(2^n))`, and one goes back from `n` large with the oddness relation `Y(-w) = -Y(w)`.

## 2. The exterior map of M (BoettP, BoettC)

For `c` outside `M`, `G_c(c) = 2 G_c(0) > G_c(0)`, so there is a unique `w = Wm(c)` with `Y_c(w) = c`, and `log|Wm(c)| = 2 G_c(0)`. `Wm` is holomorphic by the implicit function theorem.
* Properness: `c -> G_c(0)` is continuous, and `G_c(c) >= log(|c|/2)` for `|c| >= 2`. So `{a <= |Wm| <= b}`, `a > 1`, is compact.
* Near infinity: `H(t) = 1/Wm(1/t)` is holomorphic at `0`, and `(H(t)/t)^2 = v(s)^2 = v(s^2) - c s^2 -> 1` with `s = 1/Wm(c)`, `c = 1/t`, `|s| <= 2|t|`. So `H'(0) != 0`, and `Wm` is injective near infinity.
* A proper holomorphic map to `{|w| > 1}` that is injective over a neighborhood of infinity is bijective (`bijOn_of_proper`).
`Phi` is the inverse of `Wm`, so for `c = Phi(z)` the critical value `c` has the Böttcher coordinate `z`, that is `Y_c(z) = c`: this is `dh`.

`M` is connected: suppose `M = A ∪ B`, disjoint, compact, not empty. Take disjoint open neighborhoods `V`, `W`; for small `t > 0`, `{G_c(0) <= t}` lies in `V ∪ W`. The level curve `{G_c(0) = t}` is the image of a circle under `Phi`, so it lies in one of them, say `V`. Then
`{G_c(0) <= t} ∩ W = {G_c(0) < t} ∩ W` is open, closed, bounded and not empty in the plane: contradiction.

## 3. Rays (BoettS, BoettR)

`Rb c θ t = Y_c(exp(t + 2πiθ))`. Landing at periodic angles is `RayL.ray_lands` with the snail lemma; preperiodic angles by finite preimages (`RayL.ld_pre`). If the multiplier is `1`, the critical orbit accumulates at the landing point, by the flower theorem.

Stability of landing, for any continuous family of rays with `f_c(R c θ t) = R c (2θ) (2t)`:
* Periodic angle, `2^k θ = θ`, landing at the repelling point `p` for `c0`. For `(c, z)` near `(c0, p)`: `|f_c^k(z) - f_c^k(p)| >= μ|z - p|`, `μ > 1`. Let `ρ` be small, and `T` with `R c0 θ t` in `B(p, ρ)` for `t <= T`. For `c` near `c0` this holds on `[T/2^k, T]`, and `|f_c^k(p) - p| < (μ-1)ρ`.
  If `R c θ` leaves the ball at some `t <= T`, let `s` be the largest such potential; `s < T/2^k` and `|R c θ s - p| = ρ`. Then `|R c θ (2^k s) - p| > μρ - (μ-1)ρ = ρ`, although `s < 2^k s <= T`: contradiction.
* Preperiodic angle: take a circle around the landing point `w` on which `f^l` does not take the value `p`. A ray that crosses it at a small potential contradicts the first part for `2^l θ`.
* So the landing point is continuous at `c0`; as it stays repelling for near `c`, the same argument at `c` gives continuity of the ray with its end at all near parameters. The hypothesis of `Pseudo.Rays.stab` that the orbit of `w` does not meet `0` is not needed.

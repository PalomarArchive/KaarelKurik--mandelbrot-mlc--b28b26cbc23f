# `PortCopies` without `WakeConv`: paper proof (written before the Lean)

`WakeConv` was used once, in `Hyps.word`: `copy u = P_v * M` with `v = u ++ e`, `e ≠ []`, had to be excluded. It is enough to know, for every word `u ≠ []`, with `r_u` its root, `(a_u, b_u)` its pair, `n = |u|`:

(L) some `c ∈ T.main u` is not in the component of `0` of the complement of the cut of `(a_u, b_u, r_u)` ([Mil00b, Lemmas 6.1, 6.2] say this for all `c ∈ T.main u`).

**(L) gives `word`.** `copy u \ {r_u}` is connected (`Mil00bL.limb`) and does not meet the cut, so by (L) it is on the far side `W_u`; so `r_v ∈ W_u`. As `r_u ∈ copy u = P_v * M`, `r_u ∈ W_v`. Each root is on the far side of the other cut: impossible, since the cut of `v` is then
disjoint from the component `O_u` of `0` and its boundary, so `O_u ∪ cut_u` is connected, avoids `cut_v`, contains `0` and `r_u`.

**Proof of (L).** Suppose it fails. Take `c_k ∈ T.main u`, `c_k → r_u`, with the attracting cycle of period `n`.
1. No multiplier at a fixed point of `f^n` is 1, and no ray fixed by `2^n` lands on the attracting cycle; so `Hyps.exists_sector` (pigeonhole, in the library) gives a critical value sector `(t, t')` of ray period `n` at a repelling point `y_k`, and a point `α_k` of the attracting cycle in `Sec'`.
   By `wake` the parameter rays `t, t'` land at a point `r`, and `c_k` is on the far side of their cut. There are finitely many pairs: take one pair for all `k`. If `r = r_u` the pair is `(a_u, b_u)` (`rootConv`), against the assumption. So `r ≠ r_u`, and `r_u` is on the far side of the cut of `(t, t', r)`.
2. The far side carries the parameter rays with angles in `(t, t')` (orientation: the parameter ray `1/(2^q - 1)` lands at the point `1/q` of the main cardioid, `ParamFacts.first`, which is joined to `0`; take `q = n + 1`). So `a_u, b_u ∈ (t, t')`.
3. At `r_u` the dynamic rays `t`, `t'` land at repelling points. Otherwise they land on the parabolic cycle, so by `cases` `a_u` or `b_u` is `2^i t` or `2^i t'` mod 1; no such angle is in `(t, t')`, by the sector at `c_k`.
4. So the four rays that bound `Sec'` move continuously near `r_u` in `M`, with their landing points (`Rays.stab`; the critical orbit of `r_u` does not hit a repelling cycle). `α_k` tends to a point `x` of the parabolic cycle of `r_u` (`OneCycle`). Some ray `φ = 2^i a_u`, fixed by `2^n`, lands at `x`. A small disk at `x` and the ray `φ` down to it
   do not meet the four rays, at `r_u` and so at `c_k`, `k` large. So the ray `φ` of `c_k` is in `Sec'`, against `Dyn.no_fixed`.

**Hypotheses used:** `Hyps` (`Mil00bQ`: `sector`, `cases`, `pull`, `wake`, `nontrivial`, `root`; `Mil00bL`; `Rays`, `Boe`, `RaysLand`, Riemann), `Words` (`AllCenters`, `OneCycle`, ...), `ExtMap`, `first`, `Mil00bL.limb`. All are in the top theorem.
**No circularity:** `Fib.Copies` is used only in `word`, for the one word `u`; (L) does not use it. `LitRen` and `renorm` are not used. Everything takes place in `M`; bifurcations of dynamic rays outside `M` play no role.

## Done in Lean

`MLC/WakeCA.lean` (`cross`, `inner`, `Hyps.avoid_near`, `Hyps.no_limit`), `MLC/WakeCB.lean` ((L) = `Hyps.center_side`; `Hyps.word'`, `portCopies_of'`), 643 lines together. Top theorem: `mlc₄₅_wake` in `MLC/WakeCTop.lean`, on `mlc₄₅`.
In step 3 only `s`, `s'` are shown to land at repelling points through `RaysLand`; the rest is as written above.

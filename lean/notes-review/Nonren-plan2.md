# `nonren`, second route: only divergent sums (by Claude, 27 December 2026; read critically by a second agent; now proved in Lean, see the end)

Replaces `Nonren-plan.md`. No principal nest, no growth of moduli, no uniform dilatation over levels of different parameters.
Idea from [Lyubich, math/9201285, Lemma 2, Cor. 2] (area zero for Julia sets): compare a piece with ALL its pieces of the next level at once; the inner compact set `K` may have many components. The areas then multiply, and `∑ 1/N = ∞` is enough. New here: the same in the parameter plane, with the transfer of `YzZ`.

Notation of `YzItf`: `P n c x` pieces, `Q n d` parameter pieces, `v = c` critical value, `α`. `c ∈ Mrep`, not renormalizable. The orbit of `0` never hits `α`.

## Split
* **(A)** `0` recurrent (returns to every `P n c 0`) and `α ∉ ω(0)`.
* **(B)** `α ∈ ω(0)`. * **(C)** `α ∉ ω(0)`, `0` not recurrent.

## (B), (C): porosity (`Adm`)
Claim: there are a point `y` off the graphs, a depth `e` and infinitely many `k` with `f^k(v) → y` and `f^k : P (e+k) c v → P e c y` univalent.
* (C): `e` with `f^i(0) ∉ P e c 0` for `i ≥ 1`; `y ∈ ω(0)`, off all graphs since `α ∉ ω(0)`.
* (B): `S_e` = star of `α` of depth `e`. `T` = first time with `f^T(v) ∈ S_e`; then `f^T : P (e+T) c v → P e c (f^T v)` is univalent (if `0` is met at time `i`, then `f^{T-i-1}(v) ∈ S_e` earlier). `e` maximal for this `T`; go on along `α` until the orbit leaves `S_{e₀}`: univalent. If the point is then near another preimage of `α`, go on through the next passage; the orbit leaves a neighborhood of the finite set `f^{-q}(α)` again and again, since `0` has an infinite orbit.
Then a disk near `y` off `K(f_c)` is pulled back to the parameter plane (argument principle, Koebe).

## (A): area
Fix `n` with `closure (P (n+1) c 0) ⊆ P n c 0` (`exists_ring`). `K_r(c)` = union of the closures of the pieces of depth `n+r` whose closure is in `P n c 0`; finite, compact in `P n c 0`.
1. `α ∉ ω(0)` ⟹ there is `r` such that `f^i(0) ∈ P n c 0`, `i ≥ 1`, implies `f^i(0) ∈ K_r(c)` (star lemma at the finitely many preimages of `α` on `∂P n`).
2. `S`, `N` from `times_rec`: `f^k(v) ∈ P (n+1) c 0`, `f^k : P (n+k) c v → P n c 0` has at most `N k` points in a fiber, `∑_S 1/N k = ∞`. Split `S` mod `r`: one residue class still has a divergent sum; there `k < k'` gives `k + r ≤ k'`.
3. No branching over `P n ∖ K_r`: if `0 ∈ f^i(P (n+k) c v)`, then `f^{k-i}(0) ∈ P n c 0`, so it is in `K_r`. This is what `Stg.unb` says, with `K_r` instead of one piece. `Stg.tame` holds for `k ≥ k₀(c)`: `f^i(v) ∉ P (n+k-i) c 0` for `i + 1 < r`, since the critical nest is not periodic.
4. Transfer as in `YzZ`: `Z_k = H_c⁻¹(f_c^k(c)) : Q (n+k) → P n d 0` is locally quasiconformal over `P n ∖ K_r` with one constant for all `k ≥ k₀`, at most `N k` points in a fiber. So a cutoff `u ∘ Z_k` has energy `≤ D N k`, `D = D(d)`.
5. Area: `u` with compact support in `Q`, `u = 1` on the inner set `I_k = Z_k⁻¹(K_r)`: `|I_k| ≤ ∫ u² ≤ ∫|∂_x u| ∫|∂_y u| ≤ D N k |Q ∖ I_k|`. So `|I_k| ≤ (1 - 1/(1 + D N k)) |Q (n+k)|`.
6. Product. `X` = the parameters of type (A) with given `n`, `r`, residue class, `D ≤ m`, `k₀ ≤ m` (countably many choices). For `c, c' ∈ X`, `c' ∈ Q (n+k) c`: the tableau up to depth `n+k+1` is the same, so `k ∈ S` and `N k` are the same; and `Q (n+k') c' ⊆ I_k(c)` for `k' ≥ k + r`. Pieces of one depth are equal or disjoint. So with `E_k = ⋃_{c ∈ X} Q (n+k) c`: `∫_{E} ∏_{k ∈ S, k ≤ j} (1 + 1/(D N k)) ≤ |Q (n+m)|`, the product tends to `∞` on `X`: `|X| = 0`.

## What is reused, what is new in Lean
Reused: `YzB`-`YzI` as they are, `YzX`, `YzY` (`cutoff'`, `local_form`, `u_lines`), `adm_null`.
New: `Stg` and `YzS`, `YzU`, `YzV` for a union of pieces instead of one piece; step 1; step 5 (Gagliardo-Nirenberg in the plane, on lines); step 6; (B), (C).
`area_ring` (`ArZY`) is NOT needed on this route.

## Critical reading (a second Claude agent, 27 December 2026; not broken; repairs)
* **(A6), repair.** `S` of `times_rec` is not constant on `Q (n+k) c` (it contains `f^{k+1}(0) ∈ P (n+1)`, one depth too many). Use `Ŝ = {k | f^k(v) ∈ P n c 0}` and `N̂ k = 2^#{1 ≤ j ≤ k | f^j(0) ∈ P (n+k+1-j) c 0}`: constant on `X ∩ Q (n+k) c`; `S ⊆ Ŝ` and `N̂ = N` on `S`, so the sum still diverges.
* **(A1), shorter.** If no `r` works: `x_r = f^{i_r}(0) ∈ P n c 0` with a closure that is not inside; then `f^n(x_r) ∈ S_r` (`touch_iter`), `f^n(x_r) → α` (`star_shrinks`).
* **(B), gap: the chain of passages has no proved end. Other proof, no passages.** `F = f^{-n}(α)`, finite, `closure (P (n+1) 0) ⊆ P n 0`.
  1. `η > 0` with `N_η(F) ∩ P (n+1) 0 = ∅`. 2. `0 ∉ S_{n+1}`. 3. `ω(0) ⊄ F` (else `ω(0) = {α}`, against `rep_reach`); so `dist(f^k(v), F) ≥ η` infinitely often.
  4. For `e > n`: `T` = first time with `f^T(v) ∈ S_e`; `k` = first time `≥ T+e-n` with `dist(f^k(v), F) ≥ η`.
  5. `f^k : P (n+k) v → P n (f^k v)` is univalent: if `0 ∈ P (n+k-i) (f^i v)`, then `f^i(v) ∈ P (n+1) 0`, and: `i < T` contradicts the choice of `T`; `T ≤ i < T+e-n` gives `f^i(v) ∈ S_{n+1}`, against 2; later `i` contradict 1.
  6. A limit `y` of the `f^k(v)` is at distance `≥ η` from `F`, so off `G n`.
* In (B), (C) the lifting argument is trivial (no critical values): `Stg` with `F = ∅`.
* (C), (A2)-(A5), the split and the countability (`exists_base_eq`; `Θ ⊂ ℚ`) are confirmed.

In Lean, 27 December 2026: `area_step` (`AsA`, step 5), `Tree.null` (`AsB`, step 6 in general form); `YzS`, `YzU`, `YzV`, `YzZ` generalized to a finite union of inner pieces (step 3).

## Done in Lean, 27 December 2026 (`AsC`-`AsH`)
* (A): `crt_div` (the sum over the returns), `Pz.fib` (degrees), `loss_one` (steps 3-5), `Pz.exists_ret` (step 1), `los_tree`, `ta_null` (step 6).
* (B), (C): `Un` (no critical value of `f^k` on `P (n+k) v`), `Stg.one_const`: then `f_c^k(c) = x` has at most one solution in `Q (n+k) d`; homotopy `f_c^k(c) = H_{s ψ(c)}(x)`, `0 ≤ s ≤ 1`, with `count_const`. `Stg.branch`, `uni_adm`: Koebe gives disks off `M`.
* (C): `non_adm`. (B): `alpha_adm`, with a simpler choice than in the critical reading: `n` large with a ring (`Pz.deep_ring`) and `0 ∉ S_{n+1}`; `T` = first time in `S_e`; `k` = first time `≥ T+e-n` with `f^k(v) ∈ P (n+1) 0`. No distance to `F` is needed; `closure P (n+1) 0 ⊆ P n 0` keeps the limit point off `G n`.
* No countability of the bases is needed: `base_null` holds for every parameter of one `W`, and null sets are local (`measure_null_of_locally_null`).

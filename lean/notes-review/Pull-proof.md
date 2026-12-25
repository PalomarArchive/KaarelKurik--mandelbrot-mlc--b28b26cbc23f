# `pull` [Mil00b, Lemma 8.1 and the thickening after it]: paper proof (written before the Lean)

Data: `Crit` at `(t, t')`, base point `y`, `ℓ = t' - t`, `F = f^n`, `|F'(y)| > 1`. `S = Sec y t t'`, `pair` = the two rays with `y`, `g` = Green's function, `θ₃ = t + ℓ/2^n`, `θ₄ = t' - ℓ/2^n`, `w = f^(n-1)(y)`, `F_k = f^(n-k)`.
**Not used:** `nontrivial`, `wake`, `root`, `Mil00bL`. Used: `Rays`, `Boe`, `RaysLand`, Janiszewski, Riemann mapping theorem, `sector_of` and the `Orb` lemmas.

**0. `(t, t')` is a shortest pair.** By `sector_of` the shortest pair `(s, s')` of the orbit also bounds a critical value sector. No orbit point or orbit angle is in either sector, both contain `c`, so each contains the other, and the pairs are equal. Hence (`Orb.preim`) the rays `2^(n-1)θ₃`, `2^(n-1)θ₄` land at `-w`.

**1. The plane.** Every component of the complement of finitely many landing rays, also cut at a level of `g`, contains a point of a ray (`Dyn.comp_ray`). So: `ℂ \ pair = S ∪ O`, `O = Sec y t' (t+1)` connected; `S₁ = S ∩ {g < 1}` is connected; `closure S = S ∪ pair`.

**2. The thickened set.** Parameters, chosen in this order: `ρ` (`B = ball y ρ`), `s₀`, `η`. `A` = points `r(θ, s)`, `|θ - t| < η` or `|θ - t'| < η`, `s₀ < s < 1`. `U_raw = S₁ ∪ A ∪ B`; `s₀` is such that the rays `t, t'` are in `B` for `s ≤ s₀`. `N` = the component of `{g ≥ 1}` in the complement of `U_raw`,
`U` = the component of `y` in the complement of `N`. `U` is open, bounded, in `{g < 1}`, simply connected (its complement has no bounded component), contains `U_raw`, and `∂U ⊆ N`.
(Milnor truncates the rays `t - η`, `t' + η` at their first hit of the disk. A ray can leave the disk and come back, so `T ⊇ S` is not clear there. The filling avoids this.)

**3. The chain.** `W_{n-1} = f^{-1}(U)`; with a Riemann map `φ` of `U`, `φ(0) = c`: `φ(t²) - c = ψ(t)²`, `ψ` a Riemann map of `W_{n-1}`. If `c ∉ W_k`, `1 ≤ k`, then `ψ_{k-1} = sqrt(ψ_k - c)`, with the sign for which `f^(k-1)(y) ∈ W_{k-1}`. Always `F_k(ψ_k(t)) = φ(t²)`. `U' = W_0`, `e = ψ_0(0)`, `F(e) = c`: this is `QE`, when `closure W_0 ⊆ U` (5).

Model lemma: for `D ⊆ U` open and connected, each component of `W_k ∩ F_k^{-1}(D)` maps onto `D` (squaring is open and closed). So `W_k ∩ F_k^{-1}(S₁)` is connected (each component contains `ψ_k(0)`), and each component of `W_k ∩ F_k^{-1}(B)` contains one of the two points of `W_k` over `y`. A point of `U` has at most two preimages in `W_k`. `W_k` is closed in `F_k^{-1}(U)`.

**4. At level `k`.** `W_k` contains the boxes `r(2^k t + x, s)`, `0 ≤ x ≤ ℓ 2^(k-n)`, `s < 2^(k-n)`, and those at `2^k t'` to the left (connected, map into `U`, meet a neighbourhood of `f^k(y)`). So the ray `2^k θ₃` tends to a point of `W_k` over `y`, not `f^k(y)` (no ray of the orbit has an angle in `(t, t')`), and so does `2^k θ₄`: a common point `y'_k`. The preimages of `A` are the strips at `2^k t, 2^k θ₄` and `2^k t', 2^k θ₃`: two for each point.
*Filling:* if `z ∈ W_k`, then the component of `z` in the complement of `raw_k = W_k ∩ F_k^{-1}(U_raw)` is in `W_k`: otherwise its part up to `∂W_k` maps to a connected set in the complement of `U_raw` from `F_k(z)` to `∂U ⊆ N`, so `F_k(z) ∈ N`.

**`c ∉ W_k` for `1 ≤ k < n`.** `W_k ∩ F_k^{-1}(S₁)` is connected, does not meet `pair` (orbit rays are off `S`), and contains points of rays with angles just right of `2^k t`; if it met `S`, then `2^k t ≡ t`. The rays `2^k t, 2^k t', 2^k θ₃, 2^k θ₄` and their landing points are off `S` (for `θ₃`: `t` is not in the arc from `2^k t` to `2^k θ₃`, since `f^(n-k)` maps this arc to `(t, t')`).
Take a compact connected `P ⊆ S` with `c` and a point with `g = 1`. For small `ρ`, then `s₀`, then `η`, the strips and the components over `B` do not meet `P` (tube lemma; for `B`: a small neighbourhood `O_k` of `f^k(y), y'_k` with no preimage of `y` on `∂O_k`, and `B` off `F_k(∂O_k)`). So `P ∩ raw_k = ∅`, and `c ∉ W_k` by *Filling*. (`y'_k` is the landing point of `2^k θ₃`, so it does not depend on the parameters.)

**5. `closure W_0 ⊆ U`.** `closure raw_0 ⊆ U_raw`: over `S₁` it is in `closure S ∩ {g ≤ 2^-n}`; the strips at `t, t'` are in `A ∪ B`, those at `θ₃, θ₄` in `S₁`; near `y` by `|F(z) - y| ≥ κ|z - y|`, `κ > 1`; near `y'` in `S₁`. A point outside `U` is joined to infinity off `U_raw`, so off `closure raw_0`; with *Filling*, `W_0 ⊆ fill(closure raw_0) ⊆ U`, and the middle set is compact.

**6. `Sec'`.** `Q = W_0 ∩ F^{-1}(S₁)` is connected, does not meet the four rays, so `Q ⊆ Sec'`. It is closed and open in `Sec' ∩ {g < 2^-n}` (points of `W_0` over `pair` are on the four rays), and each component of this set has a point of a ray, which is in the boxes. So `Q = Sec' ∩ {g < 2^-n}`. Hence `F(Sec') ⊆ S` (for `g ≥ 2^-n` by angles), and `closure Sec' ∩ K ⊆ W_0`.

**7. `Kf`.** If `F^k(z) ∈ W_0` for all `k`, then `g(z) = 0`. If `z ∉ closure Sec'`, then `F(z) ∉ closure S`, and so for all iterates. `K \ (S ∪ ball y ρ₀)` is compact in `O`: join its points to infinity in a compact `P' ⊆ O`; for small parameters `P' ∩ raw_0 = ∅`, so `W_0 ∩ K \ closure S ⊆ ball y ρ₀`. There `F` expands distances to `y`, so `z = y`, but `y ∈ closure Sec'`. The other inclusion is 6.

`QE` asks for: Riemann maps `ψ` of `U'`, `φ` of `U` with `F ψ(t) = φ(t²)`, `closure U'` compact and in `U`. Nothing more.

**Estimate before the Lean:** 0: 60, 1: 80, 2: 100, 3: 220, 4: 330, 5: 100, 6: 120, 7: 80; about 1000-1100 lines.

## The Lean (done)

`MLC/PullA.lean` (3: models and chain, 228 lines), `PullB.lean` (2: filling, 174), `PullC.lean` (1, 2, numbers, 347), `PullD.lean` (4: one level, 223), `PullE.lean` (3, 5, 6, 7 at level 0, 407), `PullF.lean` (0, parameters, `pull_of`, 304), `PullTop.lean` (top theorem `mlc₅₁_pull`, 50). Together 1683 lines without the top file: MORE than the estimate.

Where the Lean differs from the text above:
- `y₃`, `y₄` (landing points of the rays `θ₃`, `θ₄`) are different letters until the chain exists; `y₄ = y₃` is `Lv.eq₃₄`. So the parameters are chosen before one knows that the two rays land together.
- 4: that `2^k θ₃` is off `S` is shown by angles only (`Dat.off₃`, `off₄`), and `f^k(y₃)` is then off `S` as a limit.
- *Filling* (`Fill.stay`) uses a piece of the complement of `U_raw` that is open and closed in it (component = quasi-component in a compact set), not the part of a component up to the boundary.
- 5: `closure W_0` is compared with an explicit closed subset of `U_raw`, not with `closure raw_0`.
- 7: finitely many compact connected sets, one for each point of a finite cover, in place of one set `P'`.
- 0: `orb_same`. It repeats the proof of `sector_of`, because that theorem does not say that its pair is a shortest one (`sector_orb` does).

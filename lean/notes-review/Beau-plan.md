# Beau bounds and the horseshoe

28 December 2026. **Proved in Lean** (`MLC/QbA`-`QbH`), standard axioms only. Below is the proof as formalized, and where the sketch of 27 December was wrong or incomplete. [DL] = Dudko and Lyubich, *MLC at Feigenbaum points*.
"Type `≤ b`" means: infinitely renormalizable, all relative periods `≤ b`, primitive and satellite levels in any order.

## 1. Statements

* **`Ar.beau`** (Theorem A of [DL] for all quadratic-like maps). For each `b` there is `ν > 0`, and for each `μ > 0` a depth `n₁`: if `g : U → V` is quadratic-like of type `≤ b` with modulus at least `μ`, each renormalization of `g` of a level `n ≥ n₁` has a quadratic-like restriction `X → Y` between Jordan disks with modulus at least `ν`. The orbits of `Y` up to the return stay in `U`, and the class of the restriction is the expected one.
* **`Ar.exists_shoe`** (structure `Shoe`; topological half of Theorem C). There are normalized quadratic-like maps `F ω`, one for each two-sided sequence `ω` of letters of periods `≤ b`, such that
  - moduli and sizes of the domains are bounded from below;
  - the class of `F ω` is that of the parameter with the letters `ω 1, ω 2, …`;
  - `F` of the shifted sequence is the normalized renormalization of `F ω`, near the filled set;
  - `F ω` depends continuously on `ω`, uniformly on the `ρ`-neighbourhood of the filled set;
  - the germ of `F ω` at `0` determines `ω`, the past letters too (`Shoe.inj`, proof in 4);
  - there is `r < 1`, depending on `b` only, and for each `μ > 0` a constant `C` and a depth `n₁`, such that for `n ≥ n₁` the normalized renormalization of level `n` of every `g` of type `≤ b` with modulus `≥ μ` is `C rⁿ`-near `F ω` on that neighbourhood, for every `ω` that continues the letters of `g` to the left (`Shoe.rate`, proof in 5).
* **`Ar.Shoe.embed`**: the inverse `F ω ↦ ω` is continuous. So the horseshoe is a homeomorphic copy of the two-sided shift, and the renormalization on it is the shift, in particular injective (`Shoe.ren_inj`).
* **`Ar.Shoe.close`**: the renormalizations of two maps with the same letters (so, of hybrid equivalent maps) converge to each other at such a rate.
* **`Ar.exists_ren_fixed`**: for each letter the renormalization has a fixed point, and any two have the same germ at `0`; the renormalizations of every map with this letter repeated converge to it at an exponential rate. For period doubling this is the solution of the Feigenbaum-Cvitanović equation.

## 2. Proof of the beau bounds

1. *Levels of `g`, bounds that depend on `μ`* (`QbA`, `QbB`). Straighten `g` to `f_x`. The levels of `f_x` lie in one compact box for `b`, and the ranges of the deep ones in `{G_x < δ(μ)}` (`small_lvl`: `f_x^p` doubles the Green function `p` times). The straightening carries these to `g` (`copy_lvl`). So from a level `n₀(b, μ)` on, the levels of `g` are a chain in one compact box (`exists_tg`).
2. *Limits* (`QbC`, `hist_pr`). Suppose `g_k`, `n_k → ∞`. The levels `n_k, n_k - 1, …` of `g_k`, and those of the polynomials in the same classes, have limits: two histories with the same classes and letters.
3. *Rigidity* (`rig_kf` in `ArZK`, a stronger form of `rig`). At every level the two histories have the same germ, and the filled set of the first lies in the filled set of the second. So the maps are equal on a neighbourhood of the filled set of one depth for all levels (`stay_unif`).
4. *From level `j` to level 0* (`Hi.ren_eq`, `hist_deep` in `QbD`). In a history the map of level 0 is the normalized iterate of that of level `j`, on a neighbourhood of the filled set **that depends on `b` only**, not on `j`. For large `j` the whole orbit stays where the two histories agree. So the level `n_k` of `g_k` converges to the map of the *polynomial* history on a neighbourhood that depends on `b` only, and `near_rs` (`ArZM`) gives a modulus that depends on `b` only.

## 3. The horseshoe

A *tower* of `ω` (`Tow`) is a history with the letters of `ω` that is a limit of levels of polynomials. It exists for every `ω`: take the parameters with the letters `ω (-k), ω (1 - k), …` and their levels `k`. Continuity, equivariance and attraction all follow from `hist_deep` by compactness. The fixed point is the tower of a constant sequence. *Uniqueness:* if `g` is its own renormalization, all its normalized iterates have the germ of `g` at `0`; by the identity theorem they are equal on a fixed disk; and they converge to `F`.

## 4. Injectivity

**`Ar.tow_inj`** (`QbG`, `QbH`): *if the maps of level 0 of two towers have the same germ at `0`, the two-sided sequences are equal.*

Write all levels in the plane of level 0: `g_0, g_1, …` with filled sets `K_0 ⊆ K_1 ⊆ …`, where `g_0 = g_m^{P_m}` near `K_0`, `P_m` the product of the first `m` periods; the ranges exhaust the plane (`Hi.scl_top`). The second tower has `g'_i`, `K'_i`, `P'_i`, and `g_0 = g'_0` near `0`.

1. *Nesting* (`nest_sub`). Fix `m`. For large `i` the range of `g'_i` contains the source of `g_m`. Then `K_m ⊆ K'_i`, and `g_m^{P_m} = (g'_i)^{P'_i}` near `K_m`: the set of points of `K_m` where the second iterate is defined and has the germ of the first is open, contains `0`, and is closed because iterates of quadratic-like maps are proper.
2. *Roots* (`exists_rt`). **If `g^P = e^{P'}` near `K(g) ⊆ K(e)`, then `g = e^r` near `K(g)`, with `r P = P'`.** Let `H` be the common iterate. Take `u ∈ K(g)` with `g^{P-1}(u) = 0`. It is critical for `H`, so `e^k(u) = 0` for some `k < P'`, and `g(0) = H(u) = e^r(0)` with `r = P' - k`. Both `g` and `e^r` commute with `H`, so they agree on the orbit of `0` under `H`. This orbit is infinite and stays in a compact set, so the identity theorem applies.
3. *Simple renormalizations* (`renorm_tr`, `Ch.per₁`). Take `g'_1`. By 1 and 2 there is `i` with `g'_1 = g_i^r`, and then `l` with `g_i = (g'_l)^n`. In the second tower `g'_1` is a simple renormalization of `g'_l`: the images of `K'_1` meet at most in the images of a fixed point that does not separate `K'_1`. The images under `g_i` are some of them, so `g'_1` is a simple renormalization of `g_i` too, of period `r`. The periods of the simple renormalizations of `g_i` are those of the levels below it (`Ck.periods_eq`). So `P'_1 = P_j` for some `j ≥ 1`, hence `P'_1 ≥ P_1`; by symmetry they are equal.
4. *Induction* (`Ch.same`, `Ch.uniq`). `g_1` and `g'_1` are now the same iterate of `g_i`, so they have the same filled set (McMullen's uniqueness), the same germs along it and the same class. The class gives the letters from `ω 0` on. Drop level 0 and repeat.

*Why step 3 needs both towers.* From `g'_1 = g_i^r` alone it should not follow that the renormalization is simple [expected, not proved]: a map with rotation number `1/4` at its fixed point `α` can have a renormalization of period 2 whose little sets cross at `α`, with the same renormalization of period 4 below it. A chain that contains a crossed renormalization is excluded because `g_i` is in turn an iterate of a map of the second tower.


## 5. The rate of convergence

Files `QbI`, `QbJ`, `QbK`. The idea is that of [AL11, Theorem 5.1], Schwarz's lemma on hybrid classes, but without a complex structure on a class: one holomorphic path of maps is enough.

1. *The path* (`exists_pth`). Let `F`, `F'` be near a tower and of one class. By `Ly.Close` they are conjugate near the filled set by a principal solution whose coefficient `b` is invariant, zero on the filled set, and at most `C |F - F'|`. Solve with `t b`. The conjugates `F_t` of `F` are holomorphic, `F_0 = F`, `F_1 = F'`, and `t` may run through a disk of radius `~ 1 / |F - F'|` with dilatation at most 3.
2. *All `F_t` are of the same class with a definite modulus* (`push_cls`, `push_jql`). So by the attraction, for `n ≥ n₁(ε)`, all their renormalizations of level `n` are `ε`-near the map of a tower.
3. *Schwarz* (`Pth.schwarz`, `loc`). `t ↦ Rⁿ F_t (z)` is holomorphic (`Pth.hol`) and moves by at most `2ε` on the disk, so `|Rⁿ F - Rⁿ F'| ≤ const · ε |F - F'|`.
4. *One depth for all towers* (`unif`): there are `η` and `m` such that `m + 1` renormalizations halve the distance of any two maps of one class that are `η`-near a tower; by compactness of the space of sequences. Here the filled sets have to be continuous along the towers (`tow_kf`).
5. *Iterate* (`rate_two`), and compare `g` with a level of the tower itself, of which the map of level 0 is the renormalization (`tow_nm`, `tow_rate`).

## 6. Where the sketch of 27 December was wrong or incomplete

* **Injectivity.** The sketch claimed that the renormalization is conjugate to the shift on the set of maps. Its argument gives only that the letters determine the map. The proof in 4 is our own, of 28 December; it was not compared with the literature.
* **`rig` was not enough.** It gives equal germs at `0`; step 3 of section 2 needs that one filled set lies in the domain of the other. For iterates of polynomials this is McMullen's uniqueness theorem; for two maps with one germ it is not automatic. The proof marks both conjugacies by the same polynomial (`Two.mrk`).
* The point marked "not checked" in the sketch, that limits of the levels are histories with one constant, is right: `pr_lim` and `hi_of_pr`, which exist for polynomials, use only pairs of consecutive levels.

**Not covered:** the unstable direction, so hyperbolicity (known in the parameter plane: the small copies shrink at an exponential rate, and for one repeated word the ratios converge, `Copies.md`); uniqueness of the fixed point near its whole filled set (proved: the germ at `0`).

## 7. Changes in older files

`ArZJ` (`Two.mrk`), `ArZK` (`rig_kf`, `Hi.fine`), `ArZM` (`near_rs`, split off `near_ql`), `MxTB` (`Cg`, `trg`, a general form of `tr`). The older statements are unchanged, except that the structure `Two` has one more field.

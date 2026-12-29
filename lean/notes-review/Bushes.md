# Bounds for the little bushes

28 December 2026. **Proved in Lean**, `MLC/BwA.lean`-`BwE.lean`. This is the content of Theorem 7.1 of Dudko and Lyubich ([DL]) for quadratic polynomials and for quadratic-like maps. The bush of a level is here the component of the union of the little Julia sets of the level.

The order of the argument: first bounds for quadratic-like restrictions (`Mx.thmA`, beau bounds `Ar.beau`, `Beau-plan.md`), then the bushes.

## 1. Quadratic polynomials

**Theorem** (`MLC.Bw.widLe_all`, `MLC/BwA.lean`). For each `b` there is `K(b)` such that for every quadratic polynomial that is infinitely renormalizable of type `≤ b`, and every level, the width at the bush of `0` is `≤ K(b)`.

The levels form a compact family, and near a level there are no foreign little sets (`Ar.unbranched`). So the ring of the quadratic-like restriction of level `k` goes around the bush of level `k + 1`, and its modulus bounds the width.

## 2. Quadratic-like maps

**Theorem** (`MLC.Bw.beau_wid`, `MLC/BwE.lean`). For each `b` there is `K(b)`, and for each `μ > 0` a level `n₁`, such that for every quadratic-like `g : U → V` of modulus `≥ μ`, infinitely renormalizable of type `≤ b`, and every `n ≥ n₁`, the width at the bush of level `n` in any domain `Ω ⊇ U` is `≤ K(b)`. In a bounded domain `Ω` it exists.

1. *Little sets without choices* (`BwB`). `Kg g U p` = filled set of any ql restriction of `g^p` with orbits in `U` and connected filled set. A conjugacy to `f_x` maps it to `Kn x p` (`kg_push`), so it does not depend on the restriction.
2. *Good disks for polynomials* (`BwC`, `good`). At a level `n ≥ n₀(ε)` there is a ql restriction `X → Y` of modulus `≥ ν(b)` with `Y ⊆ {Gr < ε}`; the little sets of deeper levels meet `Y` only inside the little set of `0`. If the level is primitive, this holds for the little sets of the level itself too ([Jas26a, Proposition 6.1]).
3. *Transfer* (`BwD`, `trans_gd`). By `Ar.exists_copy` a map `g` of modulus `≥ μ` has good disks of modulus `≥ ν'(μ, b)` from some level on; from a level `n₀(N)` on they are in `Stay g U N` (points that stay `N` steps). `ν'` does not depend on `N`.
4. *The constant* (`beau_gd`). Fix `k = k(μ)` from `Ar.beau`: `g₁ = g^{p_k}` has modulus `≥ ν(b)`. Step 3 for `g₁` gives disks with modulus `≥ ν'(b)` without foreign little sets *of `g₁`*. Step 3 for `g` gives one good disk of level `k`, with a bad modulus. By compactness (`cmp`) the points that stay `N(μ)` steps in the domain of `g₁` are in that disk. So the small disks contain no foreign little sets of `g` either (`Ar.no_touch`).
5. *Widths* (`BwE`). Satellite level: the disk of the level before; primitive level: its own disk. Then the ring bounds the width.

`N` depends on `μ`, and enters only in the level, not in the constant.

**The renormalizations as maps in their own domains** (`ren_wid`). Every renormalization of `g` of a level `k ≥ n₁(μ)` has widths `≤ K(b)` from a level `n₂(b)` on.

## 3. Not covered

* At a satellite level that is followed by a primitive one, the bush of [DL] also contains parts of the Hubbard continuum. Here only the little Julia sets are taken.
* The ψ•-quadratic-like maps of [DL], where the bound depends on the map only through the width of its bush.
* The iterated renormalizations of [DL], with the other bushes of the levels in between removed.

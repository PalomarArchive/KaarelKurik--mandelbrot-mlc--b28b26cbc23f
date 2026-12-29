# Julia sets that are locally connected

27 December 2026. **Proved in Lean** (`MLC/JcA`-`JcG`): if `c ∈ M` is infinitely renormalizable, of bounded type (`julia_lc`) or with infinitely many primitive levels (`julia_lc_prim`, [Jas26a, Corollary 1.5]), the filled Julia set `K` of `f_c`, which is its Julia set, is locally connected.

The route is not that of the literature (puzzle pieces around little Julia sets, Lyubich's Proposition 45.19), but the ingredients are the same.

## 1. Fibres by finite cuts (topology only, `JcA`)

`X` compact, Hausdorff, connected. `Sep x y`: there are a finite `F` and disjoint open `A ∋ x`, `B ∋ y` with `A ∪ B = X ∖ F`. `fib x = {y | ¬ Sep x y}`.
1. `Sep` is symmetric and an open relation; so `fib` is closed, also in both variables.
2. If `U ∋ x` is open and every point of `∂U` is separated from `x`, there is an open `W`, `x ∈ W ⊆ U`, with finite boundary.
3. If `W` is open with finite boundary, the component of `x ∈ W` in `closure W` is a neighbourhood of `x`: every component of `closure W` meets `∂W`, so there are finitely many.
4. **All fibres are points ⇒ `X` is locally connected.**
5. If `fib x ≠ {x}`, the component `Y x` of `x` in `fib x` is not a point.

## 2. Dynamics

`f : K → K`; preimages of finite sets are finite, so `f (fib x) ⊆ fib (f x)`, hence `f (Y x) ⊆ Y (f x)`. By 1.5, `Y x = {x}` gives `fib x = {x}`; so it is enough to show `Y x = {x}` for all `x`.
`P` = closure of the orbit of `0`; `K_l` = little filled Julia set of level `l` at `0`, `p_l` its period.

**(S) One estimate.** *Let `h_k` be univalent on the unit disk, `f^{t_k} ∘ h_k` bounded by `R`, `t_k → ∞`, `r < 1`. Then `diam h_k(|z| ≤ r) → 0`.* If not, `|h_k'(0)|` stays away from `0` (growth theorem), so the images contain disks of a fixed radius (quarter theorem) with centers in a bounded set. A disk that lies in infinitely many of them has all its orbits bounded: `K` would have interior.

**(A) Cuts.** If `w ∈ K_l` and no `f^j(w)` is one of the two points `y, y'` where the rays of level `l` land, then `fib w ⊆ K_l`. *Proof.* `Tn.kn_iff`: `x ∈ K_l` iff `f(x)` and all its images under `f^{p_l}` stay in the closure of a sector, whose boundary meets `K` in `y, y'` only. If `x ∈ K ∖ K_l`, some image leaves the closed sector while that of `w` is inside. So `{y, y'}` separates the images, and its preimage separates `w` and `x`.
The points `y, y'` never land in `K_{l+2}` (`Ar.no_touch`), so (A) applies to all images in `K_l` of a point whose orbit meets `K_{l+2}`.

**(U) Neighbourhoods.** There are simply connected open `V_l ⊇ K_l` with `closure V_l ∩ P ⊆ K_l` (`Ar.unbranched`), with sizes tending to `0`, and with Riemann maps `φ_l` such that `K_l ⊆ φ_l(|z| ≤ r)`, one `r < 1` for all `l`.

**(D) Points whose orbit meets every `K_l`** (all points of `P` are such). Let `t_l` be the first time in `K_l`; it does not decrease. If the `t_l` are bounded, some `f^t(x)` is in all `K_l`, so `f^t(x) = 0`, `fib 0 = {0}` by (A), and `Y x` is a connected subset of a finite set. Otherwise there is a branch `g` of `f^{-t_l}` on `V_l` with `f^{t_l}(x) ↦ x`: pull back step by step. If `g_s` takes the value `f(0)` on `V_l`, then `f^{s+1}(0) ∈ V_l ∩ P ⊆ K_l`, so `p_l ∣ s + 1`; now `f(K_l)` and `g_s(K_l)` are connected, both contain `f(0)`, and `f^s` maps both onto `K_l`, so they are equal. So the orbit of `x` is in `f(K_l)` one step after a time before `t_l`, hence in `± K_l = K_l` at that time, a contradiction. By (A) `Y x ⊆ g(K_l)`, and (S) applies to `g ∘ φ_l`.

**(E) Points whose orbit misses some `K_l`.** (i) The orbit has a limit point `ζ ∉ P`. Otherwise it is in the end in `{z ∈ V : f^p(z) ∈ V} ∪ (closure V)ᶜ`, an open set that contains `P`, and it comes near `K_l`; from the first part it does not get out any more, so it stays in `V` under `f^p` for ever, which means that it is in `K_l`.
(ii) By (D) all points of `P` are separated from `ζ`, and `P` is compact: there is an open `W ∋ ζ` in `K` with finite boundary and `closure W ∩ P = ∅`. Let `C` be the component of `ζ` in `closure W`, a neighbourhood of `ζ` by 1.3. If `f^n(x)` is near `ζ`, then `f^n(Y x) ⊆ fib (f^n x) ⊆ closure W`, because `∂W` is a finite cut; so `f^n(Y x) ⊆ C`.
(iii) `K` is full without interior, so `C` is full, and there is a simply connected open `Ω ⊇ C` that misses `P`. The branches of `f^{-n}` on `Ω` with `f^n(x) ↦ x` exist, `Y x ⊆ g_n(C)`, and (S) applies to `g_n` after the Riemann map of `Ω`.

So all fibres are points, and 1.4 applies.

## 3. Where it is in Lean

| file | content |
|---|---|
| `JcA` | section 1: `lc_of_fib`, `comp_nhd`, `fin_nhd_off` |
| `JcB` | (S) `shrink`; inverse branches with a base point, `branch_at`, `sub_branch` |
| `JcC` | `Levels`: what is needed of the little sets. (D) `Levels.landed`, (E) `Levels.limit`, `Levels.lc` |
| `JcD` | (A) `cut_gen`, `cut_lvl` |
| `JcE` | (U) for bounded type: `chart_unif` (compactness of the box), `levels_of`; `julia_lc` |
| `JcF` | a radius `r` from the shape only, `chart_shape` (Koebe and the pigeonhole principle) |
| `JcG` | primitive levels, from `Mx.prim_rec`: `exists_dk`; `julia_lc_prim` |

At primitive levels (U) is simpler: `V` misses all `f^i(V')`, `0 < i < p`. That the little sets shrink to `0` follows as in (S): otherwise all `V'` contain one disk around `0`, and `f^p` maps it into `ball 0 8` for infinitely many `p`, so `K` would have interior.

Not covered: satellite levels of unbounded type only. There the claim can fail ([Jas26a, §1] quotes Milnor).

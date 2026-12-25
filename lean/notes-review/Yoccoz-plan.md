# `Lit.YocCite` (Yoccoz's theorem): plan

Status: plan. No file of the library is changed. The interfaces of section 5 elaborate, and the three assembly theorems named there are proved in the scratch file
`~/.cache/mlc-scratch/yoc/Itf.lean` (axioms: propext, Classical.choice, Quot.sound). Everything else below is a plan with paper proofs, not checked in Lean. Sizes are estimates in lines.

References: [Hub93]; [Mil] = Milnor, *Local connectivity of Julia sets: expository lectures*, math/9207220; [Sch] = Schleicher, *On fibers and local connectivity of Mandelbrot and Multibrot sets*, math/9902155;
[AKLS] = math/0507240; [PR] = Petersen-Roesch, 2107.09407, section 9 (Shishikura's transfer, after [Roe00]). [Roe00] itself was not available.

## 1. The statement

`def YocCite : Prop := ∀ c : M, (renPeriods c).Finite → LCAt c` (`MLC/LitA.lean:59`).

**Use.** Only in `Lit.yoccoz (L : LitRen T) (h : YocCite) : ∀ c, ¬ T.InfRen c → LCAt c`, which is the field `yoccoz` of `Accepted`, used once in `mlc_of_accepted`. So the target can be

    ∀ c : M, ¬ T.InfRen c → LCAt c.

**Which parameters.** All of the following occur, and no other hypothesis covers them.

| case | parameters | what is available |
|---|---|---|
| A | `InHyp c`: `c` in the closure of a hyperbolic component | nothing. `LiteratureB.hyp` is about points *not* in such a closure; it helps (section 4.1) |
| B | `Mis c` | done: `LiteratureB.mis` says the ray fiber is trivial |
| C | `c ∈ Mrep` (cycles repel, critical orbit infinite), not renormalizable | the core |
| D | `c ∈ Mrep`, in finitely many copies | follows from C; **proved** in the scratch file (`trans_of`) |

Two remarks on D.
* `AngleTuning` is not needed, and would not suffice: its field `tune` is only for words of satellite letters. The proof instead: `F = RFiber c` is connected, lies in `Mrep` and in the deepest copy (`rfiber_sub_copy`). Pull it
  back by `T.comp w`. If a ray pair separated two points of the preimage, its landing point would be in the preimage; but it is not in `Mrep`.
* `LevelCite` is not used. `LitRen` is (through `ren_copy`: a renormalizable parameter is in a copy).

**Truth in special cases.** `c = 0`: interior. `c = 1/4`, `-7/4`: primitive roots; `renPeriods` finite; true, case A. `c = -3/4`: satellite root; true, case A. `c = i`, `-2`: Misiurewicz, case B. Irrational points of the
cardioid: `f_c` may be a Cremer polynomial with a Julia set that is not locally connected; `M` is locally connected there (case A), so the statement must not be derived from local connectivity of `J` in case A. Feigenbaum: excluded,
`renPeriods` infinite. I see no parameter for which the statement is false or the definition of `renPeriods` (simple renormalization only) does harm: a non-simple renormalization does not enlarge `renPeriods`, so it only
puts more parameters into the claim, and for these (crossed renormalizations of a non-renormalizable parameter in the sense of `Renorm`) the puzzle argument applies as it stands.

## 2. The routes

| route | verdict | size |
|---|---|---|
| (a) puzzle, tableau, divergence, transfer to parameters by Shishikura's method | **recommended**, with the changes of section 3 | core about 5000, case A about 1400 |
| (b) quasi-additivity and covering lemma, [AKLS] | not needed in degree 2: the tableau gives divergence. It replaces only the 450 lines of the tableau, and [AKLS] still needs a rigidity criterion (their Theorem 3.1) and qc maps between puzzle pieces | larger than (a) |
| (c) rigidity by an open-closed argument | the qc conjugacy between two maps of the same fiber needs control of the shapes of pieces ([AKLS, section 3]) or the moduli again. `Str.glue`, `Str.*` help only at the last step | larger than (a) |
| (d) Jaswal's papers | nothing. [Jas26a], [Jas26b], [Jas26d] and the main paper cite Yoccoz for these parameters; [Jas26a, App. B] uses Inou-Kiwi's combinatorial puzzles for hyperbolic maps only | - |

Not used from (a): Hubbard's extremal length estimate in the parameter plane [Hub93, Prop. 13.2], his section 14.3 (renormalizable case by a deeper puzzle), semi-critical annuli and their factor 1/2 [Mil, Problem 1-2], and
thickened puzzle pieces.

## 3. The simplifications of route (a)

1. **The fiber does the plane topology of the parameter plane.** `F = RFiber d` is connected and in `Mrep`. No point of `Mrep` is on its own puzzle graph. Hence `F` lies in the component `Q_n` of
   `{c ∈ W | c ∉ G_n(c)}` that contains `d`, for all `n`. It is not necessary to describe the boundary of `Q_n` by parameter rays, nor to show that `Q_n ∩ M` is connected. **Proved** in the scratch file (`core_final`).
2. **No moduli of annuli in the parameter plane.** Instead a capacity estimate: a function that is `≥ 1` on a continuum and `0` far away has Dirichlet integral bounded below. The function is `Σ t_k u_k`, where `u_k` is the height
   in one fixed dynamical ring, evaluated at `H_c⁻¹(f_c^k(c))`. The supports are disjoint, the energy of `u_k` is at most `const · N_k`, and `Σ 1/N_k = ∞`. No superadditivity, no uniformization of parameter annuli, no modulus of a
   covering. The same lemma, with `H = id`, gives the dynamical statement `⋂ P_n(v) = {v}`.
3. **No thickened pieces.** They are replaced by the *star lemma* (Y5): the pieces of depth `n` at an iterated preimage `z` of `α` shrink to `z`. Then every nest that does not shrink to such a `z` has `closure P_{n+r} ⊆ P_n` for some `r`.
   Where Milnor thickens (his Lemmas 2 and 4) we use this, and for Lemma 2 the trick of Y6.
4. **Recurrent and non-recurrent cases have one interface** (`Times`): infinitely many times `k` at which `f^k` maps `P_{n+k}(v)` onto one piece `P_n(w)`, over one nondegenerate ring `P_n(w) \ closure P_{n+r}(w')` as an unbranched
   covering of degree `N_k`, with `Σ 1/N_k = ∞`. Persistent recurrence plays no role (only in routes (b), (c)).

## 4. Proofs

Notation: `v` = critical value = parameter; `α(c)` the repelling fixed point with `q ≥ 2` rays; `G_n(c) = f_c^{-n}(G_0(c))`, `G_0` = the `q` closed rays and the equipotential 1; `P_n(x)` pieces; `ω` the limit set of the critical orbit.

### 4.1 Case A

* **Decoration theorem** [Sch, Thm 4.1], for hyperbolic components `H`: a point of `M` in the wake of `H` is in `closure H` or in the sublimb of a rational point of `∂H`. For the main cardioid this is in the library
  (`WakeD.core` and `MilSA-E`). For period `n` the same proof: the periodic point `x(c)` continues over the wake, repels off `closure H`, is a landing point (`McLD.lands`), and has at least two rays, because the rays of period `n` land elsewhere.
* **Ray fibers on `∂H` are small.** For `c ∈ ∂H`, `RFiber c` lies in the union of the closures of the (one or two) components whose closure contains `c`. Proof: a point outside all `InHyp` is excluded by `LiteratureB.hyp`. Let `y` be in
  `closure H'`, with `c ∉ closure H'`. Then the ray pair at the root of `H'`, or that of the sublimb of `H'` that contains `c`, separates `c` from all of `closure H'` but one point. So the part of `RFiber c` outside the closures is
  countable. A continuum that leaves a closed set has uncountably many points outside. This also does **primitive roots and 1/4**, for which [Sch, Lemma 5.1] is only a sketch with Hubbard trees and [Hub93, 14.5] leaves the details to the reader.
  (The work is then hidden in `LiteratureB.hyp`, which stays a hypothesis.)
* **Points of `closure H`** are separated from `c` by the second kind of line (`Sep₂`): two rational rays landing at `∂H` and an arc in `H`. Needed: the multiplier chart `ψ` of `H` extends to a homeomorphism from the closed disk to `closure H` (`hypJordan` is about basins in the dynamical plane, not about this; `MultChart`, `RootBoundary` and `prop_9_2` in `NoTwins.lean` give extensions near single boundary points), satellite roots dense in `∂H`, and a version of
  `lcAt_of_lines` in which the trace `L ∩ M` is connected instead of one point.
* Interior points: trivial.

### 4.2 The base

`d ∈ Mrep` is outside the closed main cardioid. `LitRen`/`WakeD.core` give the characteristic pair `t, t'` at `α` and the wake with root `r`. `W` = wake ∩ {potential of the critical value < 1}; it is simply connected. All `q` rays land at
`α(c)` for all `c ∈ W`, also outside `M`. `hyp` gives `Sep d r`, because `r` is `InHyp`.

### 4.3 Motion of the graphs

`dyr c θ t` is holomorphic in `c` (it is continuous by `DynR.dyr_joint`, and `f^k` maps it to the analytic Böttcher coordinate). So `G_0` moves holomorphically over `W`. **Lifting:** if a set `A` moves over a simply connected `D`
and `c` never meets the moving `A`, then `f_d^{-1}(A)` moves over `D`: take `√(h_c(f_d x) - c)`. By induction `G_n` moves over `Q_{n-1}`. `Q_n` is simply connected by the argument principle: for a loop in `Q_n` the winding number of
`c ↦ H_c(x) - c` is the same for all `x` outside the piece, and `0` for large `x`. With a Riemann map of `Q_n` the results of `Slod*` and `BersR*` apply.

### 4.4 The star lemma

Move `z` to `α`. The `q` pieces at `α` of depth `k`, with `α`, fill a neighborhood `S_k` of `α`. If the critical piece is among them for all `k`, then `f^q` returns the critical nest to itself and `d` is in the satellite copy (4.5). Otherwise
`f^q : S_{k+q} → S_k` is conformal for large `k`, and by Schwarz's lemma its inverse `g` contracts to `α`. Let `E = ⋂ closure S_k` and `x ∈ E`, `x ≠ α`. The points `f^{qj}(x) ∈ E` leave each compact part of `S_k`, since otherwise
`x = g^j(f^{qj}(x)) → α`. So they accumulate at a point of `∂S_k ∩ K`, an iterated preimage of `α`. The limit set is closed and invariant under `f^q`, so it contains `α ∈ S_k`: a contradiction.

### 4.5 A periodic tableau gives a renormalization

Let `p` be minimal with `f^p(0) ∈ P_n(0)` for all `n`, and `E = ⋂ closure P_n(0)`. If `E` contains an iterated preimage of `α`, then `p = q` and `d` is in the satellite copy, directly from the definition of `copyM`. Otherwise
`V_j = P_{m+pj}(0)` has closure in `V_0` for some `j`, but `f^p : V_1 → V_0` need not be quadratic-like. **Interpolation:** take `V_j ⋐ O_0 ⋐ O_1 ⋐ ... ⋐ O_{j-1} ⋐ V_0` and `D = {x | f^{pi}(x) ∈ O_i, 0 ≤ i < j}`. Then
`closure (f^{-p} D) ⊆ D` (for `i ≥ 1`: `f^{pi}x ∈ closure O_{i-1} ⊆ O_i`; for `i = 0`: `x ∈ V_j ⊆ O_0`). The component of `0` in `D` gives `TopQL`; the sets `f^i(E)` are disjoint because their nests differ. This replaces Milnor's thickening
in his Lemma 2 ("further details will be left to the reader").

### 4.6 The times

*Recurrent.* [Mil, Lemma 3 and Corollary]: there is a critical annulus with `closure P_{n₀+1}(0) ⊆ P_{n₀}(0)`; [Mil, Lemma 1] (tableau): in generation `j` it has at least `2^j` descendants, or an excellent descendant with at least `2^i` descendants
after `i` more generations. Only unbranched children are used. An annulus of generation `j` around `0` gives one around `v` with `N = 2^{j-1}`. Parent and generation of a descendant are determined by its depth, so different descendants
give different `k`.

*Non-recurrent.* There is `N` such that no `f^i(v)` is in `P_N(0)`. For `n ≥ N` all pullbacks along the orbit of `v` are conformal, `N_k = 1`. It remains to find one nondegenerate ring that is hit infinitely often: `y ∈ ω` with
`y ∉ G_n`, `n ≥ N`. If `α ∉ ω`, any `y` will do. If `α ∈ ω`, the orbit can approach `α` only through `-α`, so `-α ∈ ω`; since `f(ω) = ω`, there are points of `ω` that need arbitrarily many steps to reach `α`, and these are not on `G_n`.
The star lemma gives the ring. This is the case in which the annuli of [Mil, Lemma 4], [Hub93, section 7] degenerate at `α`.

### 4.7 Exhaustion

(Replaced by `Yoccoz-proof.md`, section 9: no hyperbolic parameters, and the case that `u` is on the graph is treated there.)

Claim: `closure Q_m ⊆ Q_n` for some `m`, and `⋂ Q_n ⊆ Mrep`. Let `K = ⋂ closure Q_m`, a continuum in `M`, `K ⊆ W ∪ {r}`.
* No point `u ∈ K ∩ W` is `InHyp`: otherwise each `Q_m` contains hyperbolic parameters of one fixed period `p'`. The immediate basin contains `0` and misses `G_m`, so `f^{p'}(0) ∈ P_m(0)`; the tableau of `d` is the same, so `d` is
  renormalizable (4.5).
* No `u ∈ K ∩ W` is `Mis`: the itinerary of the critical value of `u` is preperiodic, or it is on the graph. The nests of `d` shrink along the critical orbit, so the critical orbit of `d` would be finite.
* `r ∉ K`: a ray pair separates `d` and `r`; its landing point would be in `K ∩ W`, and is `InHyp` or `Mis`.

### 4.8 Transfer

(Steps 1 to 3 are replaced by `Yoccoz-proof.md`, section 10; `Times` has the additional field `tame`.)

Fix `Times`, and `m₀` such that `closure Q_{m₀}` is a compact subset of the base of the motion `H` of `G_{n+r}`. For `k ∈ S` and `c ∈ Q_{n+k}` let `Z_k(c) = H_c⁻¹(f_c^k(c))`.
1. *Boundary.* On `∂Q_{n+k}` the value `f_c^k(c)` is on `H_c(∂P_n(w))`, and on `Q_{n+r+k}` in the inner piece. So `u_k = height ∘ Z_k`, extended by constants, is continuous.
2. *Count.* `{c ∈ Q_{n+k} | Z_k(c) = x}` has at most `N_k` elements: the number of zeros of `c ↦ f_c^k(c) - H_c(x)` does not depend on `x` in the ring, and for a reference point on a ray it is counted by external angles (`ExtMap.inj`).
3. *Simple zeros.* Lift `H` through `f^k` over the ring by 4.3 (the critical value is not in the intermediate rings, because `c ∈ P_{n+k}(c; v)` lies inside or outside each). For the lifted motion the count is `1`, so by Hurwitz the zeros are simple.
4. *Regularity.* **Transversal lemma** (`Transv`): the solution `s = g(x)` of `m_s(x) = v(s)`, where it is simple, is metrically quasiconformal (`Gehr.MQc`) with a constant that depends only on `ρ`. Reason:
   `g(a) - g(z) = (m_{g(a)}(a) - m_{g(a)}(z)) / (1 + o(1)) / const`, quasisymmetry of `m_s` (`IsMot.qs`), and `log (m_s(b) - m_s(z))` changes by at most `C |s - s'| log(1/|b - z|) → 0` between the two parameters.
   `MQc.ac_line`, `MQc.sq_int` then give absolute continuity on lines and the energy.
5. *Conclusion* by `Cap`.

## 5. Interfaces

The exact text is in `~/.cache/mlc-scratch/yoc/Itf.lean`. Main definitions and statements:

    def G0 Θ c := {w | Gr c w = 1} ∪ {w | ∃ θ ∈ Θ, (∃ t ∈ Ioc 0 1, w = DynR.dyr Yb c θ t) ∨ Pseudo.Lands (DynR.dyr Yb) c θ w}
    def G Θ n c := (f c)^[n] ⁻¹' G0 Θ c
    def P Θ n c x := connectedComponentIn (G Θ n c)ᶜ x
    def Q Θ W n d := connectedComponentIn {c | c ∈ W ∧ c ∉ G Θ n c} d
    structure Base Θ W α   -- W open, simply connected, Gr c c < 1 on W; α holomorphic, repelling fixed point; 2 ≤ #Θ; Θ invariant under doubling; the rays exist and land at α c for all c ∈ W

    structure Times Θ d n r w w' S N : Prop where
      ring : closure (P Θ (n + r) d w') ⊆ P Θ n d w
      hit : ∀ k ∈ S, (f d)^[k] d ∈ P Θ (n + r) d w'
      unb : ∀ k ∈ S, ∀ i < k, (0 : ℂ) ∉ (f d)^[i] '' (P Θ (n + k) d d \ P Θ (n + r + k) d d)
      deg : ∀ k ∈ S, ∀ y ∈ P Θ n d w, {x ∈ P Θ (n + k) d d | (f d)^[k] x = y}.encard ≤ N k
      sep : ∀ k ∈ S, ∀ k' ∈ S, k < k' → k + r ≤ k'
      div : ¬ Summable fun k : S => (1 : ℝ) / N k

    Core     : ∀ d ∈ Mrep, (∀ p, ¬ Renorm d p) → RFiber Phi d ⊆ {d}
    Bdry T   : ∀ c : M, InHyp c → ¬ T.InfRen c → LCAt c

For `Base Θ W α`, `d ∈ W`, `d ∈ Mrep`, `d` not renormalizable (`Transfer` does not need the last):

    Star     : (f d)^[s] z = α d → ∀ O ∈ 𝓝 z, ∃ n, ∀ x ∉ G Θ n d, z ∈ closure (P Θ n d x) → closure (P Θ n d x) ⊆ O
    PerRen   : 0 < p → (∀ n, (f d)^[p] 0 ∈ P Θ n d 0) → ∃ p', Renorm d p'      -- without "not renormalizable"
    ExTimes  : ∃ n r w w' S N, Times Θ d n r w w' S N
    Shrink   : ⋂ n, P Θ n d d ⊆ {d}
    Exh      : (∃ r, (∀ x ∈ M, x ∈ closure W → x ∈ W ∨ x = r) ∧ Sep Phi d r) →
                 (∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) ∧ ⋂ n, Q Θ W n d ⊆ Mrep
    Transfer : (∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) → Times Θ d n r w w' S N → (⋂ n, Q Θ W n d).Subsingleton

`Cap` and `Transv` do not mention dynamics.

**Proved in the scratch file:**
* `core_final : Exh → ExTimes → Transfer → (∀ d ∈ Mrep, RFiber Phi d ⊆ Mrep) → (every d ∈ Mrep has a base with Sep d r) → Core`; the second to last hypothesis is `Fib.rfiber_sub`.
* `trans_of`: `SchFacts Phi → Core → LitRen T → Copies T Phi Rb → hland → hdown → ` case D.
* `yoccoz_of`: from the same and `Bdry T`: `∀ c : M, ¬ T.InfRen c → LCAt c`.

with two small open hypotheses:
`hland : ∀ θ v, IsRat θ → PLands Phi θ v → v ∉ Mrep` and `hdown : ∀ w y, (T.comp w y : ℂ) ∈ Mrep → (y : ℂ) ∈ Mrep`.

`YocCite` itself is then not proved but replaced: `Lit.yoccoz` is its only use. The new inputs (`LitRen`, `Copies`, `SchFacts` from `hyp`, `mis`) are already hypotheses or theorems for the top theorem.

## 6. Packages

| | content | lines | needs |
|---|---|---|---|
| Y0 | assembly | 190, done | - |
| Y1 | `hland` (periodic: `DynR.param_lands`; preperiodic: `DynR.stab`), `hdown` | 200 | - |
| Y2 | the base: `Base`, `r` | 300 | - |
| Y3 | holomorphic rays, lifting, motion of `G_n` over `Q_{n-1}`, `Q_n` simply connected, pieces correspond | 700 | - |
| Y4 | puzzle for one `f_d`: pieces map to pieces, degrees 1 and 2, simply connected, closures, limit points on `α`-preimages | 600 | - |
| Y5 | star lemma | 250 | Y4 |
| Y6 | `PerRen`, first nondegenerate annulus | 500 | Y4 |
| Y7 | `ExTimes`: tableau 450, non-recurrent 250 | 700 | Y4, Y5, Y6 |
| Y8 | `Cap`, energy of the sum, `Shrink` | 350 | `Cap`: -; `Shrink`: Y7 |
| Y9 | `Transv`; count of zeros | 600 | - |
| Y10 | `Exh` | 350 | Y3, Y6, Y8 |
| Y11 | `Transfer` | 400 | Y3, Y8, Y9 |
| Y12 | `Bdry`: decoration theorem 450; ray fibers on `∂H` 200; lines with connected trace 150; `closure H` as a closed disk 200; `Sep₂` and roots 400 | 1400 | - |

Sum about 6500; I would expect between 5000 and 9000. **In parallel from the start:** Y1, Y2, Y3, Y4, `Cap`, Y9, Y12. Then Y5 and Y6; then Y7; then `Shrink`, Y10, Y11.

Start with Y9 (`Transv`) and Y5: these are the two steps for which I have no complete published proof in this form, so they decide whether the plan holds. Y4 is the largest risk for size ("obvious from the picture").
The tableau part of Y7 should be stated for an abstract array with the three tableau rules; it is then pure combinatorics and independent of the puzzle.

From the library: `DynR*`, `WakeD*`, `MilS*`, `McLD.lands`, `Slod*`, `IsMot.qs`, `Gehr.MQc.*`, `Fib.*`, Janiszewski, the Riemann mapping theorem. Not needed: Grötzsch's inequality, `RingD*`, `Str.glue`, covering lemma.
From Tau Ceti (prebuilt): `Conformal.Hurwitz`, `Conformal.Rouche`, `Analytic.ZeroCount` (count of zeros, Y9), `Conformal.SquareRoots` (`IsSimplyConnected.hasHolomorphicSquareRoots`, the lifting in Y3), `Conformal.ImageSimplyConnected`.
`Conformal.ArgumentPrinciple` (winding numbers, Y3, Y9) is there as a source, not prebuilt; it would have to be fetched. A search for file texts with "puzzle", "extremal length", "conformal modulus", "tableau" found only Young tableaux
and other unrelated files, so puzzles and tableaux have to be written here.

## 7. Where the literature is only sketched, and what the plan does

| place | in the literature | here |
|---|---|---|
| finitely renormalizable parameters | [Hub93, 14.3] "only sketching"; [AKLS] by reduction | case D, proved |
| roots of primitive components, 1/4 | [Hub93, 14.5] left to the reader; [Sch, 5.1] sketch | 4.1, from `hyp` |
| annuli that degenerate at `α`; `α ∈ ω` | [Mil] thickening, with a caution | star lemma, 4.6 |
| periodic tableau implies renormalizable | [Mil, Lemma 2] details left to the reader | interpolation, 4.5 |
| pieces at preimages of `α` shrink | [Mil], last lines of the proof of Theorem 2, by reference to Lemma 4 | star lemma |
| semi-critical annuli | [Mil, Problem 1-2] | not used |
| nondegenerate parameter annuli, compactness in the wake | [Hub93, 12-14], [PR, section 9] brief | exhaustion, 4.7 |
| parameter annuli are qc images of dynamical ones | [PR, 9.4], [Roe00] | 4.8 |
| persistently recurrent parameters | matter only for (b), (c) | not used |

## 8. What remains cited afterwards

`LiteratureB.hyp` and `LiteratureB.mis` ([Sch, Cor. 5.3, Lemma 6.1, Thm 6.4]) are used in cases A, B, C, D. They are not consequences of this plan: `hyp` for a finitely renormalizable parameter would follow from the triviality of its fiber,
but that is proved here with `hyp`. A later package could prove them by the orbit separation lemma and the correspondence of ray pairs (`WakeD.core`); a rough guess is 1000 lines. The plan is not circular: `hyp` and `mis` are
used as hypotheses about all of `M`, and nothing in it is used to prove them.

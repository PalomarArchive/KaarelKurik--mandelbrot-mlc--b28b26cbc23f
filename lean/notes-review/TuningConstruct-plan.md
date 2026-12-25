# Constructing the tuning data `T`: plan

Goal: replace "for all `T`, `rot`, `𝒦` with the hypotheses ..." in `mlc₆₈` by constructed data, so that no hypothesis of the top theorem mentions `T`, `rot` or `𝒦`.

**How to read the claims.** *Lean*: checked (the appendix, or a named theorem of the library). *Hand*: a proof sketch of mine, not checked. *Open*: I have no complete argument.
Sizes are lines of Lean, guessed from the files that exist (`Str?` 2165, `Pull?` 1683, `McL?` 2185, `MilS?` 2249, `RayL?` 1882); an error of a factor 2 is possible.

## 0. Result

1. Everything about `T` follows from ONE statement without `T`, the tuning theorem `DHT`: for each portrait `(n,t,t',r)` there is a continuous injective `τ : M → M` with image `copyM n t t' r`, `τ(1/4) = r`, and `f_{τ(y)}^n` has a quadratic-like restriction of class `y`
   (for all `y`; at a satellite root not for `y = 1/4`).
2. *Lean*: `dht_of` derives `DHT` from eight statements `ResOff, ResRoot, CoCompact, ChiCont, RootLimit, NotQuarter, Uniq, Onto`; `uniq_of` derives `Uniq` from `PullBack` and `Deform`. So these pieces fit together.
3. **`DHT` does not need Lyubich 1999.** It needs Douady-Hubbard 1985, and one tool that we do not have: the pull-back argument (package G, the largest risk).
4. Lyubich 1999 is needed only for `LyuLeaves`, `LyuCodim`, `Lyu411`, `Lyu53`. They do not mention `T` after `Lyu53` is restated (`Lyu53F`; *Lean*: `lyu53_of : Lyu53F → Lyu53 T`).
5. **Correction of an idea I had before.** Injectivity of `χ` can NOT come from `copyM`, centers and plane topology alone. That argument starts with "a rational ray pair separates `c₁` from `c₂`". Two points of one nontrivial fiber are not separated, and that all fibers are trivial is MLC. So it is circular exactly at the infinitely renormalizable parameters.
   Injectivity needs analysis: package G.

## 1. The four critical points

**(1) `τ` on all of `M`, with the root.**
* Off the root: the restriction of `f_c^n` exists for every `c ∈ copyM`, `c ≠ r` (`pull_of` has it near the critical VALUE; it must be moved to `0`: package A). Its class exists (`Str.strExists`) and is unique (`hres_unique`, *Lean*).
* At a satellite root there is no restriction, and none is needed: `τ(1/4) := r`. Continuity at `1/4` is the statement `RootLimit`: `c_k → r`, `c_k ≠ r` ⇒ `χ(c_k) → 1/4`.
  *Hand*: the fixed points of `f_{c_k}^n` in the little set `K_k` are the landing point `y_k` of the rays `t, t'` and one more, `α_k`. Let `a` be a limit of `α_k`. If `a` repels, its rays are stable, so their angles stay under `2^n` in the two arcs of `S'`; the only fixed angles there are `t, t'`, so `a` is the
  landing point of `t` or `t'` at `r`, which is parabolic: contradiction. So the multiplier of `α_k` tends to 1. If `α_k` does not repel, `f_{χ(c_k)}` has a fixed point of the same multiplier, so `χ(c_k) → 1/4`. If it repels with rotation number `p_k/q_k`, Yoccoz's inequality gives `p_k/q_k → 0`, `q_k → ∞`; the rotation number is the same for
  `f_{χ(c_k)}`, and Yoccoz's inequality there gives that the multiplier of its `α` tends to 1, so `χ(c_k) → 1/4`.
  This works for primitive roots too, and avoids parabolic implosion, where upper semicontinuity of `K_c` at `r` is not clear to me. It needs the FULL inequality (`YocIneq`: a disk). We have only the bound of `|μ|` (`RayLE.ply`).
* At a primitive root the restriction exists but is needed only for the field `cls` (that is, `TuningClassP` and `SmallP` at the root), not for continuity: package B, the parabolic thickening.

**(2) Surjectivity.** `χ(copyM)` is compact. It contains every root of a hyperbolic component (tuning of periodic angles, `TuneRay`, which `AngleTuning.tune` needs anyway), then the components themselves (multipliers), so `∂M` (`Dense`). Then topology: `χ` is an embedding of a full compact set, so its image is full (`Borsuk`); a full set in `M` that contains `∂M` is `M`.
This includes possible non-hyperbolic components of the interior. It uses injectivity first. Fallback: qc surgery (put `f_y` into the center of the copy); for satellites it needs the ray-adapted conjugacies of package G, so it is not cheaper.

**(3) `DiskChoice`** is not deep, because it is local at one `y₀`: take a restriction `U' → V'` at `c₀ = T.comp w y₀` and, for `c` near `c₀`, the component of `f_c^{-n}(V')` about `0` (`Persist`). That the filled set is still `𝒦 w y` needs `Kn c n ⊆ U'` for `c ∈ copyM` near `c₀` (`Semi`, from the depth-`k` pieces) and `mcM71`.

**(4) The fields of `PrimCopyM`.**

| field | what it says | status |
|---|---|---|
| `leaves` `LyuLeaves` | near `g`, in a Banach slice, the maps of ONE class `y` lie on disjoint analytic graphs of codimension 1 with bounded slopes | Lyubich 1999; deep |
| `codim` `LyuCodim` | the class contains no open subset of the slice near `g` | Lyubich 1999; *open* whether a short proof exists |
| `dh4` `DH4` | in a one-parameter family the class `y` is isolated or constant | DH85. For `y` in the interior of `M` it is easy from E; for `y ∈ ∂M` it is topological holomorphy. It would follow from a sharper `LyuLeaves` with one leaf per class (section 5) |
| `lyu413` `Lyu413` | limits of maps of classes `y_k → y₀` have class `y₀` | DH85, not Lyubich: package E |
| `quad` `Lyu411` | the quadratic family is transverse to the classes | Lyubich 1999; *hand*: from leaves of all nearby classes and `strUnique` (section 5) |
| `nonsing` `Lyu53 T` | renormalization with disjoint little sets keeps transversality | the same, with `Uniq` in place of `strUnique` |
| `card` `CardSat T` | a copy has its root on the closed main cardioid iff its main component is that of a satellite letter | elementary for the constructed `T` |
| `touch`, `small`, `tuning` | see section 3 | from `DHT`, A, B |
| `sep` `SepFact` | [McM94, Cor. 6.7] at centers: components of `K∖{v}` lie in different ray sectors | plane topology, no `T`: package N |

**The two questions.** *Is continuity of `χ` short with what we have?* Short GIVEN `Lyu413`: `ChiCont` is `Persist` + `Semi` + `Lyu413`. `Lyu413` itself is not short; compactness of qc maps and `strUnique` alone give only that `f_{y₀}` and `f_{χ(c₀)}` are qc conjugate. This decides the case `χ(c₀) ∈ ∂M` or hyperbolic, not a non-hyperbolic component of the interior, which must be excluded or treated by hand (package E).
*Do injectivity and surjectivity come from `copyM`, `Qch.charts` and topology?* Injectivity: no (0.5). Surjectivity: yes, once injectivity, continuity and `TuneRay` are there.

## 2. The data

* `T.P := {(n,t,t',r) // Portrait, and copyM lies in no copyM of another portrait}`; `T.period := n`; `T.satellite := SameOrb t t'`; `T.τ` from `DHT`. The field `disj` is `Nest`.
* `rot i`: the representative in `[-1/2, 1/2]` of the angle of the multiplier at the root, as the root of a maximal satellite is `cardioid(e(rot i))`. So `hhalf` holds by choice.
* `𝒦 w y := if w = [] then FJ y else Kn (T.comp w y) (T.wordPeriod w)`, where `Kn c n` is the union of the filled sets of all restrictions of `f_c^n` with connected filled set. By `McL.mcM71` they are all equal, so `𝒦` needs no choice. `hJ` holds by `if_pos rfl`.

## 3. Every hypothesis that mentions `T`, `rot` or `𝒦`

"Letters" is the statement that is enough now; words come from `Comp` (composition of tunings; the topological half is `Lev.Dat.comp`).

| hypothesis | letters | from | kind |
|---|---|---|---|
| `AllCenters T` | `LetterCover T`: every center `≠ 0` is some `τ_i(x)` | `InCopy`, `Nest`; then `allCenters_of` (*Lean*) with descent of the period | combinatorics; the step stays, and is small |
| `LevelCite T` | done | `levelCite_of` | proved |
| `LiteratureB.copies` | `range τ_i = copyM` | letters: `DHT.img`; words: `Comp` | `DHT` |
| `PrimCopyM.card` | root of a satellite letter is on the cardioid; root of a primitive letter is not | `Nest`, `MilS.root_unique`, `ren_repels` (a neutral cycle in a copy has period at least that of the copy) | elementary |
| `.touch` | already only letters | `ResOff` (`Bet`) | A |
| `.small`: compact, conn, full, zero_mem, cyc | none; for any restriction | `Kf` lemmas, `mcM71` | proved in essence |
| `.small.meet` | none | `McL.almost` | proved |
| `.small.nested`, `.conj` | `Comp` for `(w, i)` | `Comp` + `mcM71` | `DHT` |
| `.small.prime` | already only letters; root included | `ResOff`, `ResRoot` (`Dis`) | A, B |
| `.tuning` | `cls` for primitive letters; root included | `DHT`, `ResRoot`, `Comp` | `DHT`, B |
| `.nonsing` | none | `Lyu53F` | Lyubich 1999 |
| `.sep` | none: state it for all `a ∈ M` | N | plane topology |
| `hJ` | – | definition | trivial |
| `SatTuning.simple` | already only letters | `DHT`, `ResOff` (`Bet`, `β`), `McL.beta` | `DHT`, A |
| `SatTuning.root_one`, `.prim` | already only letters | definition of `rot`; maximality excludes parabolic cycles of period > 1 at the root | elementary |
| `AngleTuning.tune` | `TuneRay` for one portrait | `TuneRay` for the portrait of the word (`Comp`); `y = 1/4` is the landing of `t, t'` | angles + `DHT` |
| `AngleTuning.all` | already only letters | `Itf.portrait` at `cardioid(e(1/q))`; maximal by `ren_repels` | elementary |
| `hhalf` | – | choice of `rot` | trivial |
| `DiskChoice T 𝒦` | no reduction needed; the proof is the same for words | `Persist`, `Semi`, `Comp`, continuity of `T.comp w` | C, D |

Not about `T`, unchanged: `GeoRep`, `YocCite`, the other fields of `LiteratureB`, `Mil00bS`, `Mil00bOrbit`, `DouadyFact`, `LyuLeaves`, `LyuCodim`, `DH4`, `Lyu413`, `Lyu411`.

## 4. Packages without Lyubich 1999

All interfaces are Lean statements in the appendix, and elaborate. Every package takes the interfaces it uses as hypotheses, so all can start at the same time. First step: register the definitions of the appendix as one file.

| | package | proves | uses | size | risk |
|---|---|---|---|---|---|
| A | restriction off the root | `ResOff`, `NotQuarter` | `pull_of` | 600 | low |
| B | restriction at a primitive root | `ResRoot` | `Flower`, method of `pull_of` | 1200 | medium |
| C | the copy as a set | `CoCompact`, `CoFull`, `Semi` | stability of rays at repelling points | 800 | low-medium |
| D | persistence | `Persist` | – | 400 | low |
| E | continuity of the straightening | `Lyu413`; then `ChiCont` (with C, D) | qc compactness, `Str?`, λ-lemma | 3500 | medium-high |
| F | Yoccoz's inequality; roots | `YocIneq`; then `RootLimit` | `RayLB`-`RayLE`, `Itf.mil_rotation` | 1300 | medium |
| G | pull-back | `PullBack` | `Str?`, `Btt`, qc compactness | 4500 | **high** |
| H | deformation | `Deform` | `mrmt_holomorphic_dependence_principal`, `Hyps.repelling` | 1000 | medium |
| I | angles | `TuneRay` | `Itf.pairs`, `WakeD`, `Orbit` | 1500 | medium |
| J | topology | `Borsuk` | logarithms of maps on full compact sets | 400 | low |
| K | density | `Dense` | Schottky or Montel | 300 | low |
| L | surjectivity | `Onto` | C, E, F, G+H, I, J, K as hypotheses | 1000 | medium |
| M | nesting and composition | `Nest`, `InCopy`, `Comp` | `DHT`, `ResOff`, `ResRoot`, `Lev.Dat.comp`, `Str.comp`, `Hyps.repelling` | 1800 | medium |
| N | sectors | `SepFact Btt.Rb a` for all `a ∈ M` | `Annul.janiszewski`, `StarRot` | 600 | low-medium |
| O | assembly | `∃ T rot 𝒦, Good T rot 𝒦`, and the top theorem | `DHT`, `Nest`, `InCopy`, `Comp`, `TuneRay`, `Persist`, `Semi`, `ResOff`, `ResRoot` | 2000 | low |

Sum about 20,000. **Order if there are fewer agents:** G first (if it fails, the plan changes), with E; then A, C, D, F, H; then I, J, K, M, O; B, N, L last. O can begin at once; it is the test that the interfaces are right.

**A.** Let `U' → U` be the restriction of `pull_of` near `c`, `K` its filled set, and `g = f_c^{n-1}`. Pull `U` back by `f_c` to the neighbourhood of `0`; the first return there is `f_c^n` with critical point `0`. It is enough to prove `TopQL`: `LitRen.ql_of_top` gives `QL`. `β` is the point over `y`; the types `Dis`/`Bet` follow
from `SameOrb` by the angles. `NotQuarter`: `β` repels and is fixed, but `f_{1/4}` has one fixed point, and it is parabolic; a topological conjugacy near `K` cannot take one to the other.

**B.** As `pull_of`, but `∂U` must cross the repelling petal of the parabolic point. Class `1/4`: the restriction has a fixed point that attracts a petal and has multiplier 1.

**C.** `CoCompact`: for `c ≠ r` in the closure, `c` is in the open wake; `y`, `y'` repel, so the four rays move continuously and the condition on `z c (k n + 1)` is closed. `Semi`: pieces of depth `k` move continuously and their intersection is `Kn`. `CoFull`: a bounded complementary component `B` would be a component of the interior of `M` that does not meet the copy but has its boundary in it;
the critical orbit leaves `S'` at one fixed time `k` on all of `B`, so at every point of `∂B` it is on the boundary rays at that time; these are finitely many parameters.

**E.** Steps: (E1) `Str.exists_hybrid` with a bound of the dilatation that depends only on the ring `V∖U` (now it is only `∃ H`); (E2) limits by `exists_subseq_tendstoLocallyUniformly_isQCGeometric` (*Lean*, in `ported/`): `f_{y₀}` is qc conjugate to `f_y`, `y` the class of the limit `g₀`;
(E3) if `y ≠ y₀`, the Beltrami path joins them, so both are in one component of the interior of `M`; if it is hyperbolic, the multipliers agree and `Qch.charts` gives `y = y₀`;
(E4) otherwise, use the family `g₀ + s(g_k - g₀)/‖g_k - g₀‖`, `|s| < δ`. If for some `δ` and all large `k` it has no neutral cycle and stays connected, the little Julia sets move holomorphically, so the conjugacies from `g₀` to `g_k` have dilatation tending to 1, and `y = y₀`. If not, there are maps `g'_k → g₀` with a neutral cycle, whose classes are on `∂M`; by E2, E3 `y ∈ ∂M`, a contradiction.
E3 shares the Beltrami path with H: write it once.

**G.** Two parameters `c₁, c₂` of one copy with restrictions of one class. (G1) Conjugate outside by Böttcher maps and on the rays at `y, y'`. (G2) **Ray-adapted hybrid conjugacy**: a hybrid conjugacy of the restrictions that agrees with G1 on the rays. A hybrid conjugacy is free outside `K`, on a fundamental ring; glue by `Str.glue` and `Trans.near`. For satellites the little sets touch at `α`, and the map must be qc there: this is the difficult point;
do it first, for a satellite. (G3) Lift: `f_{c₂} ∘ H_{k+1} = H_k ∘ f_{c₁}`, with the same dilatation; take the limit. (G4) On `Kn`, `H` is the hybrid conjugacy, so its derivative is complex linear almost everywhere there (`Str.ae_fderiv_eq`).
**It is not needed that the rest of the Julia set has measure zero.** That is why `Uniq` is proved in two steps: `H` may have dilatation elsewhere; then `Deform` moves `c₁` in an open set of the same class; the set of all parameters of class `y` is compact and open in `ℂ`: impossible (`uniq_of`, *Lean*).

**H.** With `μ` the coefficient of `H`, solve `sμ`: `h_s f_{c₁} h_s⁻¹ = f_{c(s)}`, `c` holomorphic, `c(0) = c₁`, `c(1) = c₂`, so not constant and open. `h_s` is holomorphic outside `K(f_{c₁})`, so rays go to rays and `c(s) ∈ copyM`; `μ = 0` on `Kn`, so the class stays `y`.

**I.** Under the hybrid conjugacy, rays of `f_c` with angles `P*θ` correspond to rays of `f_{χ(c)}` with angle `θ`. Let the parameter ray `P*x` land at `c` (`Itf.pairs`). Its dynamic ray lands on the boundary of the component of the critical value and its orbit has angles in the arcs of `S'`, so `c ∈ copyM`. Then `x` is a characteristic angle of the parabolic orbit of `f_{χ(c)}`, so the parameter ray `x` lands at `χ(c)`.

**L.** As in 1(2). A component `H'` with root `c` lies in `copyM` by the same argument as in I; `χ(H')` is one hyperbolic component by continuity, and all of it because `χ` keeps multipliers.

**M.** `Nest`: for `c` in both copies, not a root, the little set of the larger period lies in that of the smaller one ([McM94, §7]; I found no such statement for two different periods in `McL?`, so it must be proved). So `copyM₂ ∩ copyM₁` is open and closed in `copyM₂` minus its root, which is connected by `mil_limb` and `DHT`. Roots separately, by `ren_repels`. `Comp`: hybrid version of `Dat.comp`; `Hyps.repelling` gives a portrait of period `nm` for each point; it is constant by connectedness.

**O.** Fields of `Good` by the table in section 3.

## 5. Packages that need Lyubich 1999 (separate; none is needed for `DHT`)

| | package | proves | size |
|---|---|---|---|
| Y1 | leaves of all classes near `g`, one leaf for each class | a sharper `LyuLeaves`; `LyuCodim` and `DH4` should follow from it | 4000-8000 |
| Y2 | transversality | `Lyu411`, `Lyu53F` | 1000-1500 |

**Y2, *hand*.** Let a curve `γ` be tangent to the leaf of `g`. The leaves of the nearby classes extend to a holomorphic motion (Slodkowski, *Lean*: `SlodE.exists_motion`), and the projection of `γ` along them to a transversal is quasiregular, of local degree `m ≥ 2` at `g`. Branch points of such a map are isolated, so nearby classes `y' ∈ M` meet `γ` in `m` different points. For the quadratic family this contradicts `strUnique`; for a renormalized
curve it contradicts `Uniq` with the uniqueness for `γ`. So both transversality statements would be consequences of Y1 and injectivity. The present `LyuLeaves` speaks of one class only and is not enough for this. I have not compared this with the text of [Lyu99].

**Y1.** No short proof known to me. If it stays a citation, it must be stated anew and compared with [Lyu99, Lemma 4.17 and Theorem 4.11] first.

## 6. What I am unsure of

1. **G2 for satellites** is the largest uncertainty of the plan. If it fails: DH85's degree argument (extend `χ` outside `M` by a holomorphic motion of the ring, positive local degrees, degree 1). It gives injectivity and surjectivity together, but is longer, and at satellite roots there is no parameter disk around the copy.
2. E1: the constants of `Str?` are existential in several places (`mot_ext`, `extend`, `comp`). Making them uniform may mean new versions of these files, not only new corollaries.
3. E4 (from "not stable" to "neutral cycles nearby") needs a normal-family argument for one-parameter families of quadratic-like maps; I did not write it out.
4. `RootLimit` uses that the rotation number of `α_k` for the rays of `f_{c_k}` equals that for the rays of `f_{χ(c_k)}`. It is standard; in Lean it needs the correspondence of rays of package I, or an argument with the cyclic order of components.
5. `Nest`: the nesting of little sets of different periods is not in the library as far as I found, and the cases at roots I did not write out in detail.
6. In the appendix the statements elaborate, and I read them for truth; only `dht_of`, `closed_of`, `uniq_of`, `hres_unique`, `lyu53_of`, `allCenters_of` are proved. `Assembly` and all other `def … : Prop` are targets.

## Appendix: the interface file (checked with `./check.sh`; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

```lean
import MLC.LevTop
import MLC.StrI

open Set Filter Topology Metric Complex MeasureTheory
noncomputable section
namespace MLC.Tun
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open NoWanderingDomains

abbrev Po (n : ℕ) (t t' : ℝ) (r : ℂ) : Prop := Portrait Btt.Phi n t t' r
abbrev Co (n : ℕ) (t t' : ℝ) (r : ℂ) : Set ℂ := copyM Btt.Phi Btt.Rb n t t' r
def q4 : M := ⟨1 / 4, quarter_mem_M⟩

/-- the little filled Julia set, without a choice (`McL.mcM71`: all restrictions give the same) -/
def Kn (c : ℂ) (n : ℕ) : Set ℂ := {z | ∃ U V, QL (f c)^[n] U V ∧ (0 : ℂ) ∈ Kf (f c)^[n] U ∧ IsConnected (Kf (f c)^[n] U) ∧ z ∈ Kf (f c)^[n] U}

/-- `f_c^n` has a quadratic-like restriction of class `y` -/
def HRes (c : ℂ) (n : ℕ) (y : M) : Prop := ∃ U V, QL (f c)^[n] U V ∧ Cls y (f c)^[n] U

/-- the result of the tuning theorem for one portrait -/
structure Tuned (n : ℕ) (t t' : ℝ) (r : ℂ) (τ : M → M) : Prop where
  cont : Continuous τ
  inj : Function.Injective τ
  img : Subtype.val '' range τ = Co n t t' r
  root : ((τ q4 : M) : ℂ) = r
  cls : ∀ y : M, (y ≠ q4 ∨ ¬ SameOrb t t') → HRes (τ y : M) n y

def DHT : Prop := ∀ n t t' r, Po n t t' r → ∃ τ, Tuned n t t' r τ

/-! packages -/
def ResOff : Prop := ∀ n t t' r, Po n t t' r → ∀ c ∈ Co n t t' r, c ≠ r → ∃ U V β, QL (f c)^[n] U V ∧ (0 : ℂ) ∈ Kf (f c)^[n] U ∧ IsConnected (Kf (f c)^[n] U) ∧
  β ∈ Kf (f c)^[n] U ∧ (f c)^[n] β = β ∧ 1 < ‖deriv (f c)^[n] β‖ ∧ IsConnected (Kf (f c)^[n] U \ {β}) ∧ (¬ SameOrb t t' → Dis c n U) ∧ (SameOrb t t' → Bet c n U β)

def ResRoot : Prop := ∀ n t t' r, Po n t t' r → ¬ SameOrb t t' → ∃ U V, QL (f r)^[n] U V ∧ Cls (1 / 4) (f r)^[n] U ∧ Dis r n U

def CoCompact : Prop := ∀ n t t' r, Po n t t' r → IsCompact (Co n t t' r)

def Persist : Prop := ∀ (c : ℂ) (n : ℕ) (U V : Set ℂ), 0 < n → QL (f c)^[n] U V → (0 : ℂ) ∈ Kf (f c)^[n] U → IsConnected (Kf (f c)^[n] U) →
  ∃ (U' V' : Set ℂ) (W : ℂ → Set ℂ), U' ⊆ U ∧ QL (f c)^[n] U' V' ∧ (∀ᶠ b in 𝓝 c, QL (f b)^[n] (W b) V') ∧ (∀ C ⊆ U', IsCompact C → ∀ᶠ b in 𝓝 c, C ⊆ W b) ∧
    ∀ O, IsOpen O → closure U' ⊆ O → ∀ᶠ b in 𝓝 c, W b ⊆ O

/-- the little set is upper semicontinuous at the points of the copy other than the root -/
def Semi : Prop := ∀ n t t' r, Po n t t' r → ∀ c ∈ Co n t t' r, c ≠ r → ∀ O, IsOpen O → Kn c n ⊆ O → ∀ᶠ b in 𝓝[Co n t t' r] c, Kn b n ⊆ O

/-- primitive and satellite roots -/
def RootLimit : Prop := ∀ n t t' r, Po n t t' r → ∀ (c : ℕ → ℂ) (y : ℕ → M), (∀ k, c k ∈ Co n t t' r ∧ c k ≠ r ∧ HRes (c k) n (y k)) →
  Tendsto c atTop (𝓝 r) → Tendsto y atTop (𝓝 q4)

/-- the full inequality; `Btt`-free form for a fixed point of `f_c^l` with combinatorial rotation number `a/q` -/
def YocIneq : Prop := ∀ (c z : ℂ) (l q : ℕ) (a : ℕ), c ∈ M → 0 < l → 0 < q → a.Coprime q → (f c)^[l] z = z → 1 < ‖deriv (f c)^[l] z‖ →
  (∃ s : ℕ → ℝ, (∀ j < q, 0 ≤ s j ∧ s j < 1 ∧ Lands Btt.Rb c (s j) z) ∧ (∀ i j, i < j → j < q → s i < s j) ∧ ∀ j < q, ∃ m : ℤ, 2 ^ l * s j = s ((j + a) % q) + m) →
  ∃ L : ℂ, exp L = deriv (f c)^[l] z ∧ ‖L - 2 * Real.pi * I * (a / q)‖ ^ 2 ≤ 2 * (l * Real.log 2) / q * L.re

/-- continuity of the straightening at the points other than the root -/
def ChiCont : Prop := ∀ n t t' r, Po n t t' r → ∀ (c : ℕ → ℂ) (y : ℕ → M) (c₀ : ℂ) (y₀ : M), (∀ k, c k ∈ Co n t t' r ∧ c k ≠ r ∧ HRes (c k) n (y k)) → c₀ ∈ Co n t t' r → c₀ ≠ r →
  Tendsto c atTop (𝓝 c₀) → Tendsto y atTop (𝓝 y₀) → HRes c₀ n y₀

/-- the class `1/4` only at the root -/
def NotQuarter : Prop := ∀ n t t' r, Po n t t' r → ∀ c ∈ Co n t t' r, c ≠ r → ¬ HRes c n q4

def Onto : Prop := ∀ n t t' r, Po n t t' r → ∀ y : M, y ≠ q4 → ∃ c ∈ Co n t t' r, c ≠ r ∧ HRes c n y

def PullBack : Prop := ∀ n t t' r, Po n t t' r → ∀ c₁ ∈ Co n t t' r, ∀ c₂ ∈ Co n t t' r, c₁ ≠ r → c₂ ≠ r → ∀ y, HRes c₁ n y → HRes c₂ n y →
  ∃ H : ℂ ≃ₜ ℂ, (∃ K, IsQCGeometric H K) ∧ (∀ z, H (f c₁ z) = f c₂ (H z)) ∧ DifferentiableOn ℂ H (fill c₁)ᶜ ∧ Tendsto (fun z => H z / z) (cocompact ℂ) (𝓝 1) ∧
    ∀ᵐ z ∂(volume.restrict (Kn c₁ n)), DifferentiableAt ℂ H z

def Deform : Prop := ∀ n t t' r, Po n t t' r → ∀ c₁ ∈ Co n t t' r, ∀ c₂, c₁ ≠ r → c₁ ≠ c₂ → ∀ y, HRes c₁ n y →
  (∃ H : ℂ ≃ₜ ℂ, (∃ K, IsQCGeometric H K) ∧ (∀ z, H (f c₁ z) = f c₂ (H z)) ∧ DifferentiableOn ℂ H (fill c₁)ᶜ ∧ Tendsto (fun z => H z / z) (cocompact ℂ) (𝓝 1) ∧
    ∀ᵐ z ∂(volume.restrict (Kn c₁ n)), DifferentiableAt ℂ H z) → ∀ᶠ c in 𝓝 c₁, c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y

def Uniq : Prop := ∀ n t t' r, Po n t t' r → ∀ c₁ ∈ Co n t t' r, ∀ c₂ ∈ Co n t t' r, c₁ ≠ r → c₂ ≠ r → ∀ y, HRes c₁ n y → HRes c₂ n y → c₁ = c₂

def CoFull : Prop := ∀ n t t' r, Po n t t' r → IsConnected (Co n t t' r)ᶜ

def Borsuk : Prop := ∀ (A : Set ℂ) (h : ℂ → ℂ), IsCompact A → IsPreconnected Aᶜ → ContinuousOn h A → InjOn h A → IsPreconnected (h '' A)ᶜ

def Dense : Prop := frontier M ⊆ closure Att

/-- periodic angles; `x`, `A`, `B` as in `AngleTuning.tune` -/
def TuneRay : Prop := ∀ n (A B : ℕ) r, Po n (A / (2 ^ n - 1)) (B / (2 ^ n - 1)) r → ∀ x : List ℕ, x ≠ [] → (∀ b ∈ x, b = 0 ∨ b = 1) → ∀ y : M, PLands Btt.Phi (Sib.ang 1 x) y → y ≠ q4 →
  ∃ c ∈ Co n (A / (2 ^ n - 1)) (B / (2 ^ n - 1)) r, c ≠ r ∧ PLands Btt.Phi (Sib.ang n (x.map fun b => if b = 0 then A else B)) c ∧ HRes c n y

def Nest : Prop := ∀ n t t' r m s s' u, Po n t t' r → Po m s s' u → (Co n t t' r ∩ Co m s s' u).Nonempty → n ≤ m → n ∣ m ∧ Co m s s' u ⊆ Co n t t' r ∧ (n = m → t = s ∧ t' = s' ∧ r = u)

def Comp : Prop := ∀ n t t' r τ m s s' u σ, Po n t t' r → Tuned n t t' r τ → Po m s s' u → Tuned m s s' u σ → ∃ a a' v, Po (n * m) a a' v ∧ Tuned (n * m) a a' v (τ ∘ σ) ∧ (SameOrb a a' ↔ SameOrb s s')

def InCopy : Prop := ∀ (c : ℂ) (p : ℕ), Function.minimalPeriod (f c) 0 = p → 2 ≤ p → ∃ t t' r, Po p t t' r ∧ c ∈ Co p t t' r ∧ c ≠ r

def LetterCover (T : TuningData) : Prop := ∀ (c : ℂ) (p : ℕ), 0 < p → (f c)^[p] 0 = 0 → c ≠ 0 → ∃ i x, ((T.τ i x : M) : ℂ) = c

/-- what the top theorem needs of the constructed data, without the inputs that do not mention `T` -/
structure Good (T : TuningData) (rot : T.P → ℝ) (𝒦 : List T.P → M → Set ℂ) : Prop where
  cover : LetterCover T
  copies : Fib.Copies T Btt.Phi Btt.Rb
  card : PrimCopy.CardSat T
  touch : Primitive.SatTouch T 𝒦
  small : PrimCopy.SmallP T 𝒦
  tuning : PrimCopy.TuningClassP T 𝒦
  nil : ∀ y : M, 𝒦 [] y = FJ y
  sat : ParamFacts.SatTuning T rot Btt.Rb
  ang : ParamFacts.AngleTuning T rot Btt.Phi Btt.Rb
  half : ∀ i, T.satellite i → |rot i| ≤ 1 / 2
  disks : Annul.DiskChoice T 𝒦

def Assembly : Prop := DHT → Nest → InCopy → Comp → TuneRay → Persist → Semi → ResOff → ResRoot → ∃ T rot 𝒦, Good T rot 𝒦

/-- `[Lyu99, Lemma 5.3]` without `T`: any renormalization with disjoint little Julia sets -/
def Lyu53F : Prop := ∀ (p : ℕ) (x y : M), 1 ≤ p → ∀ (g : ℂ → ℂ) (V' V : Set ℂ), QL g V' V → Nrm g → Cls x g V' →
    ∀ (E E' : Set ℂ) (a : ℂ), PrimCopy.Renorm p g V' E E' y a → ∃ N₀ : Set ℂ, IsOpen N₀ ∧ Kf g V' ⊆ N₀ ∧
      ∀ (U₁ Q₁ : Set ℂ) (h₁ : Tan U₁), U₁ ⊆ N₀ ∩ V' → EqOn (fn h₁) g U₁ → Slice x U₁ Q₁ h₁ →
        ∃ N₁ : Set ℂ, IsOpen N₁ ∧ Kf (sc a⁻¹ g^[p]) (pre a⁻¹ E) ⊆ N₁ ∧
          ∀ (U₂ Q₂ : Set ℂ) (h₂ : Tan U₂), U₂ ⊆ N₁ ∩ pre a⁻¹ E → EqOn (fn h₂) (sc a⁻¹ g^[p]) U₂ → Slice y U₂ Q₂ h₂ →
            ∀ (γ : ℂ → Tan U₁) (δ : ℂ → Tan U₂), PrimCopy.Hol γ → PrimCopy.Hol δ → γ 0 = h₁ → δ 0 = h₂ →
              (∀ᶠ l in 𝓝 (0 : ℂ), ∃ b : ℂ, b ≠ 0 ∧ ∀ z ∈ U₂, (∀ j < p, (fn (γ l))^[j] (b⁻¹ * z) ∈ U₁) ∧ fn (δ l) z = sc b⁻¹ (fn (γ l))^[p] z) →
              ¬ PrimCopy.Tangent x U₁ Q₁ h₁ (deriv γ 0) → ¬ PrimCopy.Tangent y U₂ Q₂ h₂ (deriv δ 0)

theorem lyu53_of (h : Lyu53F) (T : TuningData) : PrimCopy.Lyu53 T := fun w i _ y g V' V hQ hN hc =>
  h (per T w i) (T.comp (w ++ [i]) y) y (T.one_le_wordPeriod _) g V' V hQ hN hc

/-! ## the closed-open argument, checked -/

theorem uniq_of (hP : PullBack) (hD : Deform) (hclosed : ∀ n t t' r, Po n t t' r → ∀ y : M, (∃ c ∈ Co n t t' r, c ≠ r ∧ HRes c n y) → IsCompact {c | c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y}) : Uniq := by
  intro n t t' r P c₁ h₁ c₂ h₂ hr₁ hr₂ y k₁ k₂
  by_contra hne
  set F := {c | c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y} with hF
  have hc : IsCompact F := hclosed n t t' r P y ⟨c₁, h₁, hr₁, k₁⟩
  have ho : IsOpen F := by
    rw [isOpen_iff_mem_nhds]
    rintro c ⟨a1, a2, a3⟩
    obtain ⟨d, hd, e1, e2, e3⟩ : ∃ d, c ≠ d ∧ d ∈ Co n t t' r ∧ d ≠ r ∧ HRes d n y := by
      by_cases e : c = c₁
      · exact ⟨c₂, by rw [e]; exact hne, h₂, hr₂, k₂⟩
      · exact ⟨c₁, e, h₁, hr₁, k₁⟩
    exact hD n t t' r P c a1 d a2 hd y a3 (hP n t t' r P c a1 d e1 a2 e2 y a3 e3)
  rcases isClopen_iff.1 ⟨hc.isClosed, ho⟩ with h | h
  · exact (h ▸ (⟨h₁, hr₁, k₁⟩ : c₁ ∈ F) : c₁ ∈ (∅ : Set ℂ))
  · exact noncompact_univ ℂ (h ▸ hc)

theorem hres_unique {c : ℂ} {n : ℕ} (hn : 0 < n) {y y' : M} (h : HRes c n y) (h' : HRes c n y') : y = y' := by
  obtain ⟨U, V, a, b⟩ := h
  obtain ⟨U', V', a', b'⟩ := h'
  have e := McL.mcM71 n c U V U' V' hn a a' b.1 b.2.1 b'.1
  exact Str.strUnique _ U V y y' a b ⟨b.1, b.2.1, by rw [e]; exact b'.2.2⟩

theorem closed_of (h1 : CoCompact) (h2 : ChiCont) (h3 : RootLimit) (h4 : NotQuarter) : ∀ n t t' r, Po n t t' r → ∀ y : M, (∃ c ∈ Co n t t' r, c ≠ r ∧ HRes c n y) →
    IsCompact {c | c ∈ Co n t t' r ∧ c ≠ r ∧ HRes c n y} := by
  rintro n t t' r P y ⟨a, ha, har, hay⟩
  refine (h1 n t t' r P).of_isClosed_subset (isSeqClosed_iff_isClosed.1 ?_) fun c hc => hc.1
  intro c c₀ hc hl
  have hm : c₀ ∈ Co n t t' r := (h1 n t t' r P).isClosed.mem_of_tendsto hl (Eventually.of_forall fun k => (hc k).1)
  by_cases e : c₀ = r
  · have := tendsto_nhds_unique (h3 n t t' r P c (fun _ => y) hc (e ▸ hl)) tendsto_const_nhds
    exact absurd (this ▸ hay) (h4 n t t' r P a ha har)
  · exact ⟨hm, e, h2 n t t' r P c (fun _ => y) c₀ y hc hm e hl tendsto_const_nhds⟩

/-- **The packages give the tuning theorem.** -/
theorem dht_of (hO : ResOff) (hR : ResRoot) (h1 : CoCompact) (h2 : ChiCont) (h3 : RootLimit) (h4 : NotQuarter) (hU : Uniq) (hS : Onto) : DHT := by
  classical
  intro n t t' r P
  have hn : 0 < n := by have := P.two_le; omega
  have hr : r ∈ Co n t t' r := ⟨P.root_mem, Or.inl rfl⟩
  choose g g1 g2 g3 using hS n t t' r P
  let τ : M → M := fun y => if h : y = q4 then ⟨r, P.root_mem⟩ else ⟨g y h, (g1 y h).1⟩
  have t0 : ((τ q4 : M) : ℂ) = r := by simp [τ]
  have t1 : ∀ y (h : y ≠ q4), ((τ y : M) : ℂ) = g y h := fun y h => by simp [τ, h]
  have tm : ∀ y, ((τ y : M) : ℂ) ∈ Co n t t' r := fun y => by
    by_cases h : y = q4
    · rw [h, t0]; exact hr
    · rw [t1 y h]; exact g1 y h
  have key : ∀ y : M, ∀ c ∈ Co n t t' r, c ≠ r → HRes c n y → ((τ y : M) : ℂ) = c := fun y c hc hcr hy => by
    have h : y ≠ q4 := fun h => h4 n t t' r P c hc hcr (h ▸ hy)
    rw [t1 y h]; exact hU n t t' r P _ (g1 y h) c hc (g2 y h) hcr y (g3 y h) hy
  refine ⟨τ, ?_, ?_, ?_, t0, ?_⟩
  · refine continuous_iff_continuousAt.2 fun y => tendsto_nhds_iff_seq_tendsto.2 fun u hu => ?_
    refine tendsto_subtype_rng.2 (tendsto_of_subseq_tendsto fun ns hns => ?_)
    obtain ⟨c, hc, φ, hφ, hl⟩ := (h1 n t t' r P).tendsto_subseq fun k => tm (u (ns k))
    refine ⟨φ, ?_⟩
    have hy : Tendsto (fun k => u (ns (φ k))) atTop (𝓝 y) := hu.comp (hns.comp hφ.tendsto_atTop)
    have hc' : ((τ y : M) : ℂ) = c := by
      by_cases hq : ∃ᶠ k in atTop, u (ns (φ k)) = q4
      · obtain ⟨ρ, hρ, hρ'⟩ := extraction_of_frequently_atTop hq
        have e1 : y = q4 := tendsto_nhds_unique (hy.comp hρ.tendsto_atTop) (by simp only [Function.comp_def, hρ']; exact tendsto_const_nhds)
        have e2 : c = r := tendsto_nhds_unique (hl.comp hρ.tendsto_atTop) (by simp only [Function.comp_def, hρ', t0]; exact tendsto_const_nhds)
        rw [e1, t0, e2]
      · obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hq)
        have hs := tendsto_add_atTop_nat N
        have hA : ∀ k, ((τ (u (ns (φ (k + N)))) : M) : ℂ) ∈ Co n t t' r ∧ ((τ (u (ns (φ (k + N)))) : M) : ℂ) ≠ r ∧ HRes (τ (u (ns (φ (k + N)))) : M) n (u (ns (φ (k + N)))) := fun k => by
          have h := hN (k + N) (by omega)
          rw [t1 _ h]; exact ⟨g1 _ h, g2 _ h, g3 _ h⟩
        by_cases e : c = r
        · have := tendsto_nhds_unique (h3 n t t' r P _ _ hA (e ▸ hl.comp hs)) (hy.comp hs)
          rw [← this, t0, e]
        · exact key y c hc e (h2 n t t' r P _ _ c y hA hc e (hl.comp hs) (hy.comp hs))
    rw [hc']; exact hl
  · intro y y' h
    have h' : ((τ y : M) : ℂ) = τ y' := congrArg Subtype.val h
    by_cases a : y = q4 <;> by_cases b : y' = q4
    · rw [a, b]
    · rw [a, t0, t1 y' b] at h'; exact absurd h'.symm (g2 y' b)
    · rw [b, t0, t1 y a] at h'; exact absurd h' (g2 y a)
    · rw [t1 y a, t1 y' b] at h'
      exact hres_unique hn (g3 y a) (h' ▸ g3 y' b)
  · refine Subset.antisymm ?_ fun c hc => ?_
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact tm y
    · by_cases e : c = r
      · exact ⟨τ q4, ⟨q4, rfl⟩, t0.trans e.symm⟩
      · obtain ⟨U, V, β, a1, a2, a3, -⟩ := hO n t t' r P c hc e
        obtain ⟨y, hy⟩ := Str.strExists _ U V a1 a2 a3
        exact ⟨τ y, ⟨y, rfl⟩, key y c hc e ⟨U, V, a1, a2, a3, hy⟩⟩
  · intro y hy
    by_cases h : y = q4
    · obtain ⟨U, V, a1, a2, -⟩ := hR n t t' r P (hy.resolve_left (not_not.2 h))
      rw [h, t0]; exact ⟨U, V, a1, a2⟩
    · rw [t1 y h]; exact g3 y h

/-- `AllCenters` from `LetterCover`: only the period of the center in the copy is needed -/
theorem allCenters_of {T : TuningData} (hL : LetterCover T)
    (hdesc : ∀ (i : T.P) (x : M) (p : ℕ), 0 < p → (f (T.τ i x : M))^[p] 0 = 0 → ∃ q, 0 < q ∧ q < p ∧ (f (x : ℂ))^[q] 0 = 0) : AllCenters T := by
  intro c p
  induction p using Nat.strong_induction_on generalizing c with
  | _ p ih =>
    intro hp h
    by_cases h0 : c = 0
    · exact ⟨[], h0.symm⟩
    · obtain ⟨i, x, rfl⟩ := hL c p hp h h0
      obtain ⟨q, hq, hqp, hx⟩ := hdesc i x p hp h
      obtain ⟨u, hu⟩ := ih q hqp x hq hx
      refine ⟨i :: u, ?_⟩
      have : T.comp u ⟨0, zero_mem_M⟩ = x := Subtype.ext hu
      change ((T.comp (i :: u) ⟨0, zero_mem_M⟩ : M) : ℂ) = _
      simp [TuningData.comp, this]

end MLC.Tun
#print axioms MLC.Tun.dht_of
#print axioms MLC.Tun.closed_of
#print axioms MLC.Tun.uniq_of
#print axioms MLC.Tun.lyu53_of
#print axioms MLC.Tun.allCenters_of
```

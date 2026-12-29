module

public import Mathlib
public import MLC.AsH
public import MLC.HypB
public import MLC.DkD

@[expose] public section

/-! # Solution of `ChallengeArea.lean`, from `MLC/AsH.lean` (area) and `MLC/HypB.lean` (interior, density) and `MLC/DkD.lean` (disks in hyperbolic components) -/

-- Files ported from Carleson and no-wandering-domains give `ℂ` a second instance of `MeasureSpace`. It is the same measure by definition, but the statements below are to be about Mathlib's own instance.
attribute [-instance] MeasureTheory.DoublingMeasure.toMeasureSpace

/-- **Renormalization** (Douady and Hubbard): `p > 1`, and the `p`-th iterate of `z ↦ z ^ 2 + c` restricts to a quadratic-like map `U → V` around the critical point `0` (a proper holomorphic map of degree two between topological disks, `closure U` compact in `V`), with connected filled Julia set `K`. The sets `K, f K, …, f^(p-1) K` are disjoint, or touch at the images of a fixed point `β` that does not separate `K`. "Degree two" is written out: the derivative vanishes at most at `0`, and each point of `V` has at most two preimages in `U`. -/
def QuadraticRenormalizable (c : ℂ) (p : ℕ) : Prop :=
  1 < p ∧ ∃ U V : Set ℂ, ∃ β : ℂ,
    IsOpen U ∧ IsOpen V ∧ IsSimplyConnected U ∧ IsSimplyConnected V ∧
    IsCompact (closure U) ∧ closure U ⊆ V ∧ Set.MapsTo (fun z => z ^ 2 + c)^[p] U V ∧
    (∀ A ⊆ V, IsCompact A → IsCompact (U ∩ (fun z => z ^ 2 + c)^[p] ⁻¹' A)) ∧
    (0 : ℂ) ∈ U ∧ (∀ z ∈ U, deriv ((fun z => z ^ 2 + c)^[p]) z = 0 → z = 0) ∧
    (∀ v ∈ V, (U ∩ (fun z => z ^ 2 + c)^[p] ⁻¹' {v}).encard ≤ 2) ∧
    (let K := {z | ∀ n : ℕ, ((fun z => z ^ 2 + c)^[p])^[n] z ∈ U}
     IsConnected K ∧ β ∈ K ∧ (fun z => z ^ 2 + c)^[p] β = β ∧ IsConnected (K \ {β}) ∧
      ∀ i k, i < k → k < p → ∀ z ∈ (fun z => z ^ 2 + c)^[i] '' K ∩ (fun z => z ^ 2 + c)^[k] '' K,
        z = (fun z => z ^ 2 + c)^[i] β ∧ z = (fun z => z ^ 2 + c)^[k] β)

/-- **The boundary of the Mandelbrot set has zero area**: its topological boundary in `ℂ` has two-dimensional Lebesgue measure zero. -/
theorem mandelbrot_frontier_null : MeasureTheory.volume (frontier {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}) = 0 :=
  MLC.Ar.mandelbrot_frontier_null

/-- **Almost every quadratic polynomial is hyperbolic**: for almost every `c : ℂ`, with respect to Lebesgue measure, the orbit of `0` under `z ↦ z ^ 2 + c` is unbounded or `z ^ 2 + c` has an attracting cycle. -/
theorem mandelbrot_ae_hyperbolic : ∀ᵐ c : ℂ, ¬ Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) ∨
    ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1 :=
  MLC.Ar.mandelbrot_ae_hyperbolic

/-- **The interior of the Mandelbrot set is hyperbolic**: it is the set of all `c` for which `z ^ 2 + c` has an attracting cycle. This is conjecture (HG2) of Douady and Hubbard. -/
theorem mandelbrot_interior_eq : interior {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} =
    {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} :=
  MLC.Hyp.interior_eq

/-- **Density of hyperbolicity in the quadratic family**: the `c` for which the orbit of `0` under `z ↦ z ^ 2 + c` is unbounded or `z ^ 2 + c` has an attracting cycle are dense in `ℂ`. -/
theorem mandelbrot_hyperbolic_dense : Dense {c : ℂ | ¬ Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) ∨
    ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} :=
  MLC.Hyp.hyperbolic_dense

/-- **Disks in hyperbolic components near infinitely renormalizable parameters**: let `c` be a parameter of the Mandelbrot set that is renormalizable with infinitely many periods. Then there are `κ > 0` and radii `R i → 0` such that each closed disk `D(c, R i)` contains a closed disk of radius `κ R i` in a hyperbolic component, that is, in a connected component of the set of parameters with an attracting cycle. -/
theorem mandelbrot_disks_infinitely_renormalizable (c : ℂ) (hc : Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)) (h : {p : ℕ | QuadraticRenormalizable c p}.Infinite) :
    ∃ κ : ℝ, κ > 0 ∧ ∃ R : ℕ → ℝ, (∀ i, 0 < R i) ∧ Filter.Tendsto R Filter.atTop (nhds 0) ∧ ∀ i, ∃ a ∈ {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1},
      Metric.closedBall a (κ * R i) ⊆ Metric.closedBall c (R i) ∩ connectedComponentIn {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} a :=
  MLC.Ar.disks_inf hc h

/-- **Disks in hyperbolic components at every scale, for bounded type**: for each `b` there is `κ > 0` such that the following holds for every parameter `c` of the Mandelbrot set whose relative periods are at most `b`: from `1`, and from each period `m` of renormalization, there is a larger period of renormalization that is at most `b * m`. For every `0 < R ≤ 1` the closed disk `D(c, R)` contains a closed disk of radius `κ R` in a hyperbolic component. (For `b < 2` there is no such `c`.) -/
theorem mandelbrot_disks_bounded_type (b : ℕ) : ∃ κ : ℝ, κ > 0 ∧ ∀ c : ℂ, Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) →
    (∀ m ∈ insert 1 {p : ℕ | QuadraticRenormalizable c p}, ∃ m' ∈ {p : ℕ | QuadraticRenormalizable c p}, m < m' ∧ m' ≤ b * m) →
    ∀ R : ℝ, 0 < R → R ≤ 1 → ∃ a ∈ {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1},
      Metric.closedBall a (κ * R) ⊆ Metric.closedBall c R ∩ connectedComponentIn {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} a :=
  MLC.Ar.disks_bdd b

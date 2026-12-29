module

public import Mathlib

@[expose] public section

/-! # Challenge: the boundary of the Mandelbrot set has zero area, and hyperbolicity is dense

This file imports only Mathlib. `./comparator.sh --config comparator-area.json` checks that `SolutionArea.lean` proves exactly these statements.

The Mandelbrot set is written out in each statement: the set of all `c : ℂ` for which the orbit of `0` under `z ↦ z ^ 2 + c` is bounded. "`z ^ 2 + c` has an attracting cycle" is written out too: for some `n > 0` there is a `z` that the `n`-th iterate fixes, and the derivative of the `n`-th iterate at `z` has modulus less than `1`. (The number `n` is a period of `z`, not necessarily the least one; this makes no difference, since the multiplier for a multiple of the least period is a power of the multiplier. Derivative `0` is allowed.) A parameter `c` is called hyperbolic if the orbit of `0` is unbounded or `z ^ 2 + c` has an attracting cycle.

* `mandelbrot_frontier_null`: the boundary of the Mandelbrot set has Lebesgue measure zero;
* `mandelbrot_ae_hyperbolic`: almost every `c` is hyperbolic;
* `mandelbrot_interior_eq`: the interior of the Mandelbrot set is the set of all `c` for which `z ^ 2 + c` has an attracting cycle;
* `mandelbrot_hyperbolic_dense`: the hyperbolic parameters are dense in `ℂ`;
* `mandelbrot_disks_infinitely_renormalizable`: near an infinitely renormalizable `c` there are disks in hyperbolic components, of radius comparable with the scale, at arbitrarily small scales;
* `mandelbrot_disks_bounded_type`: if the relative periods of `c` are at most `b`, there are such disks at every scale `0 < R ≤ 1`, with a constant that depends on `b` only.

The last two statements use one definition, `QuadraticRenormalizable`.

There are no hypotheses besides those written in the statements. -/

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
theorem mandelbrot_frontier_null : MeasureTheory.volume (frontier {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}) = 0 := by
  sorry

/-- **Almost every quadratic polynomial is hyperbolic**: for almost every `c : ℂ`, with respect to Lebesgue measure, the orbit of `0` under `z ↦ z ^ 2 + c` is unbounded or `z ^ 2 + c` has an attracting cycle. -/
theorem mandelbrot_ae_hyperbolic : ∀ᵐ c : ℂ, ¬ Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) ∨
    ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1 := by
  sorry

/-- **The interior of the Mandelbrot set is hyperbolic**: it is the set of all `c` for which `z ^ 2 + c` has an attracting cycle. This is conjecture (HG2) of Douady and Hubbard. -/
theorem mandelbrot_interior_eq : interior {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} =
    {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} := by
  sorry

/-- **Density of hyperbolicity in the quadratic family**: the `c` for which the orbit of `0` under `z ↦ z ^ 2 + c` is unbounded or `z ^ 2 + c` has an attracting cycle are dense in `ℂ`. -/
theorem mandelbrot_hyperbolic_dense : Dense {c : ℂ | ¬ Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) ∨
    ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} := by
  sorry

/-- **Disks in hyperbolic components near infinitely renormalizable parameters**: let `c` be a parameter of the Mandelbrot set that is renormalizable with infinitely many periods. Then there are `κ > 0` and radii `R i → 0` such that each closed disk `D(c, R i)` contains a closed disk of radius `κ R i` in a hyperbolic component, that is, in a connected component of the set of parameters with an attracting cycle. -/
theorem mandelbrot_disks_infinitely_renormalizable (c : ℂ) (hc : Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)) (h : {p : ℕ | QuadraticRenormalizable c p}.Infinite) :
    ∃ κ : ℝ, κ > 0 ∧ ∃ R : ℕ → ℝ, (∀ i, 0 < R i) ∧ Filter.Tendsto R Filter.atTop (nhds 0) ∧ ∀ i, ∃ a ∈ {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1},
      Metric.closedBall a (κ * R i) ⊆ Metric.closedBall c (R i) ∩ connectedComponentIn {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} a := by
  sorry

/-- **Disks in hyperbolic components at every scale, for bounded type**: for each `b` there is `κ > 0` such that the following holds for every parameter `c` of the Mandelbrot set whose relative periods are at most `b`: from `1`, and from each period `m` of renormalization, there is a larger period of renormalization that is at most `b * m`. For every `0 < R ≤ 1` the closed disk `D(c, R)` contains a closed disk of radius `κ R` in a hyperbolic component. (For `b < 2` there is no such `c`.) -/
theorem mandelbrot_disks_bounded_type (b : ℕ) : ∃ κ : ℝ, κ > 0 ∧ ∀ c : ℂ, Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) →
    (∀ m ∈ insert 1 {p : ℕ | QuadraticRenormalizable c p}, ∃ m' ∈ {p : ℕ | QuadraticRenormalizable c p}, m < m' ∧ m' ≤ b * m) →
    ∀ R : ℝ, 0 < R → R ≤ 1 → ∃ a ∈ {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1},
      Metric.closedBall a (κ * R) ⊆ Metric.closedBall c R ∩ connectedComponentIn {c : ℂ | ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} a := by
  sorry

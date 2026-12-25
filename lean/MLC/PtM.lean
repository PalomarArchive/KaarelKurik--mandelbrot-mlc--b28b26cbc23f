module

public import MLC.Cusps

@[expose] public section

/-! # One bush: an example

`exists_wd`: the hypotheses `Wd` of `oneBush` can be satisfied, with two holes. (The axiom audit does not see contradictory hypotheses.)

The map is `f(z) = z² + c`, `c = -36/25`, with the fixed point `α = -4/5`, `f : {|z| < 2} → {|z - c| < 4}`. Its core is the interval `X = [c, f(c)]`; `f` interchanges the disjoint intervals `Y₀ = [f³(c), f(c)] ∋ 0` and `Y₁ = [c, f²(c)] ∋ c`,
and `α` is between them. In the normal form the coordinate of `{|z| < 2}` is `z / 2`, that of `{|z - c| < 4}` is `Phi z = mob v ((z - c) / 4)`, `v = -4/25`, so that `Phi α = 0`. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Cusp

noncomputable section
namespace MLC.Pt

/-! ## 1. Real intervals -/

/-! ## 2. The coordinates -/

/-- the parameter -/
def c₀ : ℝ := -36 / 25
/-- the critical value in the disk -/
def v₀ : ℂ := -4 / 25

/-- the coordinate of the disk of radius `4` around `c₀` -/
def Phi (z : ℂ) : ℂ := mob v₀ ((z - c₀) / 4)

/-! ## 3. The example -/

end MLC.Pt

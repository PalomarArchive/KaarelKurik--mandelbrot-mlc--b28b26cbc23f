module

public import MLC.CoverF
public import MLC.ReB

@[expose] public section

/-! # The end of Part B, V: an instance of `Side` and `Cmp` for all depths (end)

The far points, the paths from far away, and the instance `Toy.exists_side`. See `ReD.lean` for what is tested and what is not. -/

open Set Filter Topology Metric Complex
open MLC.Cusp MLC.PBw
open MLC.ArmLoop (dd)

noncomputable section
namespace MLC.Re.Toy
open MLC.HC MLC.FinOrb
open MLC.Btt (Rb)

/-! ## 1. Far points -/

/-! ## 2. The paths from far away -/

variable (A : ℝ)

def E (κ : ℕ) (t : ℝ) : ℂ := if κ = 1 then ((-A + t * (A - 1) : ℝ) : ℂ) else f (-1) ((-A + t * (A - 1) : ℝ) : ℂ)

variable {A}

/-! ## 3. Paths with positive imaginary part -/

/-! ## 4. The instance -/

/-- the combinatorial data -/
def Q (θ u : ℝ) : Cmb where
  par _ κ := κ
  st _ κ := if κ = 1 then (θ, u) else (2 * θ, 2 * u)
  g _ κ _ := if κ = 1 then (θ, u) else (2 * θ, 2 * u)

variable {θ u δ₀ C : ℝ}

end MLC.Re.Toy

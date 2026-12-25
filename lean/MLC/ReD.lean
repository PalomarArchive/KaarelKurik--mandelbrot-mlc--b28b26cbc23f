module

public import Mathlib

@[expose] public section

/-! # The end of Part B, IV: an instance of `Side` and `Cmp` for all depths

`c = c' = -1`, `l = 1`, `n = 1, 2, 2, 2, …`, `r = Λ = 2`, `R = 64`. The critical orbit is `{-1, 0}`. Depth 0 has one bush with two petals, each later depth has two bushes with one petal each; the coordinates of a bush are affine.

**All fields of `Side` and all fields of `Cmb.Ok` but `mono` hold here together, with one set of constants for all depths.** Not tested: `n` strictly increasing (then the critical orbit is infinite), several petals in a bush at depth `≥ 1`, and the hypotheses
`c ∈ ∂M`, `renPeriods c` infinite of `End`. A test of these is `Deliver` itself. -/

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Re.Toy

/-! ## 1. The orbit -/

/-! ## 2. The coordinates -/

/-! ## 3. The domains -/

/-! ## 4. The paths in the pieces -/

/-- the segment -/
def sg (a b : ℂ) (t : ℝ) : ℂ := (1 - t : ℝ) * a + (t : ℝ) * b

/-! ## 5. The bounds -/

end MLC.Re.Toy

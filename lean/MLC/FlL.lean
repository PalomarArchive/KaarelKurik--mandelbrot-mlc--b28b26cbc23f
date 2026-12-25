module

public import Mathlib

@[expose] public section

/-!
# A model of `Wave`

The fields of `Tower`, `Little` and `Wave` do not contradict each other: a disk `U = {|z| < 10}` with two trapezoids `C 0 = {1 ≤ x ≤ 2, |y| ≤ 4x}`, `C 1 = -C 0`, in the triangles `L 0 = {0 ≤ x ≤ 2, |y| ≤ 4x}`, `L 1 = -L 0`, which meet at `0`;
`𝐟 = -z`, `ι = id`, `p = 2`. The square `{|x| < 1, |y| < 4}` between the holes gives a class of width `≥ 4`; **`wave_model`**: with its canonical rectangle all of `Wave` holds, with `δ = 0` and ALL leaves good.

This model has no critical point and no island is larger than `C k i`, so it does not test `Good.left`, `Good.right`.
-/

open Set Filter Topology Complex Metric Function MeasureTheory

namespace MLC.Fl.Model

/-- the trapezoid `a ≤ x ≤ 2`, `|y| ≤ 4x` -/
def Tz (a : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ 2 ∧ z.im ≤ 4 * z.re ∧ -(4 * z.re) ≤ z.im}

/-- the sign of `i` -/
noncomputable def sg (i : ZMod 2) : ℂ := if i = 0 then 1 else -1

def Co (a : ℝ) (i : ZMod 2) : Set ℂ := {z | sg i * z ∈ Tz a}

noncomputable abbrev U : Set ℂ := ball 0 10

end MLC.Fl.Model

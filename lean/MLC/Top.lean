module

public import Mathlib

@[expose] public section

/-! # The conditional theorem in its current form

`mlc` derives `LocallyConnectedSpace M` from accepted results and the NEW statements listed at the theorem. -/

open Set Filter Topology Metric

namespace MLC

/-- the exponent `θ` of the first step -/
noncomputable def theta (Cs : ℝ) : ℝ := 1 / (30 * Cs ^ 2)

lemma theta_pos {Cs : ℝ} (hCs : 1 ≤ Cs) : 0 < theta Cs := by unfold theta; positivity

lemma theta_lt {Cs : ℝ} (hCs : 1 ≤ Cs) : theta Cs < 1 := by
  unfold theta; rw [div_lt_one (by positivity)]; nlinarith

end MLC

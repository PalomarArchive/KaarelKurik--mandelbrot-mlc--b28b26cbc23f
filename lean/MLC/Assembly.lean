module

public import MLC.Mandelbrot

@[expose] public section

/-! # Theorem 1.1 and the zero-area statement, CONDITIONAL on the cited theorems -/

open Set Filter Topology MeasureTheory

namespace MLC

/-- `M` is locally connected at `c`, as defined in Section 3. -/
def LCAt (c : M) : Prop := ∀ U ∈ 𝓝 c, ∃ V ∈ 𝓝 c, V ⊆ U ∧ IsConnected V

theorem locallyConnected_of_forall (h : ∀ c, LCAt c) : LocallyConnectedSpace M := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro c U hU
  obtain ⟨V, hV, hVU, hc⟩ := h c U hU
  exact ⟨V, hV, hc.isPreconnected, hVU⟩

end MLC

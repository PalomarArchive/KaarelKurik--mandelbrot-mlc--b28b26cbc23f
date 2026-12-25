module

public import MLC.MovingC
public import MLC.Transport

public section

/-! # The top theorem with the marked motion and the dynamics at the root proved -/

open Set Filter Topology Metric Complex

namespace MLC

/-- the two statements of Slodkowski's theorem in the library are the same -/
lemma transport_slodkowski (h : Moving.Slodkowski) : Transport.Slodkowski := fun S m h0 h1 h2 => by
  obtain ⟨M, hM⟩ := h S m h0 h1 h2
  exact ⟨⟨M.H, M.start, M.hol, M.cont, M.cont_symm⟩, hM⟩

end MLC

module

public import MLC.AnnulD
public import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
public import TauCeti.Topology.JordanCurve.Interval

public section

/-! # The Schoenflies theorem, from Tau Ceti (release v4.36.0) -/

open Set Metric

namespace MLC

/-- The Schoenflies theorem in the form used here; proved in Tau Ceti. -/
theorem schoenflies : Annul.Schoenflies := fun _ h1 h2 h3 =>
  let ⟨e, h, _⟩ := (TauCeti.isJordanCurve_image_Icc one_pos h1 h2 h3).exists_homeomorph_image_sphere
  ⟨e, h⟩

end MLC

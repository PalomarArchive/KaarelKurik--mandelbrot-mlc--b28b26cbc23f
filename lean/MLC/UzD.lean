module

public import MLC.UzB
public import MLC.CoverA

public section

/-!
# `CoverFacts.PlaneUnif` is proved

`planeUnif`: a plane domain that omits two points has a holomorphic universal covering by the unit disk, in the form `Cusp.Univ`. No hypotheses.
-/

open Set Metric

namespace MLC.Uz

lemma DCov.univ {Y : Set ℂ} {P : ℂ → ℂ} (h : DCov (ball 0 1) P Y) : Cusp.Univ Y P := ⟨h.diff, h.maps, h.der, h.lift⟩

/-- **Uniformization of plane domains.** -/
theorem planeUnif : CoverFacts.PlaneUnif := fun _ hY hYc hYn => by
  obtain ⟨y, hy⟩ := hYc.nonempty
  obtain ⟨P, -, h⟩ := exists_dcov hY hYn hy
  exact ⟨P, h.univ⟩

end MLC.Uz

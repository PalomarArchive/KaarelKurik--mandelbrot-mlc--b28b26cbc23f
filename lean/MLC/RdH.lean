module

public import MLC.BuA

@[expose] public section

/-! # The comparison map (package B12), VIII: the hypotheses of `PcEx` and `OutEx` can be satisfied

The round ring `c / r < |z| < r` with the identity as `F`. The conclusions are not interesting; the proofs discharge every hypothesis. -/

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.PBw MLC.Cusp

/-- the constant homotopy -/
lemma lnd_refl {P : Set ℂ} {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1)) (hm : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ P) : Lnd P γ γ :=
  ⟨fun q => γ q.2, h.comp continuousOn_snd fun _ hq => hq.2, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩, fun _ _ t ht => hm t ht⟩

/-- the segment from `x` to `y` on the positive axis -/
def sg (x y t : ℝ) : ℂ := ((x + t * (y - x) : ℝ) : ℂ)

end MLC.Rd

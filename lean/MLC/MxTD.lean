module

public import MLC.MxTC

@[expose] public section

/-! # The hypothesis of Theorem A is not empty

`exists_feig`: **every sequence of letters with periods `≤ b`, satellite or primitive in any order, is the itinerary of a parameter that satisfies `Ck.Feig · b`** (nested compact copies). So `thmA` speaks about every bounded type.
`exists_feig_sat`: there is such a parameter of all-satellite type. -/

open Set

namespace MLC.Mx
open MLC.Ck

local notation "𝕋" => Tn.TT Tn.dht

theorem exists_feig {b : ℕ} (l : ℕ → (𝕋).P) (hb : ∀ k, (𝕋).period (l k) ≤ b) : ∃ c : M, (𝕋).Itin c l ∧ Feig c b := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : ∀ w : List (𝕋).P, IsCompact ((𝕋).copy w) := fun w => by
    have h : Continuous ((𝕋).comp w) := by
      induction w with
      | nil => exact continuous_id
      | cons i w ih => exact ((𝕋).cont i).comp ih
    exact isCompact_range h
  obtain ⟨c, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (𝕋).copy ((𝕋).pre l n)) (fun n => by
    rw [(𝕋).pre_add]; exact (𝕋).copy_append_subset _ _) (fun n => ⟨_, ⟨0, zero_mem_M⟩, rfl⟩) (hc _) fun n => (hc _).isClosed
  have hl : (𝕋).Itin c l := fun n => mem_iInter.1 h n
  exact ⟨c, hl, (feig_iff c b).1 (itin_feig hl hb)⟩

/-- a parameter of all-satellite bounded type exists -/
theorem exists_feig_sat : ∃ (b : ℕ) (c : M) (l : ℕ → (𝕋).P), (𝕋).Itin c l ∧ (∀ k, (𝕋).satellite (l k)) ∧ Feig c b := by
  obtain ⟨i, hi, -⟩ := ((Tn.sys Tn.dht).angleTuning Tn.dht TnI.tuneRay).all 2 le_rfl
  obtain ⟨c, h1, h2⟩ := exists_feig (b := (𝕋).period i) (fun _ => i) fun _ => le_rfl
  exact ⟨_, c, _, h1, fun _ => hi, h2⟩

end MLC.Mx

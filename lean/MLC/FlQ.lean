module

public import MLC.FlP
public import MLC.WdH

public section

/-!
# The towers of package F exist

`notes-review/Bounds-blueprint.md`, package A6e. `Wd.StageEx` (MLC/WdH.lean) is the form in which package F uses the towers over the bushes of level `J - 1`, `J ≥ 1`. It follows from `tower_chain`.
-/

namespace MLC.Fl

/-- **`StageEx` holds.** -/
theorem stageEx : Wd.StageEx := by
  intro b c n t t' ρ y J l p _ H hJ hl hp
  obtain ⟨U, Y', pr, fs, is, X, L⟩ := tower_chain (N := l + 1) (H.ch (l + 1) (by omega) le_rfl) hJ (by omega) hp
  refine ⟨U, _, _, Y', pr, fs, is, hJ.trans hl, hl, hp, X.tower, L, ?_, fun _ _ => rfl, fun _ _ => rfl, fun k => ?_⟩
  · rw [Wd.Base, ite_eq_right (by omega)]; exact X.proj
  · obtain ⟨x, hx, -, h0⟩ := X.crit k; exact ⟨x, hx, h0⟩

end MLC.Fl

module

public import MLC.PtW
public import MLC.WdH

public section

/-!
# Local widths in the disk of a tower, for all bases

`notes-review/WaveBd-blueprint.md`, section 2.

* `out_gen`: `Out` in one form for all bases `J`, also `J = 0`.
* `loc_le`: **the width at a bush of level `m` in `U 0` is at most `w_m + v`, for `J ≤ m + 1`.** For `m = l - 1` this is the bound for the curves that leave the second cover, also for `J = 0` and for `J = l`,
  where the bush is the base itself; for `m = l + 1` it is the one for the nontrivial curves.
-/

open Set Filter Topology Metric Complex

namespace MLC.Wv
open MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw MLC.Fl MLC.Wd

section
variable {b L₀ : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvm b c L₀ n t t' ρ y)
include H

/-- the little sets of level `m + 1` lie in the base `J ≤ m + 1` -/
lemma lit_base {J m : ℕ} (hJ : J ≤ m + 1) : Lit c (n (m + 1)) ⊆ Base c n J := by
  rw [Base]; split_ifs with h
  · exact fun z hz => H.lit_gr hz
  · exact H.lit_sub hJ (by omega)

/-- **The width at a component of level `m` in the disk of a tower with base `J ≤ m + 1`.** -/
theorem loc_le {J m i P' : ℕ} (B : Mx.Blk c P' (n (m + 1))) (hJ : J ≤ m + 1) {U Y : ℕ → Set ℂ} {pr : ℕ → ℂ → ℂ} {v w h : ℝ} {P : ℂ → ℂ} (hv : Out c n J U Y pr v) (hw : Wat c n m w)
    (hi : Bsh c P' (n (m + 1)) i ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0) (A : Height.AnnularCover (U 0) (Y 0 ∩ pr 0 ⁻¹' Lit c (n (m + 1))) (Y 0 ∩ pr 0 ⁻¹' Bsh c P' (n (m + 1)) i) h P) :
    w / 2 ≤ 1 / h ∧ 1 / h ≤ w + v := by
  have : NeZero P' := ⟨B.pos.ne'⟩
  have H' := B.cyc
  have e1 := Mx.lit_union c P' (n (m + 1))
  have e2 := B.bu
  obtain ⟨h₀, P₀, A₀, rfl⟩ := hw
  obtain ⟨g, Q, E, F, rfl⟩ := hv
  have e3 : Uk (f c)^[n (J - 1)] (Om c 0) 0 = {z | Gr c z < 1} := om_zero
  have hs := lit_base H hJ
  rw [e3] at F
  have hi' : Bsh c P' (n (m + 1)) (i : ZMod P').val = Bsh c P' (n (m + 1)) i := by rw [ZMod.val_natCast, bsh_mod]
  rw [e1, e2] at A₀
  rw [e1] at A hs
  exact H'.width_filled F hs (i := (i : ZMod P')) (by rw [hi']; exact hi) (by rw [ZMod.val_zero]; exact A₀) (by rw [hi']; exact A)
end

end MLC.Wv

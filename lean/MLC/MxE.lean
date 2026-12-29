module

public import MLC.WdK
public import MLC.WdI

@[expose] public section

/-! # Widths in a finite satellite run

`notes-review/DL-mixed-short.md`, section 2, Proposition W. The levels `1, …, N` of `c` are satellite, the level `N + 1` is of any type. `w_l` = the width at level `l`: for `l < N` at a flower, for `l = N` at a component of the union of the little
Julia sets of level `N + 1`; if this level is primitive, at a little Julia set. **If `w_N ≤ W₀`, all `w_l`, `l ≤ N`, are bounded in terms of `b` and `W₀`.** No estimate for the growth of the widths is used: the maximum is over a finite set. -/

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Wd
open MLC.HC MLC.LitRen MLC.PBw MLC.Rg MLC.FinOrb MLC.Mx MLC.Delay

section
variable {b : ℕ} {c : ℂ} {L : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (H : Lvm b c L n t t' ρ y)
include H

/-- the widths of the levels `≤ L` exist -/
theorem Lvm.exists_wat {l : ℕ} (hl : l ≤ L) : ∃ w, 0 < w ∧ Wat c n l w := by
  obtain ⟨P, -, -, B⟩ := H.blk hl
  have : NeZero P := ⟨B.pos.ne'⟩
  obtain ⟨h, Q, A⟩ := B.cyc.covers 0
  rw [ZMod.val_zero, ← B.bu, ← lit_union] at A
  exact ⟨1 / h, one_div_pos.2 A.pos, h, Q, A, rfl⟩

/-- and are unique -/
theorem Lvm.wat_uniq {l : ℕ} (hl : l ≤ L) {w w' : ℝ} (h1 : Wat c n l w) (h2 : Wat c n l w') : w = w' := by
  obtain ⟨P, -, -, B⟩ := H.blk hl
  have : NeZero P := ⟨B.pos.ne'⟩
  obtain ⟨h, Q, A, rfl⟩ := h1
  obtain ⟨h', Q', A', rfl⟩ := h2
  rw [lit_union c P, B.bu] at A A'
  exact le_antisymm (B.cyc.width_level (i := 0) (by rw [ZMod.val_zero]; exact A') (by rw [ZMod.val_zero]; exact A)).2 (B.cyc.width_level (i := 0) (by rw [ZMod.val_zero]; exact A) (by rw [ZMod.val_zero]; exact A')).2

/-- **`w_0 ≤ 2π`**, if the level `1` is satellite: there is one flower, and it lies in the filled Julia set -/
theorem Lvm.wat_zero (hL : 0 < L) {w : ℝ} (hw : Wat c n 0 w) : w ≤ 2 * π := by
  obtain ⟨P, -, hP, B⟩ := H.blk (Nat.zero_le L)
  obtain rfl : P = 1 := (hP hL).trans H.zero
  have e : Lit c (n 1) = Bsh c 1 (n 1) 0 := Subset.antisymm (fun z hz => by
    obtain ⟨i, hi, h⟩ := B.lit_iff.1 hz
    obtain rfl : i = 0 := by omega
    exact h) (B.bsh_lit 0)
  obtain ⟨h, Q, A, a1⟩ := gr_ac H.mem 0 (B.cont 0) fun z hz => H.lit_gr (B.bsh_lit 0 hz)
  obtain ⟨g, Q', A', rfl⟩ := hw
  rw [B.bu] at A'
  have h1 : h ≤ g := by
    refine collar_le A' (B.bsh_lit 0) A.h_pos A.diff (fun z hz => ?_) A.period A.low A.inj A.onto
    obtain ⟨a1, a2⟩ := A.maps hz
    refine ⟨?_, fun h => a2 (e ▸ h)⟩
    have h3 : z ∈ Funnel.S h := hz
    have := a1
    rw [Nat.cast_zero, om_zero] at this
    exact this
  simpa using (one_div_le_one_div_of_le A.h_pos h1).trans a1
end

/-- **Proposition W, as an implication.** -/
theorem bounded_run_of (hS : StageEx) (hC : Ct.CountGoal 53) (hAL : AL) (hW : WaveBd) (b : ℕ) (W₀ : ℝ) : ∃ K₁ : ℝ, ∀ (N : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Lvm b c N n t t' ρ y →
    (∀ w, Wat c n N w → w ≤ W₀) → ∀ l ≤ N, ∀ w, Wat c n l w → w ≤ K₁ := by
  obtain ⟨C, K₂, hC6, k7, St⟩ := level_step hS hC hAL hW b (lam := 2) le_rfl
  rw [max_self] at hC6
  refine ⟨max K₂ W₀, fun N c n t t' ρ y H hN => ?_⟩
  have hex : ∀ l, ∃ w, l ≤ N → 0 < w ∧ Wat c n l w := fun l => by
    by_cases h : l ≤ N
    · obtain ⟨w, h⟩ := H.exists_wat h; exact ⟨w, fun _ => h⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using hex
  suffices hs : ∀ l ≤ N, w l ≤ max K₂ W₀ from fun l hl v hv => H.wat_uniq hl hv (hw l hl).2 ▸ hs l hl
  by_contra! hcon
  obtain ⟨l₀, h1, h2⟩ := hcon
  -- the maximum of `w l / 2 ^ l` over the levels with a large width
  obtain ⟨l, hl, hmax⟩ := ((Finset.range (N + 1)).filter fun l => max K₂ W₀ < w l).exists_max_image (fun l => w l / 2 ^ l) ⟨l₀, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, h2⟩⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hl hmax
  obtain ⟨hlN, hlK⟩ := hl
  have hlK2 : K₂ < w l := (le_max_left _ _).trans_lt hlK
  have hlW : W₀ < w l := (le_max_right _ _).trans_lt hlK
  have h2π : 2 * π < 7 := by linarith [Real.pi_lt_d2]
  have hl1 : l < N := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hlN with h | rfl
    · exact h
    · exact absurd (hN _ (hw _ le_rfl).2) (not_le.2 hlW)
  have hl0 : 1 ≤ l := by
    by_contra! h
    obtain rfl : l = 0 := by omega
    linarith [H.wat_zero (by omega) (hw 0 (by omega)).2]
  have hpos := (hw l hl1.le).1
  -- the widths before `l` are not larger, the next one is at most twice as large
  have hcmp : ∀ j ≤ N, w j ≤ w l ∨ w j / 2 ^ j ≤ w l / 2 ^ l := fun j hj => by
    by_cases h : max K₂ W₀ < w j
    · exact .inr (hmax j ⟨by omega, h⟩)
    · exact .inl ((not_lt.1 h).trans hlK.le)
  have hlow : ∀ j < l, w j ≤ w l := fun j hj => by
    rcases hcmp j (by omega) with h | h
    · exact h
    · rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
      have h3 : (2 : ℝ) ^ j ≤ 2 ^ l := pow_le_pow_right₀ one_le_two hj.le
      exact le_of_mul_le_mul_right (h.trans (mul_le_mul_of_nonneg_left h3 hpos.le)) (by positivity)
  have hnext : w (l + 1) ≤ 2 * w l := by
    rcases hcmp (l + 1) (by omega) with h | h
    · linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ] at h
      refine le_of_mul_le_mul_right (a := (2 : ℝ) ^ l) ?_ (by positivity)
      linarith
  obtain ⟨WR, h4, h5⟩ := St c n t t' ρ y l hl0 (H.cut hl1) w (fun j hj => hw j (by omega)) hlK2.le hlow
  have h6 : C * (w l / 6) ≤ C * WR := mul_le_mul_of_nonneg_left h4 (by linarith)
  have h7 : 2 * w l < C / 6 * w l := mul_lt_mul_of_pos_right hC6 hpos
  rw [max_eq_left hnext] at h5
  linarith

end MLC.Wd

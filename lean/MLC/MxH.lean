module

public import MLC.MxG

@[expose] public section

/-! # The widths in a satellite run are bounded, for every bounded type

`notes-review/DL-mixed-short.md`, section 2. `wid_run`: let the levels `1, …, L` of `c` be satellite, all relative periods `≤ b`. Then the widths at the levels `0, …, L` are at most `K(b)`. Nothing is assumed about the types of the later levels.
* If a level after `L` is primitive, the first such level `N + 1` gives the bound `w_N ≤ W₀` with an absolute `W₀` (`prim_width`, [Jas26a]), and `Wd.bounded_run` goes down from there.
* If all levels are satellite, this is `Wd.bounded_lvs`. -/

open Set Filter Topology Metric Complex Function

namespace MLC.Mx
open MLC.HC MLC.LitRen MLC.Wd MLC.Rg MLC.Nc

variable {b : ℕ} {c : ℂ} {L : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- at a primitive level the blocks are the little Julia sets -/
lemma blk_self (H : Lvm b c L n t t' ρ y) (hs : ¬ SameOrb (t (L + 1)) (t' (L + 1))) : Blk c (n (L + 1)) (n (L + 1)) := by
  obtain ⟨y', K, X⟩ := exists_lv (H.po L) (H.co L).1 (H.co L).2 (H.land L).1
  exact blk_prim (H.po L) (H.co L).1 (H.co L).2 hs X

/-- a level is the last one before a primitive level, or all levels are satellite -/
lemma run_or (H : Lvm b c L n t t' ρ y) : (∃ N, L ≤ N ∧ Lvm b c N n t t' ρ y ∧ ¬ SameOrb (t (N + 1)) (t' (N + 1))) ∨ ∀ N, Lvm b c N n t t' ρ y := by
  classical
  by_cases h : ∃ N, ¬ SameOrb (t (N + 1)) (t' (N + 1))
  · refine .inl ⟨Nat.find h, ?_, { H with sat := fun k hk => not_not.1 (Nat.find_min h hk) }, Nat.find_spec h⟩
    by_contra! h1
    exact Nat.find_spec h (H.sat _ h1)
  · push Not at h
    exact .inr fun N => { H with sat := fun k _ => h k }

/-- **The widths in a satellite run are bounded in terms of `b`.** -/
theorem wid_run (b : ℕ) : ∃ K : ℝ, ∀ (L : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Lvm b c L n t t' ρ y → ∀ l ≤ L, ∀ w, Wat c n l w → w ≤ K := by
  obtain ⟨W₀, h1⟩ := prim_width
  obtain ⟨K₁, h2⟩ := bounded_run b W₀
  obtain ⟨K₂, h3⟩ := bounded_lvs growth Fl.stageEx Ct.countGoal_53 Nc.al waveBd b
  refine ⟨max K₁ K₂, fun L c n t t' ρ y H l hl w hw => ?_⟩
  rcases run_or H with ⟨N, hN, H', hs⟩ | hA
  · exact (h2 N c n t t' ρ y H' (h1 (H.po N) hs (H.co N).1 H.mem (blk_self H' hs)) l (hl.trans hN) w hw).trans (le_max_left _ _)
  · have H' : Lvs b c n t t' ρ y := ⟨H.mem, H.mono, H.per, H.le, fun N hN => (hA N).ch N hN le_rfl⟩
    exact (h3 c n t t' ρ y H' l w hw).le.trans (le_max_right _ _)

end MLC.Mx

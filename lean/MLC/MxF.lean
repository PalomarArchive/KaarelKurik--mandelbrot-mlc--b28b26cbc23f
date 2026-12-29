module

public import MLC.Main
public import MLC.MxE

@[expose] public section

/-! # Bounded widths in satellite runs, without hypotheses

`bounded_run`: Proposition W of `notes-review/DL-mixed-short.md`, section 2. -/

namespace MLC.Wd

/-- **Proposition W.** The levels `1, …, N` of `c` are satellite, with relative periods `≤ b`. If the width at level `N` is `≤ W₀`, the widths at all levels `≤ N` are `≤ K₁ (b, W₀)`. The level `N + 1` may be of any type; if it is primitive, the width at
level `N` is the width around a little Julia set of level `N + 1`. -/
theorem bounded_run (b : ℕ) (W₀ : ℝ) : ∃ K₁ : ℝ, ∀ (N : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Lvm b c N n t t' ρ y →
    (∀ w, Wat c n N w → w ≤ W₀) → ∀ l ≤ N, ∀ w, Wat c n l w → w ≤ K₁ :=
  bounded_run_of Fl.stageEx Ct.countGoal_53 Nc.al waveBd b W₀

end MLC.Wd

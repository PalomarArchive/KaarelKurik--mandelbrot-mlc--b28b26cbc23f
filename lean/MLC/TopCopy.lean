module

public import MLC.Crossing

@[expose] public section

/-! # The top theorem with the literature on primitive copies as stated by Lyubich, and without `SizeFacts` and `TuningFacts` -/

open Set Filter Topology Metric Complex

namespace MLC

/-- complex conjugation permutes the prime copies and commutes with tuning; the field `conj` of `Crossing.RotFacts`. Classical, used without citation in [Jas26b, 14.1]. -/
def ConjFact (T : TuningData) (rot : T.P → ℝ) : Prop := ∃ κ : T.P → T.P, ∀ i, T.period (κ i) = T.period i ∧ (T.satellite i → T.satellite (κ i)) ∧
  (T.satellite i → |rot i| < 1 / 2 → rot (κ i) = -rot i) ∧ ∀ x, T.τ (κ i) (Crossing.conjM x) = Crossing.conjM (T.τ i x)

end MLC

module

public import MLC.ParamFacts
public import MLC.PrimCopyA
public import MLC.RootMap

public section

/-! # The top theorem with the literature on primitive copies stated for primitive copies

`PrimCopyLit` replaces `PrimLit`: its fields speak of the copies that are attached to no other hyperbolic component, as [Lyu99, §5] does, not of the words with a primitive last letter; and `HC.Transverse` is replaced by [Lyu99, Theorem 4.11]
and [Lyu99, Lemma 5.3] for small slices. `PrimCopyLit.lit` derives `PrimLit`. -/

open Set Filter Topology Metric Complex

namespace MLC.PrimCopy
open MLC.Primitive MLC.SatFam MLC.Prim

variable {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} {𝒦 : List T.P → M → Set ℂ}

/-- **`1/4` lies in no small copy** [Jas26a, proof of Lemma 5.1], from the hypotheses for primitive copies; the class `TuningData.Quarter` is not used. -/
theorem quarter_of (S : SmallP T 𝒦) (hC : CardSat T) (F : TuningFacts T) (St : ParamFacts.SatTuning T rot R) (hO1 : RootMap.OneCycle) : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4 := by
  refine quarter S hC F ?_ ?_
  · intro n hn y hy hd
    have h1 : (f (1 / 4))^[1] (1 / 2) = 1 / 2 := by simp [f]; norm_num
    have hf : ∀ k, (f (1 / 4))^[k] (1 / 2) = 1 / 2 := fun k => Function.iterate_fixed (by simpa using h1) k
    obtain ⟨k, hk⟩ := hO1 (1 / 4) (1 / 2) 1 1 1 RootMap.isCycle_quarter one_pos IsPrimitiveRoot.one y n hn hy hd
    rw [hk, hf]
  · intro i hi
    set μ := Chart.e (rot i) with hμ
    have hp := St.prim i hi
    have hn : ‖μ‖ = 1 := by
      rw [hμ, Chart.e, show 2 * (Real.pi : ℂ) * I * (rot i : ℂ) = ((2 * Real.pi * rot i : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hd : deriv (f (T.root [i]))^[1] (μ / 2) = μ := by
      rw [Function.iterate_one, (FinOrb.hasDerivAt_f _ _).deriv]; ring
    refine ⟨1, μ / 2, one_pos, ?_, by rw [hd, hn], Or.inr ?_⟩
    · rw [Function.iterate_one, St.root_one i hi, Chart.cardioid, f]; ring
    · rw [hd]; exact hp.ne_one (by have := T.two_le_period i; omega)

end MLC.PrimCopy

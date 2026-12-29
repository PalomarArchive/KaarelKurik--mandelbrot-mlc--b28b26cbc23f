module

public import MLC.ArZW

@[expose] public section

/-! # What is left for the area of `∂M`

`feig_null` proves the field `feig` of `Rest`. The field `nonren` is left: the nonrenormalizable parameters with only repelling cycles and infinite critical orbit. It is a HYPOTHESIS of the two theorems below. -/

open Set MeasureTheory

namespace MLC.Ar
open MLC.Fib MLC.FinOrb MLC.ParamFacts MLC.Wr
open MLC.Tun (Po Tuned q4)
open MLC.Tn (TT)

/-- the hypotheses of `area_zero` follow from the nonrenormalizable case -/
theorem rest_of (h : volume {c : ℂ | c ∈ Mrep ∧ ∀ p, ¬ Renorm c p} = 0) : Rest := ⟨h, feig_null⟩

/-- `∂M` has area zero, IF the nonrenormalizable parameters have -/
theorem area_zero_of (h : volume {c : ℂ | c ∈ Mrep ∧ ∀ p, ¬ Renorm c p} = 0) : volume (frontier M) = 0 := area_zero (rest_of h)

end MLC.Ar

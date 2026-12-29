module

public import MLC.ArZX
public import MLC.AsG

@[expose] public section

/-! # The boundary of `M` has area zero

[Jaswal, Theorem 1.2]. `rest`: the two parts that `ArD` leaves: the nonrenormalizable parameters (`Yoc.nonren_null`) and the infinitely renormalizable ones of bounded type (`feig_null`).
* **`frontier_null`**: `∂M` has area zero;
* **`ae_attracting`**: for almost every `c ∈ ℂ`, `c ∉ M` or `f_c` has an attracting cycle;
* `mandelbrot_frontier_null`, `mandelbrot_ae_hyperbolic`: the same in the words of Mathlib only.

No hypotheses. The proof of the nonrenormalizable case is not the one that the paper cites (see `notes-review/Nonren-plan2.md`). -/

open Set MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.Fib MLC.FinOrb MLC.ParamFacts MLC.Wr

theorem rest : Rest := rest_of Yoc.nonren_null

/-- **the boundary of the Mandelbrot set has area zero** -/
theorem frontier_null : volume (frontier M) = 0 := area_zero rest

/-- **almost every quadratic polynomial is hyperbolic** -/
theorem ae_attracting : ∀ᵐ c : ℂ, c ∉ M ∨ HasAttractingCycle c := ae_hyperbolic rest

-- Files ported from Carleson and no-wandering-domains give `ℂ` a second instance of `MeasureSpace`. It is the same measure by definition, but the statements below are to be about Mathlib's own instance.
attribute [-instance] MeasureTheory.DoublingMeasure.toMeasureSpace

/-- the same in the words of Mathlib only: the frontier of the set of the `c` for which the orbit of `0` under `z ↦ z ^ 2 + c` is bounded has Lebesgue measure zero -/
theorem mandelbrot_frontier_null : volume (frontier {c : ℂ | Bornology.IsBounded (range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)}) = 0 := frontier_null

/-- the same in the words of Mathlib only -/
theorem mandelbrot_ae_hyperbolic : ∀ᵐ c : ℂ, ¬ Bornology.IsBounded (range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) ∨
    ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1 := ae_attracting

end MLC.Ar

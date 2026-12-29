module

public import MLC.HypA
public import MLC.Main

@[expose] public section

/-! # The interior of `M`, II: density of hyperbolicity

[Jaswal, *The Mandelbrot set is locally connected*, Corollary 1.3], first part; conjecture (HG2) of Douady and Hubbard, Fatou's conjecture for the quadratic family. In the paper it is derived from local connectivity with [DH84, Exposé XXII] or [Sch04]. Here it comes from what the proof of
local connectivity gives on the way: rigidity of the infinitely renormalizable parameters (`alone`), and cuts at the others.

* `alone`: an infinitely renormalizable parameter is alone in its small copies;
* **`interior_eq : interior M = Att`**: the interior of `M` is the set of the parameters with an attracting cycle;
* **`dense_hyp`**: the hyperbolic parameters (`c ∉ M`, or `f_c` has an attracting cycle) are dense in `ℂ`;
* `hyperbolic_dense`: the same in the words of Mathlib only.

That `z ^ 2 + c` is hyperbolic for almost every `c` is in `AsH.lean`. Not here: that this definition of "hyperbolic" agrees with expansion on the Julia set. -/

open Set Filter Topology Metric Complex

namespace MLC.Hyp
open MLC.Fib MLC.Wr

/-- the facts on the tuning data, without hypotheses -/
theorem out : Bd.Out₀ (Tn.TT Tn.dht) :=
  have hG := Lg.graphs Ly.matingF Ly.uniqLine
  Bd.out₁_of Tn.dht (Ly.lyu417B_graphs hG) fun F => Ly.transverseB hG F.renorm F.fin F.period

/-- **Rigidity.** An infinitely renormalizable parameter is the only one in its small copies. -/
theorem alone {c c' : M} (hR : (renPeriods c).Infinite) (hs : SameCopies c c') : c' = c := by
  have S := Tn.sys Tn.dht
  have O := out
  obtain ⟨b, hb⟩ := Bd.dich₀ O
  obtain ⟨l, hl⟩ := (infRen_of O.ren hR).exists_itin _
  have hl' := (sameCopies_iff S Tn.dht O.ren hl).1 hs
  rcases hb l with ⟨r, hr⟩ | hu
  swap; · exact hu c c' hl hl'
  obtain ⟨d, rfl, hd⟩ := shift r hl
  obtain ⟨d', rfl, hd'⟩ := shift r hl'
  rw [Bus.dlfib_of_wave waveBd b d d' (satFrom_zero S Tn.dht O.ren hd fun n => (hr _ (by omega)).1)
    ((Tn.TT Tn.dht).feigType_of_bounded (O.level_mem d _ hd) (fun n => (hr _ (by omega)).2) fun m hm => hm.1.le) ((sameCopies_iff S Tn.dht O.ren hd).2 hd')]

/-- no parameter with only repelling cycles and infinite critical orbit is in the interior of `M` -/
theorem mrep_off {c : ℂ} (hc : c ∈ Mrep) : c ∉ interior M := by
  by_cases hi : (renPeriods c).Infinite
  · exact inf_off (c := ⟨c, hc.1⟩) hi fun c' hs => alone hi hs
  · rcases Tr.word_cuts Tn.dht out.ren ⟨c, hc.1⟩ hc (Bd.not_inf out (not_infinite.1 hi)) with h | ⟨E, hE, h⟩
    · exact nonren_off hc h
    · exact cuts_off hE h

/-- **The interior of the Mandelbrot set is the set of the parameters with an attracting cycle.** Every component of it is hyperbolic: conjecture (HG2) of Douady and Hubbard. -/
theorem interior_eq : interior M = Att := (att_of_off fun _ => mrep_off).antisymm att_int

/-- **Density of hyperbolicity** in the quadratic family -/
theorem dense_hyp : Dense {c : ℂ | c ∉ M ∨ HasAttractingCycle c} := fun c => by
  by_cases h : c ∈ interior M
  · exact subset_closure (Or.inr (interior_eq.subset h))
  · rw [← mem_compl_iff, ← closure_compl] at h
    exact closure_mono (fun _ h' => Or.inl h') h

/-- the same in the words of Mathlib only: the `c` for which the orbit of `0` under `z ↦ z ^ 2 + c` is unbounded, or `z ↦ z ^ 2 + c` has a cycle of multiplier `< 1` in absolute value, are dense in `ℂ` -/
theorem hyperbolic_dense : Dense {c : ℂ | ¬ Bornology.IsBounded (range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0) ∨
    ∃ n : ℕ, 0 < n ∧ ∃ z, (fun z => z ^ 2 + c)^[n] z = z ∧ ‖deriv (fun z => z ^ 2 + c)^[n] z‖ < 1} := dense_hyp

end MLC.Hyp

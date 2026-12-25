module

public import MLC.Surface

@[expose] public section

/-!
# `EscData` has an instance with escaping leaves

A test of the statement, not used elsewhere: all fields of `FrameS`, `Canon`, `Lifts` and `EscData` hold together, for a set of leaves of positive measure, all of which escape.
`p = 1`, `n = 0`, `K` = the closed unit disk, `F = z²`, `V` = the disk of radius 2, `φ = id`. The rectangle is `q w = (e^{πw} + i) / (e^{πw} - i)` on `(0, 1/10) × (0, 1)`; its vertical lines are arcs outside `K` from the
circle to the circle, and `|q(x + iy)|² = (cosh πx + sin πy) / (cosh πx - sin πy)`. So they leave `V`. `N = 1`: only the last segment is tested, with `d_last` and `lift_last`; not the fields with `i + 1 < N`.
The annular cover is that of `V ∖ K`, which is what `EscData` needs for `n = 0`.
-/

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ENNReal
open scoped Classical

noncomputable section
namespace MLC.Ct.Ex
open MLC.Surf
open Funnel (S)

def q (w : ℂ) : ℂ := (exp (π * w) + I) / (exp (π * w) - I)

lemma expo (x y : ℝ) : exp (π * (x + y * I)) = (Real.exp (π * x) * Real.cos (π * y) : ℝ) + (Real.exp (π * x) * Real.sin (π * y) : ℝ) * I := by
  have e : (π * (x + y * I) : ℂ) = ((π * x : ℝ) : ℂ) + ((π * y : ℝ) : ℂ) * I := by push_cast; ring
  rw [e, exp_add_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]; push_cast; ring

lemma cosh_gt {x : ℝ} (hx : 0 < x) : 1 < Real.cosh (π * x) := Real.one_lt_cosh.2 (by positivity)

lemma den {x y : ℝ} (hx : 0 < x) : exp (π * (x + y * I)) - I ≠ 0 := fun h => by
  have h1 := congrArg norm (sub_eq_zero.1 h)
  have h2 : (π * (x + y * I) : ℂ).re = π * x := by rw [re_ofReal_mul]; simp
  rw [norm_exp, norm_I, h2, Real.exp_eq_one_iff] at h1
  exact (mul_pos Real.pi_pos hx).ne' h1

/-- the norm on the leaves -/
lemma nq {x y : ℝ} (hx : 0 < x) : ‖q (x + y * I)‖ ^ 2 * (Real.cosh (π * x) - Real.sin (π * y)) = Real.cosh (π * x) + Real.sin (π * y) := by
  have h0 := den (y := y) hx
  have hE := Real.exp_pos (π * x)
  have hc : 2 * Real.exp (π * x) * Real.cosh (π * x) = Real.exp (π * x) ^ 2 + 1 := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp
  have hs := Real.sin_sq_add_cos_sq (π * y)
  have n1 : ‖exp (π * (x + y * I)) + I‖ ^ 2 = 2 * Real.exp (π * x) * (Real.cosh (π * x) + Real.sin (π * y)) := by
    rw [expo, Complex.sq_norm, normSq_apply]; simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    linear_combination Real.exp (π * x) ^ 2 * hs - hc
  have n2 : ‖exp (π * (x + y * I)) - I‖ ^ 2 = 2 * Real.exp (π * x) * (Real.cosh (π * x) - Real.sin (π * y)) := by
    rw [expo, Complex.sq_norm, normSq_apply]; simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
    linear_combination Real.exp (π * x) ^ 2 * hs - hc
  have h2 : 0 < ‖exp (π * (x + y * I)) - I‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  rw [q, norm_div, div_pow, div_mul_eq_mul_div, div_eq_iff h2.ne', n1, n2]; ring

lemma nq_lt {x y ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) : ‖q (x + y * I)‖ < ρ ↔ (1 + ρ ^ 2) * Real.sin (π * y) < (ρ ^ 2 - 1) * Real.cosh (π * x) := by
  have h1 := nq (y := y) hx
  have h2 : 0 < Real.cosh (π * x) - Real.sin (π * y) := by linarith [cosh_gt hx, Real.sin_le_one (π * y)]
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero, ← mul_lt_mul_iff_left₀ h2, h1]
  constructor <;> intro h <;> linarith

lemma nq_gt {x y ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) : ρ < ‖q (x + y * I)‖ ↔ (ρ ^ 2 - 1) * Real.cosh (π * x) < (1 + ρ ^ 2) * Real.sin (π * y) := by
  have h1 := nq (y := y) hx
  have h2 : 0 < Real.cosh (π * x) - Real.sin (π * y) := by linarith [cosh_gt hx, Real.sin_le_one (π * y)]
  rw [← pow_lt_pow_iff_left₀ hρ.le (norm_nonneg _) two_ne_zero, ← mul_lt_mul_iff_left₀ h2, h1]
  constructor <;> intro h <;> linarith

lemma nq_eq {x y ρ : ℝ} (hx : 0 < x) (hρ : 0 < ρ) (h : (1 + ρ ^ 2) * Real.sin (π * y) = (ρ ^ 2 - 1) * Real.cosh (π * x)) : ‖q (x + y * I)‖ = ρ :=
  le_antisymm (not_lt.1 fun h1 => by have := (nq_gt hx hρ).1 h1; linarith) (not_lt.1 fun h1 => by have := (nq_lt hx hρ).1 h1; linarith)

/-! ## The surface -/

abbrev K : ZMod 1 → Set ℂ := fun _ => closedBall 0 1
abbrev X : Fin 1 → ℝ := fun _ => 1 / 10

lemma q_diff {x y : ℝ} (hx : 0 < x) : DifferentiableAt ℂ q (x + y * I) := by
  have h1 : Differentiable ℂ fun w : ℂ => exp (π * w) := (differentiable_id.const_mul _).cexp
  exact ((h1 _).add_const I).div ((h1 _).sub_const I) (den hx)

lemma q_line {x y : ℝ} (hx : 0 < x) : ContinuousAt (fun y : ℝ => q (x + y * I)) y :=
  ContinuousAt.comp (g := q) (f := fun y : ℝ => (x + y * I : ℂ)) (q_diff hx).continuousAt (by fun_prop)

lemma q_out {x y : ℝ} (hx : 0 < x) (hy : y ∈ Ioo (0 : ℝ) 1) : 1 < ‖q (x + y * I)‖ := by
  have : 0 < Real.sin (π * y) := Real.sin_pos_of_pos_of_lt_pi (by have := hy.1; positivity) (by nlinarith [Real.pi_pos, hy.2])
  rw [nq_gt hx one_pos]; linarith

lemma q_end {x y : ℝ} (hx : 0 < x) (h : Real.sin (π * y) = 0) : q (x + y * I) ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, nq_eq hx one_pos (by rw [h]; ring)]

lemma q_inj : InjOn q (Bx (1 / 10)) := by
  intro w hw w' hw' e
  have hd : ∀ w ∈ Bx (1 / 10), exp (π * w) - I ≠ 0 := fun w hw => by have := den (y := w.im) hw.1.1; rwa [re_add_im] at this
  have h1 : exp (π * w) = exp (π * w') := by
    unfold q at e
    rw [div_eq_div_iff (hd w hw) (hd w' hw')] at e
    have h2 : (2 * I) * (exp (π * w) - exp (π * w')) = 0 := by linear_combination -e
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by simp))
  have hi : ∀ w ∈ Bx (1 / 10), -π < (π * w : ℂ).im ∧ (π * w : ℂ).im ≤ π := fun w hw => by
    have h3 := hw.2.1; have h4 := hw.2.2; have := Real.pi_pos
    rw [im_ofReal_mul]; constructor <;> nlinarith
  have := exp_inj_of_neg_pi_lt_of_le_pi (hi w hw).1 (hi w hw).2 (hi w' hw').1 (hi w' hw').2 h1
  exact mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) this

/-- the arc diagram: one horizontal rectangle -/
def D : Canon univ K (fun _ => 1 / 5) 0 where
  m := 1
  n := 0
  XH := X
  XV := Fin.elim0
  qh _ := q
  qv := Fin.elim0
  rh := ⟨fun _ => by norm_num, fun _ w hw => by have := q_diff (y := w.im) hw.1.1; rw [re_add_im] at this; exact this.differentiableWithinAt, fun _ => q_inj, fun _ w hw => ⟨mem_univ _, fun h => by
      obtain ⟨_, h⟩ := mem_iUnion.1 h
      have := q_out hw.1.1 hw.2
      rw [re_add_im] at this
      exact absurd (mem_closedBall_zero_iff.1 h) (not_le.2 this)⟩, fun a b h => absurd (Subsingleton.elim a b) h⟩
  rv := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  hv _ b := b.elim0
  hs _ := 0
  ht _ := 0
  vs := Fin.elim0
  h_start _ x hx O hO hK := nhdsWithin_le_nhds ((q_line hx.1).eventually_mem (hO.mem_nhds (hK (q_end hx.1 (by simp)))))
  h_end _ x hx O hO hK := nhdsWithin_le_nhds ((q_line hx.1).eventually_mem (hO.mem_nhds (hK (q_end hx.1 (by simp)))))
  v_start a := a.elim0
  v_end a := a.elim0
  card := by norm_num
  inc i := by
    simp
    rw [ite_eq_left (Subsingleton.elim _ _)]; norm_num
  err := by
    simp
    rw [ite_eq_left (Subsingleton.elim _ _)]; norm_num

lemma q_slit {x y : ℝ} (hx : 0 < x) : q (x + y * I) ∈ slitPlane := by
  left
  have h0 := den (y := y) hx
  have hE : 1 < Real.exp (π * x) := Real.one_lt_exp_iff.2 (by positivity)
  have hs := Real.sin_sq_add_cos_sq (π * y)
  rw [q, div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 h0)
  rw [expo]
  simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im]
  have : Real.exp (π * x) ^ 2 * (Real.sin (π * y) ^ 2 + Real.cos (π * y) ^ 2) - 1 > 0 := by rw [hs]; nlinarith
  nlinarith

/-- the lift to the annular cover -/
def ψ (x y : ℝ) : ℂ := (arg (q (x + y * I)) / (2 * π) : ℝ) + (‖q (x + y * I)‖ - 1 : ℝ) * I

lemma ψ_cont {x y : ℝ} (hx : 0 < x) : ContinuousAt (ψ x) y := by
  have h1 : ContinuousAt (fun y : ℝ => arg (q (x + y * I))) y := ContinuousAt.comp (g := arg) (continuousAt_arg (q_slit hx)) (q_line hx)
  have h2 := (q_line (y := y) hx).norm
  exact (continuous_ofReal.continuousAt.comp (h1.div_const _)).add ((continuous_ofReal.continuousAt.comp (h2.sub_const 1)).mul continuousAt_const)

end MLC.Ct.Ex

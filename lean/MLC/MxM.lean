module

public import MLC.MxL

@[expose] public section

/-! # Half-planes in a strip

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.2 and 3.4.

* `half_form`: the half-plane of a strip `l'`, seen in the strip `l`: a quadratic inequality;
* `half_width`: a half-plane that does not meet the low half of `l`, nor its translate by `1`, has width `< 1` in `l`. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-- the comparison of two distances is a quadratic inequality -/
lemma cmp_form {h : ℝ} (hh : 0 < h) {l : ℂ → ℂ} (hl : Sb h l) {ζ α β : ℂ} (hζ : ζ ∈ S h) (hα : α ∈ S h) (hβ : β ∈ S h) :
    dd (l ζ) (l α) < dd (l ζ) (l β) ↔ 0 < ((exp (π * α / h)).im - (exp (π * β / h)).im) * Real.exp (π * ζ.re / h) ^ 2 +
      2 * ((exp (π * β / h)).im * (exp (π * α / h)).re - (exp (π * α / h)).im * (exp (π * β / h)).re) * (Real.exp (π * ζ.re / h) * Real.cos (π * ζ.im / h)) +
      ((exp (π * α / h)).im * normSq (exp (π * β / h)) - (exp (π * β / h)).im * normSq (exp (π * α / h))) := by
  have z0 := (exp_im hh hζ).1
  have a0 := (exp_im hh hα).1
  have b0 := (exp_im hh hβ).1
  have zn := mem_ball1.1 (cs_mem hh hζ)
  have an := mem_ball1.1 (cs_mem hh hα)
  have bn := mem_ball1.1 (cs_mem hh hβ)
  have e1 : dd (l ζ) (l α) < dd (l ζ) (l β) ↔ pd (cs h ζ) (cs h α) < pd (cs h ζ) (cs h β) := by
    rw [dd_sb hh hl hζ hα, dd_sb hh hl hζ hβ]; constructor
    · intro h1; by_contra! h2; exact (dd_le_dd zn an h2).not_gt h1
    · intro h1; by_contra! h2; exact (pd_le_of_dd zn bn zn an h2).not_gt h1
  have n1 : normSq (exp (π * ζ / h)) = Real.exp (π * ζ.re / h) ^ 2 := by
    rw [normSq_apply, (exp_strip ζ).1, (exp_strip ζ).2]; nlinarith [Real.sin_sq_add_cos_sq (π * ζ.im / h)]
  rw [e1, pd_cs hh hζ hα, pd_cs hh hζ hβ, ← n1, ← (exp_strip ζ).1]
  set Z := exp (π * ζ / h)
  set A := exp (π * α / h)
  set B := exp (π * β / h)
  have p1 : ∀ W : ℂ, 0 < W.im → 0 < ‖conj Z - W‖ := fun W hW => norm_pos_iff.2 fun e => by
    have := congrArg Complex.im e; simp at this; linarith
  have sq : ∀ W : ℂ, ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := fun W => by rw [← Complex.normSq_eq_norm_sq, normSq_apply]; ring
  have k1 : ‖Z - A‖ / ‖conj Z - A‖ < ‖Z - B‖ / ‖conj Z - B‖ ↔ ‖Z - A‖ ^ 2 * ‖conj Z - B‖ ^ 2 < ‖Z - B‖ ^ 2 * ‖conj Z - A‖ ^ 2 := by
    rw [div_lt_div_iff₀ (p1 A a0) (p1 B b0), ← mul_pow, ← mul_pow, pow_lt_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero]
  rw [k1, sq, sq, sq, sq, normSq_apply, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, conj_re, conj_im]
  have k2 : ((Z.re - B.re) ^ 2 + (Z.im - B.im) ^ 2) * ((Z.re - A.re) ^ 2 + (-Z.im - A.im) ^ 2) - ((Z.re - A.re) ^ 2 + (Z.im - A.im) ^ 2) * ((Z.re - B.re) ^ 2 + (-Z.im - B.im) ^ 2) =
      4 * Z.im * ((A.im - B.im) * (Z.re * Z.re + Z.im * Z.im) + 2 * (B.im * A.re - A.im * B.re) * Z.re + (A.im * (B.re * B.re + B.im * B.im) - B.im * (A.re * A.re + A.im * A.im))) := by ring
  rw [← sub_pos, k2]
  exact mul_pos_iff_of_pos_left (by linarith)

/-- **a half-plane in a strip** is given by a quadratic inequality -/
theorem half_form {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {l l' : ℂ → ℂ} (hl : Sb h l) (hl' : Sb h' l') : ∃ A B C : ℝ, ∀ ζ ∈ S h, l ζ ∈ l' '' S (h' / 2) ↔ 0 < A * Real.exp (π * ζ.re / h) ^ 2 + B * (Real.exp (π * ζ.re / h) * Real.cos (π * ζ.im / h)) + C := by
  have hp := Real.pi_pos
  have m1 : (h' / 4 * I : ℂ) ∈ S h' := by constructor <;> simp <;> linarith
  have m2 : (3 * h' / 4 * I : ℂ) ∈ S h' := by constructor <;> simp <;> linarith
  have im : ∀ z ∈ S h', l' z ∈ l '' S h := fun z hz => by rw [hl.2.2]; exact mem_ball1.2 (hl'.lt hz)
  obtain ⟨α, a1, a2⟩ := im _ m1
  obtain ⟨β, b1, b2⟩ := im _ m2
  refine ⟨(exp (π * α / h)).im - (exp (π * β / h)).im, 2 * ((exp (π * β / h)).im * (exp (π * α / h)).re - (exp (π * α / h)).im * (exp (π * β / h)).re),
    (exp (π * α / h)).im * normSq (exp (π * β / h)) - (exp (π * β / h)).im * normSq (exp (π * α / h)), fun ζ hζ => ?_⟩
  rw [← cmp_form hh hl hζ a1 b1, a2, b2]
  obtain ⟨z, hz, e⟩ : l ζ ∈ l' '' S h' := by rw [hl'.2.2]; exact mem_ball1.2 (hl.lt hζ)
  have e1 : l ζ ∈ l' '' S (h' / 2) ↔ z.im < h' / 2 := by
    rw [← e]; constructor
    · rintro ⟨w, hw, e'⟩; rw [← hl'.2.1 (half_sub hh' hw) hz e']; exact hw.2
    · intro h1; exact ⟨z, ⟨hz.1, h1⟩, rfl⟩
  rw [e1, ← e, cmp_form hh' hl' hz m1 m2]
  have h0 : (h' : ℂ) ≠ 0 := by exact_mod_cast hh'.ne'
  have s2 : 0 < √2 := by positivity
  have x1 : exp (π * (h' / 4 * I) / h') = (√2 / 2 : ℝ) + (√2 / 2 : ℝ) * I := by
    rw [show (π * (h' / 4 * I) / h' : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; field_simp, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have x2 : exp (π * (3 * h' / 4 * I) / h') = (-(√2 / 2) : ℝ) + (√2 / 2 : ℝ) * I := by
    rw [show (π * (3 * h' / 4 * I) / h' : ℂ) = ((π - π / 4 : ℝ) : ℂ) * I by push_cast; field_simp; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have y1 : (((√2 / 2 : ℝ) : ℂ) + (√2 / 2 : ℝ) * I).re = √2 / 2 ∧ (((√2 / 2 : ℝ) : ℂ) + (√2 / 2 : ℝ) * I).im = √2 / 2 := by constructor <;> simp
  have y2 : (((-(√2 / 2) : ℝ) : ℂ) + (√2 / 2 : ℝ) * I).re = -(√2 / 2) ∧ (((-(√2 / 2) : ℝ) : ℂ) + (√2 / 2 : ℝ) * I).im = √2 / 2 := by constructor <;> simp
  rw [x1, x2, normSq_apply, normSq_apply, y1.1, y1.2, y2.1, y2.2]
  have e0 := Real.exp_pos (π * z.re / h')
  have s4 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e3 : (√2 / 2 - √2 / 2) * Real.exp (π * z.re / h') ^ 2 + 2 * (√2 / 2 * (√2 / 2) - √2 / 2 * -(√2 / 2)) * (Real.exp (π * z.re / h') * Real.cos (π * z.im / h')) +
      (√2 / 2 * (-(√2 / 2) * -(√2 / 2) + √2 / 2 * (√2 / 2)) - √2 / 2 * (√2 / 2 * (√2 / 2) + √2 / 2 * (√2 / 2))) = 2 * (Real.exp (π * z.re / h') * Real.cos (π * z.im / h')) := by
    linear_combination (Real.exp (π * z.re / h') * Real.cos (π * z.im / h')) * s4
  rw [e3, mul_pos_iff_of_pos_left two_pos, mul_pos_iff_of_pos_left e0]
  have b3 : 0 < π * z.im / h' := div_pos (mul_pos hp hz.1) hh'
  have b4 : π * z.im / h' < π := by rw [div_lt_iff₀ hh']; exact mul_lt_mul_of_pos_left hz.2 hp
  constructor
  · intro h1
    refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
    rw [div_lt_iff₀ hh']; nlinarith
  · intro h1
    by_contra! h2
    refine (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ (by linarith)).not_gt h1
    rw [le_div_iff₀ hh']; nlinarith

/-- **the width of a half-plane in a strip**: it does not meet the low half, nor its translate -/
theorem half_width {h h' : ℝ} (hh : 0 < h) (hh' : 0 < h') {l l' : ℂ → ℂ} (hl : Sb h l) (hl' : Sb h' l') (h1 : ∀ ζ ∈ S (h / 2), l ζ ∉ l' '' S (h' / 2)) (h2 : ∀ ζ ∈ S h, l ζ ∈ l' '' S (h' / 2) → l (ζ + 1) ∉ l' '' S (h' / 2))
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ S h) (hζ₂ : ζ₂ ∈ S h) (g1 : l ζ₁ ∈ l' '' S (h' / 2)) (g2 : l ζ₂ ∈ l' '' S (h' / 2)) : ζ₂.re < ζ₁.re + 1 := by
  have hp := Real.pi_pos
  obtain ⟨A, B, C, hf⟩ := half_form hh hh' hl hl'
  have hA : A ≤ 0 := by
    by_contra! hA
    set c := Real.cos (π / 4) with hc
    -- a low point far to the right
    set T : ℝ := max 1 ((|B * c| + |C| + 1) / A) with hT
    have T1 : 1 ≤ T := le_max_left _ _
    have T2 : (|B * c| + |C| + 1) ≤ T * A := by rw [← div_le_iff₀ hA]; exact le_max_right _ _
    set z : ℂ := (h / π * Real.log T : ℝ) + (h / 4 : ℝ) * I with hz
    have z1 : z.re = h / π * Real.log T := by simp [hz]
    have z2 : z.im = h / 4 := by simp [hz]
    have zS : z ∈ S (h / 2) := ⟨by rw [z2]; linarith, by rw [z2]; linarith⟩
    refine h1 z zS ((hf z (half_sub hh zS)).2 ?_)
    rw [z1, z2, show π * (h / π * Real.log T) / h = Real.log T by field_simp, Real.exp_log (by linarith), show π * (h / 4) / h = π / 4 by field_simp]
    nlinarith [neg_abs_le (B * c), neg_abs_le C, abs_nonneg (B * c), abs_nonneg C, mul_le_mul_of_nonneg_left T1 (abs_nonneg C)]
  by_contra! hlt
  -- the better of the two angles
  have f1 := (hf ζ₁ hζ₁).1 g1
  have f2 := (hf ζ₂ hζ₂).1 g2
  set lam := Real.exp (π / h) with hlam
  have L1 : 1 < lam := Real.one_lt_exp_iff.2 (by positivity)
  set ρ₁ := Real.exp (π * ζ₁.re / h) with hρ₁
  set ρ₂ := Real.exp (π * ζ₂.re / h) with hρ₂
  have r1 : 0 < ρ₁ := Real.exp_pos _
  have r2 : 0 < ρ₂ := Real.exp_pos _
  have r12 : lam * ρ₁ ≤ ρ₂ := by
    rw [hlam, hρ₁, hρ₂, ← Real.exp_add, Real.exp_le_exp, ← add_div]; gcongr; nlinarith
  obtain ⟨z, zS, zr, zB⟩ : ∃ z ∈ S h, z.re = ζ₁.re ∧ B * Real.cos (π * ζ₁.im / h) ≤ B * Real.cos (π * z.im / h) ∧ B * Real.cos (π * ζ₂.im / h) ≤ B * Real.cos (π * z.im / h) := by
    rcases le_total (B * Real.cos (π * ζ₁.im / h)) (B * Real.cos (π * ζ₂.im / h)) with h3 | h3
    · exact ⟨ζ₁.re + ζ₂.im * I, ⟨by simpa using hζ₂.1, by simpa using hζ₂.2⟩, by simp, by simpa using h3, by simp⟩
    · exact ⟨ζ₁, hζ₁, rfl, le_rfl, h3⟩
  set b := B * Real.cos (π * z.im / h) with hb
  have k1 : 0 < A * ρ₁ ^ 2 + b * ρ₁ + C := by nlinarith [mul_le_mul_of_nonneg_right zB.1 r1.le]
  have k2 : 0 < A * ρ₂ ^ 2 + b * ρ₂ + C := by nlinarith [mul_le_mul_of_nonneg_right zB.2 r2.le]
  -- concave in the radius
  have k3 : 0 < A * (lam * ρ₁) ^ 2 + b * (lam * ρ₁) + C := by
    have r3 : ρ₁ < lam * ρ₁ := by nlinarith
    have d0 : 0 < ρ₂ - ρ₁ := by linarith
    have e1 : (ρ₂ - ρ₁) * (A * (lam * ρ₁) ^ 2 + b * (lam * ρ₁) + C) = (ρ₂ - lam * ρ₁) * (A * ρ₁ ^ 2 + b * ρ₁ + C) + (lam * ρ₁ - ρ₁) * (A * ρ₂ ^ 2 + b * ρ₂ + C) + (-A) * ((ρ₂ - lam * ρ₁) * (lam * ρ₁ - ρ₁) * (ρ₂ - ρ₁)) := by ring
    have e2 : 0 < (ρ₂ - ρ₁) * (A * (lam * ρ₁) ^ 2 + b * (lam * ρ₁) + C) := by
      rw [e1]
      have q1 := mul_nonneg (sub_nonneg.2 r12) k1.le
      have q2 := mul_pos (sub_pos.2 r3) k2
      have q3 : 0 ≤ (-A) * ((ρ₂ - lam * ρ₁) * (lam * ρ₁ - ρ₁) * (ρ₂ - ρ₁)) := mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (sub_nonneg.2 r12) (sub_pos.2 r3).le) d0.le)
      linarith
    exact pos_of_mul_pos_right e2 d0.le
  have zS' : z + 1 ∈ S h := by simpa using add_int_S zS 1
  refine h2 z zS ((hf z zS).2 ?_) ((hf _ zS').2 ?_)
  · rw [zr]; nlinarith
  · rw [show (z + 1).re = ζ₁.re + 1 by simp [zr], show (z + 1).im = z.im by simp, show π * (ζ₁.re + 1) / h = π / h + π * ζ₁.re / h by ring, Real.exp_add]
    nlinarith

end MLC.Mx

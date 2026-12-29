module

public import MLC.HyD

@[expose] public section

/-! # Conformality along the copies, I: functions that omit values

Estimates for holomorphic functions on a ball of a normed space, from one variable:

* `log_var`: a bounded function without zeros has a small relative variation, up to the logarithm of its size;
* `omit_var`: a function that omits `0` and `1` is Lipschitz, by Schottky's theorem;
* **`pair_var`: for two functions without zeros and without common values, bounded by `M`, the quotient of their values has a small relative variation, with a constant that does not depend on the size of the values.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar

/-! ## 1. Numbers near `1` -/

lemma one_mul' {a b : ℂ} {ε ε' : ℝ} (h : ‖a - 1‖ ≤ ε) (h' : ‖b - 1‖ ≤ ε') (h1 : ε' ≤ 1) : ‖a * b - 1‖ ≤ 2 * ε + ε' := by
  have h2 : ‖b‖ ≤ 2 := by
    have := norm_add_le (b - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ h')
  rw [norm_mul, mul_comm]
  exact mul_le_mul h2 h (norm_nonneg _) (by norm_num)

lemma half_le {a : ℂ} {ε : ℝ} (h : ‖a - 1‖ ≤ ε) (h1 : ε ≤ 1 / 2) : 1 / 2 ≤ ‖a‖ := by
  have := norm_sub_norm_le 1 a
  rw [norm_one, norm_sub_rev] at this; linarith

lemma one_inv' {a : ℂ} {ε : ℝ} (h : ‖a - 1‖ ≤ ε) (h1 : ε ≤ 1 / 2) : ‖a⁻¹ - 1‖ ≤ 2 * ε := by
  have h2 := half_le h h1
  have ha : a ≠ 0 := norm_pos_iff.1 (by linarith)
  rw [show a⁻¹ - 1 = -(a - 1) / a by field_simp; ring, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (a - 1)]

/-! ## 2. One variable -/

/-- the constant of `omit_var` -/
def Omt (K C : ℝ) : Prop := 0 < C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ K → ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g z - g 0‖ ≤ C * ‖z‖

/-- **functions that omit `0` and `1` are Lipschitz** -/
theorem omit_var (K : ℝ) : ∃ C, Omt K C := by
  obtain ⟨S, hS⟩ := Bd.schottky K
  refine ⟨4 * max S 1, by positivity, fun g hg ho h0 z hz => ?_⟩
  have h1 := Near.osc (g := g) (a := 0) (z := z) (ρ := 1 / 2) (C := max S 1) (hg.mono (ball_subset_ball (by norm_num)))
    (fun w hw => (hS g hg ho h0 w (mem_ball_zero_iff.1 hw).le).trans (le_max_left _ _)) (by rw [mem_ball_zero_iff]; linarith)
  rw [sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  ring

lemma log_one {q : ℂ → ℂ} {M m : ℝ} (hq : DifferentiableOn ℂ q (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ M) (hm : 0 < m) (hl : Real.log (M / ‖q 0‖) ≤ m)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (hs : 4 * m * ‖z‖ ≤ 1) : ‖q z / q 0 - 1‖ ≤ 8 * m * ‖z‖ := by
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hzm : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  obtain ⟨g, g1, g2⟩ := Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, h0m⟩ hq h0
  have h1 : ‖g z - g 0‖ ≤ 2 * m * ‖z‖ / (1 - ‖z‖) := by
    refine borelCaratheodory_zero (f := fun z => g z - g 0) hm (g1.sub_const _) (fun w hw => ?_) one_pos hzm (sub_self _)
    have e : ∀ w ∈ ball (0 : ℂ) 1, (g w).re = Real.log ‖q w‖ := fun w hw => by rw [← g2 w hw, norm_exp, Real.log_exp]
    show (g w - g 0).re ≤ m
    have hp := norm_pos_iff.2 (h0 w hw)
    rw [sub_re, e w hw, e 0 h0m]
    rw [Real.log_div (hp.trans_le (hM w hw)).ne' (norm_ne_zero_iff.2 (h0 0 h0m))] at hl
    linarith [Real.log_le_log hp (hM w hw)]
  have h2 : 2 * m * ‖z‖ / (1 - ‖z‖) ≤ 4 * m * ‖z‖ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hm.le (norm_nonneg z)]
  have h3 : q z / q 0 = exp (g z - g 0) := by rw [Complex.exp_sub, g2 z hzm, g2 0 h0m]
  rw [h3]
  linarith [norm_exp_sub_one_le ((h1.trans h2).trans hs)]

/-! ## 3. Balls in a normed space -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h₁ : E} {ρ : ℝ}

/-- the disk through two points of the half ball -/
lemma disk_two (hρ : 0 < ρ) {h h' : E} (hh : h ∈ closedBall h₁ (ρ / 2)) (hne : h' ≠ h) : ∃ L : ℂ → E, Differentiable ℂ L ∧ MapsTo L (ball 0 1) (ball h₁ ρ) ∧ L 0 = h ∧ L (2 * ‖h' - h‖ / ρ : ℝ) = h' := by
  have hn : 0 < ‖h' - h‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  refine ⟨fun s => h + s • ((ρ / (2 * ‖h' - h‖) : ℝ) : ℂ) • (h' - h), by fun_prop, fun s hs => ?_, by simp, ?_⟩
  · have h1 : ‖s • ((ρ / (2 * ‖h' - h‖) : ℝ) : ℂ) • (h' - h)‖ = ‖s‖ * (ρ / 2) := by
      rw [norm_smul, norm_smul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
    have h2 := mem_ball_zero_iff.1 hs
    have h3 := mem_closedBall_iff_norm.1 hh
    rw [mem_ball_iff_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [h1]; nlinarith
  · show h + _ = h'
    rw [smul_smul, ← ofReal_mul, show 2 * ‖h' - h‖ / ρ * (ρ / (2 * ‖h' - h‖)) = 1 by field_simp, ofReal_one, one_smul, add_sub_cancel]

/-- **the relative variation of a function without zeros** -/
theorem log_var (hρ : 0 < ρ) {q : E → ℂ} {M m : ℝ} (hq : DifferentiableOn ℂ q (ball h₁ ρ)) (h0 : ∀ h ∈ ball h₁ ρ, q h ≠ 0) (hM : ∀ h ∈ ball h₁ ρ, ‖q h‖ ≤ M) (hm : 0 < m) {h h' : E} (hh : h ∈ closedBall h₁ (ρ / 2)) (hl : Real.log (M / ‖q h‖) ≤ m)
    (hd : 4 * ‖h' - h‖ ≤ ρ) (hs : 8 * m * ‖h' - h‖ ≤ ρ) : ‖q h' / q h - 1‖ ≤ 16 * m * ‖h' - h‖ / ρ := by
  rcases eq_or_ne h' h with rfl | hne
  · rw [div_self (h0 _ (closedBall_subset_ball (by linarith) hh)), sub_self, norm_zero]; simp
  obtain ⟨L, L1, L2, L3, L4⟩ := disk_two hρ hh hne
  have hn : ‖((2 * ‖h' - h‖ / ρ : ℝ) : ℂ)‖ = 2 * ‖h' - h‖ / ρ := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := log_one (q := fun z => q (L z)) (M := M) (m := m) (hq.comp L1.differentiableOn L2) (fun z hz => h0 _ (L2 hz)) (fun z hz => hM _ (L2 hz)) hm (by rw [L3]; exact hl) (z := (2 * ‖h' - h‖ / ρ : ℝ))
    (by rw [hn, div_le_iff₀ hρ]; linarith) (by rw [hn, ← mul_div_assoc, div_le_one hρ]; linarith)
  rw [L3, L4, hn] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- **the variation of a function that omits `0` and `1`** -/
theorem omit_ball {K C : ℝ} (hC : Omt K C) (hρ : 0 < ρ) {Q : E → ℂ} (hQ : DifferentiableOn ℂ Q (ball h₁ ρ)) (h0 : ∀ h ∈ ball h₁ ρ, Q h ≠ 0 ∧ Q h ≠ 1) {h h' : E} (hh : h ∈ closedBall h₁ (ρ / 2)) (hK : ‖Q h‖ ≤ K)
    (hd : 8 * ‖h' - h‖ ≤ ρ) : ‖Q h' - Q h‖ ≤ 2 * C * ‖h' - h‖ / ρ := by
  rcases eq_or_ne h' h with rfl | hne
  · simp
  obtain ⟨L, L1, L2, L3, L4⟩ := disk_two hρ hh hne
  have hn : ‖((2 * ‖h' - h‖ / ρ : ℝ) : ℂ)‖ = 2 * ‖h' - h‖ / ρ := by rw [norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := hC.2 (fun z => Q (L z)) (hQ.comp L1.differentiableOn L2) (fun z hz => h0 _ (L2 hz)) (by rw [L3]; exact hK) (2 * ‖h' - h‖ / ρ : ℝ) (by rw [hn, div_le_iff₀ hρ]; linarith)
  rw [L3, L4, hn] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- **two functions without zeros and without common values**: the quotient of the value of `P` at `a` and that of `R` at `c`, compared with the points `a'`, `c'`. The points `a`, `c` are close together in terms of `m`, which bounds the logarithm of the size of the values, and so are `a'`, `c'`; the points `a`, `a'` are only close in terms of `ρ`. -/
theorem pair_var {K C : ℝ} (hK : 1 ≤ K) (hC : Omt (2 * K) C) (hρ : 0 < ρ) {P R : E → ℂ} {M m m' e e₁ e₁' η : ℝ} (hP : DifferentiableOn ℂ P (ball h₁ ρ)) (hR : DifferentiableOn ℂ R (ball h₁ ρ)) (h0 : ∀ h ∈ ball h₁ ρ, P h ≠ 0 ∧ R h ≠ 0 ∧ P h ≠ R h)
    (hM : ∀ h ∈ ball h₁ ρ, ‖R h‖ ≤ M) (hm : 1 ≤ m) (hm' : 1 ≤ m') {a c a' c' : E} (ha : a ∈ closedBall h₁ (ρ / 2)) (hc : c ∈ closedBall h₁ (ρ / 2)) (ha' : a' ∈ closedBall h₁ (ρ / 2)) (hc' : c' ∈ closedBall h₁ (ρ / 2))
    (l1 : Real.log (M / ‖R c‖) ≤ m) (l2 : Real.log (M / ‖R c'‖) ≤ m') (k1 : ‖P a‖ ≤ K * ‖R c‖) (k2 : ‖R c‖ ≤ K * ‖P a‖) (d1 : ‖a - c‖ ≤ e₁) (d2 : ‖a' - c'‖ ≤ e₁') (d3 : ‖a' - a‖ ≤ e) (s0 : 8 * e ≤ ρ)
    (s1 : 16 * m * e₁ ≤ η * ρ) (s2 : 16 * m' * e₁' ≤ η * ρ) (hη : η ≤ 1 / 4) :
    ‖P a' / R c' / (P a / R c) - 1‖ ≤ 16 * K * C * e / ρ + 4 * η := by
  have hsub : closedBall h₁ (ρ / 2) ⊆ ball h₁ ρ := closedBall_subset_ball (by linarith)
  have hCp := hC.1
  have key : ∀ {p q : E} {μ ε : ℝ}, 1 ≤ μ → 16 * μ * ε ≤ η * ρ → ‖p - q‖ ≤ ε → q ∈ closedBall h₁ (ρ / 2) → Real.log (M / ‖R q‖) ≤ μ → ‖R p / R q - 1‖ ≤ η := fun {p q μ ε} hμ h0' h1 h2 h3 => by
    have h4 : 16 * μ * ‖p - q‖ ≤ 16 * μ * ε := by gcongr
    have h5 : ‖p - q‖ ≤ μ * ‖p - q‖ := le_mul_of_one_le_left (norm_nonneg _) hμ
    have h6 : η * ρ ≤ 1 / 4 * ρ := by gcongr
    refine (log_var hρ hR (fun h hh => (h0 h hh).2.1) hM (by linarith) h2 h3 (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ hρ]; linarith
  have v1 := key hm s1 d1 hc l1
  have v2 := key hm' s2 d2 hc' l2
  have n1 := half_le v1 (by linarith)
  obtain ⟨p1, p2, -⟩ := h0 a (hsub ha)
  obtain ⟨p1', p2', -⟩ := h0 a' (hsub ha')
  have p3 := (h0 c (hsub hc)).2.1
  have p3' := (h0 c' (hsub hc')).2.1
  have hc0 := norm_pos_iff.2 p3
  have hra := norm_pos_iff.2 p2
  have hpa := norm_pos_iff.2 p1
  rw [norm_div, le_div_iff₀ hc0] at n1
  have n2 : ‖R a‖ ≤ 2 * ‖R c‖ := by
    have := norm_add_le (R a / R c - 1) 1
    rw [sub_add_cancel, norm_one, norm_div, div_le_iff₀ hc0] at this
    nlinarith
  -- the quotient
  have q1 : ‖P a / R a‖ ≤ 2 * K := by
    rw [norm_div, div_le_iff₀ hra]; nlinarith
  have q2 : 1 ≤ 2 * K * ‖P a / R a‖ := by
    rw [norm_div, ← mul_div_assoc, le_div_iff₀ hra]; nlinarith
  have q3 := omit_ball hC hρ (Q := fun h => P h / R h) (by simp only [div_eq_mul_inv]; exact hP.fun_mul (hR.fun_inv fun h hh => (h0 h hh).2.1)) (fun h hh => ⟨div_ne_zero (h0 h hh).1 (h0 h hh).2.1, fun h1 => (h0 h hh).2.2 ((div_eq_one_iff_eq (h0 h hh).2.1).1 h1)⟩) ha q1 (h' := a') (by linarith)
  have q0 : P a / R a ≠ 0 := div_ne_zero p1 p2
  have q4 : ‖P a' / R a' / (P a / R a) - 1‖ ≤ 4 * K * C * e / ρ := by
    have e0 : 0 ≤ e := (norm_nonneg _).trans d3
    rw [div_sub_one q0, norm_div, div_le_iff₀ (norm_pos_iff.2 q0)]
    have q5 : 2 * C * ‖a' - a‖ / ρ ≤ 2 * C * e / ρ := by gcongr
    calc _ ≤ 2 * C * e / ρ := q3.trans q5
      _ = 2 * C * e / ρ * 1 := (mul_one _).symm
      _ ≤ 2 * C * e / ρ * (2 * K * ‖P a / R a‖) := by gcongr
      _ = _ := by ring
  have r1 := one_mul' q4 v2 (by linarith)
  have r2 := one_mul' r1 (one_inv' v1 (by linarith)) (by linarith)
  have er : P a' / R a' / (P a / R a) * (R a' / R c') * (R a / R c)⁻¹ = P a' / R c' / (P a / R c) := by field_simp
  rw [er] at r2
  refine r2.trans (le_of_eq ?_)
  ring

end MLC.Ar

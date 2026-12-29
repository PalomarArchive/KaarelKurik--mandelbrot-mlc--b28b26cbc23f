module

public import MLC.SmE
public import MLC.ArJ

@[expose] public section

/-! # Tuning maps are quasisymmetric, I: the gauge

* `Gg A ρ = max (ρ ^ (1/A)) (ρ ^ A)`: the gauge of a quasisymmetric map; `Gg.comp`: composition;
* `omit_gg`: **a holomorphic function on the disk that omits `0` and `1` satisfies `|g(z)| ≤ K Gg 5 |g(0)|` for `|z| ≤ 1/2`** (Schottky and Harnack);
* `Qs P P'`: the correspondence between the parameters of two curves with the same classes is quasisymmetric near `0`; `Qs.trans`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly

/-! ## 1. The gauge -/

/-- the gauge `max (ρ ^ (1/A)) (ρ ^ A)` -/
def Gg (A ρ : ℝ) : ℝ := max (ρ ^ A⁻¹) (ρ ^ A)

variable {A A' K ρ σ : ℝ}

lemma gg_nonneg (h : 0 ≤ ρ) : 0 ≤ Gg A ρ := (Real.rpow_nonneg h _).trans (le_max_left _ _)

lemma gg_mono (hA : 1 ≤ A) (h : 0 ≤ ρ) (h1 : ρ ≤ σ) : Gg A ρ ≤ Gg A σ :=
  max_le_max (Real.rpow_le_rpow h h1 (by positivity)) (Real.rpow_le_rpow h h1 (by positivity))

/-- small arguments -/
lemma gg_small (hA : 1 ≤ A) (h : 0 ≤ ρ) (h1 : ρ ≤ 1) : Gg A ρ = ρ ^ A⁻¹ :=
  max_eq_left (Real.rpow_le_rpow_of_exponent_ge' h h1 (by positivity) ((inv_le_one_of_one_le₀ hA).trans hA))

/-- large arguments -/
lemma gg_large (hA : 1 ≤ A) (h1 : 1 ≤ ρ) : Gg A ρ = ρ ^ A :=
  max_eq_right (Real.rpow_le_rpow_of_exponent_le h1 ((inv_le_one_of_one_le₀ hA).trans hA))

lemma gg_mul (hA : 1 ≤ A) (hK : 1 ≤ K) (h : 0 ≤ ρ) : Gg A (K * ρ) ≤ K ^ A * Gg A ρ := by
  have hK0 : 0 ≤ K := by linarith
  refine max_le ?_ ?_
  · rw [Real.mul_rpow hK0 h]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hK ((inv_le_one_of_one_le₀ hA).trans hA)) (le_max_left _ _) (Real.rpow_nonneg h _) (Real.rpow_nonneg hK0 _)
  · rw [Real.mul_rpow hK0 h]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg hK0 _)

lemma gg_gg (hA : 1 ≤ A) (hA' : 1 ≤ A') (h : 0 ≤ ρ) : Gg A' (Gg A ρ) = Gg (A * A') ρ := by
  have hAA : 1 ≤ A * A' := one_le_mul_of_one_le_of_one_le hA hA'
  rcases le_total ρ 1 with h1 | h1
  · rw [gg_small hA h h1, gg_small hA' (Real.rpow_nonneg h _) (Real.rpow_le_one h h1 (by positivity)), gg_small hAA h h1, ← Real.rpow_mul h, mul_inv]
  · rw [gg_large hA h1, gg_large hA' (Real.one_le_rpow h1 (by positivity)), gg_large hAA h1, ← Real.rpow_mul h]

/-- **composition** -/
lemma gg_comp {K' τ υ : ℝ} (hA : 1 ≤ A) (hA' : 1 ≤ A') (hK : 1 ≤ K) (hK' : 1 ≤ K') (h : 0 ≤ ρ) (hσ : 0 ≤ σ) (h1 : σ ≤ K * Gg A ρ) (h2 : τ ≤ K' * Gg A' σ * υ) (hυ : 0 ≤ υ) : τ ≤ K' * K ^ A' * Gg (A * A') ρ * υ := by
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ hυ)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc Gg A' σ ≤ Gg A' (K * Gg A ρ) := gg_mono hA' hσ h1
    _ ≤ K ^ A' * Gg A' (Gg A ρ) := gg_mul hA' hK (gg_nonneg h)
    _ = _ := by rw [gg_gg hA hA' h]

/-! ## 2. Functions that omit `0` and `1` -/

/-- the constant of `omit_gg` -/
def Ogg (K : ℝ) : Prop := 1 ≤ K ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ K * Gg 5 ‖g 0‖

/-- Harnack's inequality for `log (B / |q|)` -/
lemma log_har {q : ℂ → ℂ} {B : ℝ} (hq : DifferentiableOn ℂ q (ball 0 1)) (h0 : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) (hB : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ < B) {z : ℂ} (hz : ‖z‖ ≤ 2 / 3) :
    Real.log (B / ‖q 0‖) ≤ 5 * Real.log (B / ‖q z‖) ∧ Real.log (B / ‖q z‖) ≤ 5 * Real.log (B / ‖q 0‖) := by
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hzm : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have hB0 : 0 < B := (norm_nonneg _).trans_lt (hB 0 h0m)
  obtain ⟨g, g1, g2⟩ := Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, h0m⟩ hq h0
  have e : ∀ w ∈ ball (0 : ℂ) 1, ((Real.log B : ℂ) - g w).re = Real.log (B / ‖q w‖) := fun w hw => by
    rw [sub_re, ofReal_re, ← g2 w hw, norm_exp, Real.log_div hB0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hp : ∀ w ∈ ball (0 : ℂ) 1, 0 < ((Real.log B : ℂ) - g w).re := fun w hw => by
    rw [e w hw]; exact Real.log_pos ((one_lt_div (norm_pos_iff.2 (h0 w hw))).2 (hB w hw))
  obtain ⟨h1, h2⟩ := Vertex.harnack (h := fun w => (Real.log B : ℂ) - g w) (g1.const_sub _) hp (by linarith : ‖z‖ < 1)
  have p0 := hp 0 h0m
  have pz := hp z hzm
  rw [e 0 h0m] at h1 h2 p0
  rw [e z hzm] at h1 h2 pz
  constructor <;> nlinarith

theorem omit_gg : ∃ K, Ogg K := by
  obtain ⟨S, hS1, hS⟩ := Slod.schottky_disk Bd.schottky 1 (ρ := 3 / 4) (by norm_num)
  set B := S + 1 with hB
  have hB0 : 1 ≤ B := by linarith
  -- one estimate for functions with `|g(0)| ≤ 1`
  have key : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 → ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      Real.log (B / ‖g 0‖) ≤ 5 * Real.log (B / ‖g z‖) ∧ Real.log (B / ‖g z‖) ≤ 5 * Real.log (B / ‖g 0‖) := fun g hg ho h0 z hz => by
    have hm : ∀ w ∈ ball (0 : ℂ) 1, ‖((3 / 4 : ℝ) : ℂ) * w‖ ≤ 3 / 4 := fun w hw => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      have := mem_ball_zero_iff.1 hw; linarith
    have hm' : MapsTo (fun w : ℂ => ((3 / 4 : ℝ) : ℂ) * w) (ball 0 1) (ball 0 1) := fun w hw => by
      rw [mem_ball_zero_iff]; linarith [hm w hw]
    have h1 := log_har (q := fun w => g (((3 / 4 : ℝ) : ℂ) * w)) (B := B) (hg.comp (by fun_prop) hm') (fun w hw => (ho _ (hm' hw)).1) (fun w hw => (hS g hg ho h0 _ (hm w hw)).trans_lt (by linarith)) (z := ((4 / 3 : ℝ) : ℂ) * z)
      (by rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]; linarith)
    simp only [mul_zero, ← mul_assoc, ← ofReal_mul] at h1
    norm_num at h1 ⊢; exact h1
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  refine ⟨B ^ (4 : ℝ), Real.one_le_rpow hB0 (by norm_num), fun g hg ho z hz => ?_⟩
  have hzm : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
  have p0 := norm_pos_iff.2 (ho 0 h0m).1
  have pz := norm_pos_iff.2 (ho z hzm).1
  have hBp : 0 < B := by linarith
  have hBl : 0 ≤ Real.log B := Real.log_nonneg hB0
  have hpos : 0 < B ^ (4 : ℝ) * Gg 5 ‖g 0‖ := mul_pos (Real.rpow_pos_of_pos hBp _) (lt_max_of_lt_left (Real.rpow_pos_of_pos p0 _))
  rw [← Real.log_le_log_iff pz hpos]
  rcases le_total ‖g 0‖ 1 with h1 | h1
  · rw [gg_small (by norm_num) p0.le h1, Real.log_mul (Real.rpow_pos_of_pos hBp _).ne' (Real.rpow_pos_of_pos p0 _).ne', Real.log_rpow hBp, Real.log_rpow p0]
    have := (key g hg ho h1 z hz).1
    rw [Real.log_div hBp.ne' p0.ne', Real.log_div hBp.ne' pz.ne'] at this
    linarith
  · rw [gg_large (by norm_num) h1, Real.log_mul (Real.rpow_pos_of_pos hBp _).ne' (Real.rpow_pos_of_pos p0 _).ne', Real.log_rpow hBp, Real.log_rpow p0]
    have := (key (fun w => (g w)⁻¹) (hg.fun_inv fun w hw => (ho w hw).1) (fun w hw => ⟨inv_ne_zero (ho w hw).1, fun h => (ho w hw).2 (inv_eq_one.1 h)⟩) (by simpa using inv_le_one_of_one_le₀ h1) z hz).2
    simp only [norm_inv, div_inv_eq_mul] at this
    rw [Real.log_mul hBp.ne' p0.ne', Real.log_mul hBp.ne' pz.ne'] at this
    linarith

/-- on other disks -/
lemma Ogg.disk (hK : Ogg K) {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ} {a : ℂ} (hg : DifferentiableOn ℂ g (ball a R)) (ho : ∀ z ∈ ball a R, g z ≠ 0 ∧ g z ≠ 1) {z : ℂ} (hz : ‖z - a‖ ≤ R / 2) : ‖g z‖ ≤ K * Gg 5 ‖g a‖ := by
  have hm : MapsTo (fun w : ℂ => a + R * w) (ball 0 1) (ball a R) := fun w hw => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hw)
  have hR0 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have := hK.2 (fun w => g (a + R * w)) (hg.comp (by fun_prop) hm) (fun w hw => ho _ (hm hw)) ((z - a) / R) (by
    rw [norm_div, norm_real, Real.norm_of_nonneg hR.le, div_le_iff₀ hR]; linarith)
  simpa only [mul_div_cancel₀ _ hR0, add_sub_cancel, mul_zero, add_zero] using this

/-- **three points that move holomorphically without collisions** -/
theorem Ogg.three (hK : Ogg K) {R : ℝ} (hR : 0 < R) {a z : ℂ} (hz : ‖z - a‖ ≤ R / 2) {p q r : ℂ → ℂ} (hp : DifferentiableOn ℂ p (ball a R)) (hq : DifferentiableOn ℂ q (ball a R)) (hr : DifferentiableOn ℂ r (ball a R))
    (h : ∀ u ∈ ball a R, p u ≠ q u ∧ p u ≠ r u ∧ q u ≠ r u) : ‖p z - q z‖ ≤ K * Gg 5 (‖p a - q a‖ / ‖p a - r a‖) * ‖p z - r z‖ := by
  have hzm : z ∈ ball a R := by rw [mem_ball_iff_norm]; linarith
  have h1 := hK.disk hR (g := fun u => (p u - q u) / (p u - r u)) (by
    simp only [div_eq_mul_inv]
    exact (hp.sub hq).fun_mul ((hp.sub hr).fun_inv fun u hu => sub_ne_zero.2 (h u hu).2.1)) (fun u hu => ⟨div_ne_zero (sub_ne_zero.2 (h u hu).1) (sub_ne_zero.2 (h u hu).2.1), fun e => (h u hu).2.2 (by
      have := (div_eq_one_iff_eq (sub_ne_zero.2 (h u hu).2.1)).1 e
      exact sub_right_injective this)⟩) hz
  rw [norm_div, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 (h z hzm).2.1))] at h1
  exact h1

/-! ## 3. The relation -/

/-- **quasisymmetric correspondence**: `P t x`: the point `t` of a curve has the class `x`. Three parameters of the first curve and three of the second, near `0`, with the same three classes. -/
def Qs (P P' : ℂ → M → Prop) : Prop := ∃ K A : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ ∃ W ∈ 𝓝 (0 : ℂ), ∀ (x : Fin 3 → M) (s s' : Fin 3 → ℂ), (∀ i, x i ∈ Idx ∧ s i ∈ W ∧ s' i ∈ W ∧ P (s i) (x i) ∧ P' (s' i) (x i)) → s 0 ≠ s 2 →
  ‖s' 0 - s' 1‖ ≤ K * Gg A (‖s 0 - s 1‖ / ‖s 0 - s 2‖) * ‖s' 0 - s' 2‖

/-- the curve is near the class `y₀` near `0`, meets all classes near `y₀`, and each only once -/
structure Mk (y₀ : M) (P : ℂ → M → Prop) : Prop where
  near : ∀ V ∈ 𝓝 y₀, ∀ᶠ t in 𝓝 (0 : ℂ), ∀ x, P t x → x ∈ V
  hit : ∀ W ∈ 𝓝 (0 : ℂ), ∀ᶠ x in 𝓝 y₀, x ∈ Idx → ∃ t ∈ W, P t x
  uniq : ∃ W ∈ 𝓝 (0 : ℂ), ∀ t ∈ W, ∀ t' ∈ W, ∀ x x', x ∈ Idx → P t x → P t' x' → (t = t' ↔ x = x')

variable {y₀ : M} {P P' P'' : ℂ → M → Prop}

theorem Qs.trans (h : Qs P P') (h' : Qs P' P'') (m : Mk y₀ P) (m' : Mk y₀ P') : Qs P P'' := by
  obtain ⟨K, A, hK, hA, W, hW, H⟩ := h
  obtain ⟨K', A', hK', hA', W', hW', H'⟩ := h'
  obtain ⟨W₁, hW₁, u1⟩ := m.uniq
  obtain ⟨W₂, hW₂, u2⟩ := m'.uniq
  have h1 := m.near _ (m'.hit _ (inter_mem (inter_mem hW hW') hW₂))
  refine ⟨K' * K ^ A', A * A', one_le_mul_of_one_le_of_one_le hK' (Real.one_le_rpow hK (by positivity)), one_le_mul_of_one_le_of_one_le hA hA', _, inter_mem (inter_mem (inter_mem hW hW') hW₁) h1, fun x s s' hs hne => ?_⟩
  choose r hr hrP using fun i => (hs i).2.1.2 (x i) (hs i).2.2.2.1 (hs i).1
  have e : r 0 ≠ r 2 := fun h => hne ((u1 _ (hs 0).2.1.1.2 _ (hs 2).2.1.1.2 _ _ (hs 0).1 (hs 0).2.2.2.1 (hs 2).2.2.2.1).2 ((u2 _ (hr 0).2 _ (hr 2).2 _ _ (hs 0).1 (hrP 0) (hrP 2)).1 h))
  have a1 := H x s r (fun i => ⟨(hs i).1, (hs i).2.1.1.1.1, (hr i).1.1, (hs i).2.2.2.1, hrP i⟩) hne
  have a2 := H' x r s' (fun i => ⟨(hs i).1, (hr i).1.2, (hs i).2.2.1.1.1.2, hrP i, (hs i).2.2.2.2⟩) e
  have he : 0 < ‖r 0 - r 2‖ := norm_pos_iff.2 (sub_ne_zero.2 e)
  exact gg_comp hA hA' hK hK' (by positivity) (by positivity) ((div_le_iff₀ he).2 a1) a2 (norm_nonneg _)

lemma Mk.congr (m : Mk y₀ P) (h : ∀ᶠ t in 𝓝 0, ∀ x, P t x ↔ P' t x) : Mk y₀ P' where
  near V hV := by filter_upwards [m.near V hV, h] with t a b x hx using a x ((b x).2 hx)
  hit W hW := by
    filter_upwards [m.hit _ (inter_mem hW h)] with x hx hi
    obtain ⟨t, ht, htx⟩ := hx hi
    exact ⟨t, ht.1, (ht.2 x).1 htx⟩
  uniq := by
    obtain ⟨W, hW, u⟩ := m.uniq
    exact ⟨_, inter_mem hW h, fun t ht t' ht' x x' hx a b => u t ht.1 t' ht'.1 x x' hx ((ht.2 x).2 a) ((ht'.2 x').2 b)⟩

lemma Qs.congr_right (q : Qs P P') (h : ∀ᶠ t in 𝓝 0, ∀ x, P' t x ↔ P'' t x) : Qs P P'' := by
  obtain ⟨K, A, hK, hA, W, hW, H⟩ := q
  exact ⟨K, A, hK, hA, _, inter_mem hW h, fun x s s' hs hne => H x s s' (fun i => ⟨(hs i).1, (hs i).2.1.1, (hs i).2.2.1.1, (hs i).2.2.2.1, ((hs i).2.2.1.2 _).2 (hs i).2.2.2.2⟩) hne⟩

lemma Qs.congr_left (q : Qs P' P) (h : ∀ᶠ t in 𝓝 0, ∀ x, P' t x ↔ P'' t x) : Qs P'' P := by
  obtain ⟨K, A, hK, hA, W, hW, H⟩ := q
  exact ⟨K, A, hK, hA, _, inter_mem hW h, fun x s s' hs hne => H x s s' (fun i => ⟨(hs i).1, (hs i).2.1.1, (hs i).2.2.1.1, ((hs i).2.1.2 _).2 (hs i).2.2.2.1, (hs i).2.2.2.2⟩) hne⟩

end MLC.Ar

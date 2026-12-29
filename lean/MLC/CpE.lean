module

public import MLC.CpD

@[expose] public section

/-! # Ratios of the distances along the orbits of a tuning map

`T` is a map of a set `X`, and `z k w` is the position of the point `w` in the `k`-th copy, seen from the common point of the copies: `z (k + 1) w = z k (T w)`. In univalent coordinates `ψ k` with derivatives `D k` at `0` the points of the `k`-th copy have positions `t k → s`.

* `ps_near`: then `z k w / D k` is in the end near `s`, up to `C ‖s‖ ^ 2`;
* `der_ratio`: the ratios `D (k + 1) / D k` converge to a number `μ ≠ 0`, because the point `T w` of the `k`-th copy is the point `w` of the `k + 1`-st, and the errors are small near the common point;
* **`pos_ratio`: the ratios `z (k + 1) w / z k w` converge to `μ`**, for each `w`.

No derivative of the renormalization operator is used. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar

/-! ## 1. Relative errors -/

lemma rel_mul {a b p q : ℂ} {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (ha : ‖a - p‖ ≤ ε * ‖p‖) (hb : ‖b - q‖ ≤ ε * ‖q‖) : ‖a * b - p * q‖ ≤ 3 * ε * ‖p * q‖ := by
  have e : a * b - p * q = (a - p) * (b - q) + (a - p) * q + p * (b - q) := by ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul]
  have h2 := mul_le_mul ha hb (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right ha (norm_nonneg q)
  have h4 := mul_le_mul_of_nonneg_left hb (norm_nonneg p)
  have h5 : ε * ‖p‖ * (ε * ‖q‖) ≤ ε * (‖p‖ * ‖q‖) := by
    have : 0 ≤ ‖p‖ * ‖q‖ := by positivity
    nlinarith [mul_nonneg h0 this]
  linarith

lemma rel_div {a b p q : ℂ} {ε : ℝ} (h1 : ε ≤ 1 / 2) (hq : q ≠ 0) (ha : ‖a - p‖ ≤ ε * ‖p‖) (hb : ‖b - q‖ ≤ ε * ‖q‖) : ‖a / b - p / q‖ ≤ 4 * ε * ‖p / q‖ := by
  have hq' := norm_pos_iff.2 hq
  have h2 : ‖q‖ / 2 ≤ ‖b‖ := by
    have := norm_sub_norm_le q b
    rw [norm_sub_rev] at this
    nlinarith
  have hb' : 0 < ‖b‖ := by linarith
  have hb0 : b ≠ 0 := norm_pos_iff.1 hb'
  have e : a / b - p / q = ((a - p) * q - p * (b - q)) / (b * q) := by field_simp; ring
  rw [e, norm_div, norm_mul, div_le_iff₀ (by positivity), norm_div]
  have h3 := mul_le_mul_of_nonneg_right ha (norm_nonneg q)
  have h4 := mul_le_mul_of_nonneg_left hb (norm_nonneg p)
  have h5 := norm_sub_le ((a - p) * q) (p * (b - q))
  rw [norm_mul, norm_mul] at h5
  have h6 : 4 * ε * (‖p‖ / ‖q‖) * (‖b‖ * ‖q‖) = 4 * ε * ‖p‖ * ‖b‖ := by field_simp
  rw [h6]
  have h7 : 0 ≤ ε * ‖p‖ := (norm_nonneg _).trans ha
  nlinarith [mul_le_mul_of_nonneg_left h2 h7]

/-! ## 2. Positions -/

section
variable {X : Type*} {T : X → X} {x : ℂ} {ψ : ℕ → ℂ → ℂ} {D : ℕ → ℂ} {z : ℕ → X → ℂ} {κ C : ℝ}

/-- the point `w` has positions in the coordinate disks with the limit `s ≠ 0` -/
def Ps {X : Type*} (x : ℂ) (ψ : ℕ → ℂ → ℂ) (z : ℕ → X → ℂ) (κ : ℝ) (s : ℂ) (w : X) : Prop :=
  s ≠ 0 ∧ ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 s) ∧ ∀ᶠ k in atTop, t k ∈ ball (0 : ℂ) κ ∧ ψ k (t k) - x = z k w

variable (hψ : ∀ᶠ k in atTop, D k ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) κ, ‖ψ k t - x - D k * t‖ ≤ C * ‖D k‖ * ‖t‖ ^ 2)
include hψ

lemma ps_near {s : ℂ} {w : X} (h : Ps x ψ z κ s w) {ε : ℝ} (hε : 0 < ε) (hs : C * ‖s‖ ≤ ε / 2) : ∀ᶠ k in atTop, ‖z k w / D k - s‖ ≤ ε * ‖s‖ := by
  obtain ⟨h0, t, h1, h2⟩ := h
  have h0' := norm_pos_iff.2 h0
  have h3 : Tendsto (fun k => C * ‖t k‖ ^ 2 + ‖t k - s‖) atTop (𝓝 (C * ‖s‖ ^ 2 + ‖s - s‖)) := ((h1.norm.pow 2).const_mul C).add (h1.sub_const s).norm
  rw [sub_self, norm_zero, add_zero] at h3
  have h4 : C * ‖s‖ ^ 2 < ε * ‖s‖ := by nlinarith
  filter_upwards [hψ, h2, h3.eventually_lt_const h4] with k ⟨k1, k2⟩ ⟨k3, k4⟩ k5
  have h5 := k2 _ k3
  have hD := norm_pos_iff.2 k1
  have h6 : ‖z k w / D k - t k‖ ≤ C * ‖t k‖ ^ 2 := by
    rw [← k4, show (ψ k (t k) - x) / D k - t k = (ψ k (t k) - x - D k * t k) / D k by field_simp, norm_div, div_le_iff₀ hD]
    linarith
  linarith [norm_sub_le_norm_sub_add_norm_sub (z k w / D k) (t k) s]

variable (hz : ∀ k w, z (k + 1) w = z k (T w))
include hz

omit hψ in
lemma pos_iter (k j : ℕ) (w : X) : z (k + j) w = z k (T^[j] w) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, hz, ih, iterate_succ_apply]

/-- **the ratios of the derivatives converge** -/
theorem der_ratio {w : X} {s : ℕ → ℂ} (hw : ∀ j, Ps x ψ z κ (s j) (T^[j] w)) (hs : Tendsto s atTop (𝓝 0)) : ∃ μ : ℂ, μ ≠ 0 ∧ Tendsto (fun k => D (k + 1) / D k) atTop (𝓝 μ) := by
  refine ap_lim fun ε hε => ?_
  set η := min (1 / 2) (ε / 4) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hη2 : 4 * η ≤ ε := by linarith [min_le_right (1 / 2) (ε / 4)]
  have h1 : Tendsto (fun j => C * ‖s j‖) atTop (𝓝 0) := by simpa using hs.norm.const_mul C
  have h2 := h1.eventually_lt_const (half_pos hη0)
  obtain ⟨j, j1, j2⟩ := (h2.and ((tendsto_add_atTop_nat 1).eventually h2)).exists
  have h3 := ps_near hψ (hw j) hη0 j1.le
  have h4 := ps_near hψ (hw (j + 1)) hη0 j2.le
  refine ⟨s (j + 1) / s j, div_ne_zero (hw _).1 (hw _).1, ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h3, h4, hψ, (tendsto_add_atTop_nat 1).eventually hψ] with k k1 k2 k3 k4
  have e : z (k + 1) (T^[j] w) = z k (T^[j + 1] w) := by rw [hz, iterate_succ_apply']
  have h5 := rel_div hη1 (hw j).1 k2 k1
  -- the position does not vanish
  have h6 : z k (T^[j + 1] w) ≠ 0 := fun h => by
    rw [h, zero_div, zero_sub, norm_neg] at k2
    have := norm_pos_iff.2 (hw (j + 1)).1
    nlinarith
  rw [e] at h5
  have e2 : z k (T^[j + 1] w) / D k / (z k (T^[j + 1] w) / D (k + 1)) = D (k + 1) / D k := by
    have := k3.1; have := k4.1; field_simp
  rw [e2] at h5
  exact h5.trans (mul_le_mul_of_nonneg_right hη2 (norm_nonneg _))

/-- **the ratios of the positions converge** to the limit of the ratios of the derivatives -/
theorem pos_ratio {μ : ℂ} (hμ : μ ≠ 0) (hD : Tendsto (fun k => D (k + 1) / D k) atTop (𝓝 μ)) {w : X} {s : ℕ → ℂ} (hw : ∀ᶠ j in atTop, Ps x ψ z κ (s j) (T^[j] w)) (hs : Tendsto s atTop (𝓝 0)) :
    ∃ Z : ℂ, Z ≠ 0 ∧ Tendsto (fun k => z k w / D k) atTop (𝓝 Z) ∧ Tendsto (fun k => z (k + 1) w / z k w) atTop (𝓝 μ) := by
  have hD0 : ∀ᶠ k in atTop, D k ≠ 0 := hψ.mono fun k hk => hk.1
  have hDj : ∀ j : ℕ, Tendsto (fun k => D k / D (k + j)) atTop (𝓝 (μ⁻¹ ^ j)) := fun j => by
    induction j with
    | zero => exact tendsto_const_nhds.congr' (hD0.mono fun k hk => by simp [hk])
    | succ j ih =>
      rw [pow_succ]
      refine (ih.mul ((hD.comp (tendsto_add_atTop_nat j)).inv₀ hμ)).congr' ?_
      filter_upwards [(tendsto_add_atTop_nat j).eventually hD0] with k hk
      simp only [comp_apply, inv_div]
      rw [div_mul_div_cancel₀ hk, Nat.add_assoc]
  obtain ⟨Z, hZ, hl⟩ : ∃ Z : ℂ, Z ≠ 0 ∧ Tendsto (fun k => z k w / D k) atTop (𝓝 Z) := by
    refine ap_lim fun ε hε => ?_
    set η := min 1 (ε / 3) with hη
    have hη0 : 0 < η := lt_min one_pos (by positivity)
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : 3 * η ≤ ε := by linarith [min_le_right 1 (ε / 3)]
    have h1 : Tendsto (fun j => C * ‖s j‖) atTop (𝓝 0) := by simpa using hs.norm.const_mul C
    obtain ⟨j, j1, j2⟩ := (hw.and (h1.eventually_lt_const (half_pos hη0))).exists
    have hν : μ⁻¹ ^ j ≠ 0 := pow_ne_zero _ (inv_ne_zero hμ)
    refine ⟨s j * μ⁻¹ ^ j, mul_ne_zero j1.1 hν, ?_⟩
    have h3 : ∀ᶠ k in atTop, ‖z (k + j) w / D (k + j) - s j * μ⁻¹ ^ j‖ ≤ ε * ‖s j * μ⁻¹ ^ j‖ := by
      filter_upwards [ps_near hψ j1 hη0 j2.le, Metric.tendsto_nhds.1 (hDj j) (η * ‖μ⁻¹ ^ j‖) (mul_pos hη0 (norm_pos_iff.2 hν)), hD0] with k k1 k2 k3
      rw [dist_eq_norm] at k2
      have h4 := rel_mul hη0.le hη1 k1 k2.le
      rw [div_mul_div_cancel₀ k3, ← pos_iter hz] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right hη2 (norm_nonneg _))
    obtain ⟨n, hn⟩ := eventually_atTop.1 h3
    filter_upwards [eventually_ge_atTop (n + j)] with k hk
    have := hn (k - j) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  refine ⟨Z, hZ, hl, ?_⟩
  have h1 := ((hl.comp (tendsto_add_atTop_nat 1)).div hl hZ).mul hD
  rw [div_self hZ, one_mul] at h1
  refine h1.congr' ?_
  filter_upwards [hD0, (tendsto_add_atTop_nat 1).eventually hD0, hl.eventually_ne hZ] with k k1 k2 k3
  have k4 : z k w ≠ 0 := fun h => k3 (by rw [h, zero_div])
  simp only [comp_apply, Pi.div_apply]
  field_simp

end

end MLC.Ar

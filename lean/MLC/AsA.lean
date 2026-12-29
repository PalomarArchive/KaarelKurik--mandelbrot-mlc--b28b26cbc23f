module

public import MLC.YzY

@[expose] public section

/-! # Area of the inner part of a quasiconformal ring with multiplicity

`area_step`: `Z : V → ℂ` is locally metrically quasiconformal over the ring `O ∖ K`, with at most `N` points in a fiber, and has no values in `O` on `∂V`. Then `|Z⁻¹(K)| ≤ D N |Z⁻¹(O ∖ K)|`, where `D` depends only on the constant `H` and on `O`, `K`.
`K` is any compact subset of the open set `O`; it can have many components.

Proof: `u = g ∘ Z` with a cutoff `g`; `|u(x + iy)| ≤ a(x), b(y)`, the integrals of `|∇u|` over the two lines through the point, so `∫ u² ≤ ∫ a ∫ b = (∫ |∇u|)²`, and Cauchy-Schwarz (`area_lines`). -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal NNReal

namespace MLC.Yoc
open MLC.Gehr

/-- a function that vanishes at the end of a segment is at most the integral of its derivative -/
lemma le_line {R : ℝ} {w v : ℝ → ℝ} (h0 : w (-R) = 0) (hac : AbsolutelyContinuousOnInterval w (-R) R) (hd : ∀ᵐ y, |deriv w y| ≤ v y) {y : ℝ} (hy : y ∈ Icc (-R) R) :
    ENNReal.ofReal |w y| ≤ ∫⁻ y, ENNReal.ofReal (v y) := by
  have h1 := hac.mono (c := -R) (d := y) (by rw [uIcc_of_le hy.1, uIcc_of_le (hy.1.trans hy.2)]; exact Icc_subset_Icc_right hy.2)
  have h2 := h1.integral_deriv_eq_sub
  rw [h0, sub_zero] at h2
  rw [← h2, ← Real.norm_eq_abs, ofReal_norm_eq_enorm, intervalIntegral.integral_of_le hy.1]
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono' Measure.restrict_le_self le_rfl).trans (lintegral_mono_ae ?_))
  filter_upwards [hd] with t ht
  rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal ht

lemma lint_lines' {g : ℂ → ℝ≥0∞} (hg : Measurable g) : ∫⁻ z, g z = ∫⁻ y : ℝ, ∫⁻ x : ℝ, g (x + y * I) := by
  rw [lint_lines hg]
  exact lintegral_lintegral_swap (hg.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I)).aemeasurable

/-- Cauchy-Schwarz for a function supported in `A` -/
lemma cs_supp {v : ℂ → ℝ} (hv : Measurable v) {A : Set ℂ} (hA : MeasurableSet A) (hvA : ∀ z ∉ A, v z = 0) {E : ℝ≥0∞} (hE : ∫⁻ z, ENNReal.ofReal (v z ^ 2) ≤ E) (hv0 : ∀ z, 0 ≤ v z) :
    (∫⁻ z, ENNReal.ofReal (v z)) ^ 2 ≤ E * volume A := by
  have h1 : ∫⁻ z, ENNReal.ofReal (v z) = ∫⁻ z, ENNReal.ofReal (v z) * A.indicator 1 z := lintegral_congr fun z => by
    by_cases hz : z ∈ A
    · simp [hz]
    · simp [hvA z hz]
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hv.ennreal_ofReal.aemeasurable (show AEMeasurable (A.indicator (1 : ℂ → ℝ≥0∞)) volume from (measurable_one.indicator hA).aemeasurable)
  have e1 : ∫⁻ z, ENNReal.ofReal (v z) ^ (2 : ℝ) = ∫⁻ z, ENNReal.ofReal (v z ^ 2) := lintegral_congr fun z => by rw [ENNReal.rpow_two, ENNReal.ofReal_pow (hv0 z)]
  have e2 : ∫⁻ z, (A.indicator (1 : ℂ → ℝ≥0∞) z) ^ (2 : ℝ) = volume A := by
    rw [← lintegral_indicator_one hA]
    exact lintegral_congr fun z => by by_cases hz : z ∈ A <;> simp [hz]
  simp only [Pi.mul_apply] at h2
  rw [e1, e2, ← h1] at h2
  have hs : ∀ t : ℝ≥0∞, (t ^ (1 / 2 : ℝ)) ^ 2 = t := fun t => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc _ ≤ ((∫⁻ z, ENNReal.ofReal (v z ^ 2)) ^ (1 / 2 : ℝ) * volume A ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ z, ENNReal.ofReal (v z ^ 2)) * volume A := by rw [mul_pow, hs, hs]
    _ ≤ _ := by gcongr

/-- **area by lines** -/
theorem area_lines {R : ℝ} {u v v' : ℂ → ℝ} (hu : Continuous u) (hu0 : ∀ z, R ≤ ‖z‖ → u z = 0) (hv : Measurable v) (hv' : Measurable v') (h0 : ∀ z, 0 ≤ v z) (h0' : ∀ z, 0 ≤ v' z)
    (hac : ∀ᵐ x : ℝ, AbsolutelyContinuousOnInterval (fun y : ℝ => u (x + y * I)) (-R) R) (hd : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, |deriv (fun y : ℝ => u (x + y * I)) y| ≤ v (x + y * I))
    (hac' : ∀ᵐ y : ℝ, AbsolutelyContinuousOnInterval (fun x : ℝ => u (x + y * I)) (-R) R) (hd' : ∀ᵐ y : ℝ, ∀ᵐ x : ℝ, |deriv (fun x : ℝ => u (x + y * I)) x| ≤ v' (x + y * I))
    {A : Set ℂ} (hA : MeasurableSet A) (hvA : ∀ z ∉ A, v z = 0) (hvA' : ∀ z ∉ A, v' z = 0) {E : ℝ≥0∞} (hE : ∫⁻ z, ENNReal.ofReal (v z ^ 2) ≤ E) (hE' : ∫⁻ z, ENNReal.ofReal (v' z ^ 2) ≤ E) :
    ∫⁻ z, ENNReal.ofReal (u z ^ 2) ≤ E * volume A := by
  set a : ℝ → ℝ≥0∞ := fun x => ∫⁻ y : ℝ, ENNReal.ofReal (v (x + y * I)) with ha
  set b' : ℝ → ℝ≥0∞ := fun y => ∫⁻ x : ℝ, ENNReal.ofReal (v' (x + y * I)) with hb
  have ham : Measurable a := Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => ENNReal.ofReal (v (p.1 + p.2 * I))) (hv.comp (by fun_prop)).ennreal_ofReal
  have hbm : Measurable b' := Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => ENNReal.ofReal (v' (p.1 + p.2 * I))) (hv'.comp (by fun_prop)).ennreal_ofReal
  have h1 : ∀ᵐ x : ℝ, ∀ y : ℝ, ENNReal.ofReal |u (x + y * I)| ≤ a x := by
    filter_upwards [hac, hd] with x h1 h2 y
    by_cases hy : y ∈ Icc (-R) R
    · refine le_line (w := fun y : ℝ => u (x + y * I)) (hu0 _ ?_) h1 h2 hy
      have := abs_im_le_norm ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add, abs_neg] at this
      exact (le_abs_self R).trans this
    · rw [hu0 _ ?_, abs_zero, ENNReal.ofReal_zero]; · exact zero_le
      have := abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at this
      refine le_trans ?_ this
      by_contra! h; exact hy ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  have h2 : ∀ᵐ y : ℝ, ∀ x : ℝ, ENNReal.ofReal |u (x + y * I)| ≤ b' y := by
    filter_upwards [hac', hd'] with y h1 h2 x
    by_cases hx : x ∈ Icc (-R) R
    · refine le_line (w := fun x : ℝ => u (x + y * I)) (hu0 _ ?_) h1 h2 hx
      have := abs_re_le_norm (((-R : ℝ) : ℂ) + (y : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, abs_neg] at this
      exact (le_abs_self R).trans this
    · rw [hu0 _ ?_, abs_zero, ENNReal.ofReal_zero]; · exact zero_le
      have := abs_re_le_norm ((x : ℂ) + (y : ℂ) * I)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] at this
      refine le_trans ?_ this
      by_contra! h; exact hx ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩
  have ea : ∫⁻ x, a x = ∫⁻ z, ENNReal.ofReal (v z) := (lint_lines hv.ennreal_ofReal).symm
  have eb : ∫⁻ y, b' y = ∫⁻ z, ENNReal.ofReal (v' z) := (lint_lines' hv'.ennreal_ofReal).symm
  have h3 : ∫⁻ z, ENNReal.ofReal (u z ^ 2) ≤ (∫⁻ x, a x) * ∫⁻ y, b' y := by
    rw [lint_lines (hu.measurable.pow_const 2).ennreal_ofReal, ← lintegral_mul_const _ ham]
    refine lintegral_mono_ae ?_
    filter_upwards [h1] with x hx
    rw [← lintegral_const_mul _ hbm]
    refine lintegral_mono_ae ?_
    filter_upwards [h2] with y hy
    rw [← sq_abs, pow_two, ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul' (hx y) (hy x)
  have h4 := cs_supp hv hA hvA hE h0
  have h5 := cs_supp hv' hA hvA' hE' h0'
  refine h3.trans ?_
  rw [ea, eb]
  have h6 : ∀ s t c : ℝ≥0∞, s ^ 2 ≤ c → t ^ 2 ≤ c → s * t ≤ c := fun s t c hs ht => by
    rcases le_total s t with h | h
    · exact (mul_le_mul_left h t).trans (by rwa [← pow_two])
    · exact (mul_le_mul_right h s).trans (by rwa [← pow_two])
  exact h6 _ _ _ h4 h5

/-- **the area of the inner part** -/
theorem area_step {O K : Set ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O) (hK : IsCompact K) (hKO : K ⊆ O) {H : ℝ} (hH : 0 ≤ H) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (V : Set ℂ) (Z : ℂ → ℂ) (N : ℕ), IsOpen V → Bornology.IsBounded V → ContinuousOn Z (closure V) → (∀ z ∈ frontier V, Z z ∉ O) →
      (∀ z ∈ V, Z z ∈ O → Z z ∉ K → ∃ ε > 0, MQc (ball z ε) Z H) → (∀ y ∈ O, y ∉ K → {z ∈ V | Z z = y}.encard ≤ N) →
      volume (V ∩ Z ⁻¹' K) ≤ ENNReal.ofReal (D * N) * volume (V ∩ Z ⁻¹' (O \ K)) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun V Z N _ _ _ _ _ _ => by simp⟩
  obtain ⟨g, L, hg, h1, h0⟩ := cutoff' hK hne hO hKO
  refine ⟨L ^ 2 * H * (volume O).toReal, by positivity, fun V Z N hV hVb hZ hfr hqc hN => ?_⟩
  obtain ⟨R₀, hR₀⟩ := hVb.exists_norm_le
  set R := max R₀ 0 + 1 with hRdef
  have hR : 0 < R := by positivity
  have hVR : ∀ z, R ≤ ‖z‖ → z ∉ V := fun z hz h => by have := hR₀ z h; have := le_max_left R₀ 0; linarith
  have hloc := local_form hV hZ hfr hqc h1 h0 hO hK.isClosed
  -- the lines, for a rotated map
  have key : ∀ (e : ℂ ≃ₗᵢ[ℝ] ℂ), (∀ᵐ x : ℝ, AbsolutelyContinuousOnInterval (fun y : ℝ => V.indicator (fun z => g (Z z)) (e (x + y * I))) (-R) R) ∧
      ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, |deriv (fun y : ℝ => V.indicator (fun z => g (Z z)) (e (x + y * I))) y| ≤ {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z}.indicator (fun z => L * ‖fderiv ℝ Z z‖) (e (x + y * I)) := fun e => by
    have hloc' : ∀ z, ∃ ε > 0, (∃ C : ℝ, ∀ w ∈ ball z ε, V.indicator (fun z => g (Z z)) (e w) = C) ∨ (ball z ε ⊆ (e ⁻¹' V) ∩ (Z ∘ e) ⁻¹' (O \ K) ∧ MQc (ball z ε) (Z ∘ e) H) := fun z => by
      have hb : ∀ {ε w}, w ∈ ball z ε → e w ∈ ball (e z) ε := fun {ε w} hw => by rw [mem_ball, e.dist_map]; exact hw
      obtain ⟨ε, hε, ⟨C, hC⟩ | ⟨h2, hq⟩⟩ := hloc (e z)
      · exact ⟨ε, hε, .inl ⟨C, fun w hw => hC _ (hb hw)⟩⟩
      · exact ⟨ε, hε, .inr ⟨fun w hw => h2 (hb hw), isOpen_ball, hq.cont.comp e.continuous.continuousOn fun _ hw => hb hw, fun w hw w' hw' h => e.injective (hq.inj (hb hw) (hb hw') h),
          fun w hw => (hq.met _ (hb hw)).mono fun r hr a b ha hb => hr _ _ (by rw [e.dist_map]; exact ha) (by rw [e.dist_map]; exact hb)⟩⟩
    obtain ⟨k1, k2⟩ := u_lines (u := fun z => V.indicator (fun z => g (Z z)) (e z)) (V := e ⁻¹' V) (Z := Z ∘ e) hg (fun w hw => indicator_of_mem (show e w ∈ V from hw) _) hloc' hR
    refine ⟨k1, k2.mono fun x hx => hx.mono fun y hy => hy.trans (le_of_eq ?_)⟩
    set p : ℂ := x + y * I
    have hfd : DifferentiableAt ℝ (Z ∘ e) p ↔ DifferentiableAt ℝ Z (e p) := e.toContinuousLinearEquiv.comp_right_differentiableAt_iff
    by_cases hp : e p ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z (e p)
    · rw [indicator_of_mem (show e p ∈ {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z} from hp), indicator_of_mem (show p ∈ {z | z ∈ e ⁻¹' V ∩ (Z ∘ e) ⁻¹' (O \ K) ∧ DifferentiableAt ℝ (Z ∘ e) z} from ⟨hp.1, hfd.2 hp.2⟩)]
      congr 1
      rw [show fderiv ℝ (Z ∘ e) p = (fderiv ℝ Z (e p)).comp (e.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) from e.toContinuousLinearEquiv.comp_right_fderiv]
      exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ e
    · rw [indicator_of_notMem (show e p ∉ {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z} from hp), indicator_of_notMem (show p ∉ {z | z ∈ e ⁻¹' V ∩ (Z ∘ e) ⁻¹' (O \ K) ∧ DifferentiableAt ℝ (Z ∘ e) z} from fun h => hp ⟨h.1, hfd.1 h.2⟩)]
  set u : ℂ → ℝ := V.indicator fun z => g (Z z) with hu
  set A : Set ℂ := {z | z ∈ V ∩ Z ⁻¹' (O \ K) ∧ DifferentiableAt ℝ Z z} with hAdef
  set v : ℂ → ℝ := A.indicator fun z => L * ‖fderiv ℝ Z z‖ with hv
  have hAm : MeasurableSet A := ring_meas hV hZ hO hK.isClosed
  have hvm : Measurable v := ((measurable_fderiv ℝ Z).norm.const_mul _).indicator hAm
  have huc : Continuous u := u_cont (Z := Z) (V := V) (O := O) (K := K) (H := H) hg (fun w hw => indicator_of_mem hw _) hloc
  have hv0 : ∀ z, 0 ≤ v z := fun z => indicator_nonneg (fun _ _ => by positivity) z
  have hvA : ∀ z ∉ A, v z = 0 := fun z hz => indicator_of_notMem hz _
  have hen := u_energy hV hZ hO hK.isClosed hH hqc hN L
  obtain ⟨k1, k2⟩ := key (LinearIsometryEquiv.refl ℝ ℂ)
  -- the reflection in the diagonal
  let e : ℂ ≃ₗᵢ[ℝ] ℂ := conjLIE.trans (rotation ⟨I, mem_sphere_zero_iff_norm.2 norm_I⟩)
  have he : ∀ x y : ℝ, e (x + y * I) = y + x * I := fun x y => by
    have h : e (x + y * I) = I * (starRingEnd ℂ) (x + y * I) := rfl
    rw [h, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    linear_combination (-(y : ℂ)) * I_sq
  obtain ⟨k3, k4⟩ := key e
  simp only [he] at k3 k4
  have h5 := area_lines (R := R) huc (fun z hz => indicator_of_notMem (hVR z hz) _) hvm hvm hv0 hv0 k1 k2 k3 k4 hAm hvA hvA hen hen
  have hIm : MeasurableSet (V ∩ Z ⁻¹' K) := by
    have e1 : V ∩ Z ⁻¹' K = V \ (V ∩ Z ⁻¹' Kᶜ) := by ext z; simp only [mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff, not_and, not_not]; exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
    rw [e1]; exact hV.measurableSet.diff ((hZ.mono subset_closure).isOpen_inter_preimage hV hK.isClosed.isOpen_compl).measurableSet
  calc volume (V ∩ Z ⁻¹' K) = ∫⁻ z in V ∩ Z ⁻¹' K, 1 := by simp
    _ ≤ ∫⁻ z in V ∩ Z ⁻¹' K, ENNReal.ofReal (u z ^ 2) := setLIntegral_mono' hIm fun z hz => by
        rw [hu, indicator_of_mem hz.1, (h1 _ hz.2).self_of_nhds]; simp
    _ ≤ ∫⁻ z, ENNReal.ofReal (u z ^ 2) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := h5
    _ ≤ ENNReal.ofReal (L ^ 2 * H * (volume O).toReal * N) * volume (V ∩ Z ⁻¹' (O \ K)) := by
        gcongr
        · refine le_of_eq ?_
          rw [mul_assoc (_ * _ : ℝ), ENNReal.ofReal_mul (show 0 ≤ (L : ℝ) ^ 2 * H by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hOb.measure_lt_top.ne, ENNReal.ofReal_natCast, mul_comm (volume _)]
        · exact fun z hz => hz.1

end MLC.Yoc

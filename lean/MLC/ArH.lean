module

public import MLC.ArG
public import MLC.RdA

@[expose] public section

/-! # Area of the boundary of `M`, VIII: a path of conjugates

* `trunc`: on a bounded set, a quasiconformal homeomorphism that fixes `0` is a multiple of a principal solution with compactly supported coefficient;
* `Fam`: the principal solutions of `t μ`, `0 ≤ t ≤ 1`, moved so that they fix `0`; they depend continuously on `t` (`fam_cont`), are the identity for `t = 0` and conjugate `f_y` to maps that are holomorphic near the filled Julia set (`fam_cj`). -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Ly MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains

/-! ## 1. Truncation -/

lemma ae_norm (b : BeltramiCoeff) : ∀ᵐ z, ‖b.μ z‖ ≤ b.normInf := by
  have h1 : eLpNormEssSup b.μ volume ≠ ⊤ := (lt_trans b.bound ENNReal.one_lt_top).ne
  filter_upwards [ae_le_eLpNormEssSup (f := b.μ) (μ := volume)] with z hz
  have := ENNReal.toReal_mono h1 hz
  simpa [BeltramiCoeff.normInf] using this

/-- the principal solution as a homeomorphism -/
def ph {b : BeltramiCoeff} {F : ℂ → ℂ} (h : IsPrincipalSolution b F) : ℂ ≃ₜ ℂ := h.isHomeomorph.homeomorph F

lemma ph_apply {b : BeltramiCoeff} {F : ℂ → ℂ} (h : IsPrincipalSolution b F) : (ph h : ℂ → ℂ) = F := rfl

/-- **on a bounded set a quasiconformal homeomorphism is a multiple of a principal solution** -/
theorem trunc {D : ℂ ≃ₜ ℂ} {K : ℝ} (hD : IsQCGeometric D K) (h0 : D 0 = 0) (R : ℝ) :
    ∃ (E : ℂ ≃ₜ ℂ) (b : BeltramiCoeff) (R' : ℝ) (a : ℂ), IsPrincipalSolution b E ∧ (∀ z, R' < ‖z‖ → b.μ z = 0) ∧ a ≠ 0 ∧ E 0 = 0 ∧ ∀ z, ‖z‖ ≤ R → D z = a * E z := by
  obtain ⟨b₀, -, hb₀⟩ := isQCAnalytic_of_isQCGeometric hD.1 hD
  obtain ⟨ρ, hρ, h1⟩ := ((isCompact_closedBall (0 : ℂ) (max R 0)).image D.continuous).isBounded.subset_ball_lt 0 0
  obtain ⟨R₁, -, h2⟩ := ((isCompact_closedBall (0 : ℂ) (2 * ρ)).image D.symm.continuous).isBounded.subset_ball_lt 0 0
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  -- the principal solution of the truncated coefficient
  obtain ⟨b₁, hb₁, -⟩ := exists_beltrami (μ := (ball (0 : ℂ) R₁).indicator b₀.μ) (b₀.measurable.indicator measurableSet_ball) b₀.normInf_nonneg b₀.normInf_lt_one (by
    filter_upwards [ae_norm b₀] with z hz
    exact (norm_indicator_le_norm_self _ _).trans hz)
  have hs₁ : ∀ z, R₁ < ‖z‖ → b₁.μ z = 0 := fun z hz => by rw [hb₁]; exact indicator_of_notMem (fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hz.le)) _
  obtain ⟨F, hF⟩ := exists_isPrincipalSolution b₁ hs₁
  set D₁ : ℂ ≃ₜ ℂ := ph hF with hD₁
  have hq₁ : IsQCAnalytic D₁ b₁ := hF.isQCAnalytic
  obtain ⟨L, hL⟩ := mqc_global hq₁
  -- the conformal quotient
  have hA := hol_quot hb₀ (MLC.Str.mono hL (isOpen_ball (x := (0 : ℂ)) (ε := R₁)) (subset_univ _)) (by
    filter_upwards [hq₁.2.2] with z hz hzR
    rw [hz, hb₁, indicator_of_mem hzR])
  have hsub : ∀ w ∈ closedBall (0 : ℂ) (2 * ρ), w ∈ D '' ball 0 R₁ := fun w hw => ⟨D.symm w, h2 (mem_image_of_mem _ hw), D.apply_symm_apply w⟩
  obtain ⟨ρ', -, h3⟩ := ((isCompact_closedBall (0 : ℂ) (2 * ρ)).image (D₁.continuous.comp D.symm.continuous)).isBounded.subset_ball_lt 0 0
  have hmt : ∀ t ∈ ball (0 : ℂ) 2, (ρ : ℂ) * t ∈ closedBall (0 : ℂ) (2 * ρ) := fun t ht => by
    rw [mem_ball_zero_iff] at ht
    rw [mem_closedBall_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hρ.le]; nlinarith
  obtain ⟨Ω, c, hc, -, ⟨K₁, q⟩, a1, a2⟩ := extend (R := 2) (ρ := ρ') (m := fun t => D₁ (D.symm (ρ * t))) one_lt_two
    (hA.comp (f := fun t : ℂ => (ρ : ℂ) * t) (by fun_prop) fun t ht => hsub _ (hmt t ht)) (fun s _ t _ e => mul_left_cancel₀ hρc (D.symm.injective (D₁.injective e))) fun t ht => mem_ball_zero_iff.1 (h3 (mem_image_of_mem _ (hmt t ht)))
  set E : ℂ ≃ₜ ℂ := D₁.trans Ω.symm with hE
  have hEa : ∀ z, E z = Ω.symm (D₁ z) := fun z => rfl
  have hEq : IsQCGeometric E (K₁ * b₁.K) := (symm_geometric q).comp (geometric hq₁)
  have e1 : ∀ z, ‖z‖ ≤ R → E z = c * (D z / ρ) := fun z hz => by
    have h4 : ‖D z‖ < ρ := mem_ball_zero_iff.1 (h1 (mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hz.trans (le_max_left _ _)))))
    rw [hEa, Homeomorph.symm_apply_eq, a1 (D z / ρ) (by rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact h4), mul_div_cancel₀ _ hρc, D.symm_apply_apply]
  have e10 : E 0 = 0 := by
    have h4 : ‖D 0‖ < ρ := by rw [h0, norm_zero]; exact hρ
    rw [hEa, Homeomorph.symm_apply_eq]
    have := a1 0 (by rw [norm_zero]; exact one_pos)
    rw [mul_zero, mul_zero] at this
    rw [this, ← h0, D.symm_apply_apply, h0]
  -- near infinity
  obtain ⟨R₂, h5⟩ : ∃ R₂ : ℝ, ∀ z, R₂ < ‖z‖ → ρ' ≤ ‖D₁ z‖ := by
    have h4 := D₁.isClosedEmbedding.tendsto_cocompact.eventually (isCompact_closedBall (0 : ℂ) ρ').compl_mem_cocompact
    obtain ⟨C, hC, h6⟩ := mem_cocompact.1 h4
    obtain ⟨R₂, h7⟩ := hC.isBounded.subset_closedBall 0
    refine ⟨R₂, fun z hz => ?_⟩
    have h8 : D₁ z ∈ (closedBall (0 : ℂ) ρ')ᶜ := h6 fun h => absurd (mem_closedBall_zero_iff.1 (h7 h)) (not_le.2 hz)
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at h8; exact h8.le
  set R' := max R₁ R₂ with hR'
  have e2 : ∀ z, R' < ‖z‖ → E z = D₁ z := fun z hz => by rw [hEa, Homeomorph.symm_apply_eq, a2 _ (h5 z ((le_max_right _ _).trans_lt hz))]
  -- the coefficient
  obtain ⟨b₂, -, hb₂⟩ := isQCAnalytic_of_isQCGeometric hEq.1 hEq
  obtain ⟨b, hb, -⟩ := exists_beltrami (μ := (closedBall (0 : ℂ) R').indicator b₂.μ) (b₂.measurable.indicator measurableSet_closedBall) b₂.normInf_nonneg b₂.normInf_lt_one (by
    filter_upwards [ae_norm b₂] with z hz
    exact (norm_indicator_le_norm_self _ _).trans hz)
  have hbs : ∀ z, R' < ‖z‖ → b.μ z = 0 := fun z hz => by rw [hb]; exact indicator_of_notMem (fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz)) _
  have hEb : IsQCAnalytic E b := by
    refine ⟨hb₂.1, hb₂.2.1, ?_⟩
    filter_upwards [hb₂.2.2, hq₁.2.2] with z h6 h7
    by_cases hz : R' < ‖z‖
    · have h8 : (E : ℂ → ℂ) =ᶠ[𝓝 z] D₁ := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with u hu using e2 u hu
      have h9 := h8.fderiv_eq (𝕜 := ℝ)
      rw [hbs z hz, zero_mul]
      rw [hs₁ z ((le_max_left _ _).trans_lt hz), zero_mul] at h7
      rw [← h7]; simp only [dzbar, h9]
    · rw [h6, hb, indicator_of_mem (mem_closedBall_zero_iff.2 (not_lt.1 hz))]
  refine ⟨E, b, R', ρ / c, Dh.princ_inf hEb ?_ hbs, hbs, div_ne_zero hρc hc, e10, fun z hz => ?_⟩
  · refine hF.tendsto_sub_id_cocompact.congr' ?_
    filter_upwards [(isCompact_closedBall (0 : ℂ) R').compl_mem_cocompact] with z hz
    rw [e2 z (by rwa [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz)]; rfl
  · rw [e1 z hz]; field_simp

/-! ## 2. The path -/

variable {b : BeltramiCoeff} {R' : ℝ} {y : ℂ} {N : Set ℂ}

lemma scale_lt (b : BeltramiCoeff) (t : unitInterval) : ‖((t : ℝ) : ℂ)‖ * b.normInf < 1 := by
  rw [norm_real, Real.norm_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left b.normInf_nonneg t.2.2).trans_lt b.normInf_lt_one

/-- the coefficient `t μ` -/
def bt (b : BeltramiCoeff) (t : unitInterval) : BeltramiCoeff := b.scale ((t : ℝ) : ℂ) (scale_lt b t)

lemma bt_μ (t : unitInterval) (z : ℂ) : (bt b t).μ z = ((t : ℝ) : ℂ) * b.μ z := rfl

lemma bt_supp (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) (t : unitInterval) (z : ℂ) (hz : R' < ‖z‖) : (bt b t).μ z = 0 := by rw [bt_μ, hb z hz, mul_zero]

/-- a translation in the image does not change the coefficient -/
lemma qca_sub {D : ℂ ≃ₜ ℂ} (h : IsQCAnalytic D b) (c : ℂ) : IsQCAnalytic (D.trans (Homeomorph.subRight c)) b := by
  have q1 : IsQCGeometric (D.trans (Homeomorph.subRight c)) b.K := by
    have := isQCGeometric_affine_comp (d := -c) (geometric h) one_ne_zero
    convert this using 1
    funext z; rw [Homeomorph.trans_apply, Function.comp, affineMap_apply]; change D z - c = _; ring
  obtain ⟨b', -, h'⟩ := isQCAnalytic_of_isQCGeometric q1.1 q1
  refine ⟨h'.1, h'.2.1, ?_⟩
  filter_upwards [h.2.2] with z hz
  have e : ∀ v, fderiv ℝ (D.trans (Homeomorph.subRight c)) z v = fderiv ℝ D z v := fun v => by
    rw [show ((D.trans (Homeomorph.subRight c) : ℂ ≃ₜ ℂ) : ℂ → ℂ) = fun z => D z - c from rfl, fderiv_sub_const]
  simp only [dz, dzbar, e] at hz ⊢; exact hz

/-- the principal solutions of `t μ`, moved so that they fix `0` -/
def Fam (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) (t : unitInterval) : ℂ ≃ₜ ℂ :=
  (ph (exists_isPrincipalSolution (bt b t) (bt_supp hb t)).choose_spec).trans (Homeomorph.subRight (ph (exists_isPrincipalSolution (bt b t) (bt_supp hb t)).choose_spec 0))

/-- the family by its values -/
lemma fam_eq (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) (t : unitInterval) {F : ℂ → ℂ} (hF : IsPrincipalSolution (bt b t) F) (z : ℂ) : Fam hb t z = F z - F 0 := by
  have := isPrincipalSolution_unique (exists_isPrincipalSolution (bt b t) (bt_supp hb t)).choose_spec hF
  subst this; rfl

lemma fam_an (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) (t : unitInterval) : IsQCAnalytic (Fam hb t) (bt b t) :=
  qca_sub (exists_isPrincipalSolution (bt b t) (bt_supp hb t)).choose_spec.isQCAnalytic _

/-- **the conjugates along the path are holomorphic near the filled Julia set** -/
theorem fam_cj (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) (hy : y ∈ M) (hol : ∀ᵐ z, z ∈ FJ y → b.μ z = 0) (hN : IsOpen N) (hinv : ∀ᵐ z, z ∈ N → b.μ (f y z) * conj (2 * z) = b.μ z * (2 * z)) (t : unitInterval) : Cj y N (Fam hb t) := by
  refine cj_of_inv hy (fam_an hb t) ?_ ?_ hN ?_
  · rw [fam_eq hb t (exists_isPrincipalSolution (bt b t) (bt_supp hb t)).choose_spec, sub_self]
  · filter_upwards [hol] with z hz h; rw [bt_μ, hz h, mul_zero]
  · filter_upwards [hinv] with z hz h; rw [bt_μ, bt_μ]; linear_combination ((t : ℝ) : ℂ) * hz h

lemma fam_zero (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) : Fam hb 0 = Homeomorph.refl ℂ := by
  obtain ⟨F, hF⟩ := exists_isPrincipalSolution (bt b 0) (bt_supp hb 0)
  have h1 := Rd.princ_zero (fun z => by rw [bt_μ]; simp) hF
  ext1 z; rw [fam_eq hb 0 hF, h1, h1, sub_zero]; rfl

lemma fam_one (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) {E : ℂ ≃ₜ ℂ} (hE : IsPrincipalSolution b E) (h0 : E 0 = 0) : Fam hb 1 = E := by
  have e : bt b 1 = b := by
    have : (bt b 1).μ = b.μ := funext fun z => by rw [bt_μ]; simp
    cases b; simp only [bt, BeltramiCoeff.scale, BeltramiCoeff.mk.injEq]; exact this
  ext1 z; rw [fam_eq hb 1 (F := E) (by rw [e]; exact hE), h0, sub_zero]

/-- **the path is continuous** -/
theorem fam_cont (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) {t : ℕ → unitInterval} {t₀ : unitInterval} (ht : Tendsto t atTop (𝓝 t₀)) : TendstoUniformly (fun n => Fam hb (t n)) (Fam hb t₀) atTop := by
  have hbd : ∀ s : unitInterval, eLpNormEssSup (bt b s).μ volume ≤ ENNReal.ofReal b.normInf := fun s => by
    refine eLpNormEssSup_le_of_ae_bound ?_
    filter_upwards [ae_norm b] with z hz
    rw [bt_μ, norm_mul, norm_real, Real.norm_of_nonneg s.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans hz
  choose F hF using fun s : unitInterval => exists_isPrincipalSolution (bt b s) (bt_supp hb s)
  have hc : Tendsto (fun n => (((t n : unitInterval) : ℝ) : ℂ)) atTop (𝓝 ((t₀ : ℝ) : ℂ)) := ((continuous_ofReal.comp continuous_subtype_val).tendsto t₀).comp ht
  have h1 := isPrincipalSolution_tendstoUniformly_of_ae_tendsto (bs := fun n => bt b (t n)) (b := bt b t₀) b.normInf_nonneg b.normInf_lt_one (fun n => hbd _) (hbd _) (fun n => bt_supp hb _) (bt_supp hb _)
    (.of_forall fun z => by simp only [bt_μ]; exact hc.mul_const _) (fun n => hF (t n)) (hF t₀)
  rw [Metric.tendstoUniformly_iff] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε)] with n hn z
  have h2 := hn z
  have h3 := hn 0
  rw [fam_eq hb _ (hF _), fam_eq hb _ (hF _)]
  calc dist (F t₀ z - F t₀ 0) (F (t n) z - F (t n) 0) ≤ dist (F t₀ z) (F (t n) z) + dist (F t₀ 0) (F (t n) 0) := dist_sub_sub_le _ _ _ _
    _ < ε := by linarith

end MLC.Ar

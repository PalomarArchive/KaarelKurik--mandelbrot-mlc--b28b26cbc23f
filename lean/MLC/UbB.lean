module

public import MLC.UbA
public import MLC.Lemniscate
public import MLC.FbrTop
public import MLC.FunnelHeight

@[expose] public section

/-! # Smooth extension of univalent maps, II

* `exists_diffeo`: **a univalent map of a disk agrees on a smaller disk with a smooth diffeomorphism of the plane.** -/

open Set Filter Topology Complex Metric
open scoped Real ContDiff ComplexConjugate

noncomputable section
namespace MLC.Ub
open MLC.Annul MLC.Harnack MLC.HC

/-! ## 1. The image of a closed disk -/

section
variable {q : ℂ → ℂ} {R R₁ : ℝ}

/-- the image of a closed disk does not separate the plane -/
lemma full_img (h0 : 0 < R₁) (hR : R₁ < R) (hq : DifferentiableOn ℂ q (ball 0 R)) (hi : InjOn q (ball 0 R)) : IsPreconnected (q '' closedBall 0 R₁)ᶜ := by
  obtain ⟨R', h1, h2⟩ := exists_between hR
  have hsub : closedBall (0 : ℂ) R' ⊆ ball 0 R := closedBall_subset_ball h2
  have hbd : Bornology.IsBounded (q '' closedBall 0 R') := ((isCompact_closedBall _ _).image_of_continuousOn (hq.continuousOn.mono hsub)).isBounded
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ q '' closedBall 0 R' := by
    by_contra! h
    exact NormedSpace.noncompactSpace ℝ ℂ |>.noncompact_univ ((isCompact_closedBall _ _).image_of_continuousOn (hq.continuousOn.mono hsub) |>.of_isClosed_subset isClosed_univ fun z _ => h z)
  have e : (q '' closedBall 0 R₁)ᶜ = ⋃ r : Ioc R₁ R', (q '' ball 0 r)ᶜ := by
    ext z; simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hz
      by_contra! hcon
      obtain ⟨w, hw, rfl⟩ := hcon ⟨R', h1, le_rfl⟩
      have hw1 : R₁ < ‖w‖ := by
        by_contra! h; exact hz ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
      have hw2 := mem_ball_zero_iff.1 hw
      obtain ⟨u, hu, he⟩ := hcon ⟨‖w‖, hw1, hw2.le⟩
      have hu' := mem_ball_zero_iff.1 hu
      have := hi (mem_ball_zero_iff.2 (hu'.trans (hw2.trans h2))) (mem_ball_zero_iff.2 (hw2.trans h2)) he
      rw [this] at hu'; exact lt_irrefl _ hu'
    · rintro ⟨⟨r, hr1, hr2⟩, h⟩ ⟨w, hw, rfl⟩
      exact h ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hr1), rfl⟩
  rw [e]
  refine isPreconnected_iUnion ⟨z₀, mem_iInter.2 fun r h => hz₀ (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall r.2.2)) h)⟩ fun r => ?_
  have r0 : 0 < (r : ℝ) := h0.trans r.2.1
  have rc : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hm : MapsTo (fun w : ℂ => (r : ℝ) * w) (ball 0 1) (ball 0 R) := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul, norm_real, Real.norm_of_nonneg r0.le]
    have := r.2.2; nlinarith [norm_nonneg w]
  have himg : (fun w : ℂ => (r : ℝ) * w) '' ball 0 1 = ball 0 (r : ℝ) := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_ball_zero_iff] at hu ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg r0.le]; nlinarith
    · intro hw
      refine ⟨w / (r : ℝ), ?_, mul_div_cancel₀ _ rc⟩
      rw [mem_ball_zero_iff] at hw ⊢
      rwa [norm_div, norm_real, Real.norm_of_nonneg r0.le, div_lt_one r0]
  have u : Unif (fun w => q ((r : ℝ) * w)) (q '' ball 0 (r : ℝ)) (q ((r : ℝ) * 0)) :=
    ⟨hq.comp (by fun_prop) hm, fun a ha b hb h => mul_left_cancel₀ rc (hi (hm ha) (hm hb) h), by rw [← himg, image_image], rfl⟩
  exact (Primitive.isDisk_unif u (hbd.subset (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall r.2.2))))).2.2

/-! ## 2. The diffeomorphism -/

lemma det_hol {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h : deriv f x ≠ 0) : (fderiv ℝ f x).det ≠ 0 := by
  rw [Height.fderiv_real hf.differentiableAt.hasDerivAt, Height.det_mul]
  exact pow_ne_zero _ (norm_ne_zero_iff.2 h)

/-- **Smooth extension.** A univalent map of a disk agrees on a smaller disk with a smooth diffeomorphism of the plane. -/
theorem exists_diffeo (h0 : 0 < R₁) (hR : R₁ < R) (hq : DifferentiableOn ℂ q (ball 0 R)) (hi : InjOn q (ball 0 R)) :
    ∃ Q : ℂ ≃ₜ ℂ, ContDiff ℝ ∞ Q ∧ ContDiff ℝ ∞ Q.symm ∧ ∀ w ∈ closedBall (0 : ℂ) R₁, Q w = q w := by
  have hsub : closedBall (0 : ℂ) R₁ ⊆ ball 0 R := closedBall_subset_ball hR
  set K := q '' closedBall 0 R₁ with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hq.continuousOn.mono hsub)
  obtain ⟨φ, Θ, X⟩ := extRiemann Fbr.base.riemann K hKc ((convex_closedBall (0 : ℂ) R₁).isConnected ⟨0, mem_closedBall_self h0.le⟩ |>.image _ (hq.continuousOn.mono hsub))
    (full_img h0 hR hq hi) (by
      refine ⟨q 0, mem_image_of_mem _ (mem_closedBall_self h0.le), q R₁, mem_image_of_mem _ (by simp [abs_of_pos h0]), fun h => ?_⟩
      have := hi (mem_ball_self (h0.trans hR)) (hsub (by simp [abs_of_pos h0])) h
      exact h0.ne' (by exact_mod_cast this.symm))
  have Rc : (R₁ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  set ρ₀ := Real.log (R / R₁) with hρ₀
  have hq1 : 1 < R / R₁ := (one_lt_div h0).2 hR
  have e0 : Real.exp ρ₀ = R / R₁ := Real.exp_log (one_pos.trans hq1)
  have hρ₀0 : 0 < ρ₀ := Real.log_pos hq1
  have nm : ∀ w : ℂ, ‖(R₁ : ℂ) * w‖ = R₁ * ‖w‖ := fun w => by rw [norm_mul, norm_real, Real.norm_of_nonneg h0.le]
  have hA : ∀ w : ℂ, ‖w‖ < Real.exp ρ₀ → (R₁ : ℂ) * w ∈ ball (0 : ℂ) R := fun w hw => by
    rw [e0, lt_div_iff₀ h0] at hw
    rw [mem_ball_zero_iff, nm]; linarith
  have hnK : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < Real.exp ρ₀ → q (R₁ * w) ∉ K := by
    rintro w h1 h2 ⟨u, hu, he⟩
    have := hi (hsub hu) (hA w h2) he
    rw [this, mem_closedBall_zero_iff, nm] at hu
    nlinarith
  -- the lift
  obtain ⟨B, ρ, c, r0, r1, c0, b1, b2, b3, b4, b5⟩ := ext_circ (T := fun w => Θ (q (R₁ * w))) hρ₀0
    ((X.Θ_diff hKc.isClosed).comp (hq.comp (by fun_prop) fun w hw => hA w hw.2) fun w hw => hnK w hw.1 hw.2)
    (fun a ha b hb h => by
      have h1 : q (R₁ * a) = q (R₁ * b) := by rw [← X.φ_Θ _ (hnK a ha.1 ha.2), ← X.φ_Θ _ (hnK b hb.1 hb.2)]; exact congrArg φ h
      exact mul_left_cancel₀ Rc (hi (hA a ha.2) (hA b hb.2) h1))
    (fun w h1 h2 => X.Θ_norm _ (hnK w h1 h2)) (fun η hη => by
      have hO : IsOpen (ball (0 : ℂ) R ∩ q ⁻¹' Wn K Θ η) := hq.continuousOn.isOpen_inter_preimage isOpen_ball (X.isOpen_Wn hη)
      obtain ⟨ε, hε, h1⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_thickening_subset_open hO fun w hw => ⟨hsub hw, sub_Wn η (mem_image_of_mem _ hw)⟩
      rw [thickening_closedBall hε h0.le] at h1
      have h2 : 1 < (ε + R₁) / R₁ := (one_lt_div h0).2 (by linarith)
      refine ⟨Real.log ((ε + R₁) / R₁), Real.log_pos h2, fun w h3 h4 h5 => ?_⟩
      rw [Real.exp_log (one_pos.trans h2), lt_div_iff₀ h0] at h5
      have h6 := (h1 (a := (R₁ : ℂ) * w) (by rw [mem_ball_zero_iff, nm]; linarith)).2
      exact (h6 (hnK w h3 h4)).le)
  obtain ⟨E, m, e1, e2, e3, e4, e5, e6, e7⟩ := exists_itp r0 c0 b1 b2 b4 b5
  have hexp : ∀ s : ℂ, ‖exp s‖ = Real.exp s.re := Complex.norm_exp
  -- the period
  have e4' : ∀ s : ℂ, 0 < s.re → ∀ n : ℤ, E (s + n * (2 * π * I)) = E s + n * (2 * π * I) := fun s hs n => by
    have hs0 : ∀ n : ℤ, 0 < (s + n * (2 * π * I)).re := fun n => by simpa using hs
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have := e4 _ (hs0 n)
      rw [ih] at this; push_cast at this ⊢
      rw [show s + (n + 1) * (2 * π * I) = s + n * (2 * π * I) + 2 * π * I by ring, this]; ring
    | pred n ih =>
      have := e4 _ (hs0 (-n - 1))
      push_cast at this ih ⊢
      rw [show s + (-n - 1) * (2 * π * I) + 2 * π * I = s + -n * (2 * π * I) by ring, ih] at this
      linear_combination -this
  -- the map
  classical
  set F : ℂ → ℂ := fun w => if ‖w‖ ≤ R₁ then q w else φ (exp (E (log (w / R₁)))) with hF
  have f1 : ∀ w : ℂ, ‖w‖ ≤ R₁ → F w = q w := fun w hw => ite_eq_left hw
  have f2 : ∀ s : ℂ, 0 < s.re → F (R₁ * exp s) = φ (exp (E s)) := fun s hs => by
    have h1 : ¬ ‖(R₁ : ℂ) * exp s‖ ≤ R₁ := by
      rw [nm, hexp, not_le]; nlinarith [Real.one_lt_exp_iff.2 hs]
    have h2 : F (R₁ * exp s) = φ (exp (E (log (R₁ * exp s / R₁)))) := ite_eq_right h1
    rw [h2, mul_div_cancel_left₀ _ Rc]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero s))
    rw [hn, e4' s hs, exp_add_int_I]
  have cov : ∀ w : ℂ, R₁ < ‖w‖ → ∃ s : ℂ, 0 < s.re ∧ (R₁ : ℂ) * exp s = w := fun w hw => by
    have hw0 : w / R₁ ≠ 0 := div_ne_zero (norm_pos_iff.1 (h0.trans hw)) Rc
    refine ⟨log (w / R₁), ?_, by rw [exp_log hw0, mul_div_cancel₀ _ Rc]⟩
    rw [log_re, norm_div, norm_real, Real.norm_of_nonneg h0.le]
    exact Real.log_pos ((one_lt_div h0).2 hw)
  have big : ∀ s : ℂ, 0 < s.re → 1 < ‖exp (E s)‖ := fun s hs => by rw [hexp]; exact Real.one_lt_exp_iff.2 (e5 s hs)
  have f3 : ∀ w : ℂ, ‖w‖ < R₁ * Real.exp (ρ / 4) → w ∈ ball (0 : ℂ) R ∧ F w = q w := fun w hw => by
    have h1 : R₁ * Real.exp (ρ / 4) < R := by
      have : Real.exp (ρ / 4) < Real.exp ρ₀ := Real.exp_lt_exp.2 (by linarith)
      rw [e0, lt_div_iff₀ h0] at this; linarith
    refine ⟨mem_ball_zero_iff.2 (hw.trans h1), ?_⟩
    rcases le_or_gt ‖w‖ R₁ with h | h
    · exact f1 w h
    obtain ⟨s, hs, rfl⟩ := cov w h
    have h2 : s.re < ρ / 4 := by
      rw [nm, hexp] at hw
      exact Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hw h0.le)
    have h3 : s ∈ vstrip ρ := ⟨hs, by linarith⟩
    rw [f2 s hs, e2 s h2.le, b3 s h3]
    exact X.φ_Θ _ (hnK _ (by rw [hexp]; exact Real.one_lt_exp_iff.2 hs) (by rw [hexp]; exact Real.exp_lt_exp.2 (by linarith)))
  have R1lt : R₁ < R₁ * Real.exp (ρ / 4) := by nlinarith [Real.one_lt_exp_iff.2 (show 0 < ρ / 4 by positivity)]
  -- injective
  have Fi : Function.Injective F := fun a b hab => by
    have key : ∀ a b : ℂ, ‖a‖ ≤ R₁ → R₁ < ‖b‖ → F a ≠ F b := fun a b ha hb h => by
      obtain ⟨s, hs, rfl⟩ := cov b hb
      rw [f1 a ha, f2 s hs] at h
      exact X.φ_notMem _ (big s hs) (h ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 ha))
    rcases le_or_gt ‖a‖ R₁ with ha | ha <;> rcases le_or_gt ‖b‖ R₁ with hb | hb
    · rw [f1 a ha, f1 b hb] at hab
      exact hi (hsub (mem_closedBall_zero_iff.2 ha)) (hsub (mem_closedBall_zero_iff.2 hb)) hab
    · exact absurd hab (key a b ha hb)
    · exact absurd hab.symm (key b a hb ha)
    · obtain ⟨s, hs, rfl⟩ := cov a ha
      obtain ⟨s', hs', rfl⟩ := cov b hb
      rw [f2 s hs, f2 s' hs'] at hab
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (X.inj (big s hs) (big s' hs') hab)
      rw [← e4' s' hs'] at hn
      have h1 : s = s' + n * (2 * π * I) := by
        by_contra hne
        have h2 := e6 _ _ hs (by simpa using hs') hne
        rw [hn, sub_self, zero_mul, zero_re] at h2; exact lt_irrefl _ h2
      rw [h1, exp_add_int_I]
  -- smooth, with nonzero Jacobian
  have Fs : ∀ w, ContDiffAt ℝ ∞ F w ∧ (fderiv ℝ F w).det ≠ 0 := fun w => by
    rcases lt_or_ge ‖w‖ (R₁ * Real.exp (ρ / 4)) with h | h
    · have h1 : F =ᶠ[𝓝 w] q := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with z hz using (f3 z hz).2
      have h2 := hq.analyticAt (isOpen_ball.mem_nhds (f3 w h).1)
      refine ⟨((CoverFacts.hol_real le_rfl h2).1).congr_of_eventuallyEq h1, ?_⟩
      rw [h1.fderiv_eq]
      exact det_hol h2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hq hi (f3 w h).1)
    · obtain ⟨s, hs, rfl⟩ := cov w (R1lt.trans_le h)
      set w₀ := (R₁ : ℂ) * exp s with hw₀
      have hw0 : w₀ ≠ 0 := mul_ne_zero Rc (exp_ne_zero _)
      set L : ℂ → ℂ := fun w => s + log (w / w₀) with hL
      have L0 : L w₀ = s := by simp only [hL, div_self hw0, log_one, add_zero]
      have hd1 : HasStrictDerivAt (fun w : ℂ => w / w₀) (1 / w₀) w₀ := (hasStrictDerivAt_id w₀).div_const w₀
      have hslit : w₀ / w₀ ∈ slitPlane := by rw [div_self hw0]; exact one_mem_slitPlane
      have La : AnalyticAt ℂ L w₀ := analyticAt_const.add ((analyticAt_id.div_const).clog hslit)
      have Ld : deriv L w₀ ≠ 0 := by
        have h2 : HasDerivAt L (1 / w₀ / (w₀ / w₀)) w₀ := (hd1.hasDerivAt.clog hslit).const_add s
        rw [h2.deriv, div_self hw0, div_one]; exact one_div_ne_zero hw0
      have h1 : F =ᶠ[𝓝 w₀] fun w => φ (exp (E (L w))) := by
        have h2 : ∀ᶠ w in 𝓝 w₀, 0 < (L w).re := by
          have : ContinuousAt (fun w => (L w).re) w₀ := continuous_re.continuousAt.comp La.continuousAt
          exact this.eventually_const_lt (show 0 < (L w₀).re by rw [L0]; exact hs)
        filter_upwards [h2, isOpen_compl_singleton.mem_nhds hw0] with w h3 h4
        rw [← f2 _ h3]
        congr 1
        rw [hL]; simp only
        rw [exp_add, exp_log (div_ne_zero h4 hw0), ← mul_assoc, ← hw₀, mul_div_cancel₀ _ hw0]
      have Pa : AnalyticAt ℂ (fun u => φ (exp u)) (E (L w₀)) := by
        rw [L0]
        exact AnalyticAt.comp (g := φ) (X.φ_diff.analyticAt (Ext.isOpen_ext.mem_nhds (big s hs))) analyticAt_cexp
      have Pd : deriv (fun u => φ (exp u)) (E (L w₀)) ≠ 0 := by
        rw [L0]
        have h2 := ((X.φ_diff.differentiableAt (Ext.isOpen_ext.mem_nhds (big s hs))).hasDerivAt).comp (E s) (hasDerivAt_exp (E s))
        have h3 : deriv (fun u => φ (exp u)) (E s) = deriv φ (exp (E s)) * exp (E s) := h2.deriv
        rw [h3]
        exact mul_ne_zero (Koebe.deriv_ne_zero_of_injOn Ext.isOpen_ext X.φ_diff X.inj (big s hs)) (exp_ne_zero _)
      have Es : ContDiffAt ℝ ∞ E (L w₀) := by rw [L0]; exact e1 s hs
      have Ls := (CoverFacts.hol_real (n := ∞) le_rfl La).1
      have Ps := (CoverFacts.hol_real (n := ∞) le_rfl Pa).1
      have EL : ContDiffAt ℝ ∞ (fun w => E (L w)) w₀ := Es.comp w₀ Ls
      refine ⟨(ContDiffAt.comp (g := fun u => φ (exp u)) w₀ Ps EL).congr_of_eventuallyEq h1, ?_⟩
      have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      have h2 : HasFDerivAt (fun w => φ (exp (E (L w)))) ((fderiv ℝ (fun u => φ (exp u)) (E (L w₀))).comp ((fderiv ℝ E (L w₀)).comp (fderiv ℝ L w₀))) w₀ :=
        HasFDerivAt.comp (g := fun u => φ (exp u)) w₀ (Ps.differentiableAt hn).hasFDerivAt (HasFDerivAt.comp (g := E) w₀ (Es.differentiableAt hn).hasFDerivAt (Ls.differentiableAt hn).hasFDerivAt)
      rw [h1.fderiv_eq, h2.fderiv, Height.det_comp, Height.det_comp]
      exact mul_ne_zero (det_hol Pa Pd) (mul_ne_zero (by rw [L0]; exact e7 s hs) (det_hol La Ld))
  have Fc : Continuous F := continuous_iff_continuousAt.2 fun w => (Fs w).1.continuousAt
  -- proper
  have Fp : Tendsto F (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    have h1 : Tendsto (fun w : ℂ => w * ((Real.exp m / R₁ : ℝ) : ℂ)) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      have hk : 0 < Real.exp m / R₁ := by positivity
      rw [← tendsto_norm_atTop_iff_cobounded]
      have : (fun w : ℂ => ‖w * ((Real.exp m / R₁ : ℝ) : ℂ)‖) = fun w => ‖w‖ * (Real.exp m / R₁) := funext fun w => by rw [norm_mul, norm_real, Real.norm_of_nonneg hk.le]
      rw [this]
      exact tendsto_norm_cobounded_atTop.atTop_mul_const hk
    refine (X.φ_inf.comp h1).congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (R₁ * Real.exp (ρ / 2)))] with w hw
    have h2 : R₁ < R₁ * Real.exp (ρ / 2) := by nlinarith [Real.one_lt_exp_iff.2 (show 0 < ρ / 2 by positivity)]
    obtain ⟨s, hs, rfl⟩ := cov w (h2.trans hw)
    rw [nm, hexp] at hw
    have h3 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hw h0.le)
    rw [f2 s hs, e3 s h3.le, exp_add]
    show φ (R₁ * exp s * ((Real.exp m / R₁ : ℝ) : ℂ)) = φ (exp s * exp m)
    congr 1; push_cast; field_simp
  have Fo : IsOpenMap F := isOpenMap_iff_nhds_le.2 fun w => by
    set A := (fderiv ℝ F w).toContinuousLinearEquivOfDetNeZero (Fs w).2 with hA
    have h1 : HasStrictFDerivAt F (A : ℂ →L[ℝ] ℂ) w := by
      rw [hA, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact ((Fs w).1.hasStrictFDerivAt' ((Fs w).1.differentiableAt (by simp)).hasFDerivAt (by simp))
    exact (h1.map_nhds_eq_of_equiv).ge
  have Fpr : IsProperMap F := isProperMap_iff_tendsto_cocompact.2 ⟨Fc, by rwa [← Metric.cobounded_eq_cocompact]⟩
  have Fsj : Function.Surjective F := by
    rw [← range_eq_univ]
    exact IsClopen.eq_univ ⟨Fpr.isClosedMap.isClosed_range, Fo.isOpen_range⟩ (range_nonempty F)
  set Q : ℂ ≃ₜ ℂ := (Equiv.ofBijective F ⟨Fi, Fsj⟩).toHomeomorphOfContinuousOpen Fc Fo with hQ
  have hQF : (Q : ℂ → ℂ) = F := rfl
  refine ⟨Q, hQF ▸ contDiff_iff_contDiffAt.2 fun w => (Fs w).1, contDiff_iff_contDiffAt.2 fun z => ?_, fun w hw => f1 w (mem_closedBall_zero_iff.1 hw)⟩
  refine CoverFacts.smooth_lift (p := F) (g := Q.symm) (by simp) (Fs _).1 (Fs _).2 Q.symm.continuous.continuousAt ?_
  have : (fun z => F (Q.symm z)) = fun z => z := funext fun z => Q.apply_symm_apply z
  rw [this]; exact contDiffAt_id

end

end MLC.Ub

module

public import MLC.Annulus
public import MLC.CoverFacts

@[expose] public section

/-! # Smooth extension of univalent maps, I: the exterior coordinate

`notes-review/Unbounded-plan.md`. A univalent map `q` of a disk is, outside a smaller disk and in the exterior coordinate of its image, a map `T` of an annulus `1 < |w| < e^ρ`.
* `ext_circ`: **`T` lifts to a map `B` of a strip around the imaginary axis**, `e^{B(s)} = T(e^s)`, by reflection, with `Re B' ≥ c > 0`;
* `Itp`: the interpolation `E = (1 - τ) B + τ (s + m)` between `B` and a translation; for large `m` it is strongly monotone (`Itp.pos`), hence injective and a local diffeomorphism. -/

open Set Filter Topology Complex Metric
open scoped Real ContDiff ComplexConjugate

noncomputable section
namespace MLC.Ub
open MLC.Annul MLC.Harnack

/-! ## 1. The lift -/

/-- **the lift of an injective map of an annulus at the unit circle**, extended by reflection -/
theorem ext_circ {T : ℂ → ℂ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hT : DifferentiableOn ℂ T {w | 1 < ‖w‖ ∧ ‖w‖ < Real.exp ρ₀}) (hi : InjOn T {w | 1 < ‖w‖ ∧ ‖w‖ < Real.exp ρ₀})
    (h1 : ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < Real.exp ρ₀ → 1 < ‖T w‖) (hv : ∀ η > 0, ∃ δ > 0, ∀ w : ℂ, 1 < ‖w‖ → ‖w‖ < Real.exp ρ₀ → ‖w‖ < Real.exp δ → ‖T w‖ ≤ Real.exp η) :
    ∃ (B : ℂ → ℂ) (ρ c : ℝ), 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 < c ∧ (∀ s : ℂ, |s.re| < ρ → DifferentiableAt ℂ B s) ∧ (∀ s : ℂ, |s.re| < ρ → B (s + 2 * π * I) = B s + 2 * π * I) ∧
      (∀ s ∈ vstrip ρ, exp (B s) = T (exp s)) ∧ (∀ s : ℂ, |s.re| < ρ → c ≤ (deriv B s).re) ∧ ∀ s ∈ vstrip ρ, 0 < (B s).re := by
  have hp := Real.two_pi_pos
  have hA : ∀ ζ ∈ vstrip ρ₀, exp ζ ∈ {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp ρ₀} := fun ζ hζ => ⟨one_lt_exp_of hζ, exp_lt_of hζ⟩
  have hgd : DifferentiableOn ℂ (fun ζ => T (exp ζ)) (vstrip ρ₀) := hT.comp differentiable_exp.differentiableOn hA
  have hg1 : ∀ ζ ∈ vstrip ρ₀, 1 < ‖T (exp ζ)‖ := fun ζ hζ => h1 _ (hA ζ hζ).1 (hA ζ hζ).2
  have hm : ((ρ₀ / 2 : ℝ) : ℂ) ∈ vstrip ρ₀ := by
    change (((ρ₀ / 2 : ℝ) : ℂ)).re ∈ Ioo 0 ρ₀
    rw [ofReal_re]; constructor <;> linarith
  have hsc : IsSimplyConnected (vstrip ρ₀) := by
    have : ContractibleSpace (vstrip ρ₀) := (convex_vstrip (h := ρ₀)).contractibleSpace ⟨_, hm⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨B₀, hBc, hBe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_vstrip hgd.continuousOn (by
    rintro ⟨ζ, hζ, h⟩
    have := hg1 ζ hζ
    simp only at h; rw [h, norm_zero] at this; linarith)
  have hBe : ∀ ζ ∈ vstrip ρ₀, exp (B₀ ζ) = T (exp ζ) := fun ζ hζ => hBe hζ
  have hBd : DifferentiableOn ℂ B₀ (vstrip ρ₀) := differentiableOn_of_lift (p := exp) isOpen_vstrip hgd hBc hBe
    fun s _ => ⟨_, exp_ne_zero _, hasStrictDerivAt_exp _⟩
  have hBpos : ∀ ζ ∈ vstrip ρ₀, 0 < (B₀ ζ).re := fun ζ hζ => by
    rw [← Real.one_lt_exp_iff, re_of_exp (hBe ζ hζ)]; exact hg1 ζ hζ
  have hadd : ∀ ζ ∈ vstrip ρ₀, ζ + 2 * π * I ∈ vstrip ρ₀ := fun ζ hζ => by
    have := add_int_mem hζ 1; rwa [Int.cast_one, one_mul] at this
  have hexp1 : ∀ s : ℂ, exp (s + 2 * π * I) = exp s := fun s => by
    have := exp_add_int_I s 1; rwa [Int.cast_one, one_mul] at this
  have hvan : ∀ η > 0, ∃ δ > 0, ∀ ζ ∈ vstrip ρ₀, ζ.re < δ → (B₀ ζ).re ≤ η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := hv η hη
    refine ⟨δ, hδ, fun ζ hζ hζδ => ?_⟩
    have h3 := h _ (hA ζ hζ).1 (hA ζ hζ).2 (by rw [Complex.norm_exp]; exact Real.exp_lt_exp.2 hζδ)
    rwa [← hBe ζ hζ, Complex.norm_exp, Real.exp_le_exp] at h3
  -- the degree
  have hE : ∀ ζ ∈ vstrip ρ₀, exp (B₀ (ζ + 2 * π * I) - B₀ ζ) = 1 := fun ζ hζ => by
    rw [exp_sub, hBe _ (hadd ζ hζ), hBe ζ hζ, hexp1, div_self]
    intro h; have := hg1 ζ hζ; rw [h, norm_zero] at this; linarith
  obtain ⟨d', hd'⟩ := Complex.exp_eq_one_iff.1 (hE _ hm)
  have hperZ : ∀ ζ ∈ vstrip ρ₀, B₀ (ζ + 2 * π * I) = B₀ ζ + d' * (2 * π * I) := fun ζ hζ => by
    have := const_of_exp_eq_one (f := fun ζ => B₀ (ζ + 2 * π * I) - B₀ ζ) convex_vstrip.isPreconnected
      ((hBc.comp (by fun_prop) hadd).sub hBc) hE hζ hm
    rw [hd'] at this; linear_combination this
  set M : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..2 * π, (B₀ (x + y * I)).re with hM
  have hline : ∀ x ∈ Ioo 0 ρ₀, ∀ y : ℝ, (x + y * I : ℂ) ∈ vstrip ρ₀ := fun x hx y => by
    change (x + y * I : ℂ).re ∈ Ioo 0 ρ₀
    simpa using hx
  have hlc : ∀ x ∈ Ioo 0 ρ₀, Continuous fun y : ℝ => (B₀ (x + y * I)).re := fun x hx =>
    continuous_re.comp (hBc.comp_continuous (by fun_prop) (hline x hx))
  have hMs : ∀ x ∈ Ioo 0 ρ₀, ∀ x' ∈ Ioo 0 ρ₀, M x - 2 * π * d' * x = M x' - 2 * π * d' * x' := fun x hx x' hx' => by
    have h := mean_shift (J := Ioo 0 ρ₀) (g := fun s => B₀ s - (d' - 1) * s) ordConnected_Ioo (hBd.sub (by fun_prop)) (fun s hs => by
      simp only [hperZ s hs]; ring) hx hx'
    have e : ∀ x ∈ Ioo 0 ρ₀, ∫ y in (0 : ℝ)..2 * π, (B₀ (x + y * I) - (d' - 1) * (x + y * I)).re = M x - 2 * π * ((d' - 1) * x) := fun x hx => by
      have e1 : ∀ y : ℝ, (B₀ (x + y * I) - (d' - 1) * (x + y * I)).re = (B₀ (x + y * I)).re - (d' - 1) * x := fun y => by
        rw [sub_re]; congr 1
        have : ((d' : ℂ) - 1) = ((d' - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, re_ofReal_mul]; simp
      simp only [e1]
      rw [intervalIntegral.integral_sub ((hlc x hx).intervalIntegrable _ _) intervalIntegrable_const]
      simp [hM]; ring
    rw [e x hx, e x' hx'] at h
    linarith
  have hMpos : ∀ x ∈ Ioo 0 ρ₀, 0 < M x := fun x hx =>
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hlc x hx).intervalIntegrable _ _) (fun y _ => hBpos _ (hline x hx y)) hp
  have hMsmall : ∀ η > 0, ∃ δ > 0, ∀ x ∈ Ioo 0 ρ₀, x < δ → M x ≤ 2 * π * η := fun η hη => by
    obtain ⟨δ, hδ, h⟩ := hvan η hη
    refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
    have := intervalIntegral.integral_mono_on (a := 0) (b := 2 * π) (μ := MeasureTheory.volume) hp.le ((hlc x hx).intervalIntegrable _ _)
      (intervalIntegrable_const (c := η)) fun y _ => h _ (hline x hx y) (by simpa using hxδ)
    simpa using this
  have hdpos : 0 < d' := by
    by_contra! hneg
    have hneg' : (d' : ℝ) ≤ 0 := by exact_mod_cast hneg
    have hx₀ : ρ₀ / 2 ∈ Ioo 0 ρ₀ := ⟨by positivity, by linarith⟩
    have h1 := hMpos _ hx₀
    obtain ⟨δ, hδ, h⟩ := hMsmall (M (ρ₀ / 2) / (4 * π)) (by positivity)
    set x := min δ (ρ₀ / 2) / 2 with hx
    have hm0 : 0 < min δ (ρ₀ / 2) := lt_min hδ (by positivity)
    have hx1 : x < δ := by have := min_le_left δ (ρ₀ / 2); linarith
    have hx2 : x < ρ₀ / 2 := by have := min_le_right δ (ρ₀ / 2); linarith
    have hx3 : x ∈ Ioo 0 ρ₀ := ⟨by positivity, by linarith⟩
    have h2 := h x hx3 hx1
    have h3 := hMs x hx3 _ hx₀
    have h4 : 2 * π * (M (ρ₀ / 2) / (4 * π)) = M (ρ₀ / 2) / 2 := by field_simp; ring
    have h5 : 2 * π * d' * (ρ₀ / 2) ≤ 2 * π * d' * x := by
      have : 2 * π * d' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp.le hneg'
      exact mul_le_mul_of_nonpos_left hx2.le this
    linarith
  have hdR : (0 : ℝ) < d' := by exact_mod_cast hdpos
  have hdC : (d' : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdiv : ∀ s, (B₀ s / d').re = (B₀ s).re / d' := fun s => by
    rw [show (d' : ℂ) = ((d' : ℝ) : ℂ) by simp, div_ofReal_re]
  have hperD : ∀ ζ ∈ vstrip ρ₀, B₀ (ζ + 2 * π * I) / d' = B₀ ζ / d' + 2 * π * I := fun ζ hζ => by rw [hperZ ζ hζ]; field_simp
  -- the degree is one, since `T` is injective
  have hd1 : d' = 1 := by
    have hBi : ∀ s ∈ vstrip ρ₀, ∀ s' ∈ vstrip ρ₀, exp (B₀ s) = exp (B₀ s') → exp s = exp s' := fun s hs s' hs' h => hi (hA s hs) (hA s' hs') (by rw [← hBe s hs, ← hBe s' hs', h])
    have hder : ∀ s ∈ vstrip ρ₀, deriv B₀ s ≠ 0 := by
      refine fun s hs => MLC.Koebe.deriv_ne_zero_of_injOn (U := vstrip ρ₀ ∩ ball s 1) (isOpen_vstrip.inter isOpen_ball) (hBd.mono inter_subset_left) (fun a ha b hb hab => ?_) ⟨hs, mem_ball_self one_pos⟩
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hBi a ha.1 b hb.1 (by rw [hab]))
      have h2 : ‖a - b‖ < 2 := by
        have h3 := dist_triangle_right a b s
        rw [← dist_eq_norm]; linarith [mem_ball.1 ha.2, mem_ball.1 hb.2]
      have h3 : a - b = n * (2 * π * I) := by rw [hn]; ring
      have h4 : ‖a - b‖ = |(n : ℝ)| * (2 * π) := by rw [h3, norm_mul, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le]; simp
      have h5 : n = 0 := by
        by_contra h0
        have h6 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        have h7 := Real.pi_gt_three
        nlinarith
      rw [h5] at hn; simpa using hn
    have H : Eqv (Ioi 0) ρ₀ fun s => B₀ s / d' := by
      refine ⟨hρ₀, isOpen_Ioi, ordConnected_Ioi, hBc.div_const _, fun ζ hζ => ?_, fun ζ hζ N hN => ?_, hperD⟩
      · show 0 < (B₀ ζ / d').re
        rw [hdiv]; exact div_pos (hBpos ζ hζ) hdR
      · have h2 : HasStrictDerivAt (fun s => B₀ s / d') (deriv B₀ ζ / d') ζ := ((hBd.analyticAt (isOpen_vstrip.mem_nhds hζ)).hasStrictDerivAt).div_const _
        exact (h2.map_nhds_eq (div_ne_zero (hder ζ hζ) hdC)) ▸ image_mem_map hN
    have hl : ToLeft (Ioi 0) ρ₀ fun s => B₀ s / d' := fun x hx => by
      have hx : 0 < x := hx
      obtain ⟨δ, h2, h3⟩ := hvan (d' * x / 2) (by positivity)
      refine ⟨δ, h2, fun ζ hζ h4 => ?_⟩
      show (B₀ ζ / d').re < x
      rw [hdiv, div_lt_iff₀ hdR]
      have := h3 ζ hζ h4
      nlinarith [mul_pos hdR hx]
    obtain ⟨x₁, hx₁, h2⟩ := H.cover hl hρ₀
    have hx₁ : 0 < x₁ := hx₁
    obtain ⟨a, ha, ha'⟩ := h2 ((x₁ / 2 : ℝ) : ℂ) (by simpa using hx₁) (by rw [ofReal_re]; linarith)
    obtain ⟨b, hb, hb'⟩ := h2 ((x₁ / 2 : ℝ) + 2 * π * I / d') (by
      have : (((x₁ / 2 : ℝ) : ℂ) + 2 * π * I / d').re = x₁ / 2 := by
        rw [show (2 * π * I / d' : ℂ) = ((2 * π / d' : ℝ) : ℂ) * I by push_cast; ring]; simp
      rw [this]; exact half_pos hx₁) (by
      have : (((x₁ / 2 : ℝ) : ℂ) + 2 * π * I / d').re = x₁ / 2 := by
        rw [show (2 * π * I / d' : ℂ) = ((2 * π / d' : ℝ) : ℂ) * I by push_cast; ring]; simp
      rw [this]; linarith)
    have h3 : B₀ b = B₀ a + 2 * π * I := by
      have ha' : B₀ a / d' = ((x₁ / 2 : ℝ) : ℂ) := ha'
      have hb' : B₀ b / d' = ((x₁ / 2 : ℝ) : ℂ) + 2 * π * I / d' := hb'
      rw [← ha'] at hb'
      field_simp at hb'
      linear_combination hb'
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hBi b hb a ha (by rw [h3, hexp1]))
    have h4 := H.eqv_int ha n
    rw [← hn] at h4
    have h5 : (n : ℂ) * d' = 1 := by
      have h6 : B₀ b = B₀ a + (n * d') * (2 * π * I) := by
        have h4 : B₀ b / d' = B₀ a / d' + n * (2 * π * I) := h4
        field_simp at h4; linear_combination h4
      have h7 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      have h8 : (n * d') * (2 * π * I : ℂ) = 1 * (2 * π * I) := by linear_combination h3 - h6
      exact mul_right_cancel₀ h7 h8
    have h6 : n * d' = 1 := by exact_mod_cast h5
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 h6 with h | h
    · exact h.2
    · omega
  subst hd1
  have hper : ∀ ζ ∈ vstrip ρ₀, B₀ (ζ + 2 * π * I) = B₀ ζ + 2 * π * I := fun ζ hζ => by simpa using hperZ ζ hζ
  -- reflection
  have hH : Half B₀ (ρ₀ / 2) (2 * π) := by
    have e : 2 * (ρ₀ / 2) = ρ₀ := by ring
    refine ⟨by positivity, hp, by rw [e]; exact hBd, fun s h0 h1 => by rw [e] at h1; exact hBpos s ⟨h0, h1⟩, fun η hη => ?_, fun s h0 h1 => ?_⟩
    · obtain ⟨δ, h1, h2⟩ := hvan η hη
      exact ⟨δ, h1, fun s h3 h4 h5 => h2 s ⟨h3, by rwa [e] at h5⟩ h4⟩
    · rw [e] at h1
      have := hper s ⟨h0, h1⟩
      push_cast at this ⊢; exact this
  obtain ⟨B, hG, hGe⟩ := hH.exists_lift
  have hBdiff : ∀ s : ℂ, |s.re| < ρ₀ / 2 → DifferentiableAt ℂ B s := fun s hs => hG.diffAt (abs_lt.1 hs).1 (by linarith [(abs_lt.1 hs).2])
  have hBper : ∀ s : ℂ, |s.re| < ρ₀ / 2 → B (s + 2 * π * I) = B s + 2 * π * I := fun s hs => by
    have := hG.period s (abs_lt.1 hs).1 (by linarith [(abs_lt.1 hs).2])
    rw [show s + 2 * π * I = s + (2 * π : ℝ) * I by push_cast; ring, this]
  have hdax : ∀ y : ℝ, 0 < (deriv B (y * I)).re := fun y => lt_of_lt_of_le (by positivity) (hG.deriv_bounds y).1
  have hSo : IsOpen {s : ℂ | |s.re| < ρ₀ / 2} := isOpen_lt (by fun_prop) continuous_const
  have hdc : ContinuousOn (deriv B) {s : ℂ | |s.re| < ρ₀ / 2} :=
    ((show DifferentiableOn ℂ B {s : ℂ | |s.re| < ρ₀ / 2} from fun s hs => (hBdiff s hs).differentiableWithinAt).deriv hSo).continuousOn
  have hdper : ∀ s : ℂ, |s.re| < ρ₀ / 2 → deriv B (s + 2 * π * I) = deriv B s := fun s hs => by
    have h1 : (fun s => B (s + 2 * π * I)) =ᶠ[𝓝 s] fun s => B s + 2 * π * I := by
      filter_upwards [hSo.mem_nhds hs] with z hz using hBper z hz
    rw [← deriv_comp_add_const, h1.deriv_eq, deriv_add_const]
  obtain ⟨c, hc0, ρ₁, hρ₁, hρ₁', hlow⟩ : ∃ c > 0, ∃ ρ₁ > 0, ρ₁ ≤ ρ₀ / 2 ∧ ∀ s : ℂ, |s.re| < ρ₁ → c ≤ (deriv B s).re := by
    set S : Set ℂ := Icc 0 0 ×ℂ Icc 0 (2 * π) with hS
    have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
    have hSsub : S ⊆ {s : ℂ | |s.re| < ρ₀ / 2} := fun s hs => by
      have : s.re = 0 := le_antisymm hs.1.2 hs.1.1
      change |s.re| < ρ₀ / 2; rw [this, abs_zero]; exact half_pos hρ₀
    obtain ⟨z, hz, hmin⟩ := hSc.exists_isMinOn ⟨0, by simp [hS, mem_reProdIm, hp.le]⟩ (continuous_re.comp_continuousOn (hdc.mono hSsub))
    have hz' : z = z.im * I := by
      have : z.re = 0 := le_antisymm hz.1.2 hz.1.1
      apply Complex.ext <;> simp [this]
    have hz0 : 0 < (deriv B z).re := by rw [hz']; exact hdax _
    set U : Set ℂ := {s : ℂ | |s.re| < ρ₀ / 2} ∩ (fun s => (deriv B s).re) ⁻¹' Ioi ((deriv B z).re / 2) with hU
    have hUo : IsOpen U := (continuous_re.comp_continuousOn hdc).isOpen_inter_preimage hSo isOpen_Ioi
    have hSU : S ⊆ U := fun s hs => ⟨hSsub hs, by
      have : (deriv B z).re ≤ (deriv B s).re := hmin hs
      change (deriv B z).re / 2 < (deriv B s).re; linarith⟩
    obtain ⟨ε, hε, hthick⟩ := hSc.exists_thickening_subset_open hUo hSU
    refine ⟨_, half_pos hz0, min ε (ρ₀ / 2), lt_min hε (by positivity), min_le_right _ _, fun s hs => ?_⟩
    obtain ⟨n, hn⟩ := exists_shift s
    have hs1 : ∀ n : ℤ, (s + n * (2 * π * I)).re = s.re := fun n => by simp
    have hper' : ∀ n : ℤ, deriv B (s + n * (2 * π * I)) = deriv B s := fun n => by
      have hs2 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ₀ / 2 := fun n => by rw [hs1]; exact hs.trans_le (min_le_right _ _)
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [← ih, ← hdper _ (hs2 n)]; congr 1; push_cast; ring
      | pred n ih =>
        rw [← ih, ← hdper _ (hs2 _)]; congr 1; push_cast; ring
    have h1 : s + n * (2 * π * I) ∈ U := hthick (by
      rw [mem_thickening_iff]
      refine ⟨((s + n * (2 * π * I)).im : ℂ) * I, ⟨by simp, by simpa using hn⟩, ?_⟩
      have : s + n * (2 * π * I) - ((s + n * (2 * π * I)).im : ℂ) * I = (s.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, this, norm_real]; exact hs.trans_le (min_le_left _ _))
    have h2 : (deriv B z).re / 2 < (deriv B (s + n * (2 * π * I))).re := h1.2
    rw [hper'] at h2; exact h2.le
  have hv' : vstrip ρ₁ ⊆ vstrip ρ₀ := vstrip_mono (by linarith)
  exact ⟨B, ρ₁, c, hρ₁, by linarith, hc0, fun s hs => hBdiff s (hs.trans_le hρ₁'), fun s hs => hBper s (hs.trans_le hρ₁'), fun s hs => by rw [hGe s hs.1, hBe s (hv' hs)], hlow,
    fun s hs => by rw [hGe s hs.1]; exact hBpos s (hv' hs)⟩

/-! ## 2. The interpolation -/

/-- a smooth step from `0` to `1` -/
lemma step {a b : ℝ} (hab : a < b) : ∃ (τ : ℝ → ℝ) (T : ℝ), ContDiff ℝ ∞ τ ∧ (∀ x, 0 ≤ τ x ∧ τ x ≤ 1) ∧ (∀ x ≤ a, τ x = 0) ∧ (∀ x, b ≤ x → τ x = 1) ∧ 0 < T ∧ ∀ x, 0 ≤ deriv τ x ∧ deriv τ x ≤ T := by
  have hb : 0 < b - a := sub_pos.2 hab
  set τ : ℝ → ℝ := fun x => Real.smoothTransition ((x - a) / (b - a)) with hτ
  have h1 : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have h2 : ∀ x ≤ a, τ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)
  have h3 : ∀ x, b ≤ x → τ x = 1 := fun x hx => Real.smoothTransition.one_of_one_le ((one_le_div hb).2 (by linarith))
  have hm : Monotone τ := fun x y hxy => Real.smoothTransition.monotone (by gcongr)
  have hc : Continuous (deriv τ) := h1.continuous_deriv (by simp)
  obtain ⟨T, hT⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨τ, max T 1, h1, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, h2, h3, lt_max_of_lt_right one_pos, fun x => ⟨hm.deriv_nonneg, ?_⟩⟩
  by_cases hx : x ∈ Icc a b
  · exact ((le_abs_self _).trans (hT x hx)).trans (le_max_left _ _)
  · have h4 : deriv τ x = 0 := by
      rcases not_and_or.1 hx with h | h
      · have e : τ =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy using h2 y (le_of_lt hy)
        rw [e.deriv_eq, deriv_const]
      · have e : τ =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy using h3 y (le_of_lt hy)
        rw [e.deriv_eq, deriv_const]
    rw [h4]; exact zero_le_one.trans (le_max_right _ _)

/-- the quadratic form of the derivative -/
lemma form_pos {c t T N : ℝ} {β γ v : ℂ} (hc : 0 < c) (hβ : c ≤ β.re) (ht : 0 ≤ t) (htT : t ≤ T) (hN : |γ.im| ≤ N) (hγ : T * N ^ 2 / (2 * c) ≤ γ.re) (hv : v ≠ 0) :
    0 < ((β * v + ((t * v.re : ℝ) : ℂ) * γ) * conj v).re := by
  have e : ((β * v + ((t * v.re : ℝ) : ℂ) * γ) * conj v).re = β.re * (v.re ^ 2 + v.im ^ 2) + t * (γ.re * v.re ^ 2 + γ.im * (v.re * v.im)) := by simp; ring
  rw [e]
  have h0 : 0 < v.re ^ 2 + v.im ^ 2 := by
    by_contra! h
    have h1 : v.re = 0 := by nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    have h2 : v.im = 0 := by nlinarith [sq_nonneg v.re, sq_nonneg v.im]
    exact hv (Complex.ext h1 h2)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans hN
  have h1 : γ.im * (v.re * v.im) ≥ -(N * (|v.re| * |v.im|)) := by
    have h2 : |γ.im * (v.re * v.im)| ≤ N * (|v.re| * |v.im|) := by rw [abs_mul, abs_mul]; gcongr
    linarith [neg_abs_le (γ.im * (v.re * v.im))]
  have h2 : t * (N * (|v.re| * |v.im|)) ≤ c / 2 * v.im ^ 2 + t * (T * N ^ 2 / (2 * c) * v.re ^ 2) := by
    have h3 : t * t ≤ t * T := mul_le_mul_of_nonneg_left htT ht
    have h4 : 0 ≤ (c * |v.im| - t * N * |v.re|) ^ 2 := sq_nonneg _
    have h5 : t * t * (N ^ 2 * v.re ^ 2) ≤ t * T * (N ^ 2 * v.re ^ 2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h6 : |v.im| ^ 2 = v.im ^ 2 := sq_abs _
    have h7 : |v.re| ^ 2 = v.re ^ 2 := sq_abs _
    have h8 : 2 * c * (t * (N * (|v.re| * |v.im|))) ≤ c ^ 2 * v.im ^ 2 + t * T * (N ^ 2 * v.re ^ 2) := by
      have h10 : (c * |v.im| - t * N * |v.re|) ^ 2 = c ^ 2 * v.im ^ 2 + t * t * (N ^ 2 * v.re ^ 2) - 2 * c * (t * (N * (|v.re| * |v.im|))) := by rw [← h6, ← h7]; ring
      linarith
    have h9 : c / 2 * v.im ^ 2 + t * (T * N ^ 2 / (2 * c) * v.re ^ 2) = (c ^ 2 * v.im ^ 2 + t * T * (N ^ 2 * v.re ^ 2)) / (2 * c) := by field_simp
    rw [h9, le_div_iff₀ (by positivity)]; linarith
  have h3 : t * (T * N ^ 2 / (2 * c) * v.re ^ 2) ≤ t * (γ.re * v.re ^ 2) := by gcongr
  have h4 : c * (v.re ^ 2 + v.im ^ 2) ≤ β.re * (v.re ^ 2 + v.im ^ 2) := by gcongr
  have h5 : t * (γ.im * (v.re * v.im)) ≥ -(t * (N * (|v.re| * |v.im|))) := by nlinarith
  nlinarith [sq_nonneg v.re, sq_nonneg v.im]

/-- **the interpolation between `B` near the axis and a translation far from it**, strongly monotone on the right half plane -/
theorem exists_itp {B : ℂ → ℂ} {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hd : ∀ s : ℂ, |s.re| < ρ → DifferentiableAt ℂ B s) (hp : ∀ s : ℂ, |s.re| < ρ → B (s + 2 * π * I) = B s + 2 * π * I)
    (hl : ∀ s : ℂ, |s.re| < ρ → c ≤ (deriv B s).re) (hpos : ∀ s ∈ vstrip ρ, 0 < (B s).re) :
    ∃ (E : ℂ → ℂ) (m : ℝ), (∀ s : ℂ, 0 < s.re → ContDiffAt ℝ ∞ E s) ∧ (∀ s : ℂ, s.re ≤ ρ / 4 → E s = B s) ∧ (∀ s : ℂ, ρ / 2 ≤ s.re → E s = s + m) ∧
      (∀ s : ℂ, 0 < s.re → E (s + 2 * π * I) = E s + 2 * π * I) ∧ (∀ s : ℂ, 0 < s.re → 0 < (E s).re) ∧
      (∀ s s' : ℂ, 0 < s.re → 0 < s'.re → s ≠ s' → 0 < ((E s' - E s) * conj (s' - s)).re) ∧ ∀ s : ℂ, 0 < s.re → (fderiv ℝ E s).det ≠ 0 := by
  obtain ⟨τ, T, t1, t2, t3, t4, T0, t5⟩ := step (show ρ / 4 < ρ / 2 by linarith)
  have hSo : IsOpen {s : ℂ | |s.re| < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hBd : DifferentiableOn ℂ B {s : ℂ | |s.re| < ρ} := fun s hs => (hd s hs).differentiableWithinAt
  -- bounds on the middle strip
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ s : ℂ, ρ / 4 ≤ s.re → s.re ≤ ρ / 2 → ‖s - B s‖ ≤ N := by
    have hK : IsCompact (Icc (ρ / 4) (ρ / 2) ×ℂ Icc 0 (2 * π)) := isCompact_Icc.reProdIm isCompact_Icc
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (f := fun s => s - B s) (continuousOn_id.sub (hBd.continuousOn.mono fun s hs => by
      change |s.re| < ρ; rw [abs_of_pos (by linarith [hs.1.1])]; linarith [hs.1.2]))
    refine ⟨N, fun s h1 h2 => ?_⟩
    have hs0 : ∀ n : ℤ, |(s + n * (2 * π * I)).re| < ρ := fun n => by
      have : (s + n * (2 * π * I)).re = s.re := by simp
      rw [this, abs_of_pos (by linarith)]; linarith
    have hper : ∀ n : ℤ, B (s + n * (2 * π * I)) = B s + n * (2 * π * I) := fun n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have := hp _ (hs0 n)
        rw [ih] at this; push_cast at this ⊢
        rw [show s + (n + 1) * (2 * π * I) = s + n * (2 * π * I) + 2 * π * I by ring, this]; ring
      | pred n ih =>
        have := hp _ (hs0 (-n - 1))
        push_cast at this ih ⊢
        rw [show s + (-n - 1) * (2 * π * I) + 2 * π * I = s + -n * (2 * π * I) by ring, ih] at this
        linear_combination -this
    obtain ⟨n, hn⟩ := exists_shift s
    have h3 := hN (s + n * (2 * π * I)) ⟨by simpa using ⟨h1, h2⟩, hn⟩
    simp only [hper n] at h3
    rwa [add_sub_add_right_eq_sub] at h3
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN ((ρ / 2 : ℝ) : ℂ) (by rw [ofReal_re]; linarith) (by rw [ofReal_re]))
  set c' := min c 1 with hc'
  have c0 : 0 < c' := lt_min hc one_pos
  set m : ℝ := N + T * N ^ 2 / (2 * c') with hm
  have m0 : 0 ≤ m := by positivity
  set E : ℂ → ℂ := fun s => B s + (τ s.re : ℂ) * (s + m - B s) with hE
  have e1 : ∀ s : ℂ, s.re ≤ ρ / 4 → E s = B s := fun s hs => by simp only [hE, t3 _ hs]; simp
  have e2 : ∀ s : ℂ, ρ / 2 ≤ s.re → E s = s + m := fun s hs => by simp only [hE, t4 _ hs]; push_cast; ring
  -- the derivative along a line
  have hD : ∀ s v : ℂ, 0 < s.re → ∃ L : ℂ, HasDerivAt (fun t : ℝ => E (s + t * v)) L 0 ∧ (v ≠ 0 → 0 < (L * conj v).re) := fun s v hs => by
    have hline : HasDerivAt (fun t : ℝ => s + t * v) v 0 := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := ofRealCLM.hasDerivAt
      simpa using (h0.mul_const v).const_add s
    have h00 : s + ((0 : ℝ) : ℂ) * v = s := by simp
    rcases lt_or_ge s.re ρ with h | h
    · have hs' : |s.re| < ρ := by rwa [abs_of_pos hs]
      have h1 : HasDerivAt (fun t : ℝ => B (s + t * v)) (deriv B s * v) 0 := by
        have h2 : HasDerivAt B (deriv B s) (s + ((0 : ℝ) : ℂ) * v) := by rw [h00]; exact (hd s hs').hasDerivAt
        exact HasDerivAt.comp (0 : ℝ) h2 hline
      have h2 : HasDerivAt (fun t : ℝ => (τ (s + t * v).re : ℂ)) ((deriv τ s.re * v.re : ℝ) : ℂ) 0 := by
        have h3 : HasDerivAt (fun t : ℝ => (s + t * v).re) v.re 0 := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        have h4 : HasDerivAt τ (deriv τ s.re) (s + ((0 : ℝ) : ℂ) * v).re := by rw [h00]; exact (t1.differentiable (by simp) _).hasDerivAt
        exact (HasDerivAt.comp (0 : ℝ) h4 h3).ofReal_comp
      have h3 := h1.add (h2.mul ((hline.add_const (m : ℂ)).sub h1))
      simp only [Pi.sub_apply, h00] at h3
      refine ⟨_, h3, fun hv => ?_⟩
      set β : ℂ := deriv B s + (τ s.re : ℂ) * (1 - deriv B s) with hβ
      have hβ1 : c' ≤ β.re := by
        have h4 : β.re = (1 - τ s.re) * (deriv B s).re + τ s.re := by rw [hβ, add_re, re_ofReal_mul, sub_re, one_re]; ring
        have h5 := hl s hs'
        have h6 := t2 s.re
        rw [h4]
        have h7 : c' ≤ (deriv B s).re := (min_le_left _ _).trans h5
        have h8 : c' ≤ 1 := min_le_right _ _
        nlinarith
      have e : deriv B s * v + (((deriv τ s.re * v.re : ℝ) : ℂ) * (s + m - B s) + (τ s.re : ℂ) * (v - deriv B s * v)) = β * v + ((deriv τ s.re * v.re : ℝ) : ℂ) * (s + m - B s) := by rw [hβ]; ring
      rw [e]
      by_cases h4 : ρ / 4 ≤ s.re ∧ s.re ≤ ρ / 2
      · have h5 := hN s h4.1 h4.2
        have h6 : (s + m - B s).im = (s - B s).im := by simp
        have h7 : (s + m - B s).re = (s - B s).re + m := by simp; ring
        refine form_pos c0 hβ1 (t5 _).1 (t5 _).2 (N := N) (by rw [h6]; exact (abs_im_le_norm _).trans h5) ?_ hv
        rw [h7, hm]
        have := (abs_le.1 ((abs_re_le_norm _).trans h5)).1
        linarith
      · have h5 : deriv τ s.re = 0 := by
          rcases not_and_or.1 h4 with h | h
          · have e : τ =ᶠ[𝓝 s.re] fun _ => 0 := by filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy using t3 y (le_of_lt hy)
            rw [e.deriv_eq, deriv_const]
          · have e : τ =ᶠ[𝓝 s.re] fun _ => 1 := by filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy using t4 y (le_of_lt hy)
            rw [e.deriv_eq, deriv_const]
        rw [h5]
        have h6 := form_pos (t := 0) (T := 0) (N := 0) (γ := 0) c0 hβ1 le_rfl le_rfl (by simp) (by simp) hv
        simpa using h6
    · have h1 : (fun t : ℝ => E (s + t * v)) =ᶠ[𝓝 0] fun t : ℝ => s + t * v + m := by
        have h2 : ∀ᶠ t : ℝ in 𝓝 0, ρ / 2 < (s + t * v).re := by
          have h3 : ContinuousAt (fun t : ℝ => (s + t * v).re) 0 := by fun_prop
          exact h3.eventually_const_lt (by simp only [h00]; linarith)
        filter_upwards [h2] with t ht using e2 _ ht.le
      refine ⟨v, (hline.add_const (m : ℂ)).congr_of_eventuallyEq h1, fun hv => ?_⟩
      rw [mul_conj, ofReal_re]; exact normSq_pos.2 hv
  have hsm : ∀ s : ℂ, 0 < s.re → ContDiffAt ℝ ∞ E s := fun s hs => by
    rcases lt_or_ge s.re ρ with h | h
    · have hB : ContDiffAt ℝ ∞ B s := (CoverFacts.hol_real le_rfl (hBd.analyticAt (hSo.mem_nhds (show |s.re| < ρ by rwa [abs_of_pos hs])))).1
      have hτ : ContDiffAt ℝ ∞ (fun s : ℂ => (τ s.re : ℂ)) s := ofRealCLM.contDiff.contDiffAt.comp s (t1.contDiffAt.comp s reCLM.contDiff.contDiffAt)
      exact hB.add (hτ.mul ((contDiffAt_id.add contDiffAt_const).sub hB))
    · refine (contDiffAt_id.add contDiffAt_const : ContDiffAt ℝ ∞ (fun s : ℂ => s + m) s).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show ρ / 2 < s.re by linarith)] with z hz using e2 z (le_of_lt hz)
  refine ⟨E, m, hsm, e1, e2, fun s hs => ?_, fun s hs => ?_, fun s s' hs hs' hne => ?_, fun s hs h0 => ?_⟩
  · have h1 : (s + 2 * π * I).re = s.re := by simp
    rcases lt_or_ge s.re ρ with h | h
    · simp only [hE, h1, hp s (by rwa [abs_of_pos hs])]; ring
    · rw [e2 _ (by rw [h1]; linarith), e2 _ (by linarith)]; ring
  · rcases lt_or_ge s.re ρ with h | h
    · have h1 := hpos s ⟨hs, h⟩
      have h2 : (E s).re = (1 - τ s.re) * (B s).re + τ s.re * (s.re + m) := by simp only [hE]; rw [add_re, re_ofReal_mul, sub_re, add_re, ofReal_re]; ring
      have h3 := t2 s.re
      rw [h2]
      rcases h3.1.eq_or_lt with h4 | h4
      · rw [← h4]; simpa using h1
      · have : 0 < τ s.re * (s.re + m) := by positivity
        nlinarith [mul_nonneg (sub_nonneg.2 h3.2) h1.le]
    · rw [e2 _ (by linarith), add_re, ofReal_re]; linarith
  · set v := s' - s with hv
    have hv0 : v ≠ 0 := sub_ne_zero.2 hne.symm
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (s + t * v).re := fun t ht => by
      have : (s + t * v).re = (1 - t) * s.re + t * s'.re := by rw [hv]; simp; ring
      rw [this]
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]; simpa using hs
      · nlinarith [ht.2, mul_pos h hs', mul_nonneg (sub_nonneg.2 ht.2) hs.le]
    set f : ℝ → ℝ := fun t => (E (s + t * v) * conj v).re with hf
    have hfd : ∀ t ∈ Icc (0 : ℝ) 1, ∃ L : ℝ, HasDerivAt f L t ∧ 0 < L := fun t ht => by
      obtain ⟨L, h1, h2⟩ := hD (s + t * v) v (hm t ht)
      have h3 : HasDerivAt (fun u : ℝ => E (s + u * v)) L t := by
        have h4 : HasDerivAt (fun u : ℝ => u - t) 1 t := (hasDerivAt_id t).sub_const t
        have h5 : HasDerivAt (fun u : ℝ => E (s + t * v + u * v)) L ((fun u : ℝ => u - t) t) := by simpa only [sub_self] using h1
        have h6 := HasDerivAt.scomp (g₁ := fun u : ℝ => E (s + t * v + u * v)) (h := fun u : ℝ => u - t) t h5 h4
        rw [one_smul] at h6
        refine h6.congr_of_eventuallyEq (.of_forall fun u => ?_)
        simp only [Function.comp]; congr 1; push_cast; ring
      exact ⟨_, reCLM.hasFDerivAt.comp_hasDerivAt t (h3.mul_const (conj v)), h2 hv0⟩
    have h1 : StrictMonoOn f (Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun t ht => ?_) fun t ht => ?_
      · obtain ⟨L, h, -⟩ := hfd t ht; exact h.continuousAt.continuousWithinAt
      · rw [interior_Icc] at ht
        obtain ⟨L, h, h'⟩ := hfd t (Ioo_subset_Icc_self ht); rwa [h.deriv]
    have h2 := h1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
    simp only [hf, ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul] at h2
    rw [show s + v = s' by rw [hv]; ring] at h2
    rw [sub_mul, sub_re]; linarith
  · -- the derivative is injective
    obtain ⟨v, hv, hv0⟩ : ∃ v, fderiv ℝ E s v = 0 ∧ v ≠ 0 := by
      by_contra! hcon
      have h1 : Function.Injective (fderiv ℝ E s) := (injective_iff_map_eq_zero _).2 hcon
      have h2 : LinearMap.ker (fderiv ℝ E s : ℂ →ₗ[ℝ] ℂ) = ⊥ := LinearMap.ker_eq_bot.2 h1
      exact (LinearMap.bot_lt_ker_of_det_eq_zero (f := (fderiv ℝ E s : ℂ →ₗ[ℝ] ℂ)) h0).ne' h2
    obtain ⟨L, h1, h2⟩ := hD s v hs
    have hline : HasDerivAt (fun t : ℝ => s + t * v) v 0 := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 (0 : ℝ) := ofRealCLM.hasDerivAt
      simpa using (h0.mul_const v).const_add s
    have h3 : HasFDerivAt E (fderiv ℝ E s) (s + ((0 : ℝ) : ℂ) * v) := by
      simpa using ((hsm s hs).differentiableAt (by simp)).hasFDerivAt
    have h4 := (h3.comp_hasDerivAt (0 : ℝ) hline).unique h1
    have h5 := h2 hv0
    rw [← h4, hv, zero_mul, zero_re] at h5
    exact lt_irrefl _ h5

end MLC.Ub

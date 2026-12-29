module

public import MLC.ArZD

@[expose] public section

/-! # Derivatives `z ↦ α z + β z̄` with `0 < |β| < |α|`

* `Gd Φ z`: `Φ` has such a real derivative at `z`;
* `Gd.fwd`, `Gd.bwd`: this is transported by `Φ ∘ g = R ∘ Φ`, `g` and `R` holomorphic with nonzero derivative;
* **`no_fold`: it cannot hold both at a simple critical point and at the critical value.** -/

open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar

/-- the real linear map `z ↦ α z + β z̄` -/
def rl (α β : ℂ) : ℂ →L[ℝ] ℂ := (α • (ContinuousLinearMap.id ℝ ℂ)) + β • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] lemma rl_apply (α β z : ℂ) : rl α β z = α * z + β * conj z := by simp [rl]

/-- every real linear map has this form -/
lemma exists_rl (L : ℂ →L[ℝ] ℂ) : ∃ α β, L = rl α β := by
  refine ⟨(L 1 - I * L I) / 2, (L 1 + I * L I) / 2, ContinuousLinearMap.ext fun z => ?_⟩
  have h1 : L z = z.re * L 1 + z.im * L I := by
    conv_lhs => rw [← re_add_im z, show (z.re : ℂ) + z.im * I = z.re • (1 : ℂ) + z.im • I by simp]
    rw [map_add, map_smul, map_smul]; simp
  have h2 : z = z.re + z.im * I := (re_add_im z).symm
  have h3 : conj z = z.re - z.im * I := by
    apply Complex.ext <;> simp
  rw [rl_apply, h1, h3]
  linear_combination (-(L 1 - I * L I) / 2) * h2 + (z.im * L I) * I_sq

/-- the real derivative at `z` is `α z + β z̄` with `0 < |β| < |α|` -/
def Gd (Φ : ℂ → ℂ) (z : ℂ) : Prop := ∃ α β : ℂ, β ≠ 0 ∧ ‖β‖ < ‖α‖ ∧ HasFDerivAt Φ (rl α β) z

lemma rl_ne {α β z : ℂ} (h : ‖β‖ < ‖α‖) (hz : z ≠ 0) : rl α β z ≠ 0 := fun e => by
  rw [rl_apply] at e
  have h1 : ‖α * z‖ = ‖β * conj z‖ := by rw [eq_neg_of_add_eq_zero_left e, norm_neg]
  rw [norm_mul, norm_mul, RCLike.norm_conj] at h1
  exact h.ne' (mul_right_cancel₀ (norm_ne_zero_iff.2 hz) h1)

/-- composition with holomorphic maps on both sides -/
lemma Gd.comp {Φ g R : ℂ → ℂ} {z a c : ℂ} (h : Gd Φ (g z)) (hg : HasDerivAt g a z) (ha : a ≠ 0) (hR : HasDerivAt R c (Φ (g z))) (hc : c ≠ 0) : Gd (fun w => R (Φ (g w))) z := by
  obtain ⟨α, β, h1, h2, h3⟩ := h
  refine ⟨c * α * a, c * β * conj a, mul_ne_zero (mul_ne_zero hc h1) ((map_ne_zero _).2 ha), ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
    have := norm_pos_iff.2 ha; have := norm_pos_iff.2 hc
    gcongr
  · have h1 := (hR.hasFDerivAt.restrictScalars ℝ).comp z (h3.comp z (hg.hasFDerivAt.restrictScalars ℝ))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp; ring

lemma Gd.congr {Φ Ψ : ℂ → ℂ} {z : ℂ} (h : Gd Φ z) (he : Ψ =ᶠ[𝓝 z] Φ) : Gd Ψ z := let ⟨α, β, h1, h2, h3⟩ := h; ⟨α, β, h1, h2, h3.congr_of_eventuallyEq he⟩

/-- local inverses -/
lemma loc_inv {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (h : deriv g z ≠ 0) : ∃ k : ℂ → ℂ, HasDerivAt k (deriv g z)⁻¹ (g z) ∧ k (g z) = z ∧ (∀ᶠ w in 𝓝 (g z), g (k w) = w) ∧ ∀ᶠ u in 𝓝 z, k (g u) = u := by
  have h1 := hg.hasStrictDerivAt
  refine ⟨h1.localInverse g (deriv g z) z h, (h1.to_localInverse h).hasDerivAt, ?_, ?_, ?_⟩
  · exact HasStrictFDerivAt.localInverse_apply_image (h1.hasStrictFDerivAt_equiv h)
  · exact HasStrictFDerivAt.eventually_right_inverse (h1.hasStrictFDerivAt_equiv h)
  · exact HasStrictFDerivAt.eventually_left_inverse (h1.hasStrictFDerivAt_equiv h)

theorem Gd.fwd {Φ g R : ℂ → ℂ} {z : ℂ} (h : Gd Φ z) (hg : AnalyticAt ℂ g z) (ha : deriv g z ≠ 0) (hR : DifferentiableAt ℂ R (Φ z)) (hc : deriv R (Φ z) ≠ 0) (he : ∀ᶠ w in 𝓝 z, Φ (g w) = R (Φ w)) : Gd Φ (g z) := by
  obtain ⟨k, k1, k2, k3, -⟩ := loc_inv hg ha
  have h1 : Gd (fun w => R (Φ (k w))) (g z) := Gd.comp (g := k) (z := g z) (by rwa [k2]) k1 (inv_ne_zero ha) (by rw [k2]; exact hR.hasDerivAt) hc
  have h2 : Tendsto k (𝓝 (g z)) (𝓝 z) := by have := k1.continuousAt.tendsto; rwa [k2] at this
  refine h1.congr ?_
  filter_upwards [k3, h2.eventually he] with w w1 w2
  rw [← w2, w1]

theorem Gd.bwd {Φ g R : ℂ → ℂ} {z : ℂ} (h : Gd Φ (g z)) (hΦ : ContinuousAt Φ z) (hg : DifferentiableAt ℂ g z) (ha : deriv g z ≠ 0) (hR : AnalyticAt ℂ R (Φ z)) (hc : deriv R (Φ z) ≠ 0) (he : ∀ᶠ w in 𝓝 z, Φ (g w) = R (Φ w)) : Gd Φ z := by
  obtain ⟨k, k1, k2, -, k4⟩ := loc_inv hR hc
  have h1 : Gd (fun w => k (Φ (g w))) z := Gd.comp h hg.hasDerivAt ha (by rw [he.self_of_nhds]; exact k1) (inv_ne_zero hc)
  refine h1.congr ?_
  filter_upwards [he, hΦ.eventually k4] with w w1 w2
  rw [w1, w2]

/-- **no such derivative at a simple critical point and at its value** -/
theorem no_fold {Φ g R : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0) (hg : Tendsto (fun z => (g z - g 0) / z ^ 2) (𝓝[≠] 0) (𝓝 c)) (hR : AnalyticAt ℂ R (Φ 0)) (he : ∀ᶠ w in 𝓝 0, Φ (g w) = R (Φ w))
    (h0 : Gd Φ 0) (h1 : Gd Φ (g 0)) : False := by
  obtain ⟨α, β, hβ, hαβ, hD⟩ := h0
  obtain ⟨α₁, β₁, -, hαβ₁, hD₁⟩ := h1
  set w₀ := Φ 0 with hw₀
  -- `R w - R w₀ = (w - w₀) Q w`
  set Q := dslope R w₀ with hQ
  obtain ⟨U, hU, hUR⟩ : ∃ U ∈ 𝓝 w₀, DifferentiableOn ℂ R U := by
    obtain ⟨U, hU, h⟩ := (hR.eventually_analyticAt).exists_mem
    exact ⟨U, hU, fun w hw => (h w hw).differentiableAt.differentiableWithinAt⟩
  have hQU : DifferentiableOn ℂ Q U := (differentiableOn_dslope hU).2 hUR
  have hQc : ContinuousAt Q w₀ := (hQU.differentiableAt hU).continuousAt
  set Q₁ := dslope Q w₀ with hQ₁
  have hQ₁c : ContinuousAt Q₁ w₀ := (((differentiableOn_dslope hU).2 hQU).differentiableAt hU).continuousAt
  have eR : ∀ w, R w - R w₀ = (w - w₀) * Q w := fun w => (sub_smul_dslope R w₀ w).symm
  have eQ : ∀ w, Q w - Q w₀ = (w - w₀) * Q₁ w := fun w => (sub_smul_dslope Q w₀ w).symm
  have hΦc : ContinuousAt Φ 0 := hD.continuousAt
  -- the times
  set t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with ht
  have t0 : ∀ n, 0 < t n := fun n => by positivity
  have tc : ∀ n, (t n : ℂ) ≠ 0 := fun n => by exact_mod_cast (t0 n).ne'
  have tl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tlc : Tendsto (fun n => (t n : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp tl
    rwa [ofReal_zero] at this
  have key : ∀ e : ℂ, e ≠ 0 → rl α₁ β₁ (c * e ^ 2) = rl α β e ^ 2 * Q₁ w₀ := fun e he0 => by
    have v0 : Tendsto (fun n => (t n : ℂ) * e) atTop (𝓝 0) := by simpa using tlc.mul_const e
    have v1 : Tendsto (fun n => (t n : ℂ) * e) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨v0, .of_forall fun n => mul_ne_zero (tc n) he0⟩
    -- the first order at `0`
    have a1 : Tendsto (fun n => (Φ (t n * e) - w₀) / t n) atTop (𝓝 (rl α β e)) := by
      have := hD.hasFDerivWithinAt (s := univ) |>.lim (l := atTop) (c := fun n => (t n)⁻¹) (d := fun n => (t n : ℂ) * e) (v := e) v0 (.of_forall fun _ => mem_univ _)
        (tendsto_const_nhds.congr fun n => by rw [real_smul, ofReal_inv, inv_mul_cancel_left₀ (tc n)])
      refine this.congr fun n => ?_
      rw [zero_add, real_smul, ofReal_inv, inv_mul_eq_div]
    -- the second order at the value
    have a2 : Tendsto (fun n => (Φ (g (t n * e)) - Φ (g 0)) / (t n : ℂ) ^ 2) atTop (𝓝 (rl α₁ β₁ (c * e ^ 2))) := by
      have b1 : Tendsto (fun n => (g (t n * e) - g 0) / (t n * e) ^ 2) atTop (𝓝 c) := hg.comp v1
      have b2 : Tendsto (fun n => g (t n * e) - g 0) atTop (𝓝 0) := by
        have := b1.mul (v0.pow 2)
        rw [zero_pow two_ne_zero, mul_zero] at this
        exact this.congr fun n => div_mul_cancel₀ _ (pow_ne_zero 2 (mul_ne_zero (tc n) he0))
      have := hD₁.hasFDerivWithinAt (s := univ) |>.lim (l := atTop) (c := fun n => (t n ^ 2)⁻¹) (d := fun n => g (t n * e) - g 0) (v := c * e ^ 2) b2 (.of_forall fun _ => mem_univ _)
        ((b1.mul_const (e ^ 2)).congr fun n => by rw [real_smul, ofReal_inv, ofReal_pow]; have := tc n; field_simp)
      refine this.congr fun n => ?_
      rw [add_sub_cancel, real_smul, ofReal_inv, ofReal_pow, inv_mul_eq_div]
    have hΦv : Tendsto (fun n => Φ (t n * e)) atTop (𝓝 w₀) := hΦc.tendsto.comp v0
    have hev : ∀ᶠ n in atTop, Φ (g (t n * e)) - Φ (g 0) = (Φ (t n * e) - w₀) * Q (Φ (t n * e)) := by
      filter_upwards [v0.eventually he] with n hn
      rw [hn, he.self_of_nhds, ← eR]
    have hD0 := rl_ne hαβ he0
    -- `Q w₀ = 0`
    have hQ0 : Q w₀ = 0 := by
      have b1 : Tendsto (fun n => (t n : ℂ) * ((Φ (g (t n * e)) - Φ (g 0)) / (t n : ℂ) ^ 2)) atTop (𝓝 0) := by simpa using tlc.mul a2
      have b2 : Tendsto (fun n => (Φ (t n * e) - w₀) / t n * Q (Φ (t n * e))) atTop (𝓝 (rl α β e * Q w₀)) := a1.mul (hQc.tendsto.comp hΦv)
      have b3 := tendsto_nhds_unique (b2.congr' (by filter_upwards [hev] with n hn; rw [hn]; have := tc n; field_simp)) b1
      exact (mul_eq_zero.1 b3).resolve_left hD0
    have b2 : Tendsto (fun n => ((Φ (t n * e) - w₀) / t n) ^ 2 * Q₁ (Φ (t n * e))) atTop (𝓝 (rl α β e ^ 2 * Q₁ w₀)) := (a1.pow 2).mul (hQ₁c.tendsto.comp hΦv)
    refine tendsto_nhds_unique a2 (b2.congr' ?_)
    filter_upwards [hev] with n hn
    have h5 := eQ (Φ (t n * e))
    rw [hQ0, sub_zero] at h5
    rw [hn, h5]; have := tc n; field_simp
  have k1 := key 1 one_ne_zero
  have k2 := key I I_ne_zero
  have e1 : rl α₁ β₁ (c * I ^ 2) = -rl α₁ β₁ (c * 1 ^ 2) := by rw [← map_neg]; congr 1; rw [I_sq]; ring
  rw [e1, k1] at k2
  simp only [rl_apply, map_one, conj_I] at k2
  have k3 : 4 * (α * β) * Q₁ w₀ = 0 := by linear_combination -k2 - ((α - β) ^ 2 * Q₁ w₀) * I_sq
  have hα : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαβ)
  have k4 : Q₁ w₀ = 0 := (mul_eq_zero.1 k3).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero hα hβ))
  rw [k4, mul_zero] at k1
  exact rl_ne hαβ₁ (mul_ne_zero hc (pow_ne_zero 2 one_ne_zero)) k1

end MLC.Ar

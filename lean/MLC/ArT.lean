module

public import MLC.ArS
public import MLC.FbrA

@[expose] public section

/-! # Disks in a plane domain: one more omitted point

`Ω` is an open set of the plane, `φ : 𝔻 → Ω` with `φ(0) = z`; the largest `|φ'(0)|` is a function of the hyperbolic density.
* `omit_le`: a map `𝔻 → 𝔻 ∖ {u}` with `g(0) = 0` has `|g'(0)| ≤ 2√|u| / (1 + |u|)`;
* `gain`: **if the disks `φ` omit a point of `Ω` at bounded distance from `z`, there are disks in `Ω` with a definitely larger derivative**;
* `omit_two`: an upper bound for `|φ'(0)|` if `Ω` omits two points. -/

open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar

lemma b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos

/-- Schwarz-Pick at `0` -/
lemma sp_zero {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1)) (hm : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ ≤ 1) : ‖deriv k 0‖ ≤ 1 - ‖k 0‖ ^ 2 := by
  have h0 : ‖k 0‖ ≤ 1 := hm 0 b0
  have h1 : 0 ≤ 1 - ‖k 0‖ ^ 2 := by nlinarith [norm_nonneg (k 0)]
  have hd := (hk.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have h2 : Tendsto (fun z => ‖slope k 0 z‖ ^ 2 * (1 - ‖z‖ ^ 2)) (𝓝[≠] 0) (𝓝 (‖deriv k 0‖ ^ 2 * (1 - ‖(0 : ℂ)‖ ^ 2))) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).norm.pow 2).mul (((continuous_const.sub (continuous_norm.pow 2)).tendsto 0).mono_left nhdsWithin_le_nhds)
  have h3 : Tendsto (fun z => (1 - ‖k z‖ ^ 2) * (1 - ‖k 0‖ ^ 2)) (𝓝[≠] 0) (𝓝 ((1 - ‖k 0‖ ^ 2) * (1 - ‖k 0‖ ^ 2))) :=
    (tendsto_const_nhds.sub ((hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).norm.pow 2)).mul_const _
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z hz hz1
    have h5 := Pick.pick' hk (fun z hz => hm z (mem_ball_zero_iff.2 hz)) (mem_ball_zero_iff.1 hz1) (show ‖(0 : ℂ)‖ < 1 by simp)
    have h6 : 0 < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.2 hz) 2
    have h7 : ‖slope k 0 z‖ ^ 2 * ‖z‖ ^ 2 = ‖k z - k 0‖ ^ 2 := by
      rw [slope_def_field, sub_zero, norm_div, div_pow, div_mul_cancel₀ _ h6.ne']
    rw [norm_zero, sub_zero] at h5
    refine le_of_mul_le_mul_right ?_ h6
    calc ‖slope k 0 z‖ ^ 2 * (1 - ‖z‖ ^ 2) * ‖z‖ ^ 2 = ‖k z - k 0‖ ^ 2 * ((1 - ‖z‖ ^ 2) * (1 - 0 ^ 2)) := by rw [← h7]; ring
      _ ≤ _ := h5
      _ = _ := by ring)
  rw [norm_zero] at h4
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) h1 two_ne_zero).1 (by nlinarith)

theorem omit_le {g : ℂ → ℂ} {u : ℂ} (hg : DifferentiableOn ℂ g (ball 0 1)) (hm : MapsTo g (ball 0 1) (ball 0 1)) (h0 : g 0 = 0) (hu : ‖u‖ < 1) (ho : ∀ t ∈ ball (0 : ℂ) 1, g t ≠ u) :
    ‖deriv g 0‖ * (1 + ‖u‖) ≤ 2 * Real.sqrt ‖u‖ := by
  have hu0 : u ≠ 0 := fun h => ho 0 b0 (h0.trans h.symm)
  have hden : ∀ t ∈ ball (0 : ℂ) 1, 1 - conj u * g t ≠ 0 := fun t ht => Pick.den_ne hu (mem_ball_zero_iff.1 (hm ht))
  set T : ℂ → ℂ := fun t => (g t - u) / (1 - conj u * g t)
  have hT : DifferentiableOn ℂ T (ball 0 1) := (hg.sub_const u).div ((differentiableOn_const _).sub (hg.const_mul _)) hden
  have hT0 : T 0 = -u := by simp [T, h0]
  have hTn : ∀ t ∈ ball (0 : ℂ) 1, T t ≠ 0 := fun t ht => div_ne_zero (sub_ne_zero.2 (ho t ht)) (hden t ht)
  have hT1 : ∀ t ∈ ball (0 : ℂ) 1, ‖T t‖ ≤ 1 := fun t ht => by
    have := Pick.φ_lt (a := u) hu (mem_ball_zero_iff.1 (hm ht))
    exact this.le
  obtain ⟨l, hl, hl2⟩ := Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, b0⟩ hT hTn
  set k : ℂ → ℂ := fun t => exp (l t / 2)
  have hk : DifferentiableOn ℂ k (ball 0 1) := (hl.div_const 2).cexp
  have hk2 : ∀ t ∈ ball (0 : ℂ) 1, k t ^ 2 = T t := fun t ht => by
    rw [← exp_nat_mul, ← hl2 t ht]; congr 1; push_cast; ring
  have hk1 : ∀ t ∈ ball (0 : ℂ) 1, ‖k t‖ ≤ 1 := fun t ht => by
    have := hT1 t ht
    rw [← hk2 t ht, norm_pow] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hkn : ‖k 0‖ ^ 2 = ‖u‖ := by rw [← norm_pow, hk2 0 b0, hT0, norm_neg]
  have hks : ‖k 0‖ = Real.sqrt ‖u‖ := by rw [← hkn, Real.sqrt_sq (norm_nonneg _)]
  have h1 := sp_zero hk hk1
  rw [hkn] at h1
  -- the two derivatives of `T`
  have d1 := (hg.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have d2 : HasDerivAt T (deriv g 0 * (1 - conj u * u)) 0 := by
    have := (d1.sub_const u).div ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (d1.const_mul (conj u))) (hden 0 b0)
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, h0, mul_zero, sub_zero, zero_sub, one_pow, div_one]; ring
  have d3 := ((hk.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt).pow 2
  have e : T =ᶠ[𝓝 0] fun t => k t ^ 2 := by filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (hk2 t ht).symm
  have d4 := d2.unique (d3.congr_of_eventuallyEq e)
  have hcu : (1 : ℂ) - conj u * u = ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; ring
  have hp := Pick.pos hu
  have h2 := congrArg norm d4
  rw [hcu, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le] at h2
  simp only [norm_mul, norm_pow] at h2
  have h3 : ‖deriv g 0‖ * (1 - ‖u‖ ^ 2) ≤ 2 * Real.sqrt ‖u‖ * (1 - ‖u‖) := by
    rw [h2, hks]
    have : ‖((2 : ℕ) : ℂ)‖ = 2 := by simp
    rw [this]
    simp only [Nat.add_one_sub_one, pow_one]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 - ‖u‖ by linarith)
  calc _ = ‖deriv g 0‖ * (1 - ‖u‖ ^ 2) := by ring
    _ ≤ _ := h3

/-- one step of a chain in the covering disk -/
lemma chain_step {a b : ℂ} {F : ℂ → ℂ} {t : ℂ} (hF : DifferentiableOn ℂ F (ball 0 1)) (hm : MapsTo F (ball 0 1) (ball 0 1)) (h0 : F 0 = a) (ht : ‖t‖ ≤ 1 / 2) (hb : F t = b) : (1 - ‖a‖ ^ 2) / 3 ≤ 1 - ‖b‖ ^ 2 := by
  have ht1 : ‖t‖ < 1 := by linarith
  have h1 := Pick.pick hF (fun z hz => mem_ball_zero_iff.1 (hm (mem_ball_zero_iff.2 hz))) ht1 (show ‖(0 : ℂ)‖ < 1 by simp)
  rw [h0, hb, norm_zero, sub_zero] at h1
  have ha1 : ‖a‖ < 1 := by rw [← h0]; exact mem_ball_zero_iff.1 (hm b0)
  have hb1 : ‖b‖ < 1 := by rw [← hb]; exact mem_ball_zero_iff.1 (hm (mem_ball_zero_iff.2 ht1))
  have pa := Pick.pos ha1; have pb := Pick.pos hb1
  set m := 1 - ‖a‖ ^ 2; set n := 1 - ‖b‖ ^ 2
  have ht2 : ‖t‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg t]
  have h2 : ‖b - a‖ ^ 2 * 3 ≤ n * m := by nlinarith [mul_pos pb pa, sq_nonneg ‖b - a‖]
  have h3 : |‖b‖ - ‖a‖| ≤ ‖b - a‖ := abs_norm_sub_norm_le b a
  have h4 : (m - n) ^ 2 ≤ 4 * ‖b - a‖ ^ 2 := by
    have e : m - n = (‖b‖ - ‖a‖) * (‖b‖ + ‖a‖) := by simp only [m, n]; ring
    rw [e, mul_pow]
    have h5 : (‖b‖ - ‖a‖) ^ 2 ≤ ‖b - a‖ ^ 2 := by rw [← sq_abs]; gcongr
    have h6 : (‖b‖ + ‖a‖) ^ 2 ≤ 4 := by nlinarith [norm_nonneg a, norm_nonneg b]
    nlinarith [sq_nonneg (‖b‖ - ‖a‖), sq_nonneg (‖b‖ + ‖a‖)]
  by_contra! h5
  nlinarith

/-- **the gain at an omitted point** that lies in the covering disk at `u` -/
lemma gain_pt {Ω : Set ℂ} {P φ : ℂ → ℂ} (U : Cusp.Univ Ω P) {ε : ℝ} (ε0 : 0 < ε) {u p : ℂ} (hu : ‖u‖ < 1) (hPu : P u = p) (h1 : ε ≤ 1 - ‖u‖ ^ 2) (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφm : MapsTo φ (ball 0 1) Ω) (hφ0 : φ 0 = P 0)
    (ho : ∀ t ∈ ball (0 : ℂ) 1, φ t ≠ p) : ‖deriv φ 0‖ ≤ (1 - ε ^ 2 / 32) * ‖deriv P 0‖ := by
  obtain ⟨g, g1, g2, g3, g4⟩ := U.lift φ hφ hφm 0 b0 0 b0 hφ0.symm
  have h2 := omit_le g1 g2 g4 hu fun t ht h => ho t ht (by rw [← g3 t ht, h, hPu])
  have h3 : HasDerivAt φ (deriv P 0 * deriv g 0) 0 := by
    have d1 := (g1.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
    have d2 : HasDerivAt P (deriv P (g 0)) (g 0) := (U.diff.differentiableAt (isOpen_ball.mem_nhds (g2 b0))).hasDerivAt
    have := d2.comp 0 d1
    rw [g4] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (g3 t ht).symm
  rw [h3.deriv, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  -- the numerical bound
  have hw0 : 0 ≤ ‖u‖ := norm_nonneg u
  set w := Real.sqrt ‖u‖
  have hw : w ^ 2 = ‖u‖ := Real.sq_sqrt hw0
  have hwn : 0 ≤ w := Real.sqrt_nonneg _
  have hw1 : w < 1 := by nlinarith
  rw [← hw] at h1 h2
  have h4 : ε ≤ 4 * (1 - w) := by nlinarith [pow_nonneg hwn 2, pow_nonneg hwn 3]
  have h5 : ε ^ 2 / 16 ≤ (1 - w) ^ 2 := by nlinarith
  have h6 : (0 : ℝ) < 1 + w ^ 2 := by positivity
  refine le_of_mul_le_mul_right (h2.trans ?_) h6
  nlinarith [pow_pos ε0 2]

theorem gain (J : ℕ) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ (Ω : Set ℂ) (φ : ℂ → ℂ) (z : ℕ → ℂ) (r : ℝ), IsOpen Ω → (Ωᶜ).Nontrivial → 0 < r → (∀ i ≤ J, ball (z i) r ⊆ Ω) → (∀ i < J, ‖z (i + 1) - z i‖ ≤ r / 2) →
    DifferentiableOn ℂ φ (ball 0 1) → MapsTo φ (ball 0 1) Ω → φ 0 = z 0 → (∀ t ∈ ball (0 : ℂ) 1, φ t ≠ z J) →
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) Ω ∧ ψ 0 = z 0 ∧ ‖deriv φ 0‖ ≤ τ * ‖deriv ψ 0‖ := by
  set ε : ℝ := (1 / 3) ^ J with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨1 - ε ^ 2 / 32, by nlinarith, by nlinarith [pow_pos ε0 2], fun Ω φ z r hΩ hn hr hb hs hφ hφm hφ0 ho => ?_⟩
  have hz0 : z 0 ∈ Ω := hb 0 (Nat.zero_le _) (mem_ball_self hr)
  obtain ⟨P, hP0, hP⟩ := Uz.exists_dcov hΩ hn hz0
  have U := hP.univ
  -- the lift of the chain
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have key : ∀ i ≤ J, ∃ a ∈ ball (0 : ℂ) 1, P a = z i ∧ (1 / 3 : ℝ) ^ i ≤ 1 - ‖a‖ ^ 2 := fun i => by
    induction i with
    | zero => exact fun _ => ⟨0, b0, hP0, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨a, ha, hPa, h1⟩ := ih (by omega)
      have hmb : ∀ t ∈ ball (0 : ℂ) 1, z i + r * t ∈ ball (z i) r := fun t ht => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 ht)
      obtain ⟨F, f1, f2, f3, f4⟩ := U.lift (fun t => z i + r * t) (by fun_prop) (fun t ht => hb i (by omega) (hmb t ht)) 0 b0 a ha (by simpa using hPa)
      have ht : ‖(z (i + 1) - z i) / r‖ ≤ 1 / 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]; linarith [hs i (by omega)]
      have ht1 : (z (i + 1) - z i) / r ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
      refine ⟨F ((z (i + 1) - z i) / r), f2 ht1, by rw [f3 _ ht1]; field_simp; ring, ?_⟩
      have h3 := chain_step f1 f2 f4 ht rfl
      rw [pow_succ]; linarith
  obtain ⟨u, hu, hPu, h1⟩ := key J le_rfl
  rw [mem_ball_zero_iff] at hu
  exact ⟨P, U.diff, U.maps, hP0, gain_pt U ε0 hu hPu h1 hφ hφm (hφ0.trans hP0.symm) ho⟩

/-- **an upper bound**: disks that omit two points -/
theorem omit_two (K : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℂ) (a : ℂ), a ≠ 0 → DifferentiableOn ℂ φ (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, φ t ≠ 0 ∧ φ t ≠ a) → ‖φ 0‖ ≤ K * ‖a‖ → ‖deriv φ 0‖ ≤ C * ‖a‖ := by
  obtain ⟨S, hS⟩ := Bd.schottky.disk K
  refine ⟨4 * max S 1, by positivity, fun φ a ha hφ ho h0 => ?_⟩
  have ha' := norm_pos_iff.2 ha
  have h1 := hS (fun t => φ t / a) 0 1 one_pos (hφ.div_const a) (fun t ht => ⟨div_ne_zero (ho t ht).1 ha, fun h => (ho t ht).2 ((div_eq_one_iff_eq ha).1 h)⟩) (by rw [norm_div, div_le_iff₀ ha']; exact h0)
  have h2 : ∀ t ∈ sphere (0 : ℂ) (1 / 4), ‖φ t‖ ≤ max S 1 * ‖a‖ := fun t ht => by
    have := h1 t (by rw [mem_sphere_zero_iff_norm] at ht; rw [mem_ball_zero_iff, ht]; norm_num)
    rw [norm_div, div_le_iff₀ ha'] at this
    exact this.trans (by gcongr; exact le_max_left _ _)
  have h3 := norm_deriv_le_of_forall_mem_sphere_norm_le (show (0 : ℝ) < 1 / 4 by norm_num) (hφ.diffContOnCl_ball (closedBall_subset_ball (by norm_num))) h2
  calc _ ≤ max S 1 * ‖a‖ / (1 / 4) := h3
    _ = _ := by ring

end MLC.Ar

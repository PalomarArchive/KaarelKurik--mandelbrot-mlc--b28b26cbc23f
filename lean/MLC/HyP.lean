module

public import MLC.HyF

@[expose] public section

/-! # The splitting of a hyperbolic set is continuous

For a hyperbolic set in the sense of `HypSet` the hyperplane `ker (ℓ x)` and the line of `e x` are determined by the dynamics, so they depend continuously on `x`. Here this is proved in the operator norm:

* `der_cont`: the derivative of a holomorphic map between Banach spaces is continuous;
* `HypSet.split_near`: `ℓ x'` is close to a multiple of `ℓ x`, and `e x'` to a multiple of `e x`;
* **`HypSet.cont_proj`: the projections `v ↦ ℓ x v • e x` to the unstable lines are continuous in `x`**;
* **`HypSet.cont_split`: if the normalization is continuous, so are `ℓ` and `e`**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar

/-- the derivative of a holomorphic map is continuous -/
lemma der_cont {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {O : Set E} {f : E → E'} (hO : IsOpen O) (hf : DifferentiableOn ℂ f O) {c : E} (hc : c ∈ O) : ContinuousAt (fderiv ℂ f) c := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((hO.eventually_mem hc).and ((hf.differentiableAt (hO.mem_nhds hc)).continuousAt.eventually (ball_mem_nhds _ one_pos)))
  have hd : DifferentiableOn ℂ f (ball c ρ) := hf.mono fun z hz => (h1 z hz).1
  have hb : ∀ z ∈ ball c ρ, ‖f z - f c‖ ≤ 1 := fun z hz => (mem_ball_iff_norm.1 (h1 z hz).2).le
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set s := min (ρ / 2) (ε * ρ ^ 2 / 32) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have key := (lin_near hρ zero_le_one hd hb hs0 (by linarith [min_le_left (ρ / 2) (ε * ρ ^ 2 / 32)])).2
  filter_upwards [ball_mem_nhds c hs0] with g hg
  have hgO : DifferentiableAt ℂ f g := (hd g (ball_subset_ball (by linarith [min_le_left (ρ / 2) (ε * ρ ^ 2 / 32)]) hg)).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith [min_le_left (ρ / 2) (ε * ρ ^ 2 / 32)]) hg))
  have h2 : HasFDerivAt (fun z => f z - fderiv ℂ f c z) (fderiv ℂ f g - fderiv ℂ f c) g := hgO.hasFDerivAt.sub (fderiv ℂ f c).hasFDerivAt
  have h3 : ‖fderiv ℂ f g - fderiv ℂ f c‖ ≤ 16 * 1 / ρ ^ 2 * s := h2.le_of_lip' (by positivity) (by
    filter_upwards [isOpen_ball.mem_nhds hg] with z hz
    have := key g hg z hz
    rw [map_sub] at this
    rwa [show f z - fderiv ℂ f c z - (f g - fderiv ℂ f c g) = f z - f g - (fderiv ℂ f c z - fderiv ℂ f c g) by abel])
  rw [dist_eq_norm]
  calc _ ≤ 16 * 1 / ρ ^ 2 * s := h3
    _ ≤ 16 * 1 / ρ ^ 2 * (ε * ρ ^ 2 / 32) := by gcongr; exact min_le_right _ _
    _ = ε / 2 := by field_simp; norm_num
    _ < ε := half_lt_self hε

section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] {O : Set E} {f : E → E} {S : X ≃ₜ X} {h : X → E} {ℓ : X → E →L[ℂ] ℂ} {e : X → E} {C r : ℝ}

/-- the derivatives of the iterates depend continuously on the point of the hyperbolic set -/
lemma HypSet.der (H : HypSet O f S h ℓ e C r) (n : ℕ) : Continuous fun x => fderiv ℂ f^[n] (h x) := by
  obtain ⟨h1, h2⟩ := iter_dom H.opn H.dif n
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h3 : h x ∈ {x | ∀ i < n, f^[i] x ∈ O} := fun i _ => by rw [conj_iter (S := S) H.conj]; exact H.mem _
  exact ContinuousAt.comp (g := fderiv ℂ f^[n]) (der_cont h1 h2 h3) H.emb.continuous.continuousAt

/-- the stable part of a vector -/
lemma HypSet.part (H : HypSet O f S h ℓ e C r) (x : X) (v : E) : ℓ x (v - ℓ x v • e x) = 0 ∧ ‖v - ℓ x v • e x‖ ≤ (1 + C * C) * ‖v‖ := by
  obtain ⟨hC, -, -⟩ := H.pos
  obtain ⟨l1, l2, l3⟩ := H.ang x
  refine ⟨by rw [map_sub, map_smul, l1, smul_eq_mul, mul_one, sub_self], (norm_sub_le _ _).trans ?_⟩
  rw [norm_smul]
  have := (ℓ x).le_of_opNorm_le l2 v
  calc ‖v‖ + ‖ℓ x v‖ * ‖e x‖ ≤ ‖v‖ + C * ‖v‖ * C := by gcongr
    _ = _ := by ring

/-- **near `x` the splitting is close to that at `x`** -/
theorem HypSet.split_near (H : HypSet O f S h ℓ e C r) (x : X) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x' in 𝓝 x, ‖ℓ x' - ℓ x' (e x) • ℓ x‖ ≤ ε ∧ ‖e x' - ℓ x (e x') • e x‖ ≤ ε := by
  obtain ⟨hC, hr, hr1⟩ := H.pos
  set A := (1 + C * C) * (C * (C + 1) + (C * (1 + C * C) * C + C)) + (1 + C * C) * (C * (C + 1)) * C with hA
  have hA0 : 0 < A := by positivity
  have hlim : Tendsto (fun n : ℕ => C * A * r ^ n) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul (C * A)
  obtain ⟨n, hn⟩ := (hlim.eventually_le_const hε).exists
  have hrn : r ^ n ≤ 1 := pow_le_one₀ hr.le hr1.le
  have hrn0 : 0 < r ^ n := by positivity
  set σ : X → X := fun x => (S.symm)^[n] x with hσ
  have hσc : Continuous σ := S.symm.continuous.iterate n
  have hSσ : ∀ x, S^[n] (σ x) = x := fun x => (Function.LeftInverse.iterate (g := S) (f := S.symm) S.apply_symm_apply n) x
  have c1 : ∀ᶠ x' in 𝓝 x, ‖fderiv ℂ f^[n] (h x') - fderiv ℂ f^[n] (h x)‖ < 1 := by
    filter_upwards [(H.der n).continuousAt.eventually (ball_mem_nhds _ one_pos)] with x' hx' using mem_ball_iff_norm.1 hx'
  have c2 : ∀ᶠ x' in 𝓝 x, ‖fderiv ℂ f^[n] (h (σ x')) - fderiv ℂ f^[n] (h (σ x))‖ < 1 := by
    filter_upwards [((H.der n).comp hσc).continuousAt.eventually (ball_mem_nhds _ one_pos)] with x' hx' using mem_ball_iff_norm.1 hx'
  filter_upwards [c1, c2] with x' k1 k2
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
    obtain ⟨s0, s1⟩ := H.part x v
    set s := v - ℓ x v • e x with hs
    have e1 : (ℓ x' - ℓ x' (e x) • ℓ x) v = ℓ x' s := by
      rw [hs, map_sub, map_smul]; simp only [sub_apply, smul_apply, smul_eq_mul]; ring
    obtain ⟨m, m1, m2⟩ := H.un n x'
    have e2 : ℓ (S^[n] x') (fderiv ℂ f^[n] (h x') s) = m * ℓ x' s := by
      obtain ⟨p0, -⟩ := H.part x' s
      have p2 := (H.st n x' _ p0).1
      rw [map_sub, map_smul, m1, map_sub, map_smul, map_smul, (H.ang _).1, smul_eq_mul, smul_eq_mul, mul_one] at p2
      linear_combination p2
    have e3 : ‖fderiv ℂ f^[n] (h x') s‖ ≤ (C + 1) * ‖s‖ := by
      have a1 := (H.st n x s s0).2
      have a2 := (fderiv ℂ f^[n] (h x') - fderiv ℂ f^[n] (h x)).le_of_opNorm_le k1.le s
      have a3 : fderiv ℂ f^[n] (h x') s = (fderiv ℂ f^[n] (h x') - fderiv ℂ f^[n] (h x)) s + fderiv ℂ f^[n] (h x) s := by simp
      rw [a3]
      refine (norm_add_le _ _).trans ?_
      have a4 : C * r ^ n * ‖s‖ ≤ C * 1 * ‖s‖ := by gcongr
      linarith
    have e4 : ‖m‖ * ‖ℓ x' s‖ ≤ C * ((C + 1) * ‖s‖) := by
      rw [← norm_mul, ← e2]
      exact ((ℓ _).le_of_opNorm_le (H.ang _).2.1 _).trans (mul_le_mul_of_nonneg_left e3 hC.le)
    rw [e1]
    calc ‖ℓ x' s‖ = 1 * ‖ℓ x' s‖ := (one_mul _).symm
      _ ≤ C * r ^ n * ‖m‖ * ‖ℓ x' s‖ := by gcongr
      _ = C * r ^ n * (‖m‖ * ‖ℓ x' s‖) := by ring
      _ ≤ C * r ^ n * (C * ((C + 1) * ((1 + C * C) * ‖v‖))) := mul_le_mul_of_nonneg_left (e4.trans (by gcongr)) (by positivity)
      _ = C * ((1 + C * C) * (C * (C + 1))) * r ^ n * ‖v‖ := by ring
      _ ≤ C * A * r ^ n * ‖v‖ := by
        gcongr
        rw [hA]
        have : 0 ≤ (1 + C * C) * (C * (1 + C * C) * C + C) + (1 + C * C) * (C * (C + 1)) * C := by positivity
        linarith
      _ ≤ ε * ‖v‖ := by gcongr
  · set u := e (σ x') with hu
    have hu1 : ‖u‖ ≤ C := (H.ang _).2.2
    obtain ⟨m, m1, m2⟩ := H.un n (σ x')
    rw [hSσ] at m1
    have hm0 : m ≠ 0 := by rintro rfl; rw [norm_zero, mul_zero] at m2; exact absurd m2 (by norm_num)
    obtain ⟨m', m1', -⟩ := H.un n (σ x)
    rw [hSσ] at m1'
    obtain ⟨s0, s1⟩ := H.part (σ x) u
    set s := u - ℓ (σ x) u • e (σ x) with hs
    set w := (fderiv ℂ f^[n] (h (σ x')) - fderiv ℂ f^[n] (h (σ x))) u + fderiv ℂ f^[n] (h (σ x)) s with hw
    have hw1 : ‖w‖ ≤ C * (1 + C * C) * C + C := by
      have a1 := (H.st n (σ x) s s0).2
      have a2 := (fderiv ℂ f^[n] (h (σ x')) - fderiv ℂ f^[n] (h (σ x))).le_of_opNorm_le k2.le u
      have a3 : C * r ^ n * ‖s‖ ≤ C * 1 * ((1 + C * C) * C) := by gcongr; exact s1.trans (by gcongr)
      refine (norm_add_le _ _).trans ?_
      linarith
    have e1 : m • e x' = (ℓ (σ x) u * m') • e x + w := by
      rw [← m1, hw, hs, map_sub, map_smul, m1', smul_smul]
      simp only [sub_apply]; abel
    have e2 : m • (e x' - ℓ x (e x') • e x) = w - ℓ x w • e x := by
      have a1 := congrArg (ℓ x) e1
      rw [map_smul, map_add, map_smul, (H.ang x).1, smul_eq_mul, smul_eq_mul, mul_one] at a1
      rw [smul_sub, smul_smul, a1, e1, add_smul]; abel
    have e3 : ‖m‖ * ‖e x' - ℓ x (e x') • e x‖ ≤ (1 + C * C) * (C * (1 + C * C) * C + C) := by
      rw [← norm_smul, e2]; exact (H.part x w).2.trans (by gcongr)
    calc ‖e x' - ℓ x (e x') • e x‖ = 1 * ‖e x' - ℓ x (e x') • e x‖ := (one_mul _).symm
      _ ≤ C * r ^ n * ‖m‖ * ‖e x' - ℓ x (e x') • e x‖ := by gcongr
      _ = C * r ^ n * (‖m‖ * ‖e x' - ℓ x (e x') • e x‖) := by ring
      _ ≤ C * r ^ n * ((1 + C * C) * (C * (1 + C * C) * C + C)) := by gcongr
      _ = C * ((1 + C * C) * (C * (1 + C * C) * C + C)) * r ^ n := by ring
      _ ≤ C * A * r ^ n := by
        gcongr
        rw [hA]
        have : 0 ≤ (1 + C * C) * (C * (C + 1)) + (1 + C * C) * (C * (C + 1)) * C := by positivity
        linarith
      _ ≤ ε := hn

/-- **the projections to the unstable lines are continuous**, in the operator norm. So the hyperplanes `ker (ℓ x)` and the lines of `e x` depend continuously on `x`. -/
theorem HypSet.cont_proj (H : HypSet O f S h ℓ e C r) : Continuous fun x => (ℓ x).smulRight (e x) := by
  obtain ⟨hC, -, -⟩ := H.pos
  refine continuous_iff_continuousAt.2 fun x => Metric.tendsto_nhds.2 fun ε hε => ?_
  set D := 3 * (C * C * C + C + 1) with hD
  have hD0 : 0 < D := by positivity
  filter_upwards [H.split_near x (ε := min 1 (ε / (2 * D))) (lt_min one_pos (by positivity))] with x' ⟨a1, a2⟩
  set η := min 1 (ε / (2 * D)) with hη
  have hη0 : 0 ≤ η := (norm_nonneg _).trans a1
  obtain ⟨l1, l2, l3⟩ := H.ang x
  obtain ⟨l1', l2', l3'⟩ := H.ang x'
  set a := ℓ x' (e x) with ha
  set b := ℓ x (e x') with hb
  set p := ℓ x' - a • ℓ x with hp
  set q := e x' - b • e x with hq
  have ep : ℓ x' = a • ℓ x + p := by rw [hp]; abel
  have eq' : e x' = b • e x + q := by rw [hq]; abel
  have hac : ‖a‖ ≤ C * C := ((ℓ x').le_of_opNorm_le l2' _).trans (by gcongr)
  -- the product of the two factors is close to `1`
  have e1 : a * b - 1 = -(ℓ x' q) := by
    have : ℓ x' (b • e x + q) = 1 := by rw [← eq']; exact l1'
    rw [map_add, map_smul, smul_eq_mul] at this
    linear_combination this
  have e2 : ‖a * b - 1‖ ≤ C * η := by rw [e1, norm_neg]; exact ((ℓ x').le_of_opNorm_le l2' _).trans (by gcongr)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := D * η) (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_) ?_
  · have e3 : ((ℓ x').smulRight (e x') - (ℓ x).smulRight (e x)) v = ((a * b - 1) * ℓ x v) • e x + (a * ℓ x v) • q + p v • e x' := by
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply]
      have h1 : ℓ x' v = a * ℓ x v + p v := by conv_lhs => rw [ep]
                                               simp
      rw [h1, add_smul, add_sub_right_comm]
      congr 1
      conv_lhs => rw [eq']
      rw [smul_add, smul_smul, sub_mul, one_mul, sub_smul]
      rw [show a * ℓ x v * b = a * b * ℓ x v by ring]; abel
    have hv := (ℓ x).le_of_opNorm_le l2 v
    have hpv := p.le_of_opNorm_le a1 v
    rw [e3]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, norm_mul, norm_mul]
    have b1 : ‖a * b - 1‖ * ‖ℓ x v‖ * ‖e x‖ ≤ C * η * (C * ‖v‖) * C := by gcongr
    have b2 : ‖a‖ * ‖ℓ x v‖ * ‖q‖ ≤ C * C * (C * ‖v‖) * η := by gcongr
    have b3 : ‖p v‖ * ‖e x'‖ ≤ η * ‖v‖ * C := by gcongr
    have b4 : 0 ≤ η * ‖v‖ := by positivity
    have b5 : 0 ≤ (C * C * C + 2 * C + 3) * (η * ‖v‖) := by positivity
    rw [hD]
    linarith
  · calc D * η ≤ D * (ε / (2 * D)) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- **the splitting is continuous**, if its normalization is: `ℓ` in the operator norm, and `e` in the norm -/
theorem HypSet.cont_split (H : HypSet O f S h ℓ e C r) (h1 : ∀ x, Tendsto (fun x' => ℓ x' (e x)) (𝓝 x) (𝓝 1)) : Continuous ℓ ∧ Continuous e := by
  have key : ∀ x, Tendsto (fun x' => ℓ x (e x')) (𝓝 x) (𝓝 1) := fun x => by
    have h2 := ((h1 x).inv₀ one_ne_zero)
    rw [inv_one] at h2
    obtain ⟨hC, -, -⟩ := H.pos
    have h3 : Tendsto (fun x' => ℓ x' (e x) * ℓ x (e x')) (𝓝 x) (𝓝 1) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [H.split_near x (ε := ε / (2 * C)) (by positivity)] with x' ⟨_, a2⟩
      have e1 : ℓ x' (e x) * ℓ x (e x') - 1 = -(ℓ x' (e x' - ℓ x (e x') • e x)) := by rw [map_sub, map_smul, (H.ang x').1, smul_eq_mul]; ring
      rw [dist_eq_norm, e1, norm_neg]
      calc _ ≤ C * (ε / (2 * C)) := ((ℓ x').le_of_opNorm_le (H.ang x').2.1 _).trans (by gcongr)
        _ = ε / 2 := by field_simp
        _ < ε := half_lt_self hε
    have h4 := h2.mul h3
    rw [one_mul] at h4
    refine h4.congr' ?_
    filter_upwards [(h1 x).eventually_ne one_ne_zero] with x' hx'
    rw [← mul_assoc, inv_mul_cancel₀ hx', one_mul]
  constructor
  · refine continuous_iff_continuousAt.2 fun x => ?_
    have h2 : Tendsto (fun x' => ℓ x' - ℓ x' (e x) • ℓ x) (𝓝 x) (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
      filter_upwards [H.split_near x (half_pos hε)] with x' hx'
      rw [dist_zero_right]; exact hx'.1.trans_lt (half_lt_self hε)
    have h3 := h2.add ((h1 x).smul_const (ℓ x))
    rw [zero_add, one_smul] at h3
    exact h3.congr fun x' => by abel
  · refine continuous_iff_continuousAt.2 fun x => ?_
    have h2 : Tendsto (fun x' => e x' - ℓ x (e x') • e x) (𝓝 x) (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε => by
      filter_upwards [H.split_near x (half_pos hε)] with x' hx'
      rw [dist_zero_right]; exact hx'.2.trans_lt (half_lt_self hε)
    have h3 := h2.add ((key x).smul_const (e x))
    rw [zero_add, one_smul] at h3
    exact h3.congr fun x' => by abel

end

end MLC.Ar

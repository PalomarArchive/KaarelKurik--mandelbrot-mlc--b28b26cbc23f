module

public import MLC.CpL
public import MLC.QbF

@[expose] public section

/-! # The renormalization operator between slices

`Tan U` is the Banach space of the maps on `U` normalized as `h(z) + z²`, `h(z) = h(0) + O(z³)`.

* `weak_diff`: a locally bounded map into a Banach space is differentiable if it is so after each functional of a norming family;
* `Rop q U`: the renormalization `h ↦ nm (fn h)^[q]`, restricted to `U`, as a map `Tan U' → Tan U`;
* `Dop q U`: its domain: the orbits of the scaled points of `closure U` stay in `U'`. **It is open (`dn_open`), and `Rop` is differentiable on it (`rn_diff`)**;
* `rn_comp`: renormalizations compose;
* `ren_nm`: `ren q g = nm g^[q]` for a normalized `g`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

/-! ## 1. Differentiability by functionals -/

theorem weak_diff {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (e : ι → F →L[ℂ] ℂ) (h1 : ∀ i x, ‖e i x‖ ≤ ‖x‖) (h2 : ∀ x : F, ∀ c, 0 ≤ c → (∀ i, ‖e i x‖ ≤ c) → ‖x‖ ≤ c)
    {f : E → F} {x₀ : E} {δ C : ℝ} (hδ : 0 < δ) (hb : ∀ x ∈ ball x₀ δ, ‖f x‖ ≤ C) (hd : ∀ i, DifferentiableOn ℂ (fun x => e i (f x)) (ball x₀ δ)) : DifferentiableAt ℂ f x₀ := by
  have h0 := mem_ball_self (x := x₀) hδ
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb x₀ h0)
  set φ : ι → E → ℂ := fun i x => e i (f x) with hφ
  set D : ι → E →L[ℂ] ℂ := fun i => fderiv ℂ (φ i) x₀ with hD
  have hdi : ∀ i, HasFDerivAt (φ i) (D i) x₀ := fun i => ((hd i).differentiableAt (isOpen_ball.mem_nhds h0)).hasFDerivAt
  have b1 : ∀ i, ∀ x ∈ ball x₀ δ, ‖φ i x - φ i x₀‖ ≤ 2 * C := fun i x hx => by
    have a1 := (h1 i (f x)).trans (hb x hx)
    have a2 := (h1 i (f x₀)).trans (hb x₀ h0)
    exact (norm_sub_le _ _).trans (by simp only [hφ]; linarith)
  have b2 : ∀ i, ‖D i‖ ≤ 2 * C / δ := fun i => Complex.norm_fderiv_le_div_of_mapsTo_ball (hd i) (fun x hx => by rw [mem_closedBall, dist_eq_norm]; exact b1 i x hx) hδ
  -- the remainder
  have rem : ∀ i, ∀ x ∈ ball x₀ δ, ‖φ i x - φ i x₀ - D i (x - x₀)‖ ≤ 4 * C * (‖x - x₀‖ / δ) ^ 2 := fun i x hx => by
    set ψ : E → ℂ := fun x => φ i x - φ i x₀ - D i (x - x₀) with hψ
    have e0 : ψ x₀ = 0 := by simp [hψ]
    have := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := ψ) (c := x₀) (R₁ := δ) (R₂ := 4 * C) (n := 1) (((hd i).sub_const _).sub ((D i).differentiable.comp (differentiable_id.sub_const x₀)).differentiableOn) (fun x hx => by
      rw [e0, mem_closedBall_zero_iff]
      have a1 := (D i).le_of_opNorm_le (b2 i) (x - x₀)
      have a2 : 2 * C / δ * ‖x - x₀‖ ≤ 2 * C := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hx).le (by positivity)
      exact (norm_sub_le _ _).trans (by linarith [b1 i x hx])) (by
      simp only [e0, sub_zero, pow_one]
      exact (hdi i).isLittleO.norm_right) hx
    rwa [e0, dist_zero_right, dist_eq_norm] at this
  have sep : ∀ x y : F, (∀ i, e i x = e i y) → x = y := fun x y h => sub_eq_zero.1 (norm_le_zero_iff.1 (h2 _ 0 le_rfl fun i => by rw [map_sub, h i, sub_self, norm_zero]))
  -- the derivative in one direction
  have ex : ∀ v : E, ∃ w : F, ∀ i, e i w = D i v := fun v => by
    set K := 4 * C * (‖v‖ / δ) ^ 2 with hK
    have hK0 : 0 ≤ K := by positivity
    set x : ℕ → F := fun n => ((n : ℂ) + 1) • (f (x₀ + ((n : ℂ) + 1)⁻¹ • v) - f x₀) with hx
    have hn1 : ∀ n : ℕ, ((n : ℂ) + 1) ≠ 0 := fun n => by exact_mod_cast n.succ_ne_zero
    have hnn : ∀ n : ℕ, ‖(n : ℂ) + 1‖ = n + 1 := fun n => by
      have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, norm_real, Real.norm_of_nonneg (by positivity)]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖v‖ / δ)
    have key : ∀ n ≥ N₀, ∀ i, ‖e i (x n) - D i v‖ ≤ K / (n + 1) := fun n hn i => by
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hv : ‖((n : ℂ) + 1)⁻¹ • v‖ = ‖v‖ / (n + 1) := by rw [norm_smul, norm_inv, hnn, inv_mul_eq_div]
      have hm : x₀ + ((n : ℂ) + 1)⁻¹ • v ∈ ball x₀ δ := by
        rw [mem_ball_iff_norm, add_sub_cancel_left, hv, div_lt_iff₀ hpos]
        have : (N₀ : ℝ) ≤ n := by exact_mod_cast hn
        rw [div_lt_iff₀ hδ] at hN₀
        nlinarith
      have h3 := rem i _ hm
      rw [add_sub_cancel_left, hv, map_smul] at h3
      have e1 : e i (x n) - D i v = ((n : ℂ) + 1) * (φ i (x₀ + ((n : ℂ) + 1)⁻¹ • v) - φ i x₀ - ((n : ℂ) + 1)⁻¹ • D i v) := by
        simp only [hx, hφ, map_smul, map_sub, smul_eq_mul]
        rw [mul_sub _ _ (((n : ℂ) + 1)⁻¹ * _), mul_inv_cancel_left₀ (hn1 n)]
      rw [e1, norm_mul, hnn]
      calc ((n : ℝ) + 1) * _ ≤ ((n : ℝ) + 1) * (4 * C * (‖v‖ / (n + 1) / δ) ^ 2) := mul_le_mul_of_nonneg_left h3 hpos.le
        _ = K / (n + 1) := by rw [hK]; field_simp
    have hc : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun η hη => ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * K / η)
      refine ⟨max N₀ N₁, fun n hn => ?_⟩
      set m := max N₀ N₁ with hm
      have hmp : (0 : ℝ) < m + 1 := by positivity
      have a1 : 2 * K / (m + 1) < η := by
        rw [div_lt_iff₀ hmp]
        rw [div_lt_iff₀ hη] at hN₁
        have : (N₁ : ℝ) ≤ m := by exact_mod_cast le_max_right _ _
        nlinarith
      refine lt_of_le_of_lt ?_ a1
      rw [dist_eq_norm]
      refine h2 _ _ (by positivity) fun i => ?_
      have a2 := key n ((le_max_left _ _).trans hn) i
      have a3 := key m (le_max_left _ _) i
      have a4 : K / (n + 1) ≤ K / (m + 1) := by have : (m : ℝ) ≤ n := by exact_mod_cast hn
                                                gcongr
      rw [map_sub, show e i (x n) - e i (x m) = (e i (x n) - D i v) - (e i (x m) - D i v) by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [mul_div_assoc]; linarith
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨w, fun i => tendsto_nhds_unique (((e i).continuous.tendsto w).comp hw) ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_ge_atTop N₀).mono fun n hn => key n hn i) ?_
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
    rw [mul_zero] at this
    exact this.congr fun n => mul_one_div K _
  choose L hL using ex
  let L' : E →ₗ[ℂ] F := { toFun := L, map_add' := fun v w => sep _ _ fun i => by rw [map_add, hL, hL, hL, map_add], map_smul' := fun c v => sep _ _ fun i => by rw [map_smul, hL, hL, map_smul]; rfl }
  let L₁ : E →L[ℂ] F := L'.mkContinuous (2 * C / δ) fun v => h2 _ _ (by positivity) fun i => by
    show ‖e i (L v)‖ ≤ _
    rw [hL]; exact (D i).le_of_opNorm_le (b2 i) v
  have h3 : HasFDerivAt (fun x => f x - f x₀ - L₁ (x - x₀)) (0 : E →L[ℂ] F) x₀ := by
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (Asymptotics.IsBigO.of_bound (4 * C / δ ^ 2) ?_) one_lt_two
    filter_upwards [ball_mem_nhds x₀ hδ] with x hx
    refine h2 _ _ (by positivity) fun i => ?_
    have a1 : e i (L₁ (x - x₀)) = D i (x - x₀) := hL _ i
    rw [map_sub, map_sub, a1]
    refine (rem i x hx).trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity)]; field_simp
  have h4 : HasFDerivAt (fun x => L₁ (x - x₀)) L₁ x₀ := L₁.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
  have h5 := (h3.add h4).add_const (f x₀)
  refine (h5.congr_of_eventuallyEq (.of_forall fun x => ?_)).differentiableAt
  simp

variable {U U' : Set ℂ}

/-- **differentiability of a map into a slice**, by the values at the points -/
theorem tan_diff (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Tan U} {x₀ : E} {δ C : ℝ} (hδ : 0 < δ) (hb : ∀ x ∈ ball x₀ δ, ‖f x‖ ≤ C)
    (hd : ∀ z ∈ closure U, DifferentiableOn ℂ (fun x => fn (f x) z) (ball x₀ δ)) : DifferentiableAt ℂ f x₀ := by
  have := complete hU h0
  let e : closure U → Tan U →L[ℂ] ℂ := fun z => (BoundedContinuousFunction.evalCLM ℂ z).comp (Tan U).subtypeL
  have he : ∀ z h, e z h = fn h z - z ^ 2 := fun z h => by rw [fn_of h z.2, add_sub_cancel_right]; rfl
  refine weak_diff e (fun z h => h.1.norm_coe_le_norm z) (fun h c hc H => (BoundedContinuousFunction.norm_le hc).2 H) hδ hb fun z => ?_
  simp only [he]
  exact (hd z z.2).sub_const _

/-! ## 2. The iterates are jointly holomorphic -/

/-- the iterates, as functions of the map and the point -/
lemma iter_an (hU : IsOpen U) (k : Tan U) {z : ℂ} : ∀ n : ℕ, (∀ i < n, (fn k)^[i] z ∈ U) → AnalyticAt ℂ (fun p : Tan U × ℂ => (fn p.1)^[n] p.2) (k, z)
  | 0, _ => analyticAt_snd
  | n + 1, h => by
    have ih := iter_an hU k n fun i hi => h i (hi.trans n.lt_succ_self)
    simp only [iterate_succ_apply']
    exact AnalyticAt.comp (g := fun p : Tan U × ℂ => fn p.1 p.2) (f := fun p : Tan U × ℂ => (p.1, (fn p.1)^[n] p.2)) (joint hU k (h n n.lt_succ_self)) (analyticAt_fst.prod ih)

/-- the derivative in the second variable -/
lemma an_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {J : E × ℂ → ℂ} {p₀ : E × ℂ} (h : AnalyticAt ℂ J p₀) : AnalyticAt ℂ (fun p : E × ℂ => deriv (fun z => J (p.1, z)) p.2) p₀ := by
  have h1 : AnalyticAt ℂ (fun p => fderiv ℂ J p ((0 : E), (1 : ℂ))) p₀ := (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _ |>.comp h.fderiv
  refine h1.congr ?_
  filter_upwards [h.eventually_analyticAt] with p hp
  have h2 : HasDerivAt (fun z : ℂ => (p.1, z)) ((0 : E), (1 : ℂ)) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun z : ℂ => (p.1, z)) p.2 h2).deriv.symm

lemma cf_an (hU : IsOpen U) (k : Tan U) {q : ℕ} (h : ∀ i < q, (fn k)^[i] 0 ∈ U) : AnalyticAt ℂ (fun h : Tan U => cf (fn h)^[q]) k := by
  have h1 := an_snd (an_snd (iter_an hU k q h))
  exact (h1.comp (f := fun h : Tan U => (h, (0 : ℂ))) (analyticAt_id.prod analyticAt_const)).div_const

/-! ## 3. The operator -/

/-- the restriction of a map to `U`, as a point of the slice -/
def res (U : Set ℂ) (g : ℂ → ℂ) : Tan U := open Classical in if h : ∃ k : Tan U, ∀ z ∈ closure U, fn k z = g z then h.choose else 0

/-- **the renormalization operator** -/
def Rop (q : ℕ) (U : Set ℂ) {U' : Set ℂ} (h : Tan U') : Tan U := res U (nm (fn h)^[q])

/-- the domain of the operator -/
def Dop (q : ℕ) (U : Set ℂ) {U' : Set ℂ} (h : Tan U') : Prop := cf (fn h)^[q] ≠ 0 ∧ ∀ z ∈ closure U, ∀ i < q, (fn h)^[i] (z / cf (fn h)^[q]) ∈ U'

section
variable {q : ℕ} {h : Tan U'}

lemma Dop.crit (H : Dop q U h) (h0 : (0 : ℂ) ∈ U) : ∀ i < q, (fn h)^[i] 0 ∈ U' := fun i hi => by simpa using H.2 0 (subset_closure h0) i hi

/-- the normalized iterate, as a function of the map and the point -/
lemma nm_an (hU' : IsOpen U') (H : Dop q U h) (h0 : (0 : ℂ) ∈ U) {z : ℂ} (hz : z ∈ closure U) : AnalyticAt ℂ (fun p : Tan U' × ℂ => nm (fn p.1)^[q] p.2) (h, z) := by
  have h1 : AnalyticAt ℂ (fun p : Tan U' × ℂ => cf (fn p.1)^[q]) (h, z) := AnalyticAt.comp (g := fun h : Tan U' => cf (fn h)^[q]) (f := Prod.fst) (x := (h, z)) (cf_an hU' h (H.crit h0)) analyticAt_fst
  have h2 := (iter_an hU' h q (H.2 z hz)).comp (f := fun p : Tan U' × ℂ => (p.1, p.2 / cf (fn p.1)^[q])) (x := (h, z)) (analyticAt_fst.prod (analyticAt_snd.div h1 H.1))
  exact h1.mul h2

/-- **the operator is given by the normalized iterate** -/
theorem rn_eq (hB : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (hU' : IsOpen U') (h0' : (0 : ℂ) ∈ U') (hq : 0 < q) (H : Dop q U h) : ∀ z ∈ closure U, fn (Rop q U h) z = nm (fn h)^[q] z := by
  have han : ∀ z ∈ closure U, AnalyticAt ℂ (nm (fn h)^[q]) z := fun z hz => (nm_an hU' H h0 hz).comp (f := fun z : ℂ => (h, z)) (analyticAt_const.prod analyticAt_id)
  have hi := an_iter hU' (fn_diff h).1 q (H.crit h0)
  have hcf : cf (nm (fn h)^[q]) = 1 := by rw [nm_eq, cf_sc (inv_ne_zero H.1), inv_mul_cancel₀ H.1]
  have hd : deriv (nm (fn h)^[q]) 0 = 0 := by
    have h1 : HasDerivAt (fn h) 0 0 := nrm_crit (fn_nrm hU' h0' h)
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have h2 : DifferentiableAt ℂ (fn h)^[q] (fn h 0) := (an_iter hU' (fn_diff h).1 q fun k hk => by rw [← iterate_succ_apply]; exact H.crit h0 _ (by omega)).differentiableAt
    have h3 : HasDerivAt (fn h)^[q + 1] 0 0 := by have := h2.hasDerivAt.comp (0 : ℂ) h1; rwa [mul_zero, ← iterate_succ] at this
    have h4 : HasDerivAt (fun z : ℂ => z / cf (fn h)^[q + 1]) (1 / cf (fn h)^[q + 1]) 0 := (hasDerivAt_id _).div_const _
    have h5 : HasDerivAt (fn h)^[q + 1] 0 (0 / cf (fn h)^[q + 1]) := by rwa [zero_div]
    have := (h5.comp (0 : ℂ) h4).const_mul (cf (fn h)^[q + 1])
    rw [zero_mul, mul_zero] at this
    exact this.deriv
  have hn : Nrm (nm (fn h)^[q]) := Ly.nrm_of (han 0 (subset_closure h0)) hd (by rw [cf] at hcf; linear_combination 2 * hcf)
  obtain ⟨k, hk⟩ := exists_tan hB (F := fun z => nm (fn h)^[q] z - z ^ 2) (DifferentiableOn.diffContOnCl fun z hz => ((han z hz).differentiableAt.sub (by fun_prop)).differentiableWithinAt) (hn.congr_left fun z => by ring)
  have hex : ∃ k : Tan U, ∀ z ∈ closure U, fn k z = nm (fn h)^[q] z := ⟨k, fun z hz => by rw [fn_of _ hz, hk]; ring⟩
  rw [Rop, res, dite_eq_left hex]
  exact hex.choose_spec

/-- **the domain is open** -/
theorem dn_open (hU' : IsOpen U') (hB : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (H : Dop q U h) : ∀ᶠ k in 𝓝 h, Dop q U k := by
  have h1 := cf_an hU' h (H.crit h0)
  have h2 : ∀ᶠ k : Tan U' in 𝓝 h, ∀ z ∈ closure U, ∀ i ∈ Finset.range q, (fn k)^[i] (z / cf (fn k)^[q]) ∈ U' := tube hB.isCompact_closure fun z hz => (Finset.eventually_all _).2 fun i hi => by
    rw [← nhds_prod_eq]
    have hi := Finset.mem_range.1 hi
    have h3 : AnalyticAt ℂ (fun p : Tan U' × ℂ => cf (fn p.1)^[q]) (h, z) := AnalyticAt.comp (g := fun h : Tan U' => cf (fn h)^[q]) (f := Prod.fst) (x := (h, z)) h1 analyticAt_fst
    have h4 := (iter_an hU' h i fun j hj => H.2 z hz j (hj.trans hi)).comp (f := fun p : Tan U' × ℂ => (p.1, p.2 / cf (fn p.1)^[q])) (x := (h, z)) (analyticAt_fst.prod (analyticAt_snd.div h3 H.1))
    exact h4.continuousAt.eventually_mem (hU'.mem_nhds (H.2 z hz i hi))
  filter_upwards [h1.continuousAt.eventually_ne H.1, h2] with k k1 k2 using ⟨k1, fun z hz i hi => k2 z hz i (Finset.mem_range.2 hi)⟩

/-- **the operator is differentiable** -/
theorem rn_diff (hU : IsOpen U) (hB : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (hU' : IsOpen U') (h0' : (0 : ℂ) ∈ U') (hq : 0 < q) (H : Dop q U h) : DifferentiableAt ℂ (Rop q U : Tan U' → Tan U) h := by
  -- a local bound
  have hc : ContinuousOn (fun z => ‖nm (fn h)^[q] z‖) (closure U) := fun z hz => ((nm_an hU' H h0 hz).comp (f := fun z : ℂ => (h, z)) (analyticAt_const.prod analyticAt_id)).continuousAt.norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hB.isCompact_closure.exists_bound_of_continuousOn hc
  obtain ⟨R, hR⟩ := hB.isCompact_closure.exists_bound_of_continuousOn (f := fun z : ℂ => z ^ 2) (by fun_prop)
  have h1 : ∀ᶠ k : Tan U' in 𝓝 h, ∀ z ∈ closure U, ‖nm (fn k)^[q] z‖ < C + 1 := tube hB.isCompact_closure fun z hz => by
    rw [← nhds_prod_eq]
    refine (nm_an hU' H h0 hz).continuousAt.norm.eventually_lt_const ?_
    have := hC z hz
    rw [norm_norm] at this
    exact lt_of_le_of_lt this (lt_add_one C)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (dn_open hU' hB h0 H))
  refine tan_diff hU h0 hδ (C := C + 1 + R) (fun k hk => (BoundedContinuousFunction.norm_le ?_).2 fun z => ?_) fun z hz k hk => ?_
  · have a1 := (norm_nonneg _).trans_lt ((h2 h (mem_ball_self hδ)).1 0 (subset_closure h0))
    have a2 := (norm_nonneg _).trans (hR 0 (subset_closure h0))
    linarith
  · show ‖(Rop q U k).1 z‖ ≤ _
    have a1 := (h2 k hk).1 z z.2
    rw [← rn_eq hB h0 hU' h0' hq (h2 k hk).2 z z.2, fn_of _ z.2] at a1
    change ‖(Rop q U k).1 z + (z : ℂ) ^ 2‖ < C + 1 at a1
    have a2 := hR z z.2
    have a3 := norm_sub_le ((Rop q U k).1 z + (z : ℂ) ^ 2) ((z : ℂ) ^ 2)
    rw [add_sub_cancel_right] at a3
    linarith
  · have a1 : AnalyticAt ℂ (fun k : Tan U' => nm (fn k)^[q] z) k := (nm_an hU' (h2 k hk).2 h0 hz).comp (f := fun k : Tan U' => (k, z)) (analyticAt_id.prod analyticAt_const)
    refine (a1.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hk] with k' hk' using rn_eq hB h0 hU' h0' hq (h2 k' hk').2 z hz

end

/-- **renormalizations compose** -/
theorem rn_comp {U₁ U₂ U₃ : Set ℂ} (o₁ : IsOpen U₁) (o₂ : IsOpen U₂) (z₁ : (0 : ℂ) ∈ U₁) (z₂ : (0 : ℂ) ∈ U₂) (z₃ : (0 : ℂ) ∈ U₃) (b₂ : Bornology.IsBounded U₂) (b₃ : Bornology.IsBounded U₃) {q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') {h : Tan U₁}
    (H : Dop q U₂ h) (H' : Dop q' U₃ (Rop q U₂ h)) (H'' : Dop (q * q') U₃ h) : Rop q' U₃ (Rop q U₂ h) = Rop (q * q') U₃ h := by
  have h1 := rn_eq b₂ z₂ o₁ z₁ hq H
  refine tan_ext fun z hz => ?_
  rw [rn_eq b₃ z₃ o₂ z₂ hq' H' z hz, rn_eq b₃ z₃ o₁ z₁ (Nat.mul_pos hq hq') H'' z hz]
  have h2 := nm_congr o₂ (fn_diff _).1 (fun w hw => h1 w (subset_closure hw)) (H'.crit z₃) (z := z) (H'.2 z hz)
  rw [← h2.2, nm_iter H.1, iterate_mul]

/-! ## 4. The two normalizations -/

/-- the coefficient of `z²` of an iterate is the scaling factor -/
lemma cf_ar {g : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hg : DifferentiableOn ℂ g W) (hn : Nrm g) {q : ℕ} (hq : 0 < q) (h : ∀ i < q, g^[i] 0 ∈ W) : cf g^[q] = ar q g := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have a0 : AnalyticAt ℂ g 0 := (hg.analyticOnNhd hW) 0 (h 0 hq)
  have a1 : AnalyticAt ℂ g^[q] (g 0) := an_iter hW hg q fun k hk => by rw [← iterate_succ_apply]; exact h _ (by omega)
  have e1 : deriv g^[q + 1] =ᶠ[𝓝 0] fun z => deriv g^[q] (g z) * deriv g z := by
    filter_upwards [a0.eventually_analyticAt, a0.continuousAt.eventually a1.eventually_analyticAt] with z z1 z2
    rw [iterate_succ]; exact deriv_comp z z2.differentiableAt z1.differentiableAt
  have h1 : HasDerivAt (fun z => deriv g^[q] (g z)) (deriv (deriv g^[q]) (g 0) * deriv g 0) 0 := a1.deriv.differentiableAt.hasDerivAt.comp (0 : ℂ) a0.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := a0.deriv.differentiableAt.hasDerivAt
  rw [cf, e1.deriv_eq, (show HasDerivAt (fun z => deriv g^[q] (g z) * deriv g z) _ 0 from h1.mul h2).deriv, (nrm_crit hn).deriv, Ly.nrm_two a0 hn, ar]
  simp

lemma ren_nm {g : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hg : DifferentiableOn ℂ g W) (hn : Nrm g) {q : ℕ} (hq : 0 < q) (h : ∀ i < q, g^[i] 0 ∈ W) : ren q g = nm g^[q] := by
  rw [nm_eq, cf_ar hW hg hn hq h, ren]

end MLC.Ar

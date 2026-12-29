module

public import MLC.CpF
public import MLC.Linearize

@[expose] public section

/-! # The unstable curve of a renormalization fixed point

`v ≠ []` is a word, `x` the fixed point of its tuning map, `F : Frm v …` the slice and the coordinates `ψ k` of `MLC/CpF.lean`.

* `unif_banach`: bounded holomorphic functions with values in a Banach space that converge at each point converge locally uniformly;
* `Frm.curve`: the level maps of the parameters `ψ k t` converge for each `t`, and the limit is a holomorphic curve in the slice, with the height `t` over the class of `x`;
* `Frm.shift`: `ψ (k + 1) t = ψ k (X k t)`, where `X k → χ`, `χ 0 = 0` and `χ' 0 = μ`;
* `Frm.renorm`: the renormalization of the map with the parameter `χ t` is the map with the parameter `t`;
* **`exists_unstable`: for each word `v ≠ []` there are a holomorphic family `Φ t` of normalized quadratic-like maps, `t ∈ B(0, κ)`, and a number `μ`, `0 < |μ| < 1`, such that `Φ t` is the renormalization of `Φ (μ t)`. `Φ t` has the class `x` only for `t = 0`; `1/μ` is the scaling factor of `exists_scale`.** So renormalization
  expands the curve `Φ`, by the factor `1/μ`, and `Φ 0` is its fixed point on the curve. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Convergence in a Banach space -/

theorem unif_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {κ C : ℝ} {F : ℕ → ℂ → E} {F₀ : ℂ → E} (hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball 0 κ) ∧ ∀ z ∈ ball (0 : ℂ) κ, ‖F k z‖ ≤ C)
    (hl : ∀ z ∈ ball (0 : ℂ) κ, Tendsto (fun k => F k z) atTop (𝓝 (F₀ z))) : TendstoLocallyUniformlyOn F F₀ atTop (ball 0 κ) ∧ DifferentiableOn ℂ F₀ (ball 0 κ) := by
  have h : TendstoLocallyUniformlyOn F F₀ atTop (ball 0 κ) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    set L := |C| / (r / 2)
    have hL : 0 ≤ L := by positivity
    have h1 : ∀ᶠ k in atTop, ∀ w ∈ ball z (r / 2), ‖F k w - F k z‖ ≤ L * ‖w - z‖ := by
      filter_upwards [hF] with k ⟨k1, k2⟩ w hw
      refine (convex_ball z (r / 2)).norm_image_sub_le_of_norm_deriv_le (fun u hu => k1.differentiableAt (isOpen_ball.mem_nhds (hrs (ball_subset_ball (by linarith) hu)))) (fun u hu => ?_) (mem_ball_self (by positivity)) hw
      have hsub : closedBall u (r / 2) ⊆ ball 0 κ := fun v hv => hrs (by
        rw [mem_ball] at hu ⊢; rw [mem_closedBall] at hv; linarith [dist_triangle v u z])
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ((k1.mono hsub).diffContOnCl_ball subset_rfl) fun v hv => (k2 v (hsub (sphere_subset_closedBall hv))).trans (le_abs_self C)
    have hsub2 : ball z (r / 2) ⊆ ball 0 κ := (ball_subset_ball (by linarith)).trans hrs
    have h2 : ∀ w ∈ ball z (r / 2), ‖F₀ w - F₀ z‖ ≤ L * ‖w - z‖ := fun w hw => le_of_tendsto ((hl w (hsub2 hw)).sub (hl z hz)).norm (h1.mono fun k hk => hk w hw)
    refine ⟨ball z (min (r / 2) (ε / 3 / (L + 1))), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), ?_⟩
    filter_upwards [h1, Metric.tendsto_nhds.1 (hl z hz) (ε / 3) (by positivity)] with k k1 k2 w hw
    have h3 : w ∈ ball z (r / 2) := ball_subset_ball (min_le_left _ _) hw
    have h4 : ‖w - z‖ < ε / 3 / (L + 1) := by rw [← dist_eq_norm]; exact mem_ball.1 (ball_subset_ball (min_le_right _ _) hw)
    have h5 : L * ‖w - z‖ < ε / 3 := by
      rw [lt_div_iff₀ (by positivity)] at h4
      nlinarith [norm_nonneg (w - z)]
    rw [dist_eq_norm] at k2 ⊢
    have e : F₀ w - F k w = (F₀ w - F₀ z) - (F k z - F₀ z) - (F k w - F k z) := by abel
    rw [e]
    linarith [norm_sub_le ((F₀ w - F₀ z) - (F k z - F₀ z)) (F k w - F k z), norm_sub_le (F₀ w - F₀ z) (F k z - F₀ z), h2 w h3, k1 w h3]
  exact ⟨h, h.differentiableOn (hF.mono fun k hk => hk.1) isOpen_ball⟩

variable {U : Set ℂ}

/-- maps that agree on `U` with elements of the slice that converge -/
lemma tan_cv (hU : IsOpen U) {m : ℕ → Tan U} {m₀ : Tan U} (h : Tendsto m atTop (𝓝 m₀)) {F : ℕ → ℂ → ℂ} (hF : ∀ᶠ k in atTop, EqOn (F k) (fn (m k)) U) : Cv F (fn m₀) U := by
  refine ⟨hU, (fn_diff _).1, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hU w hw
    exact ⟨r, hr, hrs, hF.mono fun k hk => ((fn_diff (m k)).1.mono hrs).congr fun z hz => hk (hrs hz)⟩
  · have h1 : Tendsto (fun q : ℕ × ℂ => fn (m q.1) q.2) (atTop ×ˢ 𝓝 w) (𝓝 (fn m₀ w)) := tendsto_iff_seq_tendsto.2 fun q hq =>
      eval_lim hU (h.comp (tendsto_fst.comp hq)) hw (tendsto_snd.comp hq)
    refine h1.congr' ?_
    filter_upwards [hF.prod_mk (hU.mem_nhds hw)] with q hq using (hq.1 hq.2).symm

/-- the value at a point is holomorphic along a holomorphic curve in the slice -/
lemma fn_curve {m : ℂ → Tan U} {s : Set ℂ} (h : DifferentiableOn ℂ m s) {z : ℂ} (hz : z ∈ closure U) : DifferentiableOn ℂ (fun t => fn (m t) z) s := by
  have e : (fun t => fn (m t) z) = fun t => ((BoundedContinuousFunction.evalCLM ℂ (⟨z, hz⟩ : closure U)).comp (Tan U).subtypeL) (m t) + z ^ 2 := funext fun t => fn_of _ hz
  rw [e]
  exact (((BoundedContinuousFunction.evalCLM ℂ (⟨z, hz⟩ : closure U)).comp (Tan U).subtypeL).differentiable.comp_differentiableOn h).add_const _

/-! ## 2. The curve -/

lemma nq_mono (v : List (𝕋).P) : Monotone (nq v) := fun j k h => Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) 1

/-- the period of the next level -/
lemma lp_nq {v : List (𝕋).P} (hv : v ≠ []) (k : ℕ) : lp (pseq v hv) (nq v (k + 1)) = lp (pseq v hv) (nq v k) * (𝕋).wordPeriod v := by
  have hq := len_pos hv
  have h1 : (𝕋).pre (pseq v hv) v.length = v := List.ext_getElem (by simp) fun j h1 h2 => by
    simp [TuningData.pre, pseq, Nat.mod_eq_of_lt h2, List.getElem?_eq_getElem h2]
  have h2 : ∀ k, (fun j => pseq v hv (v.length * k + j)) = pseq v hv := fun k => funext fun j => by rw [pseq, pseq, Nat.mul_add_mod]
  have h3 : ∀ k, nq v k + 1 = v.length * (k + 1) := fun k => Nat.sub_add_cancel (Nat.mul_pos hq (Nat.succ_pos k))
  rw [lp, lp, Lit.lvl_eq, Lit.lvl_eq, h3, h3, Nat.mul_succ, (𝕋).pre_add, h2, h1]
  simp [TuningData.wordPeriod]

section
variable {v : List (𝕋).P} {hv : v ≠ []} {x : M} {b : ℕ} {B δ θ : ℝ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {S : Unit → ℕ → Co} {d : Unit → ℕ → M} {Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}
  {κ : ℝ} {ψ : ℕ → ℂ → ℂ} {μ : ℂ} {t : ℕ → ℕ → ℂ} {s : ℕ → ℂ} {m : ℕ → Tan U} (F : Frm v hv x b B δ θ r ε B' δ' θ' τ S d Q T h₀ e ρ₀ r₁ Λ r₃ κ ψ μ t s m)
include F

/-- **the limits of the level maps form a holomorphic curve** -/
theorem Frm.curve : ∃ Φ : ℂ → Tan U, DifferentiableOn ℂ Φ (ball 0 κ) ∧ TendstoLocallyUniformlyOn (fun k t => hR (lp (pseq v hv) (nq v k)) U (ψ k t)) Φ atTop (ball 0 κ) ∧ ∀ t ∈ ball (0 : ℂ) κ, Φ t ∈ ball h₀ ρ₀ ∧ Λ x (Φ t) = t := by
  have W := F.W
  have hc : CompleteSpace (Tan U) := complete W.uo W.z0
  set H : ℕ → ℂ → Tan U := fun k t => hR (lp (pseq v hv) (nq v k)) U (ψ k t) with hH
  have b1 : ∀ᶠ k in atTop, DifferentiableOn ℂ (H k) (ball 0 κ) ∧ ∀ t ∈ ball (0 : ℂ) κ, H k t ∈ ball h₀ ρ₀ := by
    filter_upwards [F.crd, W.near'] with k ⟨p1, _, p3, _, _⟩ k2
    exact ⟨fun t ht => ((hR_diff _ U ((p3 ht).2 _ le_rfl).1).comp t (p1.differentiableAt (isOpen_ball.mem_nhds ht))).differentiableWithinAt, fun t ht => k2 _ (p3 ht)⟩
  have b2 : ∀ᶠ k in atTop, DifferentiableOn ℂ (H k) (ball 0 κ) ∧ ∀ t ∈ ball (0 : ℂ) κ, ‖H k t‖ ≤ ‖h₀‖ + ρ₀ := b1.mono fun k hk => ⟨hk.1, fun t ht => by
    have h1 := mem_ball_iff_norm.1 (hk.2 t ht)
    linarith [norm_le_norm_add_norm_sub' (H k t) h₀]⟩
  have hvit : ∀ z ∈ U, ∃ g : ℂ → ℂ, ∀ t ∈ ball (0 : ℂ) κ, Tendsto (fun k => fn (H k t) z) atTop (𝓝 (g t)) := fun z hz => by
    have hzc := subset_closure hz
    obtain ⟨g, -, h2⟩ := vitali_ball (C := ‖fn h₀ z‖ + ρ₀) F.hκ (F := fun k t => fn (H k t) z) (b1.mono fun k hk => ⟨fn_curve hk.1 hzc, fun t ht => by
      have h1 := fn_sub_le (H k t) h₀ hzc
      have h2 := mem_ball_iff_norm.1 (hk.2 t ht)
      linarith [norm_le_norm_add_norm_sub' (fn (H k t) z) (fn h₀ z)]⟩) F.lim (L := fun j => fn (m j) z) (fun j => eval_lim W.uo (F.val j) hz tendsto_const_nhds) F.s0 F.sne
    exact ⟨g, fun t ht => h2.tendsto_at ht⟩
  obtain ⟨ρ₁, hρ₁, hU⟩ := Metric.isOpen_iff.1 W.uo 0 W.z0
  have hlim : ∀ t ∈ ball (0 : ℂ) κ, ∃ m ∈ ball h₀ ρ₀, Tendsto (fun k => H k t) atTop (𝓝 m) := fun t ht => by
    choose! g hg using hvit
    refine W.cv (c := fun k => ψ k t) (F.crd.mono fun k hk => hk.2.2.1 ht) (g := fun z => g z t) hρ₁ fun z hz => ?_
    refine (hg z (hU hz) t ht).congr' (F.crd.mono fun k hk => ?_)
    exact W.fnR ((hk.2.2.1 ht).2 _ le_rfl).1 (subset_closure (hU hz))
  choose! Φ hΦ hl using hlim
  obtain ⟨h1, h2⟩ := unif_banach b2 hl
  refine ⟨Φ, h2, h1, fun t ht => ⟨hΦ t ht, ?_⟩⟩
  refine tendsto_nhds_unique (((W.gr_y.1 _ (hΦ t ht)).continuousAt.tendsto).comp (hl t ht)) (tendsto_const_nhds.congr' (F.crd.mono fun k hk => ?_))
  have := hk.2.2.2.2 t ht
  rw [F.dn] at this
  exact this.symm

/-- **the change of the coordinates from one level to the next converges**; its derivative at `0` is `μ` -/
theorem Frm.trans : ∃ (X : ℕ → ℂ → ℂ) (χ : ℂ → ℂ), DifferentiableOn ℂ χ (ball 0 κ) ∧ χ 0 = 0 ∧ HasDerivAt χ μ 0 ∧ TendstoLocallyUniformlyOn X χ atTop (ball 0 κ) ∧ ∀ᶠ k in atTop, ∀ t ∈ ball (0 : ℂ) (κ / 8), X k t ∈ ball (0 : ℂ) κ ∧ ψ k (X k t) = ψ (k + 1) t := by
  have W := F.W
  have hκ := F.hκ
  have h0κ : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  set X : ℕ → ℂ → ℂ := fun k t => Λ x (hR (lp (pseq v hv) (nq v k)) U (ψ (k + 1) t)) with hX
  have crd' := (tendsto_add_atTop_nat 1).eventually F.crd
  have hcrd : ∀ᶠ k in atTop, ∀ t ∈ ball (0 : ℂ) κ, Λ x (hR (lp (pseq v hv) (nq v k)) U (ψ k t)) = t := F.crd.mono fun k hk t ht => by
    have := hk.2.2.2.2 t ht
    rwa [F.dn] at this
  have hmem : ∀ᶠ k in atTop, MapsTo (ψ (k + 1)) (ball 0 κ) (On (fun _ : Unit => pseq v hv) S r ε (fun _ => x) τ () (nq v k)) := crd'.mono fun k hk t ht => om_mono (nq_mono v (Nat.le_succ k)) (hk.2.2.1 ht)
  have b1 : ∀ᶠ k in atTop, DifferentiableOn ℂ (X k) (ball 0 κ) ∧ ∀ t ∈ ball (0 : ℂ) κ, ‖X k t‖ ≤ r₁ := by
    filter_upwards [crd', hmem, W.diff, W.near'] with k k1 k2 k3 k4
    exact ⟨(k3 x W.gr_y).comp k1.1 k2, fun t ht => (W.gr_y.2 _ (k4 _ (k2 ht))).1.le⟩
  -- a point of the next level, seen from the level
  have hpt : ∀ᶠ k in atTop, ∀ t t', t' ∈ ball (0 : ℂ) κ → ψ (k + 1) t = ψ k t' → X k t = t' := hcrd.mono fun k hk t t' ht' h => by
    simp only [hX]; rw [h]; exact hk t' ht'
  obtain ⟨χ, x1, x2⟩ := vitali_ball hκ b1 (t := fun j k => t j (k + 1)) (fun j => (F.lim j).comp (tendsto_add_atTop_nat 1)) (L := fun j => s (j + 1)) (fun j => (F.lim (j + 1)).congr' (by
    filter_upwards [hpt, F.step j] with k k1 k2 using (k1 _ _ k2.2.1 k2.2.2).symm)) F.s0 F.sne
  have hX0 : ∀ᶠ k in atTop, X k 0 = 0 := by
    filter_upwards [hpt, F.crd, crd'] with k k1 k2 k3 using k1 0 0 h0κ (by rw [k3.2.2.2.1, k2.2.2.2.1])
  have hχ0 : χ 0 = 0 := tendsto_nhds_unique (x2.tendsto_at h0κ) (tendsto_const_nhds.congr' (hX0.mono fun k hk => hk.symm))
  have hD : ∀ᶠ k in atTop, deriv (ψ k) 0 ≠ 0 := F.crd.mono fun k hk => Koebe.deriv_ne_zero_of_injOn isOpen_ball hk.1 hk.2.1 h0κ
  -- the images are nested
  have hnest : ∀ᶠ k in atTop, ∀ t ∈ ball (0 : ℂ) (κ / 8), X k t ∈ ball (0 : ℂ) κ ∧ ψ k (X k t) = ψ (k + 1) t := by
    filter_upwards [F.crd, crd', hpt, hD, F.der.norm.eventually_lt_const F.hμ1] with k k1 k2 k3 k4 k5 t ht
    rw [norm_div, div_lt_one (norm_pos_iff.2 k4)] at k5
    have h3 := (Two.koebe_disk hκ k1.1 k1.2.1).1
    have h4 := (Two.koebe_disk hκ k2.1 k2.2.1).2 (1 / 8) (by norm_num) t (by rw [sub_zero]; linarith [mem_ball_zero_iff.1 ht])
    obtain ⟨t', ht', e'⟩ := h3 (show ψ (k + 1) t ∈ _ by
      rw [mem_ball, dist_eq_norm, k1.2.2.2.1]
      rw [k2.2.2.2.1] at h4
      refine h4.trans_lt ?_
      have := norm_pos_iff.2 k4
      have h6 : κ * ‖deriv (ψ (k + 1)) 0‖ ≤ κ * ‖deriv (ψ k) 0‖ := by gcongr
      have h7 : 0 < κ * ‖deriv (ψ k) 0‖ := by positivity
      rw [show κ * ‖deriv (ψ (k + 1)) 0‖ * (1 / 8) / (1 - 1 / 8) ^ 2 = κ * ‖deriv (ψ (k + 1)) 0‖ * (8 / 49) by ring]
      linarith)
    have h5 := k3 t t' ht' e'.symm
    rw [h5]; exact ⟨ht', e'⟩
  have hder : HasDerivAt χ μ 0 := by
    have h3 : HasDerivAt χ (deriv χ 0) 0 := (x1.differentiableAt (isOpen_ball.mem_nhds h0κ)).hasDerivAt
    have h4 : Tendsto (fun k => deriv (X k) 0) atTop (𝓝 (deriv χ 0)) := (x2.deriv (b1.mono fun k hk => hk.1) isOpen_ball).tendsto_at h0κ
    have h5 : deriv χ 0 = μ := tendsto_nhds_unique h4 (F.der.congr' (by
      filter_upwards [F.crd, crd', hnest, hX0, hD, b1] with k k1 k2 k3 k4 k5 k6
      have h6 : HasDerivAt (X k) (deriv (X k) 0) 0 := (k6.1.differentiableAt (isOpen_ball.mem_nhds h0κ)).hasDerivAt
      have h7 : HasDerivAt (ψ k) (deriv (ψ k) 0) (X k 0) := by rw [k4]; exact (k1.1.differentiableAt (isOpen_ball.mem_nhds h0κ)).hasDerivAt
      have h8 : ψ k ∘ X k =ᶠ[𝓝 0] ψ (k + 1) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : 0 < κ / 8)] with t ht using (k3 t ht).2
      rw [← h8.deriv_eq, (h7.comp 0 h6).deriv, mul_div_cancel_left₀ _ k5]))
    rwa [h5] at h3
  exact ⟨X, χ, x1, hχ0, hder, x2, hnest⟩

/-- the maps of the level `k` at the parameters of the coordinate of the level `k + 1` converge -/
theorem Frm.shift {Φ : ℂ → Tan U} (h1 : DifferentiableOn ℂ Φ (ball 0 κ)) (h2 : TendstoLocallyUniformlyOn (fun k t => hR (lp (pseq v hv) (nq v k)) U (ψ k t)) Φ atTop (ball 0 κ)) :
    ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball 0 κ) ∧ χ 0 = 0 ∧ HasDerivAt χ μ 0 ∧ ∃ κ₁ > 0, κ₁ ≤ κ ∧ ∀ t ∈ ball (0 : ℂ) κ₁, χ t ∈ ball (0 : ℂ) κ ∧ Tendsto (fun k => hR (lp (pseq v hv) (nq v k)) U (ψ (k + 1) t)) atTop (𝓝 (Φ (χ t))) := by
  have hκ := F.hκ
  obtain ⟨X, χ, x1, hχ0, hder, x2, hnest⟩ := F.trans
  obtain ⟨κ₂, hκ₂, h3⟩ := Metric.mem_nhds_iff.1 (hder.continuousAt.preimage_mem_nhds (by rw [hχ0]; exact ball_mem_nhds _ hκ))
  refine ⟨χ, x1, hχ0, hder, min κ₂ (κ / 8), by positivity, (min_le_right _ _).trans (by linarith), fun t ht => ?_⟩
  have h4 : χ t ∈ ball (0 : ℂ) κ := h3 (ball_subset_ball (min_le_left _ _) ht)
  have ht8 : t ∈ ball (0 : ℂ) (κ / 8) := ball_subset_ball (min_le_right _ _) ht
  refine ⟨h4, ?_⟩
  have h5 : Tendsto (fun k => X k t) atTop (𝓝[ball 0 κ] (χ t)) := tendsto_nhdsWithin_iff.2 ⟨x2.tendsto_at (ball_subset_ball (by linarith) ht8), hnest.mono fun k hk => (hk t ht8).1⟩
  exact (h2.tendsto_comp (h1.continuousOn _ h4) h4 h5).congr' (hnest.mono fun k hk => by simp only []; rw [(hk t ht8).2])

/-- the map on the curve with the height `t` is quadratic-like, and it has the class `x` only for `t = 0` -/
lemma Frm.cls {Φ : ℂ → Tan U} (h : ∀ t ∈ ball (0 : ℂ) κ, Φ t ∈ ball h₀ ρ₀ ∧ Λ x (Φ t) = t) {t : ℂ} (ht : t ∈ ball (0 : ℂ) κ) :
    QL (fn (Φ t)) (cs (fn (Φ t)) U Q) Q ∧ cs (fn (Φ t)) U Q ⊆ U ∧ (Cls x (fn (Φ t)) (cs (fn (Φ t)) U Q) ↔ t = 0) := by
  have W := F.W
  have h1 := W.gr.good _ (h t ht).1 0 (by rw [norm_zero]; exact W.gr.hr.le)
  have h2 := (W.gr_y.2 _ (h t ht).1).2 0 (by rw [norm_zero]; exact W.gr.hr.le)
  rw [zero_smul, add_zero] at h1 h2
  rw [(h t ht).2] at h2
  exact ⟨h1.ql, fun z hz => (connectedComponentIn_subset _ _ hz).1, h2.trans eq_comm⟩

/-- **the renormalization of the map with the parameter `χ t` is the map with the parameter `t`** -/
theorem Frm.renorm {Φ : ℂ → Tan U} (h1 : DifferentiableOn ℂ Φ (ball 0 κ)) (h2 : TendstoLocallyUniformlyOn (fun k t => hR (lp (pseq v hv) (nq v k)) U (ψ k t)) Φ atTop (ball 0 κ)) (h3 : ∀ t ∈ ball (0 : ℂ) κ, Φ t ∈ ball h₀ ρ₀ ∧ Λ x (Φ t) = t)
    {χ : ℂ → ℂ} (hχ : ContinuousAt χ 0) (hχ0 : χ 0 = 0) {κ₁ : ℝ} (hκ₁ : 0 < κ₁) (hκκ : κ₁ ≤ κ) (h4 : ∀ t ∈ ball (0 : ℂ) κ₁, χ t ∈ ball (0 : ℂ) κ ∧ Tendsto (fun k => hR (lp (pseq v hv) (nq v k)) U (ψ (k + 1) t)) atTop (𝓝 (Φ (χ t)))) :
    ∃ κ₂ > 0, κ₂ ≤ κ₁ ∧ ∃ ρ > 0, ball (0 : ℂ) ρ ⊆ U ∧ ∀ t ∈ ball (0 : ℂ) κ₂, ar ((𝕋).wordPeriod v) (fn (Φ (χ t))) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ,
      (∀ i < (𝕋).wordPeriod v, (fn (Φ (χ t)))^[i] (z / ar ((𝕋).wordPeriod v) (fn (Φ (χ t)))) ∈ U) ∧ fn (Φ t) z = ren ((𝕋).wordPeriod v) (fn (Φ (χ t))) z := by
  have W := F.W
  have h0κ : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self F.hκ
  set q := (𝕋).wordPeriod v with hq
  have hq0 : 0 < q := Annul.wordPeriod_pos v
  set G₀ := fn (Φ 0) with hG₀
  -- the critical orbit of the map at `0`
  obtain ⟨c1, c2, c3⟩ := F.cls h3 h0κ
  have hcl := c3.2 rfl
  have horb : ∀ i, G₀^[i] 0 ∈ cs G₀ U Q := hcl.1
  have horbU : ∀ i, G₀^[i] 0 ∈ U := fun i => c2 (horb i)
  have har : ar q G₀ ≠ 0 := by
    have h5 := deriv_iter_on c1.isOpen c1.diff (z := G₀ 0) (q - 1) fun k _ => by rw [← iterate_succ_apply]; exact horb _
    rw [ar, h5.deriv]
    refine Finset.prod_ne_zero_iff.2 fun k _ hk => ?_
    rw [← iterate_succ_apply] at hk
    have h6 := (Lg.cls_per c1 hcl (k + 1)).1 (ql_crit c1 (horb _) hk)
    exact W.fr.2 (center_off k.succ_pos h6)
  -- near `0`
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 0 ×ˢ 𝓝 0, ar q (fn (Φ (χ p.1))) ≠ 0 ∧ ∀ i < q, (fn (Φ (χ p.1)))^[i] (p.2 / ar q (fn (Φ (χ p.1)))) ∈ U := by
    rw [Filter.eventually_iff_seq_eventually]
    intro p hp
    have p1 : Tendsto (fun k => (p k).1) atTop (𝓝 0) := tendsto_fst.comp hp
    have p2 : Tendsto (fun k => (p k).2) atTop (𝓝 0) := tendsto_snd.comp hp
    have h5 : Tendsto (fun k => χ (p k).1) atTop (𝓝 0) := by have := hχ.tendsto.comp p1; rwa [hχ0] at this
    have h6 : Tendsto (fun k => Φ (χ (p k).1)) atTop (𝓝 (Φ 0)) := ((h1.differentiableAt (isOpen_ball.mem_nhds h0κ)).continuousAt.tendsto).comp h5
    have C : Cv (fun k => fn (Φ (χ (p k).1))) G₀ U := tan_cv W.uo h6 (.of_forall fun k _ _ => rfl)
    have h7 := C.ar (fun j _ => horbU j) hq0
    have h8 : Tendsto (fun k => (p k).2 / ar q (fn (Φ (χ (p k).1)))) atTop (𝓝 0) := by have := p2.div h7 har; rwa [zero_div] at this
    have h9 : ∀ᶠ k in atTop, ∀ i ∈ Finset.range q, (fn (Φ (χ (p k).1)))^[i] ((p k).2 / ar q (fn (Φ (χ (p k).1)))) ∈ U := (Filter.eventually_all_finset _).2 fun i _ => (C.orb h8 i fun j _ => horbU j).eventually (W.uo.mem_nhds (horbU i))
    filter_upwards [h7.eventually_ne har, h9] with k k1 k2 using ⟨k1, fun i hi => k2 i (Finset.mem_range.2 hi)⟩
  rw [← nhds_prod_eq] at hev
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨ρ₁, hρ₁, hU⟩ := Metric.isOpen_iff.1 W.uo 0 W.z0
  have key : ∀ t ∈ ball (0 : ℂ) η, ∀ z ∈ ball (0 : ℂ) η, ar q (fn (Φ (χ t))) ≠ 0 ∧ ∀ i < q, (fn (Φ (χ t)))^[i] (z / ar q (fn (Φ (χ t)))) ∈ U := fun t ht z hz => hη' (t, z) (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨ht, hz⟩)
  refine ⟨min η κ₁, by positivity, min_le_right _ _, min η ρ₁, by positivity, (ball_subset_ball (min_le_right _ _)).trans hU, fun t ht => ?_⟩
  have htη : t ∈ ball (0 : ℂ) η := ball_subset_ball (min_le_left _ _) ht
  have htκ₁ : t ∈ ball (0 : ℂ) κ₁ := ball_subset_ball (min_le_right _ _) ht
  have htκ : t ∈ ball (0 : ℂ) κ := ball_subset_ball hκκ htκ₁
  have ha := (key t htη 0 (mem_ball_self hη)).1
  refine ⟨ha, fun z hz => ?_⟩
  have hzη : z ∈ ball (0 : ℂ) η := ball_subset_ball (min_le_left _ _) hz
  have hzU : z ∈ U := hU (ball_subset_ball (min_le_right _ _) hz)
  refine ⟨(key t htη z hzη).2, ?_⟩
  have crd' := (tendsto_add_atTop_nat 1).eventually F.crd
  have C : Cv (fun k => Ret (lp (pseq v hv) (nq v k)) (ψ (k + 1) t)) (fn (Φ (χ t))) U := tan_cv W.uo (h4 t htκ₁).2 (crd'.mono fun k hk w hw =>
    (W.fnR (((hk.2.2.1 htκ).2 _ (nq_mono v (Nat.le_succ k))).1) (subset_closure hw)).symm)
  have C' := C.ren hq0 (fun j hj => by have := (key t htη 0 (mem_ball_self hη)).2 j hj; rwa [zero_div] at this) ha isOpen_ball fun w hw j hj => (key t htη w hw).2 j hj
  have h5 := C'.at (tendsto_const_nhds (x := z)) hzη
  have h6 : Tendsto (fun k => fn (hR (lp (pseq v hv) (nq v (k + 1))) U (ψ (k + 1) t)) z) atTop (𝓝 (fn (Φ t) z)) := (eval_lim W.uo (h2.tendsto_at htκ) hzU tendsto_const_nhds).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique h6 (h5.congr' (crd'.mono fun k hk => ?_))
  have a1 := ((hk.2.2.1 htκ).2 _ (nq_mono v (Nat.le_succ k))).1
  have a2 := ((hk.2.2.1 htκ).2 _ le_rfl).1
  refine Eq.trans ?_ (W.fnR a2 (subset_closure hzU)).symm
  have a3 := a2
  simp only [lp_nq] at a3 ⊢
  rw [A_mul (lp_pos _ _) hq0 a1] at a3
  rw [Ret_mul (lp_pos _ _) hq0 a1 (right_ne_zero_of_mul a3)]

end

/-! ## 3. The unstable curve -/

/-- **The unstable curve of renormalization.** `v ≠ []` is a word, `x` the fixed point of its tuning map, `q` its period. There are a domain `U`, numbers `μ` with `0 < |μ| < 1`, `κ`, `ρ`, and maps `Φ t : U → ℂ` for `|t| < κ`, holomorphic in `t` too, such that
* each `Φ t` is normalized and has a quadratic-like restriction, and this has the class `x` only for `t = 0`;
* **`Φ t` is the renormalization of period `q` of `Φ (μ t)`**, near `0`;
* each `Φ t` is a limit of the maps of the levels `|v|, 2 |v|, …` of parameters `c k → x`;
* `1/μ` is the scaling factor in the parameter plane. -/
theorem exists_unstable {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ (U : Set ℂ) (κ ρ : ℝ) (μ : ℂ) (Φ : ℂ → ℂ → ℂ), IsOpen U ∧ IsPreconnected U ∧ 0 < κ ∧ 0 < ρ ∧ ball (0 : ℂ) ρ ⊆ U ∧ μ ≠ 0 ∧ ‖μ‖ < 1 ∧
    (∀ t ∈ ball (0 : ℂ) κ, DifferentiableOn ℂ (Φ t) U ∧ Nrm (Φ t)) ∧ (∀ z ∈ U, DifferentiableOn ℂ (fun t => Φ t z) (ball 0 κ)) ∧
    (∀ t ∈ ball (0 : ℂ) κ, ∃ V' V, QL (Φ t) V' V ∧ V' ⊆ U ∧ (Cls x (Φ t) V' ↔ t = 0)) ∧
    (∀ t ∈ ball (0 : ℂ) κ, ar ((𝕋).wordPeriod v) (Φ (μ * t)) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ, (∀ i < (𝕋).wordPeriod v, (Φ (μ * t))^[i] (z / ar ((𝕋).wordPeriod v) (Φ (μ * t))) ∈ U) ∧ Φ t z = ren ((𝕋).wordPeriod v) (Φ (μ * t)) z) ∧
    (∀ t ∈ ball (0 : ℂ) κ, ∃ c : ℕ → ℂ, Tendsto c atTop (𝓝 x) ∧ ∀ z ∈ U, Tendsto (fun k => Ret (lp (pseq v hv) (nq v k)) (c k) z) atTop (𝓝 (Φ t z))) ∧
    ∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k + 2] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 μ) := by
  obtain ⟨b, B, δ, θ, r, ε, B', δ', θ', τ, S, d, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, κ, ψ, μ, t, s, m, F⟩ := exists_frm hv hx
  have W := F.W
  have hκ := F.hκ
  have h0κ : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  obtain ⟨Φ, h1, h2, h3⟩ := F.curve
  obtain ⟨χ, x1, x2, x3, κ₁, hκ₁, hκκ, h4⟩ := F.shift h1 h2
  obtain ⟨κ₂, hκ₂, hκκ₂, ρ, hρ, hρU, h5⟩ := F.renorm h1 h2 h3 x3.continuousAt x2 hκ₁ hκκ h4
  -- the linearizing coordinate
  obtain ⟨L, l1, l2, l3, l4, -⟩ := Lin.koenigs_attracting (x1.analyticAt (isOpen_ball.mem_nhds h0κ)) x2 x3 F.hμ F.hμ1
  obtain ⟨g, g1, g2, -, g4, g5⟩ := Lin.exists_local_inverse l1 l2 l3 one_ne_zero
  have gc : Tendsto g (𝓝 0) (𝓝 0) := by have := g1.continuousAt.tendsto; rwa [g2] at this
  have hχc : Tendsto χ (𝓝 0) (𝓝 0) := by have := x3.continuousAt.tendsto; rwa [x2] at this
  have ev : ∀ᶠ t in 𝓝 (0 : ℂ), g t ∈ ball (0 : ℂ) κ₂ ∧ L (g t) = t ∧ g (μ * t) = χ (g t) ∧ DifferentiableAt ℂ g t := by
    filter_upwards [gc.eventually (ball_mem_nhds 0 hκ₂), g5, gc.eventually l4, (hχc.comp gc).eventually g4, g1.eventually_analyticAt] with t t1 t2 t3 t4 t5
    refine ⟨t1, t2, ?_, t5.differentiableAt⟩
    rw [comp_apply, t3, t2] at t4
    exact t4
  obtain ⟨κ₃, hκ₃, h6⟩ := Metric.eventually_nhds_iff_ball.1 ev
  have hgκ : ∀ t ∈ ball (0 : ℂ) κ₃, g t ∈ ball (0 : ℂ) κ := fun t ht => ball_subset_ball (hκκ₂.trans hκκ) (h6 t ht).1
  refine ⟨U, κ₃, ρ, μ, fun t => fn (Φ (g t)), W.uo, W.con, hκ₃, hρ, hρU, F.hμ, F.hμ1, fun t _ => ⟨(fn_diff _).1, fn_nrm W.uo W.z0 _⟩, fun z hz => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, F.all⟩
  · exact (fn_curve h1 (subset_closure hz)).comp (fun t ht => (h6 t ht).2.2.2.differentiableWithinAt) hgκ
  · obtain ⟨c1, c2, c3⟩ := F.cls h3 (hgκ t ht)
    refine ⟨_, _, c1, c2, c3.trans ⟨fun h => ?_, fun h => by rw [h, g2]⟩⟩
    have := (h6 t ht).2.1
    rw [h, l2] at this
    exact this.symm
  · have := h5 _ (h6 t ht).1
    rw [← (h6 t ht).2.2.1] at this
    exact this
  · refine ⟨fun k => ψ k (g t), ?_, fun z hz => ?_⟩
    · refine Metric.tendsto_nhds.2 fun η hη => ?_
      filter_upwards [F.crd, W.close hη] with k k1 k2 using k2 (k1.2.2.1 (hgκ t ht))
    · refine (eval_lim W.uo (h2.tendsto_at (hgκ t ht)) hz tendsto_const_nhds).congr' (F.crd.mono fun k hk => ?_)
      exact W.fnR ((hk.2.2.1 (hgκ t ht)).2 _ le_rfl).1 (subset_closure hz)

end MLC.Ar

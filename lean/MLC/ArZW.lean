module

public import MLC.ArZV

@[expose] public section

/-! # Parameters of bounded type have area zero

* `nrm_crit`: the critical point of a normalized map; `att_of_cv`: maps near a map with a periodic critical point have an attracting cycle;
* `Wi.unif`: the heights over all classes near `y₀` are uniformly near the heights over the levels; `Wi.center`: a center with this property; `Wi.att`: near a parameter with this class all parameters are off `∂M`;
* **`adm_feig`: near `x`, there are disks off `∂M` of size comparable with the distance from `x`**; **`feig_null`**. -/

open Set Filter Topology Metric Complex Function MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u u' : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

lemma nrm_crit {g : ℂ → ℂ} (h : Nrm g) : HasDerivAt g 0 0 := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun z : ℂ => z ^ 3) =o[𝓝 0] fun z : ℂ => z := by simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℂ) (m := 1) (n := 3) (by norm_num)
  have h2 : (fun z : ℂ => z ^ 2) =o[𝓝 0] fun z : ℂ => z := by simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℂ) (m := 1) (n := 2) (by norm_num)
  have h3 := (h.trans_isLittleO h1).add h2
  simpa using h3

/-- **maps near a map with a periodic critical point have an attracting cycle** -/
theorem att_of_cv {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {W : Set ℂ} (C : Cv F g W) {q : ℕ} (hq : 0 < q) (hW : ∀ j, g^[j] 0 ∈ W) (h0 : g^[q] 0 = 0) (h1 : HasDerivAt g 0 0) : ∀ᶠ k in atTop, ∃ z, (F k)^[q] z = z ∧ ‖deriv (F k)^[q] z‖ < 1 := by
  have hd0 : deriv g^[q] 0 = 0 := by
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have h2 := (C.dit (tendsto_const_nhds (x := (g 0))) q fun j _ => by rw [← iterate_succ_apply]; exact hW _).1
    rw [iterate_succ]
    simpa using (h2.hasDerivAt.comp (0 : ℂ) h1).deriv
  -- a disk where the derivatives are small
  have h2 : ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 0, DifferentiableAt ℂ (F u.1)^[q] u.2 ∧ ‖deriv (F u.1)^[q] u.2‖ < 1 / 2 := by
    rw [Filter.eventually_iff_seq_eventually]
    intro v hv
    have h3 := (C.sub (tendsto_fst.comp hv)).dit (tendsto_snd.comp hv) q fun j _ => hW j
    have h4 := h3.2.2.norm
    rw [hd0, norm_zero] at h4
    filter_upwards [h3.2.1, h4.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k k1 k2 using ⟨k1, k2⟩
  obtain ⟨P, hP, P', hP', h3⟩ := eventually_prod_iff.1 h2
  obtain ⟨t, ht, h4⟩ := nhds_basis_closedBall.mem_iff.1 (show {z | P' z} ∈ 𝓝 (0 : ℂ) from hP')
  have h5 := (C.orb (tendsto_const_nhds (x := (0 : ℂ))) q fun j _ => hW j).norm
  rw [h0, norm_zero] at h5
  filter_upwards [hP, h5.eventually (gt_mem_nhds (by positivity : 0 < t / 4))] with k k1 k2
  have hd : ∀ z ∈ closedBall (0 : ℂ) t, DifferentiableAt ℂ (F k)^[q] z ∧ ‖deriv (F k)^[q] z‖ < 1 / 2 := fun z hz => h3 k1 (h4 hz)
  set f₁ : ℂ → ℂ := fun z => z - (F k)^[q] z with hf₁
  have hLip : ∀ z ∈ closedBall (0 : ℂ) t, ‖(F k)^[q] z - (F k)^[q] 0‖ ≤ 1 / 2 * ‖z - 0‖ := fun z hz =>
    (convex_closedBall (0 : ℂ) t).norm_image_sub_le_of_norm_deriv_le (fun w hw => (hd w hw).1) (fun w hw => (hd w hw).2.le) (mem_closedBall_self ht.le) hz
  have hge : ∀ z ∈ sphere (0 : ℂ) t, t / 2 ≤ ‖f₁ z - f₁ 0‖ := fun z hz => by
    have h6 := hLip z (sphere_subset_closedBall hz)
    rw [mem_sphere_zero_iff_norm] at hz
    have e1 : f₁ z - f₁ 0 = z - ((F k)^[q] z - (F k)^[q] 0) := by simp only [hf₁]; ring
    have h7 := norm_sub_norm_le z ((F k)^[q] z - (F k)^[q] 0)
    rw [e1]; rw [sub_zero, hz] at h6; linarith
  have hdf : DiffContOnCl ℂ f₁ (ball 0 t) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    rw [closure_ball _ ht.ne'] at hz
    exact (differentiableAt_id.sub (hd z hz).1).differentiableWithinAt
  have hfr : ∃ᶠ z in 𝓝 (0 : ℂ), f₁ z ≠ f₁ 0 := by
    have h8 : ∃ᶠ z : ℂ in 𝓝 0, z ≠ 0 := by
      have : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
      exact frequently_iff_neBot.2 this
    refine (h8.and_eventually (closedBall_mem_nhds (0 : ℂ) ht)).mono fun z ⟨z1, z2⟩ hz => z1 ?_
    have h6 := hLip z z2
    have e1 : (F k)^[q] z - (F k)^[q] 0 = z := by simp only [hf₁] at hz; linear_combination -hz
    rw [e1, sub_zero] at h6
    exact norm_eq_zero.1 (le_antisymm (by linarith [norm_nonneg z]) (norm_nonneg z))
  have h9 := hdf.ball_subset_image_closedBall ht hge hfr
  obtain ⟨z, hz, hz0⟩ := h9 (show (0 : ℂ) ∈ ball (f₁ 0) (t / 2 / 2) by
    rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; simp only [hf₁, zero_sub, norm_neg]; linarith)
  exact ⟨z, (sub_eq_zero.1 hz0).symm, (hd z hz).2.trans (by norm_num)⟩

/-- **a map whose class has a periodic critical point has a periodic critical point** -/
lemma cls_per {g : ℂ → ℂ} {U V : Set ℂ} {w : M} (hQ : QL g U V) (hcl : Cls w g U) {q : ℕ} (hq0 : (f (w : ℂ))^[q] 0 = 0) : g^[q] 0 = 0 := by
  obtain ⟨-, O, D, H, H₀, -, -, hKO, -, C, -⟩ := conj_lim (fun _ : ℕ => hQ) (fun _ => hcl) hQ hcl.1 tendsto_const_nhds fun K hK _ =>
    ⟨.of_forall fun _ => hK, Metric.tendstoUniformlyOn_iff.2 fun η hη => .of_forall fun _ z _ => by rw [dist_self]; exact hη⟩
  have h6 := push_iter C.dyn q fun i _ => hKO (kf_iter hcl.1 i)
  rw [C.zero, hq0] at h6
  exact C.inj (C.sub (hKO (kf_iter hcl.1 q))) (C.sub (hKO hcl.1)) (h6.trans C.zero.symm)

/-- **functions near the identity have a zero near `0`** -/
lemma zero_near {F : ℂ → ℂ} {κ η : ℝ} (hη : 0 < η) (hηκ : η < κ) (hF : DifferentiableOn ℂ F (ball 0 κ)) (h : ∀ t ∈ ball (0 : ℂ) κ, ‖F t - t‖ < η / 4) : ∃ t₀ ∈ closedBall (0 : ℂ) η, F t₀ = 0 := by
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self (hη.trans hηκ)
  have hF0 : ‖F 0‖ < η / 4 := by simpa using h 0 h0m
  have hcb : closedBall (0 : ℂ) η ⊆ ball 0 κ := closedBall_subset_ball hηκ
  have hge : ∀ z ∈ sphere (0 : ℂ) η, η / 2 ≤ ‖F z - F 0‖ := fun z hz => by
    have h4 := h z (hcb (sphere_subset_closedBall hz))
    rw [mem_sphere_zero_iff_norm] at hz
    have e1 : z = (F z - F 0) - (F z - z) + F 0 := by ring
    have h5 : ‖z‖ ≤ ‖F z - F 0‖ + ‖F z - z‖ + ‖F 0‖ := by
      calc ‖z‖ = ‖(F z - F 0) - (F z - z) + F 0‖ := by rw [← e1]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    linarith
  have hfr : ∃ᶠ z in 𝓝 (0 : ℂ), F z ≠ F 0 := by
    by_contra h
    rw [not_frequently] at h
    have h4 : EqOn F (fun _ => F 0) (ball 0 κ) := (hF.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected h0m (h.mono fun z hz => not_not.1 hz)
    have h5 : ((η : ℝ) : ℂ) ∈ sphere (0 : ℂ) η := by rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hη.le]
    have h6 := hge _ h5
    rw [h4 (hcb (sphere_subset_closedBall h5)), sub_self, norm_zero] at h6
    linarith
  have hdc : DiffContOnCl ℂ F (ball 0 η) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hη.ne']; exact hF.mono hcb
  exact hdc.ball_subset_image_closedBall hη hge hfr (show (0 : ℂ) ∈ ball (F 0) (η / 2 / 2) by rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]; linarith)

/-- a return map with an attracting cycle -/
lemma att_ret {p q : ℕ} {c : ℂ} (hp : 0 < p) (hq : 0 < q) (hA : A p c ≠ 0) {z : ℂ} (h1 : (Ret p c)^[q] z = z) (h2 : ‖deriv (Ret p c)^[q] z‖ < 1) : c ∉ frontier M := fun hfr => by
  have hA' := inv_ne_zero hA
  have e1 : (Ret p c)^[q] = sc (A p c)⁻¹ ((f c)^[p])^[q] := funext fun z => sc_iterate hA' _ _ z
  have hd : Differentiable ℂ ((f c)^[p])^[q] := by rw [← iterate_mul]; exact Pseudo.f_iter_diff c _
  rw [e1] at h1 h2
  rw [deriv_sc hA' hd, ← iterate_mul] at h2
  rw [sc, inv_inv, ← iterate_mul] at h1
  refine hfr.2 (Hyp.att_int ⟨p * q, Nat.mul_pos hp hq, (A p c)⁻¹ * z, ?_, h2⟩)
  rw [eq_inv_mul_iff_mul_eq₀ hA]; exact h1

section
variable (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

/-- a subsequence along which the maps in the slice converge -/
lemma Wi.subl {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {c : ℕ → ℂ} (hc : ∀ j, c j ∈ On l S r ε x τ (u (κ j)) (n (κ j))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m ∈ ball h₀ ρ₀, Tendsto (fun j => hR (lp (l (u (κ (φ j)))) (n (κ (φ j)))) U (c (φ j))) atTop (𝓝 m) := by
  obtain ⟨φ, σ', y, ι, ρ, hφ, H⟩ := lev_lim W.K (u := fun j => u (κ j)) (L := fun j => n (κ j)) hc fun j => le_rfl
  obtain ⟨-, -, m, m1, -, m3⟩ := W.lims (κ := fun j => κ (φ j)) (hκ.comp hφ.tendsto_atTop) (fun j => hc (φ j)) H
  exact ⟨φ, hφ, m, closedBall_subset_ball (by have := W.gr.hρ; linarith) m1, m3⟩

/-- **the heights over classes near `y₀`** are uniformly near the heights over the levels -/
theorem Wi.unif {η : ℝ} (hη : 0 < η) : ∃ V ∈ 𝓝 y₀, ∀ᶠ k in atTop, ∀ w ∈ V, w ∈ Idx → w ∈ Gr Q h₀ e ρ₀ r₁ Λ ∧
    ∀ c ∈ On l S r ε x τ (u k) (n k), ‖Λ w (hR (lp (l (u k)) (n k)) U c) - Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ < η := by
  have hg : {w | w ∈ Idx → w ∈ Gr Q h₀ e ρ₀ r₁ Λ} ∈ 𝓝 y₀ := eventually_nhdsWithin_iff.1 W.gr.graph
  by_contra! hcon
  have h1 : ∀ j : ℕ, ∃ k ≥ j, ∃ w : M, w ∈ Gr Q h₀ e ρ₀ r₁ Λ ∧ dist w y₀ < 1 / ((j : ℝ) + 1) ∧ ∃ c ∈ On l S r ε x τ (u k) (n k), η ≤ ‖Λ w (hR (lp (l (u k)) (n k)) U c) - Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ := fun j => by
    obtain ⟨k, k1, w, w1, w2, w3⟩ := (frequently_atTop.1 (hcon _ (inter_mem hg (ball_mem_nhds y₀ (by positivity : 0 < 1 / ((j : ℝ) + 1)))))) j
    exact ⟨k, k1, w, w1.1 w2, w1.2, w3 (w1.1 w2)⟩
  choose κ hκ w hwG hwd c hc hge using h1
  have w1 : Tendsto w atTop (𝓝 y₀) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => (hwd j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono hκ tendsto_id
  obtain ⟨φ, hφ, m, m1, m2⟩ := W.subl hκt hc
  have hφt := hφ.tendsto_atTop
  have h2 := Graph.jc W.gr W.uo W.qu W.tc W.tq (w1.comp hφt) (.of_forall fun j => hwG _) W.gr_y m2 m1
  have h3 := Graph.jc W.gr W.uo W.qu W.tc W.tq (W.hd.comp (hκt.comp hφt)) ((hκt.comp hφt).eventually W.gr_d) W.gr_y m2 m1
  have h4 := (h2.sub h3).norm
  rw [sub_self, norm_zero] at h4
  obtain ⟨j, hj⟩ := (h4.eventually (gt_mem_nhds hη)).exists
  exact absurd (hge (φ j)) (not_le.2 hj)

/-- **the height over a center** is near the height over the levels of `x` -/
theorem Wi.center {η : ℝ} (hη : 0 < η) : ∃ w ∈ Gr Q h₀ e ρ₀ r₁ Λ, (∃ q, 0 < q ∧ (f (w : ℂ))^[q] 0 = 0) ∧
    ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), ‖Λ w (hR (lp (l (u k)) (n k)) U c) - Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ < η := by
  obtain ⟨V, hV, h1⟩ := W.unif hη
  obtain ⟨w, q, w1, w2⟩ := centers W.fr
  obtain ⟨j, hj⟩ := (w1.eventually hV).exists
  have hj' : ∃ q, 0 < q ∧ (f (w j : ℂ))^[q] 0 = 0 := ⟨q j, (w2 j).1, (w2 j).2.1⟩
  obtain ⟨k, hk⟩ := h1.exists
  exact ⟨w j, (hk _ hj (.inr hj')).1, hj', h1.mono fun k hk => (hk _ hj (.inr hj')).2⟩

/-- **near a parameter with the class of a center there are only parameters off `∂M`** -/
theorem Wi.att {w : M} (hw : w ∈ Gr Q h₀ e ρ₀ r₁ Λ) {q : ℕ} (hq : 0 < q) (hq0 : (f (w : ℂ))^[q] 0 = 0) :
    ∃ ν > 0, ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), ∀ c' ∈ On l S r ε x τ (u k) (n k), Λ w (hR (lp (l (u k)) (n k)) U c) = 0 → ‖hR (lp (l (u k)) (n k)) U c' - hR (lp (l (u k)) (n k)) U c‖ ≤ ν → c' ∉ frontier M := by
  by_contra! hcon
  have h1 : ∀ j : ℕ, ∃ k ≥ j, ∃ c ∈ On l S r ε x τ (u k) (n k), ∃ c' ∈ On l S r ε x τ (u k) (n k), Λ w (hR (lp (l (u k)) (n k)) U c) = 0 ∧ ‖hR (lp (l (u k)) (n k)) U c' - hR (lp (l (u k)) (n k)) U c‖ ≤ 1 / ((j : ℝ) + 1) ∧ c' ∈ frontier M := fun j =>
    (frequently_atTop.1 (hcon (1 / ((j : ℝ) + 1)) (by positivity))) j
  choose κ hκ c hc c' hc' h2 h3 h4 using h1
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono hκ tendsto_id
  obtain ⟨φ, hφ, m, m1, m2⟩ := W.subl hκt hc
  have hφt := hφ.tendsto_atTop
  have hgm := Graph.good' W.gr m1
  -- the class of the limit
  have h5 : Λ w m = 0 := by
    have := Graph.jc W.gr W.uo W.qu W.tc W.tq (tendsto_const_nhds (x := w)) (.of_forall fun _ => hw) hw m2 m1
    exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun j => (h2 (φ j)).symm)
  have hcl := (Gr.zero W.gr hw m1).1 h5
  have hcs : cs (fn m) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hper : (fn m)^[q] 0 = 0 := cls_per hgm.ql hcl hq0
  -- the maps of `c'`
  have m3 : Tendsto (fun j => hR (lp (l (u (κ (φ j)))) (n (κ (φ j)))) U (c' (φ j))) atTop (𝓝 m) := by
    have h7 : Tendsto (fun j => hR (lp (l (u (κ (φ j)))) (n (κ (φ j)))) U (c' (φ j)) - hR (lp (l (u (κ (φ j)))) (n (κ (φ j)))) U (c (φ j))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => h3 (φ j)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφt)
    simpa using h7.add m2
  have hCv : Cv (fun j => Ret (lp (l (u (κ (φ j)))) (n (κ (φ j)))) (c' (φ j))) (fn m) U := by
    refine ⟨W.uo, (fn_diff m).1, fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨t, t1, t2⟩ := Metric.isOpen_iff.1 W.uo z hz
      exact ⟨t, t1, t2, .of_forall fun j => (Ret_diff _ _).differentiableOn⟩
    · rw [Ly.Jt, tendsto_iff_seq_tendsto]
      intro v hv
      have v1 : Tendsto (fun j => (v j).1) atTop atTop := tendsto_fst.comp hv
      have v2 : Tendsto (fun j => (v j).2) atTop (𝓝 z) := tendsto_snd.comp hv
      refine (eval_lim W.uo (m3.comp v1) hz v2).congr' ?_
      filter_upwards [v2.eventually (W.uo.mem_nhds hz)] with j hj
      exact W.fnR ((hc' _).2 _ le_rfl).1 (subset_closure hj)
  obtain ⟨j, z, z1, z2⟩ := (att_of_cv hCv hq (fun j => hcs (hcl.1 j)) hper (nrm_crit (fn_nrm W.uo W.z0 m))).exists
  exact att_ret (lp_pos _ _) hq ((hc' _).2 _ le_rfl).1 z1 z2 (h4 _)

/-- **porosity at `x`** -/
theorem Wi.adm {x₀ : M} (hx : ∀ k, x (u k) = x₀) : ∃ κ > 0, Adm κ (frontier M) x₀ := by
  obtain ⟨κ, hκ, h1⟩ := W.section
  obtain ⟨w, hw, ⟨q, hq, hq0⟩, h2⟩ := W.center (by positivity : 0 < κ / 16)
  obtain ⟨ν, hν, h3⟩ := W.att hw hq hq0
  have hρ := W.gr.hρ
  set s : ℝ := min (κ / 4) (ν * κ / (4 * ρ₀)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s ≤ κ / 4 := min_le_left _ _
  have hs2 : s ≤ ν * κ / (4 * ρ₀) := min_le_right _ _
  -- one level
  have key : ∀ᶠ k in atTop, ∃ (a : ℂ) (t : ℝ), 0 < t ∧ ‖(x₀ : ℂ) - a‖ ≤ 4 * κ / s * t ∧ Disjoint (ball a t) (frontier M) ∧ ball a t ⊆ On l S r ε x τ (u k) (n k) := by
    filter_upwards [h1, h2, h3, W.near, W.diff, W.near'] with k ⟨ψ, p1, p2, p3, p4, p5⟩ k2 k3 k4 k5 k6
    set γ : ℂ → Tan U := fun t => hR (lp (l (u k)) (n k)) U (ψ t) with hγ
    set F : ℂ → ℂ := fun t => Λ w (γ t) with hF
    have hO : IsOpen (On l S r ε x τ (u k) (n k)) := om_open W.K.hθ (W.K.tw _).lv.box
    rw [hx k] at p4
    have hFd : DifferentiableOn ℂ F (ball 0 κ) := (k5 w hw).comp p1 p3
    have hFt : ∀ t ∈ ball (0 : ℂ) κ, ‖F t - t‖ < κ / 16 := fun t ht => by have := k2 _ (p3 ht); rwa [p5 t ht] at this
    have hcb : closedBall (0 : ℂ) (κ / 4) ⊆ ball 0 κ := closedBall_subset_ball (by linarith)
    obtain ⟨t₀, ht₀, hz₀⟩ := zero_near (by positivity : 0 < κ / 4) (by linarith) hFd fun t ht => by linarith [hFt t ht]
    have ht₀n := mem_closedBall_zero_iff.1 ht₀
    have hb2 : ball t₀ (κ / 2) ⊆ ball 0 κ := ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have hbs : ball t₀ s ⊆ ball 0 κ := (ball_subset_ball (by linarith)).trans hb2
    have ht₀κ : t₀ ∈ ball (0 : ℂ) κ := hcb ht₀
    -- Schwarz's lemma in the slice
    have hγd : DifferentiableOn ℂ γ (ball t₀ (κ / 2)) := fun t ht => ((hR_diff _ U ((p3 (hb2 ht)).2 _ le_rfl).1).comp t ((p1 t (hb2 ht)).differentiableAt (isOpen_ball.mem_nhds (hb2 ht)))).differentiableWithinAt
    have hγm : MapsTo γ (ball t₀ (κ / 2)) (closedBall (γ t₀) ρ₀) := fun t ht => by
      have h4 := k4 _ (p3 (hb2 ht))
      have h5 := k4 _ (p3 ht₀κ)
      rw [mem_closedBall] at h4 h5 ⊢
      linarith [dist_triangle_right (γ t) (γ t₀) h₀]
    have hoff : ∀ t ∈ ball t₀ s, ψ t ∉ frontier M := fun t ht => by
      have h4 := dist_le_div_mul_dist_of_mapsTo_ball hγd hγm (ball_subset_ball (by linarith) ht)
      refine k3 _ (p3 ht₀κ) _ (p3 (hbs ht)) hz₀ ?_
      rw [dist_eq_norm] at h4
      refine h4.trans ?_
      have h5 : dist t t₀ ≤ ν * κ / (4 * ρ₀) := (mem_ball.1 ht).le.trans hs2
      calc ρ₀ / (κ / 2) * dist t t₀ ≤ ρ₀ / (κ / 2) * (ν * κ / (4 * ρ₀)) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = ν / 2 := by field_simp; ring
        _ ≤ ν := by linarith
    -- Koebe
    have hψ' : deriv ψ t₀ ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball p1 p2 ht₀κ
    have hn0 : 0 < ‖deriv ψ t₀‖ := norm_pos_iff.2 hψ'
    have g1 := (Two.koebe_disk hs0 (p1.mono hbs) (p2.mono hbs)).1
    have g2 := (Two.koebe_disk (by positivity : 0 < κ / 2) (p1.mono hb2) (p2.mono hb2)).2 (1 / 2) (by norm_num) 0 (by rw [zero_sub, norm_neg]; linarith)
    refine ⟨ψ t₀, s * ‖deriv ψ t₀‖ / 4, by positivity, ?_, Set.disjoint_left.2 fun c hc => ?_, fun c hc => ?_⟩
    · rw [p4] at g2
      refine g2.trans (le_of_eq ?_)
      field_simp; ring
    · obtain ⟨t, ht, rfl⟩ := g1 hc; exact hoff t ht
    · obtain ⟨t, ht, rfl⟩ := g1 hc; exact p3 (hbs ht)
  -- all levels
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  choose a t t0 ha hd' hsub using fun k => hN (k + N) (Nat.le_add_left _ _)
  have ht : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Metric.tendsto_nhds.2 fun η hη => ?_, .of_forall t0⟩
    filter_upwards [(tendsto_add_atTop_nat N).eventually (W.close (by positivity : 0 < η / 4))] with k hk
    rw [hx] at hk
    rw [dist_zero_right, Real.norm_of_nonneg (t0 k).le]
    have h4 := hk (hsub k (mem_ball_self (t0 k)))
    have h5 := hk (hsub k (show a k + ((t k / 2 : ℝ) : ℂ) ∈ ball (a k) (t k) by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith [t0 k])]; linarith [t0 k]))
    have h6 := dist_triangle_right (a k + ((t k / 2 : ℝ) : ℂ)) (a k) (x₀ : ℂ)
    rw [dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by linarith [t0 k])] at h6
    rw [mem_ball] at h4 h5
    linarith
  exact ⟨_, by positivity, Adm.of_near (C := 4 * κ / s) (by positivity) ht (Frequently.of_forall fun k => ⟨ha k, hd' k⟩)⟩

end

/-- an infinitely renormalizable parameter of bounded type has an itinerary with bounded periods -/
lemma feig_itin {c : ℂ} (hc : c ∈ M) {b : ℕ} (h : Ck.Feig c b) : ∃ l, (𝕋).Itin ⟨c, hc⟩ l ∧ ∀ k, (𝕋).period (l k) ≤ b := by
  have hF := (Ck.feig_iff c b).2 h
  have hinf : (renPeriods c).Infinite := Ck.infinite_of hF
  obtain ⟨l, hl⟩ := (Wr.infRen_of (c := ⟨c, hc⟩) Hyp.out.ren hinf).exists_itin _
  have hper := Ck.periods_eq hl
  have hmono := Wr.lvl_mono l
  refine ⟨l, hl, fun k => ?_⟩
  have hk : (𝕋).lvlPeriod l k ∈ insert 1 (renPeriods c) := by
    rcases k with _ | k
    · exact Or.inl (by simp [TuningData.lvlPeriod])
    · exact Or.inr (hper ▸ ⟨k, rfl⟩)
  obtain ⟨m', a1, a2, a3⟩ := hF _ hk
  rw [show renPeriods c = _ from hper] at a1
  obtain ⟨j, rfl⟩ := a1
  have h1 := (hmono.monotone (Nat.succ_le_of_lt (hmono.lt_iff_lt.1 a2))).trans a3
  have hpos : 0 < (𝕋).lvlPeriod l k := Finset.prod_pos fun k _ => two_pos.trans_le ((𝕋).two_le_period (l k))
  rw [Nat.succ_eq_add_one, (𝕋).lvlPeriod_succ, Nat.mul_comm] at h1
  exact Nat.le_of_mul_le_mul_right h1 hpos

/-- **porosity of `∂M` at parameters of bounded type** -/
theorem adm_feig {c : ℂ} (hc : c ∈ M) {b : ℕ} (h : Ck.Feig c b) : ∃ κ > 0, Adm κ (frontier M) c := by
  obtain ⟨l, hl, hb⟩ := feig_itin hc h
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := exists_lv b
  obtain ⟨S, d, T⟩ := H _ l hl hb
  obtain ⟨φ, r, ε, B', δ', θ', τ, y₀, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, -, W⟩ := exists_wi hδ hθ (fun _ : Unit => T) (fun _ => ()) tendsto_id
  exact W.adm fun _ => rfl

/-- **the infinitely renormalizable parameters of bounded type have area zero** -/
theorem feig_null (b : ℕ) : volume {c : ℂ | c ∈ M ∧ Ck.Feig c b} = 0 :=
  adm_null (S := frontier M) (fun c hc => by obtain ⟨l, hl, -⟩ := feig_itin hc.1 hc.2; exact itin_frontier hl) fun c hc => adm_feig hc.1 hc.2

end MLC.Ar

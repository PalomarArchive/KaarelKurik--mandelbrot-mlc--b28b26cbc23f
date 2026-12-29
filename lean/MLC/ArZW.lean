module

public import MLC.ArZV

@[expose] public section

/-! # Parameters near a center, for the nests of bounded type

* `nrm_crit`: the critical point of a normalized map; `att_of_cv`: maps near a map with a periodic critical point have an attracting cycle;
* `Wi.unif`: the heights over all classes near `y₀` are uniformly near the heights over the levels; `Wi.center`: a center with this property; `Wi.att`: near a parameter with this class all parameters are off `∂M`; `DkB.lean` gets disks from this;
* `feig_itin`: the itinerary of a parameter of bounded type. -/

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

end MLC.Ar

module

public import MLC.ArZG

@[expose] public section

/-! # Rigidity of histories

* `lift_hol`: inverse branches are holomorphic in the coordinates `Θ`;
* `stay_joint`, `lim_hol`: limits of the maps in the coordinates;
* `no_gd`: in a limit, `Gd` cannot hold near a zero of the map;
* **`rigid`: a quasiconformal `Φ` that carries all maps of a history to holomorphic maps, and is conformal almost everywhere on all filled sets, is linear.** -/

open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen NoWanderingDomains

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

/-! ## 1. Inverse branches in coordinates -/

lemma lift_hol {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) (hg : DifferentiableOn ℂ g U) {q t : ℕ} {c : ℂ} {r : ℝ} {H : ℂ → ℂ} (hB : Br g U t c r H) (hc : ball c r ⊆ Stay g U q) (Θ : ℂ ≃ₜ ℂ)
    (hR : ∀ z ∈ Stay g U q, DifferentiableAt ℂ (fun w => Θ (g (Θ.symm w))) (Θ z)) {u : ℂ} (hu : u ∈ ball c r) : DifferentiableAt ℂ (fun w => Θ (H (Θ.symm w))) (Θ u) := by
  set R : ℂ → ℂ := fun w => Θ (g (Θ.symm w)) with hRd
  have hit : ∀ i v, R^[i] (Θ v) = Θ (g^[i] v) := fun i v => by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', ih, iterate_succ_apply']; simp only [hRd, Θ.symm_apply_apply]
  have hst : ∀ v ∈ ball c r, ∀ i < t, g^[i] (H v) ∈ Stay g U q := fun v hv i hi k hk => by
    rw [← iterate_add_apply]
    rcases Nat.lt_or_ge (k + i) t with h1 | h1
    · exact hB.orb v hv _ h1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
      rw [hm, Nat.add_comm, iterate_add_apply, hB.right v hv]; exact hc hv m (by omega)
  have hRt : ∀ v ∈ ball c r, ∀ i ≤ t, DifferentiableAt ℂ R^[i] (Θ (H v)) := fun v hv i => by
    induction i with
    | zero => exact fun _ => differentiableAt_id
    | succ i ih =>
      intro hi
      rw [iterate_succ']
      refine DifferentiableAt.comp _ ?_ (ih (by omega))
      rw [hit]; exact hR _ (hst v hv i (by omega))
  have hHo : IsOpen (H '' ball c r) := img_op hB.diff.continuousOn hB.inj subset_rfl isOpen_ball
  have hWo : IsOpen (Θ '' (H '' ball c r)) := Θ.isOpenMap _ hHo
  have hWd : DifferentiableOn ℂ R^[t] (Θ '' (H '' ball c r)) := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact (hRt v hv t le_rfl).differentiableWithinAt
  have hval : ∀ v ∈ ball c r, R^[t] (Θ (H v)) = Θ v := fun v hv => by rw [hit, hB.right v hv]
  have hWi : InjOn R^[t] (Θ '' (H '' ball c r)) := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩ _ ⟨_, ⟨v', hv', rfl⟩, rfl⟩ e
    rw [hval v hv, hval v' hv'] at e
    rw [Θ.injective e]
  have hm : Θ (H u) ∈ Θ '' (H '' ball c r) := mem_image_of_mem _ (mem_image_of_mem _ hu)
  have hne := Koebe.deriv_ne_zero_of_injOn hWo hWd hWi hm
  have hHc : ContinuousAt H u := (hB.diff.differentiableAt (isOpen_ball.mem_nhds hu)).continuousAt
  have hcont : ContinuousAt (fun w => Θ (H (Θ.symm w))) (Θ u) := by
    refine Θ.continuous.continuousAt.comp (ContinuousAt.comp ?_ Θ.symm.continuous.continuousAt)
    rwa [Θ.symm_apply_apply]
  have hd : HasDerivAt R^[t] (deriv R^[t] (Θ (H u))) (Θ (H (Θ.symm (Θ u)))) := by
    rw [Θ.symm_apply_apply]; exact (hRt u hu t le_rfl).hasDerivAt
  refine (HasDerivAt.of_local_left_inverse hcont hd hne ?_).differentiableAt
  have h1 : ∀ᶠ w in 𝓝 (Θ u), Θ.symm w ∈ ball c r := Θ.symm.continuous.continuousAt.eventually (by rw [Θ.symm_apply_apply]; exact isOpen_ball.mem_nhds hu)
  filter_upwards [h1] with w hw
  rw [hval _ hw, Θ.apply_symm_apply]

/-! ## 2. Limits -/

section
variable {S : ℕ → Co} {s : Co}

lemma stay_joint (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (q : ℕ) {z : ℂ} (hz : z ∈ Stay (G s) (src s) q) :
    ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 z, u.2 ∈ Stay (G (S u.1)) (src (S u.1)) q := by
  rw [Filter.eventually_iff_seq_eventually]
  intro x hx
  exact orb_ev hδ (fun n => hS (x n).1) hs (hl.comp (tendsto_fst.comp hx)) (tendsto_snd.comp hx) q hz

lemma lim_hol (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (h0 : 0 ∈ Kf (G s) (src s)) (q : ℕ) {Ψ : ℕ → ℂ ≃ₜ ℂ} {Ψ₀ : ℂ ≃ₜ ℂ}
    (j1 : ∀ z, Ly.Jt (fun j => Ψ j) Ψ₀ z) (j2 : ∀ z, Ly.Jt (fun j => (Ψ j).symm) Ψ₀.symm z) (hR : ∀ n, ∀ z ∈ Stay (G (S n)) (src (S n)) q, DifferentiableAt ℂ (fun w => Ψ n (G (S n) ((Ψ n).symm w))) (Ψ n z)) :
    DifferentiableOn ℂ (fun w => Ψ₀ (G s (Ψ₀.symm w))) (Ψ₀ '' Stay (G s) (src s) q) := by
  have hE := (stay_dom (ql_G hθ hs) h0 q).1
  have hWo : IsOpen (Ψ₀ '' Stay (G s) (src s) q) := Ψ₀.isOpenMap _ hE
  have hU : IsOpen (src s) := (ql_G hθ hs).isOpen
  have hsym : ∀ w ∈ Ψ₀ '' Stay (G s) (src s) q, Ψ₀.symm w ∈ Stay (G s) (src s) q := by rintro _ ⟨z, hz, rfl⟩; rwa [Ψ₀.symm_apply_apply]
  have hcont : ContinuousOn (fun w => Ψ₀ (G s (Ψ₀.symm w))) (Ψ₀ '' Stay (G s) (src s) q) := fun w hw => by
    have h1 : ContinuousAt (G s) (Ψ₀.symm w) := ((G_diff hs).differentiableAt (hU.mem_nhds (hsym w hw 0 (Nat.zero_le _)))).continuousAt
    exact (Ψ₀.continuous.continuousAt.comp (ContinuousAt.comp (f := Ψ₀.symm) h1 Ψ₀.symm.continuous.continuousAt)).continuousWithinAt
  have hjt : ∀ w ∈ Ψ₀ '' Stay (G s) (src s) q, Ly.Jt (fun n w => Ψ n (G (S n) ((Ψ n).symm w))) (fun w => Ψ₀ (G s (Ψ₀.symm w))) w := fun w hw => by
    have h1 : Tendsto (fun u : ℕ × ℂ => (S u.1, (Ψ u.1).symm u.2)) (atTop ×ˢ 𝓝 w) (𝓝[Box B δ θ] s ×ˢ 𝓝 (Ψ₀.symm w)) := ((box_nw hS hl).comp tendsto_fst).prodMk (j2 w)
    have h2 := (tendsto_G hδ hs (hsym w hw 0 (Nat.zero_le _))).comp h1
    exact (j1 _).at tendsto_fst h2
  intro w hw
  have h1 : ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 w, DifferentiableAt ℂ (fun w => Ψ u.1 (G (S u.1) ((Ψ u.1).symm w))) u.2 := by
    have h2 := stay_joint hδ hS hs hl q (hsym w hw)
    have h3 : Tendsto (fun u : ℕ × ℂ => (u.1, (Ψ u.1).symm u.2)) (atTop ×ˢ 𝓝 w) (atTop ×ˢ 𝓝 (Ψ₀.symm w)) := tendsto_fst.prodMk (j2 w)
    refine (h3.eventually h2).mono fun u hu => ?_
    have := hR u.1 _ hu
    rwa [(Ψ u.1).apply_symm_apply] at this
  obtain ⟨P, hP, Q, hQ, h2⟩ := eventually_prod_iff.1 h1
  obtain ⟨B', hB', hBo, hwB⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hQ (hWo.mem_nhds hw))
  have h3 := Ly.jt_loc (hcont.mono fun v hv => (hB' hv).2) fun v hv => hjt v (hB' hv).2
  have h4 := h3.differentiableOn (hP.mono fun n hn v hv => (h2 hn (hB' hv).1).differentiableWithinAt) hBo
  exact (h4.differentiableAt (hBo.mem_nhds hwB)).differentiableWithinAt

end

/-- a normalized map at the critical point -/
lemma nrm_lim (hδ : 0 < δ) {s : Co} (hs : s ∈ Box B δ θ) : Tendsto (fun z => (G s z - G s 0) / z ^ 2) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : (fun z => G s z - G s 0 - z ^ 2) =O[𝓝[≠] 0] fun z : ℂ => z ^ 3 := (nrm_G hδ hs).mono nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := h1.bound
  have h2 : Tendsto (fun z => (G s z - G s 0) / z ^ 2 - 1) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h3 : Tendsto (fun z : ℂ => C * ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
      have : Continuous fun z : ℂ => C * ‖z‖ := by fun_prop
      simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [hC, self_mem_nhdsWithin] with z a1 a2
    have hz : z ≠ 0 := a2
    have hz' := norm_pos_iff.2 hz
    rw [show (G s z - G s 0) / z ^ 2 - 1 = (G s z - G s 0 - z ^ 2) / z ^ 2 by field_simp, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    rw [norm_pow] at a1
    calc _ ≤ _ := a1
      _ = _ := by ring
  simpa using h2.add_const 1

/-- **`Gd` cannot hold near a zero of the map** -/
theorem no_gd (hδ : 0 < δ) (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {y : M} (hy : Bty b y) (hc : Cls y (G s) (src s)) {q : ℕ} {Ψ₀ : ℂ ≃ₜ ℂ} (hR : DifferentiableOn ℂ (fun w => Ψ₀ (G s (Ψ₀.symm w))) (Ψ₀ '' Stay (G s) (src s) q))
    {p : ℂ} (hp : p ∈ Stay (G s) (src s) q) (hp0 : G s p = 0) (hG : ∀ᶠ z in 𝓝 p, Gd Ψ₀ z) : False := by
  set R : ℂ → ℂ := fun w => Ψ₀ (G s (Ψ₀.symm w)) with hRd
  have hU : IsOpen (src s) := (ql_G hθ hs).isOpen
  have hE := (stay_dom (ql_G hθ hs) hc.1 q).1
  have hWo : IsOpen (Ψ₀ '' Stay (G s) (src s) q) := Ψ₀.isOpenMap _ hE
  have hdyn : ∀ w, Ψ₀ (G s w) = R (Ψ₀ w) := fun w => by simp only [hRd, Ψ₀.symm_apply_apply]
  have hga : ∀ z ∈ Stay (G s) (src s) q, AnalyticAt ℂ (G s) z := fun z hz => (G_diff hs).analyticAt (hU.mem_nhds (hz 0 (Nat.zero_le _)))
  have hgd : ∀ z ∈ Stay (G s) (src s) q, z ≠ 0 → deriv (G s) z ≠ 0 := fun z hz => G_crit hs (hz 0 (Nat.zero_le _))
  have hRa : ∀ z ∈ Stay (G s) (src s) q, AnalyticAt ℂ R (Ψ₀ z) := fun z hz => hR.analyticAt (hWo.mem_nhds (mem_image_of_mem _ hz))
  have hRd' : ∀ z ∈ Stay (G s) (src s) q, z ≠ 0 → deriv R (Ψ₀ z) ≠ 0 := fun z hz h0 => by
    obtain ⟨k₀, -, -, -, h1⟩ := loc_inv (hga z hz) (hgd z hz h0)
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1 (h1.and (hE.mem_nhds hz))
    refine Koebe.deriv_ne_zero_of_injOn (Ψ₀.isOpenMap _ hOo) (hR.mono (image_mono fun v hv => (hO hv).2)) ?_ (mem_image_of_mem _ hzO)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ e
    rw [← hdyn, ← hdyn] at e
    rw [← (hO ha).1, Ψ₀.injective e, (hO ha').1]
  have h0S : ∀ i, (G s)^[i] 0 ∈ Stay (G s) (src s) q := fun i k _ => kf_iter hc.1 i k
  have hpn : p ≠ 0 := fun e => g0_ne hθ hs hy hc (by have h1 := hp0; rw [e] at h1; exact h1)
  -- near `0`
  have hG0 : ∀ᶠ w in 𝓝 (0 : ℂ), Gd Ψ₀ w := by
    have h1 : map (G s) (𝓝 p) = 𝓝 (G s p) := (hga p hp).hasStrictDerivAt.map_nhds_eq (hgd p hp hpn)
    rw [hp0] at h1
    rw [← h1, eventually_map]
    filter_upwards [hG, hE.mem_nhds hp, isOpen_ne.mem_nhds hpn] with z a1 a2 a3
    exact a1.fwd (hga z a2) (hgd z a2 a3) (hRa z a2).differentiableAt (hRd' z a2 a3) (.of_forall hdyn)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hG0
  obtain ⟨n, hn, hnε⟩ := recur hθ hs hy hc hε
  have hback : ∀ i, 1 ≤ i → Gd Ψ₀ ((G s)^[i] 0) → Gd Ψ₀ ((G s)^[1] 0) := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base => exact id
    | succ i hi ih =>
      intro h1
      rw [iterate_succ_apply'] at h1
      have h2 := orb_ne hθ hs hy hc (n := i) (by omega)
      exact ih (h1.bwd Ψ₀.continuous.continuousAt (hga _ (h0S i)).differentiableAt (hgd _ (h0S i) h2) (hRa _ (h0S i)) (hRd' _ (h0S i) h2) (.of_forall hdyn))
  have hv := hback n hn (hball _ (mem_ball_zero_iff.2 hnε))
  exact no_fold one_ne_zero (nrm_lim hδ hs) (hRa 0 (h0S 0)) (.of_forall hdyn) hG0.self_of_nhds hv

end MLC.Ar

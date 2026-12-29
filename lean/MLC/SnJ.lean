module

public import MLC.SnI
public import MLC.CpJ
public import Mathlib.Analysis.Convex.TotallyBounded
public import Mathlib.Analysis.Complex.MeanValue

@[expose] public section

/-! # Escaping maps, VII: the curves of a slice

* `der_cpt`: the derivatives of holomorphic curves with values in a totally bounded set are in a compact set;
* `Wi.tend`: small heights force closeness to the center of the slice and at all levels;
* **`Wi.sys`: the coordinates of the parameter plane at the levels of a slice are a system of curves (`Sys`).** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Derivatives of curves -/

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem der_cpt {A : Set F} (hA : TotallyBounded A) {R : ℝ} (hR : 0 < R) :
    ∃ D : Set F, IsCompact D ∧ ∀ (g : ℂ → F) (t : ℂ), DifferentiableOn ℂ g (ball t (2 * R)) → (∀ s ∈ closedBall t R, g s ∈ A) → deriv g t ∈ D := by
  have hAc : IsCompact (closure A) := isCompact_iff_totallyBounded_isComplete.2 ⟨hA.closure, isClosed_closure.isComplete⟩
  set D₀ : Set F := (fun p : ℂ × F × F => p.1 • (p.2.1 - p.2.2)) '' (sphere (0 : ℂ) R⁻¹ ×ˢ closure A ×ˢ closure A) with hD₀
  have h1 : IsCompact D₀ := ((isCompact_sphere _ _).prod (hAc.prod hAc)).image (by fun_prop)
  refine ⟨closure (convexHull ℝ D₀), isCompact_iff_totallyBounded_isComplete.2 ⟨(h1.totallyBounded.convexHull).closure, isClosed_closure.isComplete⟩, fun g t hg hgA => ?_⟩
  have h2 : DifferentiableOn ℂ (dslope g t) (ball t (2 * R)) := (Complex.differentiableOn_dslope (ball_mem_nhds t (by positivity))).2 hg
  have hsub : closedBall t R ⊆ ball t (2 * R) := closedBall_subset_ball (by linarith)
  have h3 : Real.circleAverage (dslope g t) t R = deriv g t := by
    rw [← dslope_same g t]
    refine DiffContOnCl.circleAverage ?_
    rw [abs_of_pos hR]
    exact DifferentiableOn.diffContOnCl (h2.mono (by rwa [closure_ball t hR.ne']))
  rw [← h3, Real.circleAverage_eq_intervalAverage]
  have h4 : Continuous fun θ : ℝ => dslope g t (circleMap t R θ) :=
    (h2.continuousOn.mono hsub).comp_continuous (continuous_circleMap t R) fun θ => circleMap_mem_closedBall t hR.le θ
  refine (convex_convexHull ℝ D₀).closure.set_average_mem isClosed_closure ?_ ?_ (Eventually.of_forall fun θ => subset_closure (subset_convexHull ℝ _ ?_)) ?_
  · rw [uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]; simp [Real.pi_pos]
  · rw [uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · have h5 : circleMap t R θ ≠ t := circleMap_ne_center hR.ne'
    refine ⟨((circleMap t R θ - t)⁻¹, g (circleMap t R θ), g t), ⟨?_, subset_closure (hgA _ (circleMap_mem_closedBall t hR.le θ)), subset_closure (hgA t (mem_closedBall_self hR.le))⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_inv, ← dist_eq_norm, circleMap_mem_sphere t hR.le θ]
    · rw [dslope_of_ne _ h5, slope_def_module]
  · rw [uIoc_of_le Real.two_pi_pos.le]
    exact (h4.integrableOn_Icc).mono_set Ioc_subset_Icc_self

omit [NormedSpace ℂ F] [CompleteSpace F] in
/-- sets in which all sequences have convergent subsequences -/
lemma tb_seq {A : Set F} (h : ∀ x : ℕ → F, (∀ n, x n ∈ A) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, Tendsto (fun j => x (φ j)) atTop (𝓝 a)) : TotallyBounded A := by
  have h1 : IsSeqCompact (closure A) := fun x hx => by
    choose y hy hxy using fun n : ℕ => Metric.mem_closure_iff.1 (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨φ, hφ, a, ha⟩ := h y hy
    have h2 : Tendsto (fun j => x (φ j)) atTop (𝓝 a) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun j => dist_triangle _ (y (φ j)) _) ?_)
      have h3 : Tendsto (fun j => dist (x (φ j)) (y (φ j))) atTop (𝓝 0) := squeeze_zero (fun _ => dist_nonneg) (fun j => (hxy (φ j)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      simpa using h3.add (tendsto_iff_dist_tendsto_zero.1 ha)
    exact ⟨a, mem_closure_of_tendsto ha (.of_forall fun j => hy _), φ, hφ, h2⟩
  exact h1.totallyBounded.subset subset_closure

end

/-! ## 2. Small heights -/

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

section
variable (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

/-- **small heights force closeness at all levels** and to the center of the slice -/
theorem Wi.tend {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {c : ℕ → ℂ} (hc : ∀ j, c j ∈ On l S r ε x τ (u (κ j)) (n (κ j)))
    (hs : Tendsto (fun j => Λ (d (u (κ j)) (n (κ j))) (hR (lp (l (u (κ j))) (n (κ j))) U (c j))) atTop (𝓝 0)) :
    (∀ η > 0, ∀ᶠ j in atTop, ∀ L ≤ n (κ j), Nr r η (S (u (κ j)) L) (Ret (lp (l (u (κ j))) L) (c j))) ∧ Tendsto (fun j => hR (lp (l (u (κ j))) (n (κ j))) U (c j)) atTop (𝓝 h₀) := by
  have K := W.K
  have ht : ∀ (φ : ℕ → ℕ) σ' y ι ρ, StrictMono φ → Ld B δ θ r ε l S d (fun j => u (κ (φ j))) (fun j => n (κ (φ j))) (fun j => c (φ j)) σ' y ι ρ → Cls y ρ (Stay (G σ') (src σ') r) := fun φ σ' y ι ρ hφ H => by
    have hφt := hκ.comp hφ.tendsto_atTop
    obtain ⟨rfl, hus, m, m1, m2, m3⟩ := W.lims hφt (fun j => hc (φ j)) H
    have hmb : m ∈ ball h₀ ρ₀ := closedBall_subset_ball (by have := W.gr.hρ; linarith) m1
    have h2 := Graph.jc W.gr W.uo W.qu W.tc W.tq (W.hd.comp hφt) (hφt.eventually W.gr_d) W.gr_y m3 hmb
    have h4 := (Gr.zero W.gr W.gr_y hmb).1 (tendsto_nhds_unique h2 (hs.comp hφ.tendsto_atTop))
    exact (cls_slice W.uo m2 W.tq (Graph.good' W.gr hmb) hus ((W.dp _ H.mem _ H.cls _ H.nr H.nrm).trans (W.stay_lim hφt H.mem H.hS)) W.qu _).1 h4
  have h1 : ∀ η > 0, ∀ᶠ j in atTop, ∀ L ≤ n (κ j), Nr r η (S (u (κ j)) L) (Ret (lp (l (u (κ j))) L) (c j)) := fun η hη =>
    om_half K (u := fun j => u (κ j)) (n := fun j => n (κ j)) (c := c) (W.top.comp hκ) hc ht hη
  refine ⟨h1, Metric.tendsto_nhds.2 fun η hη => ?_⟩
  filter_upwards [h1 (η / 4) (by positivity), hκ.eventually W.sub, hκ.eventually (W.unc (by positivity : 0 < η / 4))] with j j1 j2 j3
  rw [dist_eq_norm]
  refine (tan_dist_le (C := η / 2) (by positivity) fun z hz => ?_).trans_lt (by linarith)
  rw [W.fnR ((hc j).2 _ le_rfl).1 hz]
  have h2 := (j1 _ le_rfl).near z (j2 hz)
  linarith [norm_sub_le_norm_sub_add_norm_sub (Ret (lp (l (u (κ j))) (n (κ j))) (c j) z) (G (S (u (κ j)) (n (κ j))) z) (fn h₀ z), j3 z hz]

variable {κ : ℝ} {ψ : ℕ → ℂ → ℂ}

/-- the same for the coordinates: a property of the levels, the parameters `ψ k t` with small `t` and large `k` have it if it holds along all sequences with maps tending to the center -/
lemma Wi.ev (hκ : 0 < κ) (hψ : ∀ᶠ k in atTop, Crd x l S d u n r ε τ Λ κ (ψ k) k) {p : ℕ → ℂ → Prop}
    (h : ∀ (k : ℕ → ℕ) (t : ℕ → ℂ), Tendsto k atTop atTop → Tendsto t atTop (𝓝 0) → (∀ j, t j ∈ ball (0 : ℂ) (κ / 2) ∧ Crd x l S d u n r ε τ Λ κ (ψ (k j)) (k j)) → ∃ᶠ j in atTop, p (k j) (t j)) : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 0, p q.1 q.2 := by
  by_contra hcon
  have h1 : ∃ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 0, ¬ p q.1 q.2 ∧ q.2 ∈ ball (0 : ℂ) (κ / 2) ∧ Crd x l S d u n r ε τ Λ κ (ψ q.1) q.1 :=
    (not_eventually.1 hcon).and_eventually (((show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball (0 : ℂ) (κ / 2) from ball_mem_nhds 0 (by positivity)).prod_inr _).and (hψ.prod_inl _))
  obtain ⟨q, q1, q2⟩ := exists_seq_forall_of_frequently h1
  obtain ⟨j, hj⟩ := (h (fun j => (q j).1) (fun j => (q j).2) (tendsto_fst.comp q1) (tendsto_snd.comp q1) fun j => (q2 j).2).exists
  exact (q2 j).1 hj

lemma Wi.tend' (hψ : ∀ᶠ k in atTop, Crd x l S d u n r ε τ Λ κ (ψ k) k) (hκ : 0 < κ) {k : ℕ → ℕ} {t : ℕ → ℂ} (hk : Tendsto k atTop atTop) (ht : Tendsto t atTop (𝓝 0)) (h : ∀ j, t j ∈ ball (0 : ℂ) (κ / 2) ∧ Crd x l S d u n r ε τ Λ κ (ψ (k j)) (k j)) :
    (∀ η > 0, ∀ᶠ j in atTop, ∀ L ≤ n (k j), Nr r η (S (u (k j)) L) (Ret (lp (l (u (k j))) L) (ψ (k j) (t j)))) ∧ Tendsto (fun j => hR (lp (l (u (k j))) (n (k j))) U (ψ (k j) (t j))) atTop (𝓝 h₀) := by
  have hs : ball (0 : ℂ) (κ / 2) ⊆ ball 0 κ := ball_subset_ball (by linarith)
  refine W.tend hk (c := fun j => ψ (k j) (t j)) (fun j => (h j).2.2.2.1 (hs (h j).1)) (ht.congr fun j => ((h j).2.2.2.2.2 _ (hs (h j).1)).symm)

/-- the derivatives of the heights are jointly continuous -/
lemma Wi.lam_der {ι : ℕ → ℕ} (hι : Tendsto ι atTop atTop) {h v : ℕ → Tan U} {v₀ : Tan U} (hh : Tendsto h atTop (𝓝 h₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun j => fderiv ℂ (Λ (d (u (ι j)) (n (ι j)))) (h j) (v j)) atTop (𝓝 (fderiv ℂ (Λ y₀) h₀ v₀)) := by
  have hρ := W.gr.hρ
  set δ₀ := ρ₀ / (2 * (‖v₀‖ + 1)) with hδ₀
  have d0 : 0 < δ₀ := by positivity
  have hm : ∀ {h' v' : Tan U}, ‖h' - h₀‖ < ρ₀ / 2 → ‖v'‖ < ‖v₀‖ + 1 → ∀ s ∈ ball (0 : ℂ) δ₀, h' + s • v' ∈ ball h₀ ρ₀ := fun {h' v'} h1 h2 s hs => by
    rw [mem_ball_zero_iff, hδ₀, lt_div_iff₀ (by positivity)] at hs
    rw [mem_ball_iff_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v']
  have hl : ∀ {h' : Tan U} (v' : Tan U) (s : ℂ), HasDerivAt (fun s : ℂ => h' + s • v') v' s := fun {h'} v' s => by
    simpa using ((hasDerivAt_id s).smul_const v').const_add h'
  have e1 : ∀ᶠ j in atTop, ‖h j - h₀‖ < ρ₀ / 2 ∧ ‖v j‖ < ‖v₀‖ + 1 ∧ d (u (ι j)) (n (ι j)) ∈ Gr Q h₀ e ρ₀ r₁ Λ := by
    filter_upwards [hh.eventually_mem (ball_mem_nhds h₀ (by positivity : 0 < ρ₀ / 2)), hv.norm.eventually_lt_const (lt_add_one ‖v₀‖), hι.eventually W.gr_d] with j j1 j2 j3 using ⟨mem_ball_iff_norm.1 j1, j2, j3⟩
  have hd1 : ∀ {w : M} {h' v' : Tan U}, w ∈ Gr Q h₀ e ρ₀ r₁ Λ → ‖h' - h₀‖ < ρ₀ / 2 → ‖v'‖ < ‖v₀‖ + 1 → DifferentiableOn ℂ (fun s : ℂ => Λ w (h' + s • v')) (ball 0 δ₀) := fun {w h' v'} hw h1 h2 s hs =>
    ((hw.1 _ (hm h1 h2 s hs)).differentiableAt.comp s (hl v' s).differentiableAt).differentiableWithinAt
  have h0 : ‖h₀ - h₀‖ < ρ₀ / 2 := by rw [sub_self, norm_zero]; positivity
  have key := unif_of_pt (l := atTop) (δ := δ₀) (C := r₁) (m := fun j s => Λ (d (u (ι j)) (n (ι j))) (h j + s • v j)) (m₀ := fun s => Λ y₀ (h₀ + s • v₀))
    (e1.mono fun j hj => ⟨hd1 hj.2.2 hj.1 hj.2.1, fun s hs => (hj.2.2.2 _ (hm hj.1 hj.2.1 s hs)).1.le⟩) (hd1 W.gr_y h0 (lt_add_one _)) fun s hs =>
    Graph.jc W.gr W.uo W.qu W.tc W.tq (W.hd.comp hι) (hι.eventually W.gr_d) W.gr_y (hh.add (hv.const_smul s)) (hm h0 (lt_add_one _) s hs)
  have h1 := (key.deriv (e1.mono fun j hj => hd1 hj.2.2 hj.1 hj.2.1) isOpen_ball).tendsto_at (mem_ball_self d0)
  have h2 : ∀ {w : M} {h' v' : Tan U}, w ∈ Gr Q h₀ e ρ₀ r₁ Λ → ‖h' - h₀‖ < ρ₀ / 2 → ‖v'‖ < ‖v₀‖ + 1 → deriv (fun s : ℂ => Λ w (h' + s • v')) 0 = fderiv ℂ (Λ w) h' v' := fun {w h' v'} hw h1 h2 => by
    have h3 := hm h1 h2 0 (mem_ball_self d0)
    have h4 : HasFDerivAt (Λ w) (fderiv ℂ (Λ w) h') (h' + (0 : ℂ) • v') := by
      rw [zero_smul, add_zero] at h3 ⊢
      exact (hw.1 _ h3).differentiableAt.hasFDerivAt
    exact (h4.comp_hasDerivAt 0 (hl v' 0)).deriv
  rw [Function.comp_def] at h1
  have h3 := h2 W.gr_y h0 (lt_add_one _)
  rw [h3] at h1
  exact h1.congr' (e1.mono fun j hj => h2 hj.2.2 hj.1 hj.2.1)

/-- **the coordinates of a slice are a system of curves** -/
theorem Wi.sys (Sl : Slice y₀ U Q h₀) (hno : ∀ v, fderiv ℂ (Λ y₀) h₀ v ≠ 0 → ∀ N, IsOpen N → Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N → N ⊆ U → ¬ Fo h₀ v N) (hκ : 0 < κ) (hψ : ∀ᶠ k in atTop, Crd x l S d u n r ε τ Λ κ (ψ k) k) {E : ℕ → Set ℂ}
    (hE : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 0, ψ q.1 q.2 ∈ E q.1 → 0 ∈ Kf (fn (hR (lp (l (u q.1)) (n q.1)) U (ψ q.1 q.2))) (cs (fn (hR (lp (l (u q.1)) (n q.1)) U (ψ q.1 q.2))) U Q)) :
    Sys atTop Q T h₀ κ (fun k t => hR (lp (l (u k)) (n k)) U (ψ k t)) ψ E := by
  have hgood : ∀ᶠ h in 𝓝 h₀, Good U Q T h := by filter_upwards [ball_mem_nhds h₀ W.gr.hρ] with h hh using Graph.good' W.gr hh
  have hQo : IsOpen Q := by
    obtain ⟨χ, R, h1, h2, h3, h4⟩ := Sl.diskQ
    rw [← h4]; exact Pt.inj_open (h2.mono (ball_subset_ball h1.le)) (h3.mono (ball_subset_ball h1.le)) isOpen_ball
  have b' : Bse U Q T h₀ := ⟨W.uo, hQo, W.qu, W.tc, W.tq, hgood, Sl.cls.1⟩
  have hlim : Tendsto (fun q : ℕ × ℂ => hR (lp (l (u q.1)) (n q.1)) U (ψ q.1 q.2)) (atTop ×ˢ 𝓝 0) (𝓝 h₀) :=
    Metric.tendsto_nhds.2 fun η hη => W.ev (p := fun k t => dist (hR (lp (l (u k)) (n k)) U (ψ k t)) h₀ < η) hκ hψ fun k t hk ht h => ((W.tend' hψ hκ hk ht h).2.eventually (ball_mem_nhds h₀ hη)).frequently
  have hdf : ∀ {k : ℕ}, Crd x l S d u n r ε τ Λ κ (ψ k) k → DifferentiableOn ℂ (fun t => hR (lp (l (u k)) (n k)) U (ψ k t)) (ball 0 κ) := fun {k} h t ht =>
    ((hR_diff _ U ((h.2.2.1 ht).2 _ le_rfl).1).comp t (h.1.differentiableAt (isOpen_ball.mem_nhds ht))).differentiableWithinAt
  refine ⟨b', hκ, ?_, ?_, hψ.mono fun k hk => hdf hk, hψ.mono fun k hk => hk.1, hψ.mono fun k hk => hk.2.1, hlim, hE, fun P hP hPQ => ?_⟩
  · filter_upwards [hψ, W.gr_d, W.near'] with k k1 k2 k3
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
    exact ((Gr.zero W.gr k2 (k3 _ (k1.2.2.1 h0))).1 (k1.2.2.2.2 0 h0)).1
  · have hK := Sl.ql.isCompact_Kf
    refine conn_sub hQo (adisk_conn Sl.diskQ) (W.uc.isBounded.subset (W.qu.trans subset_closure)) hK (Kf_subset.trans Sl.ql.subset) (Sides.full_iff hK (ql_full Sl.ql Sl.cls.1 ((fn_diff h₀).1.mono (csU _))))
  · refine W.ev (p := fun k t => ∀ S, Up Q (hR (lp (l (u k)) (n k)) U (ψ k t)) S → orb (hR (lp (l (u k)) (n k)) U (ψ k t)) S ∈ P → 1 ≤ ‖deriv (fun s => orb (hR (lp (l (u k)) (n k)) U (ψ k s)) S) t‖) hκ hψ fun k t hk ht h => ?_
    by_contra hcon
    set γ : ℕ → ℂ → Tan U := fun j s => hR (lp (l (u (k j))) (n (k j))) U (ψ (k j) s) with hγ
    have h1 : ∀ᶠ j in atTop, ∃ S, Up Q (γ j (t j)) S ∧ orb (γ j (t j)) S ∈ P ∧ ‖deriv (fun s => orb (γ j s) S) (t j)‖ < 1 := (not_frequently.1 hcon).mono fun j hj => by push Not at hj; exact hj
    obtain ⟨S', hS'⟩ := ev_choice h1
    -- the directions
    have : CompleteSpace (Tan U) := complete W.uo W.z0
    have hA : TotallyBounded {m : Tan U | ∃ j, ∃ s ∈ closedBall (0 : ℂ) (3 * κ / 4), γ j s = m} := tb_seq fun m hm => by
      choose i s hs hm using hm
      have hsκ : ∀ j, s j ∈ ball (0 : ℂ) κ := fun j => closedBall_subset_ball (by linarith) (hs j)
      rcases top_or_const i with h2 | ⟨a, φ, hφ, h2⟩
      · obtain ⟨φ, hφ, m₀, -, h3⟩ := W.subl (hk.comp h2) (c := fun j => ψ (k (i j)) (s j)) fun j => (h (i j)).2.2.2.1 (hsκ j)
        exact ⟨φ, hφ, m₀, h3.congr fun j => hm (φ j)⟩
      · obtain ⟨s₀, hs₀, χ, hχ, h3⟩ := (isCompact_closedBall (0 : ℂ) (3 * κ / 4)).tendsto_subseq fun j => hs (φ j)
        refine ⟨fun j => φ (χ j), hφ.comp hχ, γ a s₀, ?_⟩
        have h4 := ((hdf (h a).2).differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith : 3 * κ / 4 < κ) hs₀))).continuousAt.tendsto.comp h3
        refine h4.congr fun j => ?_
        rw [← hm, h2]; rfl
    obtain ⟨D, hD, hD'⟩ := der_cpt hA (by positivity : 0 < κ / 8)
    have h3 : ∀ j, deriv (γ j) (t j) ∈ D := fun j => by
      have h4 := mem_ball_zero_iff.1 (h j).1
      refine hD' (γ j) (t j) ((hdf (h j).2).mono (ball_subset_ball' ?_)) fun s hs => ⟨j, s, closedBall_subset_closedBall' ?_ hs, rfl⟩
      · rw [dist_zero_right]; linarith
      · rw [dist_zero_right]; linarith
    obtain ⟨v₀, -, φ, hφ, h5⟩ := hD.tendsto_subseq h3
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hS'.and (hφ.tendsto_atTop.eventually hS'))
    obtain ⟨w, hw, χ, hχ, h6⟩ := hP.tendsto_subseq (x := fun j => orb (γ (φ (j + N)) (t (φ (j + N)))) (S' (φ (j + N)))) fun j => (hN _ (Nat.le_add_left _ _)).2.2.1
    have hζ : Tendsto (fun j => φ (χ j + N)) atTop atTop := hφ.tendsto_atTop.comp ((tendsto_add_atTop_nat N).comp hχ.tendsto_atTop)
    have h7 : Tendsto (fun j => deriv (γ (φ (χ j + N))) (t (φ (χ j + N)))) atTop (𝓝 v₀) := h5.comp ((tendsto_add_atTop_nat N).comp hχ.tendsto_atTop)
    have h8 : Tendsto (fun j => γ (φ (χ j + N)) (t (φ (χ j + N)))) atTop (𝓝 h₀) := (W.tend' hψ hκ hk ht h).2.comp hζ
    -- the direction is transverse
    have h9 : fderiv ℂ (Λ y₀) h₀ v₀ = 1 := by
      refine tendsto_nhds_unique (W.lam_der (hk.comp hζ) h8 h7) (tendsto_const_nhds.congr' ?_)
      filter_upwards [(hk.comp hζ).eventually W.gr_d, (hk.comp hζ).eventually W.near'] with j j1 j2
      set i := φ (χ j + N)
      have hti : t i ∈ ball (0 : ℂ) κ := ball_subset_ball (by linarith) (h i).1
      have k1 := (hdf (h i).2).differentiableAt (isOpen_ball.mem_nhds hti)
      have k2 := (j1.1 _ (j2 _ ((h i).2.2.2.1 hti))).differentiableAt.hasFDerivAt.comp_hasDerivAt (t i) k1.hasDerivAt
      have k3 : HasDerivAt (fun s => Λ (d (u (k i)) (n (k i))) (γ i s)) 1 (t i) := (hasDerivAt_id _).congr_of_eventuallyEq (by
        filter_upwards [isOpen_ball.mem_nhds hti] with s hs using (h i).2.2.2.2.2 s hs)
      exact (k2.unique k3).symm
    refine fast b' (hno v₀ (by rw [h9]; exact one_ne_zero)) (hPQ hw).1 (hPQ hw).2 ⟨1, _, _, fun j => S' (φ (χ j + N)), h8, h7, fun j => (hN _ (Nat.le_add_left _ _)).2.1, h6, fun j => ?_⟩
    obtain ⟨-, q1, -, q3⟩ := hN (χ j + N) (Nat.le_add_left _ _)
    have hti : t (φ (χ j + N)) ∈ ball (0 : ℂ) κ := ball_subset_ball (by linarith) (h _).1
    have k1 := (hdf (h (φ (χ j + N))).2).differentiableAt (isOpen_ball.mem_nhds hti)
    have k2 := orb_der W.uo W.z0 k1 (j := S' (φ (χ j + N))) fun i hi => csU _ (q1 i hi)
    rw [k2.deriv] at q3
    exact q3.le

end

end MLC.Ar

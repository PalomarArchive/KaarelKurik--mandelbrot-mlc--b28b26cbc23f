module

public import MLC.UdF
public import MLC.CpK

@[expose] public section

/-! # A finite atlas for the parameter disks, and the sources of the restrictions

* `tan_cpt`: the elements of a slice that extend with a bound to a neighborhood lie in a compact set; `diag_cpt`: the diagonal argument for countably many compact sets;
* `Eqn.cs_near`, `Eqn.full_lim`, `Eqn.kf_lim`, **`Eqn.thick`: on a compact set of maps in the domain of an equation, the source of the restriction contains a neighborhood of definite size of the filled set, also of the filled set of a nearby map**;
* **`atlas`: finitely many charts such that every parameter disk of `disk_size` lies in one of them**, and in it the return at the points of the copy with class near the class of the center has the class of the point. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.HC

/-! ## 1. Compactness -/

lemma tan_cpt {U Up : Set ℂ} (hU : IsOpen U) (hb : Bornology.IsBounded U) (h0 : (0 : ℂ) ∈ U) (hUp : IsOpen Up) (hUU : closure U ⊆ Up) (B : ℝ) :
    ∃ K : Set (Tan U), IsCompact K ∧ ∀ h : Tan U, (∃ g : ℂ → ℂ, DifferentiableOn ℂ g Up ∧ (∀ z ∈ Up, ‖g z‖ ≤ B) ∧ ∀ z ∈ closure U, fn h z = g z) → h ∈ K := by
  set S : Set (Tan U) := {h | ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Up ∧ (∀ z ∈ Up, ‖g z‖ ≤ B) ∧ ∀ z ∈ closure U, fn h z = g z} with hS
  refine ⟨closure S, ?_, fun h hh => subset_closure hh⟩
  rw [isCompact_iff_isSeqCompact]
  intro u hu
  choose v hvS hv using fun n => Metric.mem_closure_iff.1 (hu n) (1 / ((n : ℝ) + 1)) (by positivity)
  choose g g1 g2 g3 using hvS
  obtain ⟨k, φ, hφ, hl⟩ := montel hU hb h0 hUp hUU g1 g2 g3
  have h1 : Tendsto (fun n => dist (v (φ n)) (u (φ n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    rw [dist_comm]; exact (hv (φ n)).le
  have h2 : Tendsto (u ∘ φ) atTop (𝓝 k) := hl.congr_dist h1
  exact ⟨k, isClosed_closure.mem_of_tendsto h2 (.of_forall fun n => hu _), φ, hφ, h2⟩

/-- the diagonal argument -/
lemma diag_cpt {ι : Type*} [Countable ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) {f : ℕ → ∀ i, X i} (h : ∀ i, ∀ᶠ n in atTop, f n i ∈ K i) :
    ∃ (φ : ℕ → ℕ) (x : ∀ i, X i), StrictMono φ ∧ ∀ i, x i ∈ K i ∧ Tendsto (fun n => f (φ n) i) atTop (𝓝 (x i)) := by
  classical
  choose p hp using fun i => (h i).exists.imp fun n hn => hn
  set f' : ℕ → ∀ i, X i := fun n i => if f n i ∈ K i then f n i else f (p i) i with hf'
  obtain ⟨x, hx, φ, hφ, hl⟩ := (isCompact_univ_pi hK).tendsto_subseq (x := f') fun n i _ => by
    simp only [hf']; split_ifs with h1
    exacts [h1, hp i]
  refine ⟨φ, x, hφ, fun i => ⟨hx i (mem_univ _), ?_⟩⟩
  refine ((tendsto_pi_nhds.1 hl) i).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (h i)] with n hn
  simp only [comp_apply, hf', if_pos hn]

/-! ## 2. The source of the restriction -/

section
variable {y : ℂ} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

/-- the source is open, jointly in the map -/
lemma Eqn.cs_near (E : Eqn y U Q T W Ψ) {k : Tan U} (hk : k ∈ W) {w : ℂ} (hw : w ∈ cs (fn k) U Q) : ∀ᶠ q : Tan U × ℂ in 𝓝 (k, w), q.2 ∈ cs (fn q.1) U Q := by
  have hq := E.ql k hk
  have hcsU : cs (fn k) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hq.isOpen.mem_nhds hw)
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := hq.exhaust (isCompact_closedBall w ε) hεs
  have h1 : IsCompact (fn k '' C) := c1.image_of_continuousOn ((fn_diff k).1.continuousOn.mono (c4.trans hcsU))
  obtain ⟨δ, hδ, h2⟩ := h1.exists_thickening_subset_open E.openQ (by rintro _ ⟨z, hz, rfl⟩; exact (cs_subset _ _ _ (c4 hz)).2)
  filter_upwards [prod_mem_nhds (ball_mem_nhds k hδ) (closedBall_mem_nhds w hε)] with q hq'
  have h3 : C ⊆ {z ∈ U | fn q.1 z ∈ Q} := fun z hz => by
    refine ⟨hcsU (c4 hz), h2 (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩)⟩
    rw [dist_eq_norm]
    exact (fn_sub_le _ _ (subset_closure (hcsU (c4 hz)))).trans_lt (by rw [← dist_eq_norm]; exact mem_ball.1 hq'.1)
  exact c2.subset_connectedComponentIn c5 h3 (c3 hq'.2)

/-- a point has at most two preimages in the source -/
lemma QL.two {g : ℂ → ℂ} {U' V : Set ℂ} (h : QL g U' V) {a b c : ℂ} (ha : a ∈ U') (hb : b ∈ U') (hc : c ∈ U') (h1 : g a = g b) (h2 : g a = g c) : a = b ∨ a = c ∨ b = c := by
  obtain ⟨⟨ψ, φ, hψ, hφ, e⟩, -⟩ := h
  rw [← hψ.image] at ha hb hc
  obtain ⟨s, hs, rfl⟩ := ha
  obtain ⟨t, ht, rfl⟩ := hb
  obtain ⟨u, hu, rfl⟩ := hc
  rw [e s hs, e t ht] at h1
  rw [e s hs, e u hu] at h2
  have h1 := hφ.inj (sq_mem_ball hs) (sq_mem_ball ht) h1
  have h2 := hφ.inj (sq_mem_ball hs) (sq_mem_ball hu) h2
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with rfl | h3
  · exact .inl rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with rfl | h4
  · exact .inr (.inl rfl)
  · exact .inr (.inr (by rw [show t = u from neg_injective (h3.symm.trans h4)]))

/-- a value that is not the critical one has two preimages in the source -/
lemma QL.exists_two {g : ℂ → ℂ} {U' V : Set ℂ} (h : QL g U' V) {v : ℂ} (hv : v ∈ V) (h0 : v ≠ g 0) : ∃ a ∈ U', ∃ b ∈ U', a ≠ b ∧ g a = v ∧ g b = v := by
  obtain ⟨⟨ψ, φ, hψ, hφ, e⟩, -⟩ := h
  rw [← hφ.image] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = t := IsAlgClosed.exists_pow_nat_eq t two_pos
  have hs1 : s ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at ht ⊢
    rw [← hs, norm_pow] at ht
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ht
  have hs1' : -s ∈ ball (0 : ℂ) 1 := by simpa using hs1
  refine ⟨ψ s, hψ.image ▸ mem_image_of_mem _ hs1, ψ (-s), hψ.image ▸ mem_image_of_mem _ hs1', fun h => h0 ?_, by rw [e s hs1, hs], by rw [e _ hs1', neg_sq, hs]⟩
  have h1 : s = 0 := by
    have := hψ.inj hs1 hs1' h
    exact self_eq_neg.1 this
  rw [← hs, h1, zero_pow two_ne_zero, hφ.zero]

lemma nrm_not_const {g : ℂ → ℂ} (h : Nrm g) : ¬ ∀ᶠ z in 𝓝 0, g z = g 0 := fun hc => by
  obtain ⟨C, hC⟩ := h.bound
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ ^ 2 ≤ C * ‖z‖ ^ 3 := by
    filter_upwards [hC, hc] with z h1 h2
    simpa [h2] using h1
  have h2 : ∀ᶠ z : ℂ in 𝓝 0, |C| * ‖z‖ < 1 := by
    have : Tendsto (fun z : ℂ => |C| * ‖z‖) (𝓝 0) (𝓝 (|C| * ‖(0 : ℂ)‖)) := (continuous_const.mul continuous_norm).tendsto 0
    rw [norm_zero, mul_zero] at this
    exact this.eventually_lt_const one_pos
  obtain ⟨z, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))).exists
  have h6 : 0 < ‖z‖ := norm_pos_iff.2 h5
  have h7 : C * ‖z‖ ^ 3 ≤ |C| * ‖z‖ * ‖z‖ ^ 2 := by
    calc C * ‖z‖ ^ 3 ≤ |C| * ‖z‖ ^ 3 := by gcongr; exact le_abs_self C
      _ = _ := by ring
  nlinarith [sq_pos_of_pos h6]

/-- **a limit of points of the sources whose image is in the target is in the source** -/
theorem Eqn.full_lim (E : Eqn y U Q T W Ψ) (h0U : (0 : ℂ) ∈ U) {h : ℕ → Tan U} {k : Tan U} (hh : ∀ᶠ n in atTop, h n ∈ W) (hk : k ∈ W) (hl : Tendsto h atTop (𝓝 k)) {w : ℕ → ℂ} {w₀ : ℂ} (hw : Tendsto w atTop (𝓝 w₀)) (hwU : w₀ ∈ U)
    (hc : ∀ᶠ n in atTop, w n ∈ cs (fn (h n)) U Q) (hQ : fn k w₀ ∈ Q) : w₀ ∈ cs (fn k) U Q := by
  by_contra hno
  set S := {z ∈ U | fn k z ∈ Q} with hS
  have hkc : ContinuousOn (fn k) U := (fn_diff k).1.continuousOn
  have hSo : IsOpen S := hkc.isOpen_inter_preimage E.openU E.openQ
  have hw₀ : w₀ ∈ connectedComponentIn S w₀ := mem_connectedComponentIn ⟨hwU, hQ⟩
  -- a small ball around the limit lies in the sources
  obtain ⟨ε, hε, hεs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hSo.connectedComponentIn (x := w₀)).mem_nhds hw₀)
  have hεS : closedBall w₀ ε ⊆ S := hεs.trans (connectedComponentIn_subset _ _)
  have h1 : IsCompact (fn k '' closedBall w₀ ε) := (isCompact_closedBall _ _).image_of_continuousOn (hkc.mono fun z hz => (hεS hz).1)
  obtain ⟨δ, hδ, h2⟩ := h1.exists_thickening_subset_open E.openQ (by rintro _ ⟨z, hz, rfl⟩; exact (hεS hz).2)
  have h3 : ∀ᶠ n in atTop, closedBall w₀ ε ⊆ cs (fn (h n)) U Q := by
    filter_upwards [hc, hw.eventually (closedBall_mem_nhds w₀ hε), hl.eventually (ball_mem_nhds k hδ)] with n n1 n2 n3
    have : closedBall w₀ ε ⊆ {z ∈ U | fn (h n) z ∈ Q} := fun z hz => ⟨(hεS hz).1, h2 (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, by
      rw [dist_eq_norm]; exact (fn_sub_le _ _ (subset_closure (hεS hz).1)).trans_lt (by rw [← dist_eq_norm]; exact n3)⟩)⟩
    rw [cs, connectedComponentIn_eq n1]
    exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn n2 this
  -- a point of the ball whose value is not critical
  have han : AnalyticOnNhd ℂ (fn k) U := (fn_diff k).1.analyticOnNhd E.openU
  obtain ⟨w₁, hw₁, hv⟩ : ∃ w₁ ∈ closedBall w₀ ε, fn k w₁ ≠ fn k 0 := by
    by_contra! hcon
    refine nrm_not_const (fn_nrm E.openU h0U k) ?_
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const E.conn hwU (g := fun _ => fn k 0) (by filter_upwards [closedBall_mem_nhds w₀ hε] with z hz using hcon z hz)
    filter_upwards [E.openU.mem_nhds h0U] with z hz using this hz
  obtain ⟨a, ha, a', ha', hne, e1, e2⟩ := (E.ql k hk).exists_two (hεS hw₁).2 hv
  have hcsU : cs (fn k) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hnm : ∀ b ∈ cs (fn k) U Q, b ≠ w₁ := fun b hb e => hno (by
    have h4 : w₁ ∈ connectedComponentIn S w₀ := hεs hw₁
    have h5 : w₁ ∈ connectedComponentIn S 0 := e ▸ hb
    have h6 := (connectedComponentIn_eq h4).trans (connectedComponentIn_eq h5).symm
    rw [cs, ← hS, ← h6]; exact hw₀)
  -- the preimages persist
  have key : ∀ b ∈ cs (fn k) U Q, fn k b = fn k w₁ → ∀ η > 0, ∀ᶠ n in atTop, ∃ t ∈ ball b η, fn (h n) t - fn (h n) w₁ = 0 := fun b hb e η hη => by
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 E.openU b (hcsU hb)
    refine hurwitz (F := fun n t => fn (h n) t - fn (h n) w₁) (g := fun t => fn k t - fn k w₁) hr (.of_forall fun n => ((fn_diff (h n)).1.mono hrs).sub_const _) (fun t ht => ?_) (((fn_diff k).1.mono hrs).sub_const _) (by simp [e]) (fun hc => ?_) hη
    · refine Tendsto.sub ?_ ((Lg.eval_lim E.openU hl (hεS hw₁).1 tendsto_const_nhds).comp tendsto_fst)
      exact tendsto_iff_seq_tendsto.2 fun q hq => Lg.eval_lim E.openU (hl.comp (tendsto_fst.comp hq)) (hrs ht) (tendsto_snd.comp hq)
    · refine nrm_not_const (fn_nrm E.openU h0U k) ?_
      have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const E.conn (hcsU hb) (g := fun _ => fn k w₁) (by filter_upwards [hc] with z hz using sub_eq_zero.1 hz)
      filter_upwards [E.openU.mem_nhds h0U] with z hz
      exact (this hz).trans (this h0U).symm
  set η := min (dist a a') (min (dist a w₁) (dist a' w₁)) / 2 with hη
  have d1 := dist_pos.2 hne
  have d2 := dist_pos.2 (hnm a ha)
  have d3 := dist_pos.2 (hnm a' ha')
  have hη0 : 0 < η := by positivity
  have g1 : 2 * η ≤ dist a a' := by rw [hη]; linarith [min_le_left (dist a a') (min (dist a w₁) (dist a' w₁))]
  have g2 : 2 * η ≤ dist a w₁ := by rw [hη]; linarith [(min_le_right (dist a a') (min (dist a w₁) (dist a' w₁))).trans (min_le_left _ _)]
  have g3 : 2 * η ≤ dist a' w₁ := by rw [hη]; linarith [(min_le_right (dist a a') (min (dist a w₁) (dist a' w₁))).trans (min_le_right _ _)]
  have near : ∀ b ∈ cs (fn k) U Q, ∃ ζ > 0, ζ ≤ η ∧ ∀ᶠ n in atTop, ball b ζ ⊆ cs (fn (h n)) U Q := fun b hb => by
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (E.cs_near hk hb)
    obtain ⟨ζ, hζ, hζs⟩ := Metric.mem_nhds_iff.1 hv
    refine ⟨min ζ η, lt_min hζ hη0, min_le_right _ _, ?_⟩
    filter_upwards [hl.eventually hu] with n hn t ht
    exact huv (show (h n, t) ∈ u ×ˢ v from ⟨hn, hζs (ball_subset_ball (min_le_left _ _) ht)⟩)
  obtain ⟨ζ, z1, z2, z3⟩ := near a ha
  obtain ⟨ζ', z1', z2', z3'⟩ := near a' ha'
  obtain ⟨n, n1, n2, n3, n4, n5, n6⟩ := (hh.and (h3.and (z3.and (z3'.and ((key a ha e1 ζ z1).and (key a' ha' e2 ζ' z1')))))).exists
  obtain ⟨t, t1, t2⟩ := n5
  obtain ⟨t', t1', t2'⟩ := n6
  have t3 := (mem_ball.1 t1).trans_le z2
  have t3' := (mem_ball.1 t1').trans_le z2'
  rcases (E.ql _ n1).two (n2 hw₁) (n3 t1) (n4 t1') (sub_eq_zero.1 t2).symm (sub_eq_zero.1 t2').symm with e | e | e
  · rw [← e, dist_comm] at t3; linarith
  · rw [← e, dist_comm] at t3'; linarith
  · rw [e] at t3; linarith [dist_triangle_left a a' t']

/-- **the filled sets are upper semicontinuous** -/
lemma Eqn.kf_lim (E : Eqn y U Q T W Ψ) (h0U : (0 : ℂ) ∈ U) {h : ℕ → Tan U} {k : Tan U} (hh : ∀ᶠ n in atTop, h n ∈ W) (hk : k ∈ W) (hl : Tendsto h atTop (𝓝 k)) {w : ℕ → ℂ} {w₀ : ℂ} (hw : Tendsto w atTop (𝓝 w₀))
    (hc : ∀ᶠ n in atTop, w n ∈ Kf (fn (h n)) (cs (fn (h n)) U Q)) : w₀ ∈ Kf (fn k) (cs (fn k) U Q) := by
  have hTU : T ⊆ U := E.subT.trans E.QU'
  have hT : ∀ j, ∀ᶠ n in atTop, (fn (h n))^[j] (w n) ∈ T := fun j => by
    filter_upwards [hh, hc] with n n1 n2 using interior_subset (E.trap _ n1 (subset_closure (n2 j)))
  have hj : ∀ j, (fn k)^[j] w₀ ∈ T ∧ Tendsto (fun n => (fn (h n))^[j] (w n)) atTop (𝓝 ((fn k)^[j] w₀)) := fun j => by
    induction j with
    | zero => exact ⟨E.compT.isClosed.mem_of_tendsto hw (hT 0), hw⟩
    | succ j ih =>
      have h1 : Tendsto (fun n => (fn (h n))^[j + 1] (w n)) atTop (𝓝 ((fn k)^[j + 1] w₀)) := by
        simp only [iterate_succ_apply']
        exact Lg.eval_lim E.openU hl (hTU ih.1) ih.2
      exact ⟨E.compT.isClosed.mem_of_tendsto h1 (hT _), h1⟩
  refine fun j => E.full_lim h0U hh hk hl (hj j).2 (hTU (hj j).1) (hc.mono fun n hn => hn j) ?_
  rw [← iterate_succ_apply' (fn k)]; exact E.subT (hj _).1

/-- **the source contains a neighborhood of definite size of the filled set**, uniformly on a compact set of maps -/
theorem Eqn.thick (E : Eqn y U Q T W Ψ) (h0U : (0 : ℂ) ∈ U) {K : Set (Tan U)} (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ η > 0, ∀ h ∈ K, ∀ h' ∈ K, ‖h' - h‖ ≤ η → ∀ u ∈ Kf (fn h) (cs (fn h) U Q), ∀ w, ‖w - u‖ ≤ η → w ∈ cs (fn h') U Q := by
  by_contra! hcon
  choose h hh h' hh' hd u hu w hw hno using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨k, hk, φ, hφ, hl⟩ := hK.tendsto_subseq hh
  have huT : ∀ n, u n ∈ T := fun n => interior_subset (E.trap _ (hKW (hh n)) (subset_closure (hu n 0)))
  obtain ⟨u₀, -, χ, hχ, hl'⟩ := E.compT.tendsto_subseq fun n => huT (φ n)
  have hφχ : Tendsto (fun n => φ (χ n)) atTop atTop := (hφ.comp hχ).tendsto_atTop
  have hz : Tendsto (fun n => 1 / ((φ (χ n) : ℝ) + 1)) atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφχ
  have h1 : Tendsto (fun n => h (φ (χ n))) atTop (𝓝 k) := hl.comp hχ.tendsto_atTop
  have h2 := E.kf_lim h0U (.of_forall fun n => hKW (hh _)) (hKW hk) h1 hl' (.of_forall fun n => hu _)
  have h3 : Tendsto (fun n => h' (φ (χ n))) atTop (𝓝 k) := by
    have := (squeeze_zero_norm (fun n => hd (φ (χ n))) hz).add h1
    simpa using this
  have h4 : Tendsto (fun n => w (φ (χ n))) atTop (𝓝 u₀) := by
    have := (squeeze_zero_norm (fun n => hw (φ (χ n))) hz).add hl'
    simpa using this
  obtain ⟨n, hn⟩ := ((h3.prodMk_nhds h4).eventually (E.cs_near (hKW hk) (h2 0))).exists
  exact hno _ hn

end

/-! ## 3. The atlas -/

/-- the maps of a chart lie in a compact subset of its domain -/
lemma Chart.cpt {y : M} {b M' δ θ L : ℝ} (X : Chart y b M' δ θ) : ∃ K : Set (Tan X.U), IsCompact K ∧ K ⊆ closedBall X.h₀ X.r ∧ ∀ p, 1 ≤ p → ∀ a c, c ∈ OO X L p a → hR p X.U c ∈ K := by
  obtain ⟨K, hK, h⟩ := tan_cpt X.E.openU X.E.bdd X.zeroU X.openUp X.UUp (L / 2)
  refine ⟨K ∩ closedBall X.h₀ X.r, hK.inter_right isClosed_closedBall, inter_subset_right, fun p hp a c hc => ⟨h _ ⟨Ret p c, ?_, fun z hz => (hc.2.2.2.1 z (subset_closure hz)).le, fun z hz => fn_hR hp X.E.bdd hc.1 hz⟩, mem_closedBall_iff_norm.2 hc.2.2.1.le⟩⟩
  have e : Ret p c = fun z => A p c * (f c)^[p] (z / A p c) := funext fun z => Ret_apply p c z
  rw [e]
  exact (((Pseudo.f_iter_diff c p).comp (differentiable_id.div_const _)).const_mul _).differentiableOn

end MLC.HC

namespace MLC.Ub
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize

local notation "𝕋" => Tn.TT Tn.dht

/-- nearby points of `M` lie in small connected subsets -/
lemma conn_near {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ y x : M, dist x y < δ → ∃ C : Set M, IsPreconnected C ∧ y ∈ C ∧ x ∈ C ∧ C ⊆ ball y ε := by
  have := mlc_unconditional
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set M)) (c := fun z : M => connectedComponentIn (ball z (ε / 2)) z) isCompact_univ (fun z => isOpen_ball.connectedComponentIn)
    fun z _ => mem_iUnion.2 ⟨z, mem_connectedComponentIn (mem_ball_self (half_pos hε))⟩
  refine ⟨δ, hδ, fun y x hx => ?_⟩
  obtain ⟨z, hz⟩ := h y (mem_univ _)
  have hy := hz (mem_ball_self hδ)
  refine ⟨_, isPreconnected_connectedComponentIn, hy, hz hx, fun u hu => ?_⟩
  have h1 := mem_ball.1 (connectedComponentIn_subset _ _ hu)
  have h2 := mem_ball.1 (connectedComponentIn_subset _ _ hy)
  rw [mem_ball]; linarith [dist_triangle_right u y z]

/-- **a finite atlas** -/
structure Atlas (J : Type) (b D θ L κ δ : ℝ) (Y : J → M) (X : ∀ j, Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) : Prop where
  fin : Finite J
  pos : 0 < b ∧ 0 < D ∧ θ < 1 ∧ 0 < L ∧ 0 < κ ∧ 0 < δ
  /-- every parameter disk lies in a chart, and there the returns at the points of the copy near the center have the class of the point -/
  at_ : ∀ w i, ¬ (𝕋).satellite i → ∀ y : M, (y : ℂ) ∈ frontier M → ∃ j, (∀ c ∈ ball (pt 𝕋 w i y) (κ * diam ((𝕋).copy (w ++ [i]))), c ∈ OO (X j) L (per 𝕋 w i) (cen 𝕋 w i)) ∧
    ∀ y' : M, dist y' y < δ → pt 𝕋 w i y' ∈ ball (pt 𝕋 w i y) (κ / 2 * diam ((𝕋).copy (w ++ [i]))) ∧
      Cls y' (fn (hR (per 𝕋 w i) (X j).U (pt 𝕋 w i y'))) (cs (fn (hR (per 𝕋 w i) (X j).U (pt 𝕋 w i y'))) (X j).U (X j).Q)
  /-- in a chart the class determines the parameter -/
  one : ∀ j w i, ¬ (𝕋).satellite i → ∀ c ∈ OO (X j) L (per 𝕋 w i) (cen 𝕋 w i), ∀ y' : M, Cls y' (fn (hR (per 𝕋 w i) (X j).U c)) (cs (fn (hR (per 𝕋 w i) (X j).U c)) (X j).U (X j).Q) → c = pt 𝕋 w i y'

theorem atlas : ∃ J b D θ L κ δ Y X, Atlas J b D θ L κ δ Y X := by
  obtain ⟨b, hb, D, hD, θ, hθ, N8⟩ := new8T
  obtain ⟨L₁, ρ, hρ, κ₁, hκ₁, H₁⟩ := disk_size
  set L := 2 * (D ^ 2 / b ^ 2) + 1 with hLd
  have hL : 2 * (D ^ 2 / b ^ 2) < L := by linarith
  have hL0 : 0 < L := by positivity
  choose a X m ε hε hbd hclose hcov using fun y : FM => One.family hb hD hθ hL (lit8At y) N8 (ne_zero_of_frontier y.2)
  choose V hV H using fun y : FM => One.near_chart hb hD hθ hL (lit8At y) N8 (hε y) (hcov y)
  obtain ⟨t, ht⟩ := (isCompact_univ (X := FM)).elim_nhds_subcover (fun z => {m : FM | (m : M) ∈ V z}) fun z _ => (continuous_subtype_val.tendsto z).eventually (hV z)
  -- one bound for the change of the returns
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ z ∈ t, ∀ j, ∑ k : Fin (m z j), (2 * ((m z j : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 ≤ 1 / 2 := by
    refine (Filter.eventually_all_finset t).2 fun z _ => eventually_all.2 fun j => ?_
    have h1 : Continuous fun η : ℝ => ∑ k : Fin (m z j), (2 * ((m z j : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num)
  obtain ⟨η, h1, h2⟩ := (hη.and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := h2
  set s := min 1 (η / (2 * |L₁| + 1)) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hκ : 0 < s * κ₁ := by positivity
  obtain ⟨ε₀, hε₀, hq⟩ := equi (half_pos (half_pos hκ))
  obtain ⟨δ, hδ, hcn⟩ := conn_near hε₀
  refine ⟨Σ z : t, Fin (a z), b, D, θ, L, s * κ₁, δ, fun j => (j.1 : FM), fun j => X j.1 j.2, inferInstance, ⟨hb, hD, hθ, hL0, hκ, hδ⟩, fun w i hi y hy => ?_, fun j w i hi c hc y' h => ?_⟩
  swap
  · have hp1 : 1 ≤ per 𝕋 w i := (𝕋).one_le_wordPeriod _
    have hcU : cs (fn (hR (per 𝕋 w i) (X j.1 j.2).U c)) (X j.1 j.2).U (X j.1 j.2).Q ⊆ (X j.1 j.2).U := fun u hu => (cs_subset _ _ _ hu).1
    have he : EqOn (fn (hR (per 𝕋 w i) (X j.1 j.2).U c)) (Ret (per 𝕋 w i) c) (X j.1 j.2).U := fun u hu => fn_hR hp1 (X j.1 j.2).E.bdd hc.1 (subset_closure hu)
    exact One.ident (lit8At j.1) N8 (X j.1 j.2) hi (subset_closure hc) (h.transfer (Kf_congr (he.mono hcU)).symm (X j.1 j.2).E.openU (Kf_subset.trans hcU) he)
  obtain ⟨z, hz, hm⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (⟨y, hy⟩ : FM)))
  obtain ⟨j, k1, k2, k3⟩ := H z w i hi y hm
  have hp3 := (lit8At z).three_le (w := w) hi
  have hp1 : 1 ≤ per 𝕋 w i := by omega
  have hx1 := hclose z j _ k2
  simp only [tc_hR hp1 (X z j).E.openU (X z j).E.bdd (X z j).zeroU k1.1] at hx1
  have hd : 0 < κ₁ * diam ((𝕋).copy (w ++ [i])) := mul_pos hκ₁ (Ar.copy_pos _)
  have hN := H₁ w i hi y hy
  have hst : ball (pt 𝕋 w i y) (s * κ₁ * diam ((𝕋).copy (w ++ [i]))) ⊆ OO (X z j) L (per 𝕋 w i) (cen 𝕋 w i) := by
    rw [mul_assoc]
    refine One.stay_chart (X z j) hρ hη0.le (h1 z hz j) hp3 (hbd z j w i hi) k1 hx1 (convex_ball _ _).isPreconnected (mem_ball_self (by positivity)) fun c hc u hu => ?_
    refine (One.ret_lip (B := |L₁|) hd (fun c hc => (hN c hc).1) (fun c hc => ((hN c hc).2 u hu).trans (le_abs_self L₁)) (ball_subset_ball (mul_le_of_le_one_left hd.le (min_le_left _ _)) hc)).trans ?_
    have h1 := (mem_ball_iff_norm.1 hc).le
    calc 2 * |L₁| / (κ₁ * diam ((𝕋).copy (w ++ [i]))) * ‖c - pt 𝕋 w i y‖ ≤ 2 * |L₁| / (κ₁ * diam ((𝕋).copy (w ++ [i]))) * (s * (κ₁ * diam ((𝕋).copy (w ++ [i])))) := by gcongr
      _ = 2 * |L₁| * s := by have := (Ar.copy_pos (w ++ [i])).ne'; field_simp
      _ ≤ (2 * |L₁| + 1) * (η / (2 * |L₁| + 1)) := mul_le_mul (by linarith) (min_le_right _ _) hs0.le (by positivity)
      _ = η := by field_simp
  have hdc := Ar.copy_pos (w ++ [i])
  have hnear : ∀ y' : M, dist y' y < ε₀ → pt 𝕋 w i y' ∈ ball (pt 𝕋 w i y) (s * κ₁ / 2 * diam ((𝕋).copy (w ++ [i]))) := fun y' hy' => by
    rw [mem_ball_iff_norm]
    refine (hq w i hi y y' hy hy').trans_lt ?_
    exact mul_lt_mul_of_pos_right (half_lt_self (half_pos hκ)) hdc
  refine ⟨⟨⟨z, hz⟩, j⟩, hst, fun y' hy' => ?_⟩
  obtain ⟨C, c1, c2, c3, c4⟩ := hcn y y' hy'
  refine ⟨hnear y' (c4 c3), ?_⟩
  have hsub : ball (pt 𝕋 w i y) (s * κ₁ / 2 * diam ((𝕋).copy (w ++ [i]))) ⊆ ball (pt 𝕋 w i y) (s * κ₁ * diam ((𝕋).copy (w ++ [i]))) :=
    ball_subset_ball (mul_le_mul_of_nonneg_right (half_le_self hκ.le) hdc.le)
  refine One.slice_cls hb hD hθ (lit8At z) N8 (X z j) hi c1 (fun m hm => hst (hsub (hnear m (c4 hm)))) c2 ?_ y' c3
  have hW := weak_of_closure (X z j) hp3 (subset_closure k1)
  have hcU : cs (fn (hR (per 𝕋 w i) (X z j).U (pt 𝕋 w i y))) (X z j).U (X z j).Q ⊆ (X z j).U := fun u hu => (cs_subset _ _ _ hu).1
  have he : EqOn (Ret (per 𝕋 w i) (pt 𝕋 w i y)) (fn (hR (per 𝕋 w i) (X z j).U (pt 𝕋 w i y))) (X z j).U := fun u hu => (fn_hR hp1 (X z j).E.bdd hW.A0 (subset_closure hu)).symm
  exact k3.transfer (Kf_congr (he.symm.mono hcU)) (X z j).E.openU (Kf_subset.trans hcU) he

end MLC.Ub

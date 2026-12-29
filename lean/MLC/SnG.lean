module

public import MLC.SnF
public import MLC.PtE

@[expose] public section

/-! # Escaping maps, IV: inverse branches

* `inv_br`: a holomorphic function `F` with a lower bound of the derivative over a disk has an inverse branch on this disk. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar

/-- an inverse branch on a closed disk extends to a larger disk -/
lemma br_step {Ω : Set ℂ} (hΩ : IsOpen Ω) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) {w : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ (closedBall w ρ)) (hm : MapsTo ψ (closedBall w ρ) Ω)
    (he : ∀ u ∈ closedBall w ρ, F (ψ u) = u) (hd : ∀ u ∈ closedBall w ρ, deriv F (ψ u) ≠ 0) :
    ∃ ρ' > ρ, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball w ρ') ∧ MapsTo χ (ball w ρ') Ω ∧ (∀ u ∈ ball w ρ', F (χ u) = u) ∧ ∀ u ∈ closedBall w ρ, χ u = ψ u := by
  set C := ψ '' closedBall w ρ
  have hC : IsCompact C := (isCompact_closedBall w ρ).image_of_continuousOn hψ
  have hCΩ : C ⊆ Ω := hm.image_subset
  have hFa : ∀ z ∈ Ω, AnalyticAt ℂ F z := fun z hz => hF.analyticAt (hΩ.mem_nhds hz)
  have h1 : InjOn F C := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [he u hu, he v hv] at h; rw [h]
  obtain ⟨t, ht, h2⟩ := h1.exists_mem_nhdsSet hC (fun z hz => (hFa z (hCΩ hz)).continuousAt) (by
    rintro _ ⟨u, hu, rfl⟩
    have h3 : HasStrictDerivAt F (deriv F (ψ u)) (ψ u) := (hFa _ (hm hu)).hasStrictDerivAt
    set e := h3.hasStrictFDerivAt_equiv (hd u hu) |>.toOpenPartialHomeomorph F
    exact ⟨e.source, e.open_source.mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _), e.injOn⟩)
  obtain ⟨O, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 ht
  set W := O ∩ Ω with hW
  have hWo : IsOpen W := o1.inter hΩ
  have hWi : InjOn F W := h2.mono (inter_subset_left.trans o3)
  have hWd : DifferentiableOn ℂ F W := hF.mono inter_subset_right
  have hCW : closedBall w ρ ⊆ F '' W := fun u hu => ⟨ψ u, ⟨o2 (mem_image_of_mem _ hu), hm hu⟩, he u hu⟩
  obtain ⟨δ, hδ, h3⟩ := (isCompact_closedBall w ρ).exists_thickening_subset_open (Pt.inj_open hWd hWi hWo) hCW
  have h4 : ball w (ρ + δ) ⊆ F '' W := by rwa [thickening_closedBall hδ hρ, add_comm] at h3
  refine ⟨ρ + δ, by linarith, invFunOn F W, (Pt.inv_holo hWd hWi hWo).mono h4, fun u hu => (invFunOn_mem (h4 hu)).2, fun u hu => invFunOn_eq (h4 hu), fun u hu => ?_⟩
  exact hWi (invFunOn_mem (hCW hu)) ⟨o2 (mem_image_of_mem _ hu), hm hu⟩ ((invFunOn_eq (hCW hu)).trans (he u hu).symm)

/-- **an inverse branch on a disk** -/
theorem inv_br {Ω : Set ℂ} (hΩ : IsOpen Ω) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) {d w : ℂ} (hd : d ∈ Ω) (hw : F d = w) {r B : ℝ} (hr : 0 < r) (hB : 0 < B) (h1 : ∀ u ∈ Ω, F u ∈ ball w r → B ≤ ‖deriv F u‖)
    (h2 : ∀ u ∈ closedBall d (r / B), u ∈ closure (Ω ∩ F ⁻¹' ball w r) → u ∈ Ω) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball w r) ∧ ψ w = d ∧ (∀ u ∈ ball w r, ψ u ∈ Ω ∧ ‖ψ u - d‖ ≤ r / B ∧ F (ψ u) = u) := by
  -- the radii with an inverse branch
  set A : Set ℝ := {ρ | 0 < ρ ∧ ρ ≤ r ∧ ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball w ρ) ∧ ψ w = d ∧ MapsTo ψ (ball w ρ) Ω ∧ ∀ u ∈ ball w ρ, F (ψ u) = u} with hA
  have hder : ∀ {ρ : ℝ} {ψ : ℂ → ℂ}, ρ ≤ r → DifferentiableOn ℂ ψ (ball w ρ) → MapsTo ψ (ball w ρ) Ω → (∀ u ∈ ball w ρ, F (ψ u) = u) → ∀ u ∈ ball w ρ, ‖deriv ψ u‖ ≤ B⁻¹ := fun {ρ ψ} hρ a1 a2 a3 u hu => by
    have b1 := (a1.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
    have b2 := (hF.differentiableAt (hΩ.mem_nhds (a2 hu))).hasDerivAt
    have b3 : deriv F (ψ u) * deriv ψ u = 1 := (b2.comp u b1).unique ((hasDerivAt_id u).congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds hu] with v hv using a3 v hv))
    have b4 := h1 _ (a2 hu) (by rw [a3 u hu]; exact ball_subset_ball hρ hu)
    have b5 : ‖deriv F (ψ u)‖ * ‖deriv ψ u‖ = 1 := by rw [← norm_mul, b3, norm_one]
    rw [← mul_one B⁻¹, le_inv_mul_iff₀ hB]
    calc _ ≤ ‖deriv F (ψ u)‖ * ‖deriv ψ u‖ := by gcongr
      _ = 1 := b5
  have hlip : ∀ {ρ : ℝ} {ψ : ℂ → ℂ}, ρ ≤ r → DifferentiableOn ℂ ψ (ball w ρ) → MapsTo ψ (ball w ρ) Ω → (∀ u ∈ ball w ρ, F (ψ u) = u) → ∀ u ∈ ball w ρ, ∀ v ∈ ball w ρ, ‖ψ u - ψ v‖ ≤ B⁻¹ * ‖u - v‖ := fun {ρ ψ} hρ a1 a2 a3 u hu v hv =>
    (convex_ball w ρ).norm_image_sub_le_of_norm_deriv_le (fun z hz => a1.differentiableAt (isOpen_ball.mem_nhds hz)) (hder hρ a1 a2 a3) hv hu
  have hw0 : ∀ {ρ : ℝ}, 0 < ρ → w ∈ ball w ρ := fun h => mem_ball_self h
  -- two branches agree
  have huq : ∀ {ρ ρ' : ℝ} {ψ ψ' : ℂ → ℂ}, 0 < ρ → ρ ≤ ρ' → ρ' ≤ r → DifferentiableOn ℂ ψ (ball w ρ) → ψ w = d → MapsTo ψ (ball w ρ) Ω → (∀ u ∈ ball w ρ, F (ψ u) = u) →
      DifferentiableOn ℂ ψ' (ball w ρ') → ψ' w = d → MapsTo ψ' (ball w ρ') Ω → (∀ u ∈ ball w ρ', F (ψ' u) = u) → EqOn ψ ψ' (ball w ρ) := fun {ρ ρ' ψ ψ'} h0 hle hr' a1 a2 a3 a4 b1 b2 b3 b4 => by
    have hs : ball w ρ ⊆ ball w ρ' := ball_subset_ball hle
    have h3 : HasStrictDerivAt F (deriv F d) d := (hF.analyticAt (hΩ.mem_nhds hd)).hasStrictDerivAt
    have h4 : deriv F d ≠ 0 := norm_pos_iff.1 (hB.trans_le (h1 d hd (by rw [hw]; exact hw0 hr)))
    have h5 := h3.hasStrictFDerivAt_equiv h4
    set e := h5.toOpenPartialHomeomorph F
    have h6 : e.source ∈ 𝓝 d := e.open_source.mem_nhds h5.mem_toOpenPartialHomeomorph_source
    have c1 : ContinuousAt ψ w := (a1.differentiableAt (isOpen_ball.mem_nhds (hw0 h0))).continuousAt
    have c2 : ContinuousAt ψ' w := (b1.differentiableAt (isOpen_ball.mem_nhds (hw0 (h0.trans_le hle)))).continuousAt
    refine (a1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq ((b1.mono hs).analyticOnNhd isOpen_ball) (convex_ball w ρ).isPreconnected (hw0 h0) ?_
    filter_upwards [isOpen_ball.mem_nhds (hw0 h0), c1.eventually_mem (by rw [a2]; exact h6), c2.eventually_mem (by rw [b2]; exact h6)] with u u1 u2 u3
    exact e.injOn u2 u3 ((a4 u u1).trans (b4 u (hs u1)).symm)
  -- a branch on an open disk extends to a larger disk
  have hext : ∀ {ρ : ℝ} {ψ : ℂ → ℂ}, 0 < ρ → ρ < r → DifferentiableOn ℂ ψ (ball w ρ) → ψ w = d → MapsTo ψ (ball w ρ) Ω → (∀ u ∈ ball w ρ, F (ψ u) = u) → ∃ ρ' > ρ, ρ' ∈ A := fun {ρ ψ} h0 hρr a1 a2 a3 a4 => by
    have hl : LipschitzOnWith ⟨B⁻¹, by positivity⟩ ψ (ball w ρ) := LipschitzOnWith.of_dist_le_mul fun u hu v hv => by
      rw [dist_eq_norm, dist_eq_norm]; exact hlip hρr.le a1 a3 a4 u hu v hv
    obtain ⟨g, hg, hge⟩ := hl.extend_finite_dimension
    have hgc := hg.continuous
    have hcl : ∀ u ∈ closedBall w ρ, u ∈ closure (ball w ρ) := fun u hu => by rwa [closure_ball w h0.ne']
    have b1 : ∀ u ∈ closedBall w ρ, g u ∈ closure (Ω ∩ F ⁻¹' ball w r) := fun u hu => by
      refine map_mem_closure hgc (hcl u hu) fun v hv => ?_
      rw [← hge hv]; exact ⟨a3 hv, by rw [mem_preimage, a4 v hv]; exact ball_subset_ball hρr.le hv⟩
    have b2 : ∀ u ∈ closedBall w ρ, g u ∈ closedBall d (r / B) := fun u hu => by
      refine isClosed_closedBall.closure_subset (map_mem_closure hgc (hcl u hu) fun v hv => ?_)
      rw [← hge hv, mem_closedBall, dist_eq_norm]
      have h5 := hlip hρr.le a1 a3 a4 v hv w (hw0 h0)
      rw [a2] at h5
      refine h5.trans ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((mem_ball_iff_norm.1 hv).le.trans hρr.le) (by positivity)
    have b3 : ∀ u ∈ closedBall w ρ, g u ∈ Ω := fun u hu => h2 _ (b2 u hu) (b1 u hu)
    have b4 : ∀ u ∈ closedBall w ρ, F (g u) = u := fun u hu => by
      have h5 : ContinuousWithinAt (fun v => F (g v)) (ball w ρ) u := ((hF.differentiableAt (hΩ.mem_nhds (b3 u hu))).continuousAt.comp hgc.continuousAt).continuousWithinAt
      have h6 : (𝓝[ball w ρ] u).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl u hu)
      refine tendsto_nhds_unique h5 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [← hge hv, a4 v hv]; rfl
    obtain ⟨ρ', h5, χ, c1, c2, c3, c4⟩ := br_step hΩ hF h0.le hgc.continuousOn b3 b4 fun u hu h => by
      have := h1 _ (b3 u hu) (by rw [b4 u hu]; exact closedBall_subset_ball hρr hu)
      rw [h, norm_zero] at this; linarith
    have hs : ball w (min ρ' r) ⊆ ball w ρ' := ball_subset_ball (min_le_left _ _)
    refine ⟨min ρ' r, lt_min h5 hρr, lt_min (h0.trans h5) hr, min_le_right _ _, χ, c1.mono hs, ?_, fun u hu => c2 (hs hu), fun u hu => c3 u (hs hu)⟩
    rw [c4 w (mem_closedBall_self h0.le), ← hge (hw0 h0), a2]
  have hne : A.Nonempty := by
    obtain ⟨ρ', h5, χ, c1, c2, c3, c4⟩ := br_step (ψ := fun _ => d) hΩ hF (le_refl (0 : ℝ)) (w := w) continuousOn_const (fun _ _ => hd) (fun u hu => by rw [closedBall_zero, mem_singleton_iff] at hu; rw [hu, hw]) fun u _ h => by
      have := h1 d hd (by rw [hw]; exact hw0 hr)
      rw [h, norm_zero] at this; linarith
    have hs : ball w (min ρ' r) ⊆ ball w ρ' := ball_subset_ball (min_le_left _ _)
    exact ⟨min ρ' r, lt_min h5 hr, min_le_right _ _, χ, c1.mono hs, c4 w (mem_closedBall_self le_rfl), fun u hu => c2 (hs hu), fun u hu => c3 u (hs hu)⟩
  have hbd : BddAbove A := ⟨r, fun ρ h => h.2.1⟩
  set ρ₀ := sSup A with hρ₀
  -- the largest radius
  have hlt : ∀ u ∈ ball w ρ₀, ∃ ρ ∈ A, u ∈ ball w ρ := fun u hu => by
    obtain ⟨ρ, h5, h6⟩ := exists_lt_of_lt_csSup hne (mem_ball.1 hu)
    exact ⟨ρ, h5, h6⟩
  choose! ρ hρA hρu using hlt
  have hex : ∀ σ ∈ A, ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball w σ) ∧ ψ w = d ∧ MapsTo ψ (ball w σ) Ω ∧ ∀ u ∈ ball w σ, F (ψ u) = u := fun σ h => h.2.2
  choose! ψ p1 p2 p3 p4 using hex
  have hag : ∀ σ ∈ A, ∀ u ∈ ball w σ, u ∈ ball w ρ₀ ∧ ψ (ρ u) u = ψ σ u := fun σ hσ u hu => by
    have h5 : u ∈ ball w ρ₀ := ball_subset_ball (le_csSup hbd hσ) hu
    refine ⟨h5, ?_⟩
    have hA' := hρA u h5
    rcases le_total (ρ u) σ with h | h
    · exact huq hA'.1 h hσ.2.1 (p1 _ hA') (p2 _ hA') (p3 _ hA') (p4 _ hA') (p1 _ hσ) (p2 _ hσ) (p3 _ hσ) (p4 _ hσ) (hρu u h5)
    · exact (huq hσ.1 h hA'.2.1 (p1 _ hσ) (p2 _ hσ) (p3 _ hσ) (p4 _ hσ) (p1 _ hA') (p2 _ hA') (p3 _ hA') (p4 _ hA') hu).symm
  obtain ⟨σ₀, hσ₀⟩ := hne
  have h0 : 0 < ρ₀ := hσ₀.1.trans_le (le_csSup hbd hσ₀)
  have q1 : DifferentiableOn ℂ (fun u => ψ (ρ u) u) (ball w ρ₀) := fun u hu => by
    refine (((p1 _ (hρA u hu)).differentiableAt (isOpen_ball.mem_nhds (hρu u hu))).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds (hρu u hu)] with v hv using (hag _ (hρA u hu) v hv).2
  have q2 : ψ (ρ w) w = d := p2 _ (hρA w (hw0 h0))
  have q3 : MapsTo (fun u => ψ (ρ u) u) (ball w ρ₀) Ω := fun u hu => p3 _ (hρA u hu) (hρu u hu)
  have q4 : ∀ u ∈ ball w ρ₀, F (ψ (ρ u) u) = u := fun u hu => p4 _ (hρA u hu) u (hρu u hu)
  have hle : ρ₀ ≤ r := csSup_le ⟨σ₀, hσ₀⟩ fun ρ h => h.2.1
  obtain h5 : ρ₀ = r := by
    by_contra h
    obtain ⟨ρ', h6, h7⟩ := hext h0 (lt_of_le_of_ne hle h) q1 q2 q3 q4
    exact absurd (le_csSup hbd h7) (not_le.2 h6)
  rw [h5] at q1 q3 q4
  refine ⟨_, q1, q2, fun u hu => ⟨q3 hu, ?_, q4 u hu⟩⟩
  have h6 := hlip le_rfl q1 q3 q4 u hu w (hw0 hr)
  simp only [q2] at h6
  refine h6.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hu).le (by positivity)

/-! ## Chains -/

/-- `b` is reached from `a` by `J` steps, each at most half of the distance to `E` -/
inductive Hops (E : Set ℂ) : ℕ → ℂ → ℂ → Prop
  | refl (a : ℂ) : Hops E 0 a a
  | step {J : ℕ} {a b c : ℂ} {ρ : ℝ} (h : Hops E J a b) (hρ : 0 < ρ) (hE : Disjoint (ball b ρ) E) (hc : ‖c - b‖ ≤ ρ / 2) : Hops E (J + 1) a c

/-- a step of a chain in a univalent disk -/
lemma koebe_step {E : Set ℂ} {φ : ℂ → ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ φ (ball w r)) (hi : InjOn φ (ball w r)) (hE : ∀ u ∈ ball w r, φ u ∉ E) {u : ℂ} (hu : ‖u - w‖ ≤ r / 10) :
    ∃ ρ > 0, Disjoint (ball (φ w) ρ) E ∧ ‖φ u - φ w‖ ≤ ρ / 2 := by
  obtain ⟨k1, k2⟩ := Two.koebe_disk hr hd hi
  have h0 : 0 < ‖deriv φ w‖ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self hr))
  refine ⟨r * ‖deriv φ w‖ / 4, by positivity, Set.disjoint_left.2 fun v hv hvE => ?_, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := k1 hv; exact hE s hs hvE
  · have := k2 (1 / 10) (by norm_num) u (by simpa [mem_closedBall, dist_eq_norm] using (by linarith : ‖u - w‖ ≤ 1 / 10 * r))
    refine this.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    have : 0 < r * ‖deriv φ w‖ := by positivity
    nlinarith

end MLC.Ar

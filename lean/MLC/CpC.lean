module

public import MLC.CpB
public import MLC.LemmaA2

@[expose] public section

/-! # Limits of the levels with converging letters, and three lemmas about sequences

* **`tow_same`: a two-sided sequence determines the filled set and the germ of the map of its tower**; `exists_tcv`: the constants of the towers of maps and of the towers of parameters can be the same;
* `lev_germ`: so all limits of the levels `n k` have one germ and one filled set if the letters around them converge;
* `vitali_ball`: bounded holomorphic functions on a disk that converge at the points of a sequence with limit `0` converge;
* `univ_two`: a univalent function is linear up to a quadratic error, with a constant that depends on the disk only;
* `ap_lim`: a sequence that is near some number `q ≠ 0` up to a small multiple of `‖q‖`, for each multiple, has a limit `≠ 0`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ ρ : ℝ} {b N : ℕ}

/-! ## 1. One germ -/

/-- **a two-sided sequence determines the filled set and the germ of the map of its tower** -/
theorem tow_same (K : Tc b B δ θ N ρ) {ω : ℤ → (𝕋).P} {s s' : ℕ → Co} {y y' : ℕ → M} (T : Tow b B δ θ ω s y) (T' : Tow b B δ θ ω s' y') :
    Kf (G (s 0)) (src (s 0)) = Kf (G (s' 0)) (src (s' 0)) ∧ EqOn (G (s 0)) (G (s' 0)) (cthickening (2 * ρ) (Kf (G (s' 0)) (src (s' 0)))) := by
  have hc : IsClosed (Kf (G (s 0)) (src (s 0))) := (ql_G K.hθ (T.pr 0).b₁).isCompact_Kf.isClosed
  have hc' : IsClosed (Kf (G (s' 0)) (src (s' 0))) := (ql_G K.hθ (T'.pr 0).b₁).isCompact_Kf.isClosed
  refine ⟨Subset.antisymm (fun z hz => ?_) fun z hz => ?_, fun z hz => ?_⟩
  · rw [← hc'.closure_eq, Metric.mem_closure_iff_infDist_zero ⟨0, (T'.pr 0).c₁.1⟩]
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) infDist_nonneg
    obtain ⟨k, -, hk⟩ := (tow_kf K (fun _ : ℕ => T) T' (fun _ => .of_forall fun _ => rfl) hη).exists
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 (hk hz)
    rw [zero_add]; exact (infDist_le_dist_of_mem hw).trans hzw.le
  · rw [← hc.closure_eq, Metric.mem_closure_iff_infDist_zero ⟨0, (T.pr 0).c₁.1⟩]
    refine le_antisymm (le_of_forall_pos_le_add fun η hη => ?_) infDist_nonneg
    obtain ⟨k, hk, -⟩ := (tow_kf K (fun _ : ℕ => T) T' (fun _ => .of_forall fun _ => rfl) hη).exists
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 (hk hz)
    rw [zero_add]; exact (infDist_le_dist_of_mem hw).trans hzw.le
  · refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη => ?_))
    obtain ⟨-, -, -, hk⟩ := tow_cv₀ K (fun _ : ℕ => T) T' (fun _ => .of_forall fun _ => rfl) hη
    rw [zero_add]; exact hk z hz

/-- one box for the towers of maps and the levels of parameters -/
lemma exists_tcv (b : ℕ) : ∃ (B δ θ : ℝ) (N : ℕ) (ρ : ℝ), Tc b B δ θ N ρ ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∃ (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d := by
  obtain ⟨B, δ, θ, hδ, hθ, hT⟩ := exists_lv b
  obtain ⟨N, hN⟩ := hi_of_pr b B hδ hθ
  obtain ⟨ρ, hρ, h⟩ := kf_thick (B := B) hδ hθ (2 * N + 2 + 1)
  exact ⟨B, δ, θ, N, ρ / 3, ⟨hδ, hθ, hN, by positivity, fun s hs y hc => by rw [show 2 * (ρ / 3) + ρ / 3 = ρ by ring]; exact h s hs y hc⟩, hT⟩

/-- **if the letters around the levels `n k` converge, all limits of the maps of the levels have one germ and one filled set** -/
theorem lev_same (K : Tc b B δ θ N ρ) {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} (T : ∀ k, Tw b B δ θ (x k) (l k) (S k) (d k)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ω : ℤ → (𝕋).P} (hl : ∀ j : ℤ, ∀ᶠ k in atTop, l k (n k + j).toNat = ω j) :
    ∃ s y, Tow b B δ θ ω s y ∧ ∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → Tendsto (fun j => S (κ j) (n (κ j))) atTop (𝓝 σ) → Kf (G σ) (src σ) = Kf (G (s 0)) (src (s 0)) ∧ ball 0 (2 * ρ) ⊆ src σ ∧ EqOn (G σ) (G (s 0)) (cthickening (2 * ρ) (Kf (G (s 0)) (src (s 0)))) := by
  obtain ⟨-, s, y, -, T₀, -⟩ := tow_lim K.hδ K.hθ T hn hl
  refine ⟨s, y, T₀, fun κ σ hκ hσ => ?_⟩
  obtain ⟨φ, s', y', hφ, T', h1, -⟩ := tow_lim K.hδ K.hθ (fun k => T (κ k)) (hn.comp hκ) fun j => hκ.eventually (hl j)
  obtain rfl : σ = s' 0 := tendsto_nhds_unique (hσ.comp hφ.tendsto_atTop) h1
  obtain ⟨h2, h3⟩ := tow_same K T' T₀
  refine ⟨h2, fun z hz => ?_, h3⟩
  exact K.th _ (T'.pr 0).b₁ _ (T'.pr 0).c₁ (cthickening_mono (by linarith [K.hρ]) _ (thickening_subset_cthickening _ _ (ball_subset_thickening (T'.pr 0).c₁.1 _ hz))) 0 (Nat.zero_le _)

/-- the same near `0`, for a set and a map that are not named -/
theorem lev_germ (K : Tc b B δ θ N ρ) {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} (T : ∀ k, Tw b B δ θ (x k) (l k) (S k) (d k)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ω : ℤ → (𝕋).P} (hl : ∀ j : ℤ, ∀ᶠ k in atTop, l k (n k + j).toNat = ω j) :
    ∃ (g : ℂ → ℂ) (E : Set ℂ), ∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → Tendsto (fun j => S (κ j) (n (κ j))) atTop (𝓝 σ) → Kf (G σ) (src σ) = E ∧ ball 0 (2 * ρ) ⊆ src σ ∧ EqOn (G σ) g (ball 0 (2 * ρ)) := by
  obtain ⟨s, y, T₀, h⟩ := lev_same K T hn hl
  exact ⟨G (s 0), _, fun κ σ hκ hσ => ⟨(h κ σ hκ hσ).1, (h κ σ hκ hσ).2.1, (h κ σ hκ hσ).2.2.mono ((ball_subset_thickening (T₀.pr 0).c₁.1 _).trans (thickening_subset_cthickening _ _))⟩⟩

/-- **a tower for each sequence**, with the constants of the levels of parameters -/
theorem tcv_tow (K : Tc b B δ θ N ρ) (hT : ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∃ (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d) {ω : ℤ → (𝕋).P} (hω : Bd b ω) : ∃ s y, Tow b B δ θ ω s y := by
  have h1 : ∀ k : ℕ, ∃ (x : M) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x (fun i : ℕ => ω (i - k)) S d := fun k => by
    obtain ⟨x, hx, -⟩ := Mx.exists_feig (fun i : ℕ => ω (i - k)) fun _ => hω _
    exact ⟨x, hT x _ hx fun _ => hω _⟩
  choose x S d T using h1
  obtain ⟨-, s, y, -, T₀, -⟩ := tow_lim K.hδ K.hθ T (n := fun k => k) tendsto_id (ω := ω) fun j => by
    filter_upwards [eventually_ge_atTop (-j).toNat] with k hk
    congr 1; omega
  exact ⟨s, y, T₀⟩

/-- **the maps of the levels converge near `0`** if the letters around the levels converge -/
theorem lev_cv (K : Tc b B δ θ N ρ) {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} (T : ∀ k, Tw b B δ θ (x k) (l k) (S k) (d k)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ω : ℤ → (𝕋).P} (hl : ∀ j : ℤ, ∀ᶠ k in atTop, l k (n k + j).toNat = ω j) :
    ∃ g : ℂ → ℂ, ∀ z ∈ ball (0 : ℂ) (2 * ρ), Tendsto (fun k => Ret (lp (l k) (n k)) (x k) z) atTop (𝓝 (g z)) := by
  obtain ⟨g, E, hg⟩ := lev_germ K T hn hl
  refine ⟨g, fun z hz => tendsto_of_subseq_tendsto fun κ hκ => ?_⟩
  obtain ⟨σ, hσ, φ, hφ, h1⟩ := (show IsCompact (Box B δ θ) from box_compact K.hδ K.hθ).tendsto_subseq (x := fun j => S (κ j) (n (κ j))) fun j => (T _).lv.box _
  obtain ⟨-, h2, h3⟩ := hg (fun j => κ (φ j)) σ (hκ.comp hφ.tendsto_atTop) h1
  have C := box_cv K.hδ (fun j => (T (κ (φ j))).lv.box (n (κ (φ j)))) hσ h1
  refine ⟨φ, ?_⟩
  have h4 := C.at (tendsto_const_nhds (x := z)) (h2 hz)
  rw [h3 hz] at h4
  refine h4.congr' ?_
  have h5 := (stay_joint K.hδ (fun j => (T (κ (φ j))).lv.box (n (κ (φ j)))) hσ h1 0 (z := z) fun i hi => by rw [Nat.le_zero.1 hi]; exact h2 hz).curry.mono fun k hk => hk.self_of_nhds
  exact h5.mono fun j hj => (T (κ (φ j))).lv.eq _ (hj 0 le_rfl)

/-! ## 2. Bounded holomorphic functions -/

/-- **Vitali's theorem** on a disk, for functions that converge at points `t j k → s j` with `s j → 0` -/
theorem vitali_ball {κ C : ℝ} (hκ : 0 < κ) {F : ℕ → ℂ → ℂ} (hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball 0 κ) ∧ ∀ z ∈ ball (0 : ℂ) κ, ‖F k z‖ ≤ C) {t : ℕ → ℕ → ℂ} {s L : ℕ → ℂ}
    (h1 : ∀ j, Tendsto (t j) atTop (𝓝 (s j))) (h2 : ∀ j, Tendsto (fun k => F k (t j k)) atTop (𝓝 (L j))) (h3 : Tendsto s atTop (𝓝 0)) (h4 : ∀ j, s j ≠ 0) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 κ) ∧ TendstoLocallyUniformlyOn F Φ atTop (ball 0 κ) := by
  have key : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 κ) ∧ TendstoLocallyUniformlyOn F g 𝒰 (ball 0 κ) ∧ ∀ j, s j ∈ ball (0 : ℂ) κ → g (s j) = L j := fun 𝒰 h𝒰 => by
    obtain ⟨g, g1, g2⟩ := Ident.montel (𝒰 := 𝒰) (F := F) isOpen_ball (U := ball (0 : ℂ) κ) fun x hx => by
      obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
      exact ⟨r, hr, C, h𝒰 (hF.mono fun k hk => ⟨hk.1.mono hrs, fun w hw => hk.2 w (hrs hw)⟩)⟩
    refine ⟨g, g1, g2, fun j hj => tendsto_nhds_unique ?_ ((h2 j).mono_left h𝒰)⟩
    exact g2.tendsto_comp (g1.continuousOn _ hj) hj (tendsto_nhdsWithin_iff.2 ⟨(h1 j).mono_left h𝒰, h𝒰 ((h1 j).eventually (isOpen_ball.mem_nhds hj))⟩)
  obtain ⟨Φ, p1, -, p3⟩ := key (hyperfilter ℕ) (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)
  refine ⟨Φ, p1, unif_of_pt hF p1 fun z hz => tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒰 h𝒰 => ?_⟩
  obtain ⟨g, g1, g2, g3⟩ := key 𝒰 h𝒰
  have hball := h3.eventually (ball_mem_nhds 0 hκ)
  have he : EqOn g Φ (ball 0 κ) := by
    refine (g1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (p1.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hκ) ?_
    have h5 : Tendsto s atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨h3, .of_forall h4⟩
    exact h5.frequently (hball.mono fun j hj => by rw [g3 j hj, p3 j hj]).frequently
  rw [← he hz]
  exact g2.tendsto_at hz

/-- **a univalent function is linear up to a quadratic error** -/
theorem univ_two {κ : ℝ} (hκ : 0 < κ) : ∃ C > 0, ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 κ) → InjOn ψ (ball 0 κ) → ∀ t ∈ ball (0 : ℂ) (κ / 2), ‖ψ t - ψ 0 - deriv ψ 0 * t‖ ≤ C * ‖deriv ψ 0‖ * ‖t‖ ^ 2 := by
  refine ⟨10 / κ, by positivity, fun ψ h1 h2 t ht => ?_⟩
  set a := deriv ψ 0 with ha
  have hκ2 : 0 < κ / 2 := by positivity
  have hsub : ball (0 : ℂ) (κ / 2) ⊆ ball 0 κ := ball_subset_ball (by linarith)
  have hbd : ∀ t ∈ ball (0 : ℂ) (κ / 2), ‖ψ t - ψ 0‖ ≤ 2 * κ * ‖a‖ := fun t ht => by
    have h3 := (Two.koebe_disk hκ h1 h2).2 (1 / 2) (by norm_num) t (by rw [sub_zero]; linarith [mem_ball_zero_iff.1 ht])
    refine h3.trans (le_of_eq ?_)
    rw [← ha]; ring
  set f : ℂ → ℂ := fun t => ψ t - ψ 0 - a * t with hf
  have hfd : DifferentiableOn ℂ f (ball 0 (κ / 2)) := ((h1.mono hsub).sub_const _).sub (by fun_prop)
  have f0 : f 0 = 0 := by simp [hf]
  have hfb : ∀ t ∈ ball (0 : ℂ) (κ / 2), ‖f t‖ ≤ 5 / 2 * κ * ‖a‖ := fun t ht => by
    have h3 := norm_sub_le (ψ t - ψ 0) (a * t)
    rw [norm_mul] at h3
    have h4 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 ht).le (norm_nonneg a)
    have := hbd t ht
    change ‖ψ t - ψ 0 - a * t‖ ≤ _
    linarith
  have hf' : deriv f 0 = 0 := by
    have h3 : HasDerivAt ψ a 0 := ((h1 0 (mem_ball_self hκ)).differentiableAt (ball_mem_nhds _ hκ)).hasDerivAt
    have h4 := (h3.sub_const (ψ 0)).sub ((hasDerivAt_id (0 : ℂ)).const_mul a)
    have h5 : HasDerivAt f (a - a * 1) 0 := h4
    rw [h5.deriv]; ring
  -- twice Schwarz's lemma
  set h : ℂ → ℂ := dslope f 0 with hh
  have hhd : DifferentiableOn ℂ h (ball 0 (κ / 2)) := (Complex.differentiableOn_dslope (ball_mem_nhds _ hκ2)).2 hfd
  have h00 : h 0 = 0 := by rw [hh, dslope_same, hf']
  have hhb : ∀ t ∈ ball (0 : ℂ) (κ / 2), ‖h t‖ ≤ 5 * ‖a‖ := fun t ht => by
    have := Complex.norm_dslope_le_div_of_mapsTo_ball (R₂ := 5 / 2 * κ * ‖a‖) hfd (fun s hs => by rw [mem_closedBall, dist_eq_norm, f0, sub_zero]; exact hfb s hs) ht
    refine this.trans (le_of_eq ?_)
    field_simp
  have h5 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 5 * ‖a‖) hhd (fun s hs => by rw [mem_closedBall, dist_eq_norm, h00, sub_zero]; exact hhb s hs) ht
  rw [dist_eq_norm, dist_eq_norm, h00, sub_zero, sub_zero] at h5
  have h6 : f t = t * h t := by
    have := sub_smul_dslope f 0 t
    rw [f0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  change ‖f t‖ ≤ _
  rw [h6, norm_mul]
  refine (mul_le_mul_of_nonneg_left h5 (norm_nonneg t)).trans (le_of_eq ?_)
  field_simp; ring

/-! ## 3. Relative closeness -/

/-- for each `ε` the sequence is in the end `ε ‖q‖`-near to some `q ≠ 0` -/
def Ap (a : ℕ → ℂ) : Prop := ∀ ε > 0, ∃ q : ℂ, q ≠ 0 ∧ ∀ᶠ k in atTop, ‖a k - q‖ ≤ ε * ‖q‖

/-- **such a sequence has a limit `≠ 0`** -/
theorem ap_lim {a : ℕ → ℂ} (h : Ap a) : ∃ L : ℂ, L ≠ 0 ∧ Tendsto a atTop (𝓝 L) := by
  obtain ⟨q₀, h0, h1⟩ := h (1 / 2) (by norm_num)
  have hq₀ := norm_pos_iff.2 h0
  have hup : ∀ᶠ k in atTop, ‖a k‖ ≤ 2 * ‖q₀‖ := h1.mono fun k hk => by linarith [norm_sub_norm_le (a k) q₀]
  have hlo : ∀ᶠ k in atTop, ‖q₀‖ / 2 ≤ ‖a k‖ := h1.mono fun k hk => by linarith [norm_sub_norm_le q₀ (a k), norm_sub_rev q₀ (a k)]
  have hc : CauchySeq a := by
    refine Metric.cauchySeq_iff'.2 fun η hη => ?_
    set ε := min (1 / 2) (η / (16 * ‖q₀‖)) with hε
    have e1 : ε ≤ 1 / 2 := min_le_left _ _
    have e2 : ε * (16 * ‖q₀‖) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have e0 : 0 < ε := lt_min (by norm_num) (by positivity)
    obtain ⟨q, -, h2⟩ := h ε e0
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h2.and hup)
    have hq : ‖q‖ ≤ 4 * ‖q₀‖ := by
      obtain ⟨h3, h4⟩ := hn n le_rfl
      have h5 := norm_sub_norm_le q (a n)
      rw [norm_sub_rev] at h5
      nlinarith [norm_nonneg q, mul_le_mul_of_nonneg_right e1 (norm_nonneg q)]
    refine ⟨n, fun k hk => ?_⟩
    have h3 := (hn k hk).1
    have h4 := (hn n le_rfl).1
    have h5 := mul_le_mul_of_nonneg_left hq e0.le
    rw [← dist_eq_norm] at h3 h4
    have h6 := dist_triangle_right (a k) (a n) q
    nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun h2 => ?_, hL⟩
  have h3 := ge_of_tendsto hL.norm hlo
  rw [h2, norm_zero] at h3
  linarith

/-- a limit of ratios is bounded by the rate of an exponential bound -/
lemma ratio_exp {z : ℕ → ℂ} (hz : ∀ k, z k ≠ 0) {L : ℂ} (h : Tendsto (fun k => z (k + 1) / z k) atTop (𝓝 L)) {C r : ℝ} (hr : 0 < r) (hb : ∀ k, ‖z k‖ ≤ C * r ^ k) : ‖L‖ ≤ r := by
  by_contra! hL
  obtain ⟨s, h1, h2⟩ := exists_between hL
  have hs : 0 < s := hr.trans h1
  obtain ⟨n, hn⟩ := eventually_atTop.1 (h.norm.eventually_const_lt h2)
  have h3 : ∀ j, s ^ j * ‖z n‖ ≤ ‖z (n + j)‖ := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h4 := (hn (n + j) (Nat.le_add_right _ _)).le
      rw [norm_div, le_div_iff₀ (norm_pos_iff.2 (hz _))] at h4
      calc s ^ (j + 1) * ‖z n‖ = s * (s ^ j * ‖z n‖) := by ring
        _ ≤ s * ‖z (n + j)‖ := mul_le_mul_of_nonneg_left ih hs.le
        _ ≤ _ := h4
  have h5 : Tendsto (fun j : ℕ => C * r ^ n * (r / s) ^ j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hs).2 h1)).const_mul (C * r ^ n)
  obtain ⟨j, hj⟩ := (h5.eventually (gt_mem_nhds (norm_pos_iff.2 (hz n)))).exists
  have h6 := (h3 j).trans (hb (n + j))
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)] at hj
  rw [pow_add] at h6
  nlinarith

end MLC.Ar

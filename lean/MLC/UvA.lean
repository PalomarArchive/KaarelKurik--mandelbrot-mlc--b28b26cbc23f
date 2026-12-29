module

public import MLC.SnB
public import MLC.ArZV

@[expose] public section

/-! # Universality, I: the ratios of the parameters of a curve

A curve `γ` of maps in a slice, through a map of the class `y₀`, that meets each class once (`Curve`). Let `w k → y₀` be classes and `s k → 0` the parameters of the curve with the classes `w k`.
* `near_lin`: functions near `f₀` are uniformly nearly linear on small disks;
* `zero_asym`: `Λ (w k) (γ 0) / s k → - a`, `a ≠ 0`, so the ratios `s k / s (k + 1)` are asymptotically the ratios of the heights `Λ (w k) (γ 0)` of the classes over the base point: they depend only on the base point of the curve;
* `omit_osc`: a holomorphic function on a large disk that omits `0` and `1` is nearly constant near the center (Schottky);
* `height_ratio`: so the ratios of the heights over two points `p`, `p'` of the class `y₀` differ by `O (‖p - p'‖)`, with one constant for all classes: `(Λ w - Λ y₀) / (Λ w' - Λ y₀)` omits `0` and `1` along a line;
* **`Curve.ratio`: the ratios of the parameters of two curves differ asymptotically by `O (‖γ 0 - γ' 0‖)`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly

/-! ## 1. Zeros of converging functions -/

/-- functions that converge to `f₀` are uniformly near the linear part of `f₀` on small disks -/
theorem near_lin {ι : Type*} {l : Filter ι} [l.NeBot] {δ : ℝ} (hδ : 0 < δ) {f : ι → ℂ → ℂ} {f₀ : ℂ → ℂ} (hf : ∀ᶠ k in l, DifferentiableOn ℂ (f k) (ball 0 δ)) (hl : TendstoLocallyUniformlyOn f f₀ l (ball 0 δ)) {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ᶠ k in l, ∀ z ∈ ball (0 : ℂ) ρ, ∀ z' ∈ ball (0 : ℂ) ρ, ‖(f k z' - deriv f₀ 0 * z') - (f k z - deriv f₀ 0 * z)‖ ≤ η * ‖z' - z‖ := by
  have hf₀ : DifferentiableOn ℂ f₀ (ball 0 δ) := hl.differentiableOn hf isOpen_ball
  have hc : ContinuousAt (deriv f₀) 0 := ((hf₀.deriv isOpen_ball).differentiableAt (ball_mem_nhds 0 hδ)).continuousAt
  have hd := hl.deriv hf isOpen_ball
  obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hd (η / 2) (by positivity) 0 (mem_ball_self hδ)
  rw [isOpen_ball.nhdsWithin_eq (mem_ball_self hδ)] at ht
  have h2 := inter_mem ht (inter_mem (ball_mem_nhds (0 : ℂ) hδ) (Metric.tendsto_nhds.1 hc (η / 2) (by positivity)))
  obtain ⟨ρ, hρ, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hf, h1] with k k1 k2
  set a := deriv f₀ 0
  have h4 : ∀ z ∈ ball (0 : ℂ) ρ, HasDerivWithinAt (fun z => f k z - a * z) (deriv (f k) z - a) (ball 0 ρ) z ∧ ‖deriv (f k) z - a‖ ≤ η := fun z hz => by
    obtain ⟨m1, m2, m3⟩ := h3 hz
    have d1 := (k1.differentiableAt (isOpen_ball.mem_nhds m2)).hasDerivAt.sub ((hasDerivAt_id z).const_mul a)
    rw [mul_one] at d1
    refine ⟨d1.hasDerivWithinAt, ?_⟩
    have m4 : dist (deriv f₀ z) (deriv (f k) z) < η / 2 := k2 z m1
    have m5 : dist (deriv f₀ z) a < η / 2 := m3
    rw [← dist_eq_norm]
    linarith [dist_triangle_left (deriv (f k) z) a (deriv f₀ z)]
  exact fun z hz z' hz' => (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (h4 z hz).1) (fun z hz => (h4 z hz).2) hz hz'

theorem zero_asym {δ : ℝ} (hδ : 0 < δ) {f : ℕ → ℂ → ℂ} {f₀ : ℂ → ℂ} {s : ℕ → ℂ} (hf : ∀ᶠ k in atTop, DifferentiableOn ℂ (f k) (ball 0 δ)) (hl : TendstoLocallyUniformlyOn f f₀ atTop (ball 0 δ)) (hs : Tendsto s atTop (𝓝 0))
    (h0 : ∀ᶠ k in atTop, f k (s k) = 0) (hs0 : ∀ᶠ k in atTop, s k ≠ 0) : Tendsto (fun k => f k 0 / s k) atTop (𝓝 (-deriv f₀ 0)) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨ρ, hρ, h1⟩ := near_lin hδ hf hl (half_pos hη)
  filter_upwards [h1, h0, hs0, hs.eventually_mem (ball_mem_nhds 0 hρ)] with k k1 k3 k4 k5
  set a := deriv f₀ 0
  have h5 := k1 _ k5 _ (mem_ball_self hρ)
  rw [k3, mul_zero, sub_zero, zero_sub, sub_neg_eq_add, zero_sub, norm_neg] at h5
  have h6 : 0 < ‖s k‖ := norm_pos_iff.2 k4
  rw [dist_eq_norm, show f k 0 / s k - -a = (f k 0 + a * s k) / s k by field_simp; ring, norm_div, div_lt_iff₀ h6]
  exact h5.trans_lt (by nlinarith)

/-- the ratios of two sequences with converging quotients -/
lemma ratio_cv {s p : ℕ → ℂ} {a : ℂ} (ha : a ≠ 0) (h : Tendsto (fun k => p k / s k) atTop (𝓝 a)) : Tendsto (fun k => (s k / s (k + 1)) / (p k / p (k + 1))) atTop (𝓝 1) := by
  have h1 := (h.comp (tendsto_add_atTop_nat 1)).div h ha
  rw [div_self ha] at h1
  refine h1.congr fun k => ?_
  simp only [comp_apply, Pi.div_apply]
  rw [div_div_div_eq, div_div_div_eq]; congr 1; ring

/-! ## 2. Functions that omit two values, on large disks -/

theorem omit_osc (K : ℝ) : ∃ C > 0, ∀ (g : ℂ → ℂ) (R : ℝ), DifferentiableOn ℂ g (ball 0 R) → (∀ z ∈ ball (0 : ℂ) R, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ K → ∀ z ∈ ball (0 : ℂ) (R / 2), ‖g z - g 0‖ ≤ C / R * ‖z‖ := by
  obtain ⟨S, hS⟩ := Bd.schottky.disk K
  refine ⟨4 * max S 1, by positivity, fun g R hg ho h0 z hz => ?_⟩
  have hR : 0 < R := by have := nonempty_ball.1 ⟨z, hz⟩; linarith
  have h1 := Near.osc (hg.mono (ball_subset_ball (by linarith))) (fun z hz => (hS g 0 R hR hg ho h0 z hz).trans (le_max_left S 1)) hz
  rw [sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

/-! ## 3. Heights over two points of the class -/

variable {y₀ : M} {g : ℂ → ℂ} {U Q T V' : Set ℂ} {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ}

theorem height_ratio (K : ℝ) : ∃ C > 0, ∀ {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ}, Graph y₀ Q T h₀ e ρ r Λ → y₀ ∈ Gr Q h₀ e ρ r Λ → ∀ w ∈ Gr Q h₀ e ρ r Λ, ∀ w' ∈ Gr Q h₀ e ρ r Λ, w ≠ y₀ → w' ≠ y₀ → w ≠ w' →
    ∀ p ∈ ball h₀ (ρ / 2), ∀ p' ∈ ball h₀ (ρ / 2), Λ y₀ p = 0 → Λ y₀ p' = 0 → ‖p' - p‖ < ρ / 4 → ‖Λ w p / Λ w' p‖ ≤ K → ‖Λ w p' / Λ w' p' - Λ w p / Λ w' p‖ ≤ C / ρ * ‖p' - p‖ := by
  obtain ⟨C, hC, H⟩ := omit_osc K
  refine ⟨2 * C, by positivity, fun {y₀ U Q T h₀ e ρ r Λ} G hy w hw w' hw' h1 h2 h3 p hp p' hp' z1 z2 hd hK => ?_⟩
  have hρ := G.hρ
  rcases eq_or_ne p p' with rfl | hne
  · simp
  have hn : 0 < ‖p' - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  set R := ρ / 2 / ‖p' - p‖ with hR
  have hR0 : 0 < R := by positivity
  set L : ℂ → Tan U := fun u => p + u • (p' - p) with hL
  have hLm : ∀ u ∈ ball (0 : ℂ) R, L u ∈ ball h₀ ρ := fun u hu => by
    rw [mem_ball_iff_norm] at hp ⊢
    have a1 : ‖u‖ * ‖p' - p‖ < ρ / 2 := by rw [← lt_div_iff₀ hn]; exact mem_ball_zero_iff.1 hu
    calc ‖p + u • (p' - p) - h₀‖ = ‖(p - h₀) + u • (p' - p)‖ := by congr 1; abel
      _ ≤ ‖p - h₀‖ + ‖u‖ * ‖p' - p‖ := (norm_add_le _ _).trans_eq (by rw [norm_smul])
      _ < ρ := by linarith
  have hLd : Differentiable ℂ L := by fun_prop
  have hdf : ∀ v ∈ Gr Q h₀ e ρ r Λ, DifferentiableOn ℂ (fun u => Λ v (L u)) (ball 0 R) := fun v hv => hv.1.differentiableOn.comp hLd.differentiableOn hLm
  have hnv : ∀ v ∈ Gr Q h₀ e ρ r Λ, ∀ v' ∈ Gr Q h₀ e ρ r Λ, v ≠ v' → ∀ u ∈ ball (0 : ℂ) R, Λ v (L u) ≠ Λ v' (L u) := fun v hv v' hv' h u hu e' => h (Gr.inj G hv hv' (hLm u hu) e')
  have L0 : L 0 = p := by simp [hL]
  have L1 : L 1 = p' := by simp [hL]
  have h01 : (1 : ℂ) ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball_zero_iff, norm_one, hR, div_div, div_div, one_lt_div (by positivity)]; linarith
  have key := H (fun u => (Λ w (L u) - Λ y₀ (L u)) / (Λ w' (L u) - Λ y₀ (L u))) R (((hdf w hw).sub (hdf _ hy)).div ((hdf w' hw').sub (hdf _ hy)) fun u hu => sub_ne_zero.2 (hnv _ hw' _ hy h2 u hu))
    (fun u hu => ⟨div_ne_zero (sub_ne_zero.2 (hnv _ hw _ hy h1 u hu)) (sub_ne_zero.2 (hnv _ hw' _ hy h2 u hu)), fun h => hnv _ hw _ hw' h3 u hu (by
      rw [div_eq_one_iff_eq (sub_ne_zero.2 (hnv _ hw' _ hy h2 u hu))] at h; exact sub_left_injective h)⟩) (by simp only [L0, z1, sub_zero]; exact hK) 1 h01
  simp only [L0, L1, z1, z2, sub_zero, norm_one, mul_one] at key
  refine key.trans (le_of_eq ?_)
  rw [hR]; field_simp

/-! ## 4. Two curves -/

/-- **the parameters of a curve are asymptotically proportional to the heights over the base point** -/
theorem Curve.asym (hy : (y₀ : ℂ) ∈ frontier M) (G : Graph y₀ Q T h₀ e ρ r Λ) {γ : ℂ → Tan U} (C : Curve y₀ g V' Q γ) (h0 : γ 0 ∈ ball h₀ ρ) {w : ℕ → M} (hw : Tendsto w atTop (𝓝[Idx] y₀)) (hwy : ∀ᶠ k in atTop, w k ≠ y₀)
    {s : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 0)) (hsw : ∀ᶠ k in atTop, mrk Q γ (s k) (w k)) : ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun k => Λ (w k) (γ 0) / s k) atTop (𝓝 a) := by
  obtain ⟨-, -, -, ε, -, -, a, W, ⟨ha, ha0⟩, -⟩ := C.fam hy G h0 one_pos
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 (C.diff.and (C.cont.eventually_mem (isOpen_ball.mem_nhds h0)))
  have hyG : y₀ ∈ Gr Q h₀ e ρ r Λ := G.graph.self_of_nhdsWithin (.inl hy)
  have hG := hw.eventually G.graph
  have hdf : ∀ v ∈ Gr Q h₀ e ρ r Λ, DifferentiableOn ℂ (fun s => Λ v (γ s)) (ball 0 δ) := fun v hv s hs => ((hv.1 _ (hD s hs).2).differentiableAt.comp s (hD s hs).1).differentiableWithinAt
  have hlu : TendstoLocallyUniformlyOn (fun k s => Λ (w k) (γ s)) (fun s => Λ y₀ (γ s)) atTop (ball 0 δ) :=
    unif_of_pt (C := r) (hG.mono fun k hk => ⟨hdf _ hk, fun s hs => (hk.2 _ (hD s hs).2).1.le⟩) (hdf _ hyG) fun s hs => (G.lim _ (hD s hs).2).comp hw
  refine ⟨-a, neg_ne_zero.2 ha0, ?_⟩
  rw [ha]
  have hz : ∀ᶠ k in atTop, Λ (w k) (γ (s k)) = 0 := by
    filter_upwards [hG, hsw, hs.eventually_mem (ball_mem_nhds 0 hδ)] with k k1 k2 k3 using (Gr.zero G k1 (hD _ k3).2).2 k2
  refine zero_asym hδ (hG.mono fun k hk => hdf _ hk) hlu hs hz ?_
  filter_upwards [hsw, hwy] with k k1 k2 h
  rw [h] at k1
  exact k2 (cls_inj (Graph.good' G h0).ql k1 C.cls)

/-- **two curves in one slice**: if the ratios of the parameters of the second one converge, those of the first one are asymptotically near the limit, up to the distance of the base points -/
theorem Curve.ratio (ζ : ℂ) : ∃ C₀ > 0, ∀ {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ r : ℝ} {Λ : M → Tan U → ℂ}, (y₀ : ℂ) ∈ frontier M → Graph y₀ Q T h₀ e ρ r Λ → ∀ {g g' : ℂ → ℂ} {V' W' : Set ℂ} {γ γ' : ℂ → Tan U}, Curve y₀ g V' Q γ → Curve y₀ g' W' Q γ' →
    γ 0 ∈ ball h₀ (ρ / 2) → γ' 0 ∈ ball h₀ (ρ / 2) → ‖γ 0 - γ' 0‖ < ρ / 4 → ∀ {w : ℕ → M}, Tendsto w atTop (𝓝[Idx] y₀) → (∀ᶠ k in atTop, w k ≠ y₀) → (∀ᶠ k in atTop, w k ≠ w (k + 1)) → ∀ {s s' : ℕ → ℂ}, Tendsto s atTop (𝓝 0) → Tendsto s' atTop (𝓝 0) →
    (∀ᶠ k in atTop, mrk Q γ (s k) (w k)) → (∀ᶠ k in atTop, mrk Q γ' (s' k) (w k)) → Tendsto (fun k => s' k / s' (k + 1)) atTop (𝓝 ζ) → ∀ η > 0, ∀ᶠ k in atTop, ‖s k / s (k + 1) - ζ‖ ≤ C₀ / ρ * ‖γ 0 - γ' 0‖ + η := by
  obtain ⟨C₀, hC₀, H⟩ := height_ratio (‖ζ‖ + 1)
  refine ⟨C₀, hC₀, fun {y₀ U Q T h₀ e ρ r Λ} hy G {g g' V' W' γ γ'} C C' h0 h0' hd {w} hw hwy hww {s s'} hs hs' hsw hsw' hζ η hη => ?_⟩
  have hρ := G.hρ
  have hb : ball h₀ (ρ / 2) ⊆ ball h₀ ρ := ball_subset_ball (by linarith)
  have hyG : y₀ ∈ Gr Q h₀ e ρ r Λ := G.graph.self_of_nhdsWithin (.inl hy)
  obtain ⟨a, ha, hA⟩ := C.asym hy G (hb h0) hw hwy hs hsw
  obtain ⟨a', ha', hA'⟩ := C'.asym hy G (hb h0') hw hwy hs' hsw'
  have R := ratio_cv ha hA
  have R' := ratio_cv ha' hA'
  set p : ℕ → ℂ := fun k => Λ (w k) (γ 0) / Λ (w (k + 1)) (γ 0) with hp
  set p' : ℕ → ℂ := fun k => Λ (w k) (γ' 0) / Λ (w (k + 1)) (γ' 0) with hp'
  have hG := hw.eventually G.graph
  have hG1 := (tendsto_add_atTop_nat 1).eventually hG
  have hwy1 := (tendsto_add_atTop_nat 1).eventually hwy
  have z0 : Λ y₀ (γ 0) = 0 := (Gr.zero G hyG (hb h0)).2 C.cls
  have z0' : Λ y₀ (γ' 0) = 0 := (Gr.zero G hyG (hb h0')).2 C'.cls
  have hne : ∀ {q : Tan U}, q ∈ ball h₀ ρ → Λ y₀ q = 0 → ∀ v ∈ Gr Q h₀ e ρ r Λ, v ≠ y₀ → Λ v q ≠ 0 := fun hq hq0 v hv h h1 => h (Gr.inj G hv hyG hq (h1.trans hq0.symm))
  -- the ratios of the heights over the second base point converge
  have P' : Tendsto p' atTop (𝓝 ζ) := by
    have := hζ.div R' one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [hG, hG1, hwy, hwy1, hA'.eventually_ne ha', (hA'.comp (tendsto_add_atTop_nat 1)).eventually_ne ha'] with k k1 k2 k3 k4 k5 k6
    have b1 := hne (hb h0') z0' _ k1 k3
    have b2 := hne (hb h0') z0' _ k2 k4
    have b3 : s' k ≠ 0 := fun h => k5 (by rw [h, div_zero])
    have b4 : s' (k + 1) ≠ 0 := fun h => k6 (by simp only [comp_apply]; rw [h, div_zero])
    simp only [Pi.div_apply, hp']
    field_simp
  have key : ∀ᶠ k in atTop, ‖p k - p' k‖ ≤ C₀ / ρ * ‖γ 0 - γ' 0‖ := by
    filter_upwards [hG, hG1, hwy, hwy1, hww, P'.norm.eventually_le_const (lt_add_one _)] with k k1 k2 k3 k4 k5 k6
    exact H G hyG _ k1 _ k2 k3 k4 k5 _ h0' _ h0 z0' z0 hd k6
  set D := C₀ / ρ * ‖γ 0 - γ' 0‖ with hDd
  have hD0 : 0 ≤ D := by positivity
  -- the ratios of the parameters
  set B := D + ‖ζ‖ + 1 with hB
  have hB0 : 0 < B := by positivity
  filter_upwards [key, P'.norm.eventually_le_const (lt_add_one _), Metric.tendsto_nhds.1 P' (η / 2) (by positivity), Metric.tendsto_nhds.1 R (η / 2 / B) (by positivity), hG, hG1, hwy, hwy1] with k k1 k2 k3 k4 k5 k6 k7 k8
  have b1 : p k ≠ 0 := div_ne_zero (hne (hb h0) z0 _ k5 k7) (hne (hb h0) z0 _ k6 k8)
  have b2 : ‖p k‖ ≤ B := by have := norm_le_norm_add_norm_sub' (p k) (p' k); linarith
  rw [dist_eq_norm] at k3 k4
  have e1 : s k / s (k + 1) - ζ = (s k / s (k + 1) / p k - 1) * p k + (p k - p' k) + (p' k - ζ) := by field_simp; ring
  have b3 : ‖(s k / s (k + 1) / p k - 1) * p k‖ ≤ η / 2 := by
    rw [norm_mul]
    calc _ ≤ η / 2 / B * B := mul_le_mul k4.le b2 (norm_nonneg _) (by positivity)
      _ = η / 2 := by field_simp
  rw [e1]
  linarith [norm_add₃_le (a := (s k / s (k + 1) / p k - 1) * p k) (b := p k - p' k) (c := p' k - ζ)]

end MLC.Ar

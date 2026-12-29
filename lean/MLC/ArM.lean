module

public import MLC.ArL
public import MLC.MxTA

@[expose] public section

/-! # Compactness of the normalized quadratic-like maps of modulus `≥ μ`

* `sq_coef`: `φ'(0) = ψ'(0)²` for the Riemann maps of a normalized quadratic-like map;
* `box_of`: **a normalized quadratic-like map of modulus `≥ μ` has a restriction in one compact set `Box`** of [Jas26a, Section 8.1], with the same filled Julia set;
* `box_lim`: so a sequence of such maps has a limit, locally uniform on its source, and the classes converge. -/

open Set Filter Topology Metric Complex Function
open scoped Real

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.TnE MLC.Funnel

/-- `φ'(0) = ψ'(0)²` for a normalized map -/
lemma sq_coef {g ψ φ : ℂ → ℂ} (hg : Nrm g) (hψ : DifferentiableAt ℂ ψ 0) (h0 : ψ 0 = 0) (hφ : DifferentiableAt ℂ φ 0) (hφ0 : φ 0 = g 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), g (ψ t) = φ (t ^ 2)) : deriv φ 0 = deriv ψ 0 ^ 2 := by
  have h1 : Tendsto (fun t : ℂ => ψ t / t) (𝓝[≠] 0) (𝓝 (deriv ψ 0)) := by
    have := hψ.hasDerivAt.tendsto_slope
    refine this.congr fun t => ?_
    rw [slope_def_field, h0, sub_zero, sub_zero]
  have hsq : Tendsto (fun t : ℂ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℂ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using pow_ne_zero 2 ht
  have h2 : Tendsto (fun t : ℂ => (φ (t ^ 2) - φ 0) / t ^ 2) (𝓝[≠] 0) (𝓝 (deriv φ 0)) := by
    refine (hφ.hasDerivAt.tendsto_slope.comp hsq).congr fun t => ?_
    simp only [comp_apply]
    rw [slope_def_field, sub_zero]
  have hψt : Tendsto ψ (𝓝[≠] 0) (𝓝 0) := by
    have := hψ.continuousAt.tendsto; rw [h0] at this; exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨C, hC⟩ := hg.bound
  have h3 : Tendsto (fun t : ℂ => (φ (t ^ 2) - φ 0) / t ^ 2 - (ψ t / t) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have hb : Tendsto (fun t : ℂ => C * (‖ψ t / t‖ ^ 2 * ‖ψ t‖)) (𝓝[≠] 0) (𝓝 (C * (‖deriv ψ 0‖ ^ 2 * ‖(0 : ℂ)‖))) := ((h1.norm.pow 2).mul hψt.norm).const_mul C
    rw [norm_zero, mul_zero, mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [self_mem_nhdsWithin, hψt.eventually hC, h.filter_mono nhdsWithin_le_nhds] with t ht k1 k2
    have ht0 : t ≠ 0 := ht
    have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have e : (φ (t ^ 2) - φ 0) / t ^ 2 - (ψ t / t) ^ 2 = (g (ψ t) - g 0 - ψ t ^ 2) / t ^ 2 := by rw [k2, hφ0]; field_simp
    rw [e, norm_div, norm_pow, div_le_iff₀ (by positivity)]
    refine k1.trans_eq ?_
    rw [norm_pow, norm_div]; field_simp
  have h4 := h2.sub (h1.pow 2)
  exact sub_eq_zero.1 (tendsto_nhds_unique h4 h3)

/-- **normalized maps of modulus `≥ μ` have restrictions in one compact set, with the same filled Julia set** -/
theorem box_of {μ : ℝ} (hμ : 0 < μ) : ∃ B δ θ : ℝ, 0 < δ ∧ θ < 1 ∧ ∀ (g : ℂ → ℂ) (X Y : Set ℂ) (m : ℝ), QL g X Y → Nrm g → IsMod (Y \ closure X) m → μ ≤ m → 0 ∈ Kf g X →
    ∃ s ∈ Box B δ θ, src s ⊆ X ∧ tgt s ⊆ Y ∧ EqOn (G s) g (src s) ∧ Kf (G s) (src s) = Kf g X := by
  obtain ⟨R, ρ, ρ₂, hρ₂, H⟩ := Mx.nf hμ
  by_cases hex : ∃ q : ℂ → ℂ, Pair q R ρ
  swap
  · exact ⟨0, 1, 0, one_pos, one_pos, fun g X Y m hQ _ hm hμm h0 => by
      obtain ⟨ψ, φ, χ, q, W, X', S, -⟩ := H g X Y m hQ hm hμm h0
      exact (hex ⟨q, S.pair⟩).elim⟩
  obtain ⟨q₁, P₁⟩ := hex
  have hR := P₁.one_lt
  have hρ1 := P₁.lt_one
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (P₁.bd 0 (mem_ball_self (one_pos.trans hR)))
  -- the constants
  set r : ℝ := Real.sqrt ((1 + ρ) / 2) with hr
  have r2 : r ^ 2 = (1 + ρ) / 2 := Real.sq_sqrt (by linarith)
  have r0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have r1 : r < 1 := by nlinarith
  have r21 : r ^ 2 < 1 := by rw [r2]; linarith
  have r20 : 0 < r ^ 2 := by positivity
  have hρr : ρ < r ^ 2 := by rw [r2]; linarith
  set L : ℝ := 8 / (1 - ρ) ^ 3 with hL
  have hρ' : 0 < 1 - ρ := by linarith
  have L0 : 0 < L := by positivity
  set κ : ℝ := ρ₂ / 2 * (1 - 1 / R) ^ 2 with hκ
  have hR1 : 1 / R < 1 := (div_lt_one (by linarith)).2 hR
  have hR1' : 0 < 1 - 1 / R := by linarith
  have κ0 : 0 < κ := by positivity
  set b : ℝ := (L / κ) ^ 2 with hb
  have b0 : 0 < b := by positivity
  set B : ℝ := b * ρ / (1 - ρ) ^ 2 + b * r ^ 2 / (1 - r ^ 2) ^ 2 with hB
  have r2' : 0 < 1 - r ^ 2 := by linarith
  refine ⟨B, r / (2 * L), ρ / r ^ 2, by positivity, (div_lt_one r20).2 hρr, fun g X Y m hQ hg hm hμm h0 => ?_⟩
  obtain ⟨ψ, φ, χ, q, W, X', S, h0W, hXY, ⟨⟨w₁, u1, u2⟩, w₂, u3, u4⟩, hWX, hK⟩ := H g X Y m hQ hm hμm h0
  have b1 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hP := S.pair
  have hφd := S.tgt.diff
  have hφi := S.tgt.inj
  have hq0 : ‖q 0‖ ≤ ρ := hP.bd 0 (mem_ball_self (by linarith))
  have hq0' : q 0 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hq0.trans_lt hρ1)
  have hφq : φ (q 0) = 0 := by rw [S.φp b1, S.src.zero]
  have hqd : DifferentiableAt ℂ q 0 := hP.diff.differentiableAt (ball_mem_nhds 0 (by linarith))
  have hφ1 : DifferentiableAt ℂ φ (q 0) := hφd.differentiableAt (isOpen_ball.mem_nhds hq0')
  have hφ2 : DifferentiableAt ℂ φ 0 := hφd.differentiableAt (ball_mem_nhds 0 one_pos)
  have hψ1 : DifferentiableAt ℂ ψ 0 := S.src.diff.differentiableAt (ball_mem_nhds 0 one_pos)
  -- the derivatives
  have e1 : deriv ψ 0 = deriv φ (q 0) * deriv q 0 := by
    have := hφ1.hasDerivAt.comp (0 : ℂ) hqd.hasDerivAt
    refine (this.congr_of_eventuallyEq ?_).deriv
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (S.φp ht).symm
  have e2 : deriv φ 0 = deriv ψ 0 ^ 2 := by
    refine sq_coef hg hψ1 S.src.zero hφ2 S.tgt.zero ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using S.dyn t ht
  obtain ⟨d1, d2⟩ := MLC.Vertex.koebe_dist hφd hφi hρ1 hq0
  have q1 : ‖deriv q 0‖ ≤ 2 := by
    have := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 2) (hP.diff.mono (ball_subset_ball hR.le)) (fun t ht => ?_) one_pos
    · rwa [div_one] at this
    · rw [mem_closedBall, dist_eq_norm]
      have := norm_sub_le (q t) (q 0)
      have := hP.bd t (ball_subset_ball hR.le ht)
      linarith
  have q2 : κ ≤ ‖deriv q 0‖ := by
    have hgr : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖q w - q 0‖ ≤ ‖deriv q 0‖ / (1 - 1 / R) ^ 2 := fun w hw => by
      have e : 1 / R * R = 1 := by field_simp
      have := Delay.growth_R (by linarith) hP.diff hP.inj hR1 (z := w) (by rw [e]; exact hw)
      rwa [e, mul_one] at this
    have k1 := hgr w₁ u1
    have k2 := hgr w₂ u3
    rw [u4, zero_sub, norm_neg] at k2
    have k3 : ‖q w₁‖ ≤ ‖q w₁ - q 0‖ + ‖q 0‖ := by simpa using norm_add_le (q w₁ - q 0) (q 0)
    have k4 : ρ₂ / 2 ≤ ‖deriv q 0‖ / (1 - 1 / R) ^ 2 := by linarith
    rwa [le_div_iff₀ (by positivity)] at k4
  have hd0 : 0 < ‖deriv φ 0‖ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hφd hφi b1)
  have e3 : ‖deriv φ 0‖ = (‖deriv φ (q 0)‖ * ‖deriv q 0‖) ^ 2 := by rw [e2, norm_pow, e1, norm_mul]
  have hup : ‖deriv φ 0‖ ≤ b := by
    have k1 : ‖deriv φ 0‖ * κ / L ≤ ‖deriv φ (q 0)‖ * ‖deriv q 0‖ := by
      rw [div_le_iff₀ L0]
      calc ‖deriv φ 0‖ * κ ≤ L * ‖deriv φ (q 0)‖ * ‖deriv q 0‖ := mul_le_mul d2 q2 κ0.le (by positivity)
        _ = _ := by ring
    have k2 : (‖deriv φ 0‖ * κ / L) ^ 2 ≤ ‖deriv φ 0‖ := (pow_le_pow_left₀ (by positivity) k1 2).trans_eq e3.symm
    have k3 : ‖deriv φ 0‖ * (‖deriv φ 0‖ * (κ / L) ^ 2) ≤ ‖deriv φ 0‖ * 1 := by calc _ = (‖deriv φ 0‖ * κ / L) ^ 2 := by ring
      _ ≤ _ := by rw [mul_one]; exact k2
    have k4 := le_of_mul_le_mul_left k3 hd0
    rw [hb, ← inv_div κ L, inv_pow, ← one_div, le_div_iff₀ (by positivity)]; exact k4
  have hlo : 1 / (2 * L) ≤ ‖deriv ψ 0‖ := by
    have hψ0 : 0 < ‖deriv ψ 0‖ := by
      have : ‖deriv φ 0‖ = ‖deriv ψ 0‖ ^ 2 := by rw [e2, norm_pow]
      exact (norm_nonneg _).lt_of_ne fun h => by rw [← h] at this; rw [this] at hd0; norm_num at hd0
    have k1 : ‖deriv ψ 0‖ * 1 ≤ ‖deriv ψ 0‖ * (‖deriv ψ 0‖ * (2 * L)) := by
      calc ‖deriv ψ 0‖ * 1 = ‖deriv φ (q 0)‖ * ‖deriv q 0‖ := by rw [mul_one, e1, norm_mul]
        _ ≤ L * ‖deriv φ 0‖ * 2 := by gcongr
        _ = _ := by rw [e2, norm_pow]; ring
    rw [div_le_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left k1 hψ0
  -- the bound of the maps
  have hgr : ∀ (u : ℂ) (x : ℝ), x < 1 → ‖u‖ ≤ x → ‖φ u - φ 0‖ ≤ b * x / (1 - x) ^ 2 := fun u x hx hu => by
    have := Delay.growth_R one_pos hφd hφi hx (z := u) (by rwa [mul_one])
    rw [mul_one] at this
    refine this.trans ?_
    have : 0 ≤ x := (norm_nonneg _).trans hu
    gcongr
  have h00 : ‖φ 0‖ ≤ b * ρ / (1 - ρ) ^ 2 := by
    have := hgr (q 0) ρ hρ1 hq0
    rwa [hφq, zero_sub, norm_neg] at this
  have hφB : ∀ u : ℂ, ‖u‖ ≤ r ^ 2 → ‖φ u‖ ≤ B := fun u hu => by
    have k1 := hgr u _ r21 hu
    have k2 : ‖φ u‖ ≤ ‖φ u - φ 0‖ + ‖φ 0‖ := by simpa using norm_add_le (φ u - φ 0) (φ 0)
    rw [hB]; linarith
  have nr : ∀ t : ℂ, ‖(r : ℂ) * t‖ = r * ‖t‖ := fun t => by rw [norm_mul, norm_real, Real.norm_of_nonneg r0.le]
  have nr2 : ∀ t : ℂ, ‖(r : ℂ) ^ 2 * t‖ = r ^ 2 * ‖t‖ := fun t => by rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg r0.le]
  have rc : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have s1 : ∀ t ∈ ball (0 : ℂ) 1, (r : ℂ) * t ∈ ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff] at ht ⊢; rw [nr]; nlinarith [norm_nonneg t]
  have s2' : ∀ t ∈ ball (0 : ℂ) 1, ‖(r : ℂ) ^ 2 * t‖ ≤ r ^ 2 := fun t ht => by
    rw [mem_ball_zero_iff] at ht; rw [nr2]; exact mul_le_of_le_one_right r20.le ht.le
  have s2 : ∀ t ∈ ball (0 : ℂ) 1, (r : ℂ) ^ 2 * t ∈ ball (0 : ℂ) 1 := fun t ht => mem_ball_zero_iff.2 ((s2' t ht).trans_lt r21)
  have hqb : ∀ t ∈ ball (0 : ℂ) 1, ‖q (r * t)‖ ≤ ρ := fun t ht => hP.bd _ (ball_subset_ball hR.le (s1 t ht))
  have d1' : DifferentiableOn ℂ (fun t : ℂ => ψ (r * t)) (ball 0 1) := S.src.diff.comp (by fun_prop) s1
  have d2' : DifferentiableOn ℂ (fun t : ℂ => φ ((r : ℂ) ^ 2 * t)) (ball 0 1) := hφd.comp (by fun_prop) s2
  obtain ⟨a, ha, hae⟩ := exists_ev d1' (M := B) fun t ht => by
    rw [← S.φp (s1 t ht)]; exact hφB _ ((hqb t ht).trans hρr.le)
  obtain ⟨a', ha', hae'⟩ := exists_ev d2' (M := B) fun t ht => hφB _ (s2' t ht)
  have c1 : a 1 = r * deriv ψ 0 := by
    refine (ev_deriv ha).unique ?_
    have h1 : HasDerivAt (fun t : ℂ => (r : ℂ) * t) (r : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have h2 : HasDerivAt ψ (deriv ψ 0) ((r : ℂ) * 0) := by rw [mul_zero]; exact hψ1.hasDerivAt
    have := h2.comp (0 : ℂ) h1
    rw [mul_comm] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (hae t ht).symm
  have c2 : a' 1 = r ^ 2 * deriv φ 0 := by
    refine (ev_deriv ha').unique ?_
    have h1 : HasDerivAt (fun t : ℂ => (r : ℂ) ^ 2 * t) ((r : ℂ) ^ 2) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((r : ℂ) ^ 2)
    have h2 : HasDerivAt φ (deriv φ 0) ((r : ℂ) ^ 2 * 0) := by rw [mul_zero]; exact hφ2.hasDerivAt
    have := h2.comp (0 : ℂ) h1
    rw [mul_comm] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (hae' t ht).symm
  have hbox : ((a, a') : HC.Co) ∈ Box B (r / (2 * L)) (ρ / r ^ 2) := by
    refine ⟨fun n => ⟨ha n, ha' n⟩, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
    · have := hae 0 b1; rw [ev_zero, mul_zero, S.src.zero] at this; exact this.symm
    · simp only [c1, norm_mul, norm_real, Real.norm_of_nonneg r0.le]
      calc r / (2 * L) = r * (1 / (2 * L)) := by ring
        _ ≤ _ := by gcongr
    · simp only [c1, c2, e2]; ring
    · exact (show InjOn (fun t : ℂ => ψ (r * t)) (ball 0 1) from fun x hx y hy e => mul_left_cancel₀ rc (S.src.inj (s1 x hx) (s1 y hy) e)).congr hae
    · exact (show InjOn (fun t : ℂ => φ ((r : ℂ) ^ 2 * t)) (ball 0 1) from fun x hx y hy e => mul_left_cancel₀ (pow_ne_zero 2 rc) (hφi (s2 x hx) (s2 y hy) e)).congr hae'
    · have k0 : ‖q (r * t) / (r : ℂ) ^ 2‖ ≤ ρ / r ^ 2 := by
        rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg r0.le]; gcongr; exact hqb t ht
      refine ⟨q (r * t) / (r : ℂ) ^ 2, mem_closedBall_zero_iff.2 k0, ?_⟩
      rw [← hae t ht, ← hae' _ (mem_ball_zero_iff.2 (k0.trans_lt ((div_lt_one r20).2 hρr)))]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 rc), S.φp (s1 t ht)]
    · simp only; rw [← hae' t ht]; exact hφB _ (s2' t ht)
  have hsrc : ∀ z, z ∈ src (a, a') ↔ ∃ t ∈ ball (0 : ℂ) 1, ψ (r * t) = z := fun z =>
    ⟨fun ⟨t, ht, e⟩ => ⟨t, ht, (hae t ht).trans e⟩, fun ⟨t, ht, e⟩ => ⟨t, ht, (hae t ht).symm.trans e⟩⟩
  have hsW : src (a, a') ⊆ W := fun z hz => by
    obtain ⟨t, ht, rfl⟩ := (hsrc z).1 hz; exact S.mψ (s1 t ht)
  have hG : EqOn (G (a, a')) g (src (a, a')) := fun z hz => by
    obtain ⟨t, ht, rfl⟩ := (hsrc z).1 hz
    have k1 := G_ev hbox ht
    rw [← hae t ht] at k1
    rw [k1, S.dyn _ (s1 t ht), ← hae' _ (sq_mem_ball ht), mul_pow]
  refine ⟨(a, a'), hbox, hsW.trans hWX, ?_, hG, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [← hae' t ht]
    exact hXY (by rw [← S.tgt.image]; exact mem_image_of_mem φ (s2 t ht))
  · rw [Kf_congr hG, hK]
    refine Subset.antisymm (fun z hz n => hsW (hz n)) fun z hz n => ?_
    have k1 : g^[n] z ∈ Kf g W := fun k => by rw [← iterate_add_apply]; exact hz _
    obtain ⟨t, ht, e⟩ := S.kf.2 k1
    have ht' : ‖t‖ ^ 2 < r ^ 2 := by rw [r2]; exact ht
    have ht2 : ‖t‖ < r := lt_of_pow_lt_pow_left₀ 2 r0.le ht'
    refine (hsrc _).2 ⟨t / r, ?_, by rw [mul_div_cancel₀ _ rc]; exact e⟩
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg r0.le]; exact (div_lt_one r0).2 ht2

/-- **a sequence of normalized maps of modulus `≥ μ` with classes has a limit**, locally uniform on its source, with the limit class -/
theorem box_lim {μ : ℝ} (hμ : 0 < μ) {g : ℕ → ℂ → ℂ} {X Y : ℕ → Set ℂ} {y : ℕ → M} (hQ : ∀ n, QL (g n) (X n) (Y n)) (hg : ∀ n, Nrm (g n))
    (hm : ∀ n, ∃ m, μ ≤ m ∧ IsMod (Y n \ closure (X n)) m) (hy : ∀ n, Cls (y n) (g n) (X n)) :
    ∃ (φ : ℕ → ℕ) (y₀ : M) (g₀ : ℂ → ℂ) (X₀ Y₀ : Set ℂ), StrictMono φ ∧ Tendsto (y ∘ φ) atTop (𝓝 y₀) ∧ QL g₀ X₀ Y₀ ∧ Nrm g₀ ∧ Cls y₀ g₀ X₀ ∧
      ∀ C : Set ℂ, IsCompact C → C ⊆ X₀ → (∀ᶠ n in atTop, C ⊆ X (φ n)) ∧ TendstoUniformlyOn (fun n => g (φ n)) g₀ atTop C := by
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := box_of hμ
  have h1 : ∀ n, ∃ s ∈ Box B δ θ, src s ⊆ X n ∧ EqOn (G s) (g n) (src s) ∧ Kf (G s) (src s) = Kf (g n) (X n) := fun n => by
    obtain ⟨m, hm1, hm2⟩ := hm n
    obtain ⟨s, k1, k2, -, k3, k4⟩ := H (g n) (X n) (Y n) m (hQ n) (hg n) hm2 hm1 (hy n).1
    exact ⟨s, k1, k2, k3, k4⟩
  choose S hS hSX hSg hSK using h1
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨s, y₀⟩, ⟨hs, -⟩, φ, hφ, hl⟩ := ((box_compact (M := B) hδ hθ).prod (isCompact_univ (X := M))).tendsto_subseq (x := fun n => (S n, y n)) fun n => ⟨hS n, mem_univ _⟩
  have l1 : Tendsto (S ∘ φ) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (y ∘ φ) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hl
  have hc : ∀ n, Cls (y n) (G (S n)) (src (S n)) := fun n =>
    (hy n).transfer (hSK n) (isOpen_unif (unif_src (hS n))) (by rw [← hSK n]; exact Kf_subset) (hSg n).symm
  have hsl : Tendsto (S ∘ φ) atTop (𝓝[Box B δ θ] s) := tendsto_nhdsWithin_iff.2 ⟨l1, .of_forall fun n => hS _⟩
  refine ⟨φ, y₀, G s, src s, tgt s, hφ, l2, ql_G hθ hs, nrm_G hδ hs, limclass TnE.lyu413 hδ hθ (fun n => hS (φ n)) hs l1 l2 fun n => hc _, fun C hC hCs => ⟨?_, ?_⟩⟩
  · exact (hsl.eventually (near_compact hδ hs hC hCs one_pos)).mono fun n h => h.1.trans (hSX _)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hsl.eventually (near_compact hδ hs hC hCs hε)] with n hn z hz
    rw [dist_comm, dist_eq_norm, ← hSg _ (hn.1 hz)]; exact hn.2 z hz

end MLC.Ar

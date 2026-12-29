module

public import MLC.WdJ

@[expose] public section

/-! # A straightening with constants that depend on the modulus only

Step (T) of `notes-review/DL-mixed-short.md`, section 1, first part. Let `g : X → Y` be quadratic-like with connected filled Julia set and `mod (Y ∖ X) ≥ μ`.
* `nf`: **a restriction of `g` is given by a pair `q` on `|w| < R` with `|q| ≤ ρ`, and `q` stays away from the constants**; `R`, `ρ` and the distance depend on `μ` only;
* `uni_pair`: such pairs have straightenings with one dilatation and one `δ` (Montel, Hurwitz and `Wd.stn_near`);
* `cpy_unif`: so a renormalization with modulus `≥ μ` is a copy `Wd.Cpy` of its straightening with constants that depend on `μ` only. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Mx
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.TnE MLC.Wd MLC.HC NoWanderingDomains
open MLC.Tun (Po Co Tuned Kn q4)

/-! ## 1. The normal form -/

/-- a connected set in the unit disk that contains `0` and has a thick collar is in a smaller disk -/
lemma in_ball {A : Set ℂ} {m : ℝ} (hA : A ⊆ ball 0 1) (hAc : IsCompact A) (hc : IsConnected A) (h0 : (0 : ℂ) ∈ A) (h : IsMod (ball 0 1 \ A) m) {a : ℂ} (ha : a ∈ A) : ‖a‖ * (1 + 1 / 2 * Real.exp (-(2 * π / m))) ≤ 1 := by
  have hm := h.1
  have h1 := modGE_of_isMod isOpen_ball isBounded_ball hA hAc hc h
  by_cases ha0 : a = 0
  · rw [ha0, norm_zero, zero_mul]; exact zero_le_one
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hn1 : ‖a‖ < 1 := mem_ball_zero_iff.1 (hA ha)
  set y : ℂ := ((1 / ‖a‖ : ℝ) : ℂ) * a with hy
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp
  have h2 := circle_estimate isBounded_ball hA hc.isPreconnected hm h1 ha (y := y) (by rw [mem_ball_zero_iff, hy1]; exact lt_irrefl _)
  have h3 : ‖y - a‖ = 1 - ‖a‖ := by
    have e : y - a = ((1 / ‖a‖ - 1 : ℝ) : ℂ) * a := by rw [hy]; push_cast; ring
    have h4 : 1 ≤ 1 / ‖a‖ := (one_le_div hn).2 hn1.le
    rw [e, norm_mul, norm_real, Real.norm_of_nonneg (by linarith)]; field_simp
  have h4 : ‖a‖ ≤ diam A := by have := dist_le_diam_of_mem hAc.isBounded ha h0; rwa [dist_zero_right] at this
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 / 2 * Real.exp (-(2 * π / m)) by positivity)
  linarith

/-- the scale: an injective map `p` with `|p| ≤ e^8` on the unit disk has, after the change of scale by some `T ≤ e²`, the maximum `e⁴` on the closed unit disk, and is `≤ e⁴ r²` on `|w| ≤ r`, `1 ≤ r < 1 / T` -/
lemma scale {p : ℂ → ℂ} (hd : DifferentiableOn ℂ p (ball 0 1)) (hi : InjOn p (ball 0 1)) {e : ℝ} (e0 : 0 < e) (e1 : e < 1) (hb : ∀ w ∈ ball (0 : ℂ) 1, ‖p w‖ ≤ e ^ 8) :
    ∃ T, 0 < T ∧ T ≤ e ^ 2 ∧ (∃ w : ℂ, ‖w‖ ≤ T ∧ e ^ 4 * T ^ 2 ≤ ‖p w‖) ∧ ∀ T', T ≤ T' → T' < 1 → ∀ w : ℂ, ‖w‖ ≤ T' → ‖p w‖ ≤ e ^ 4 * T' ^ 2 := by
  have ht : e ^ 2 < 1 := pow_lt_one₀ e0.le e1 two_ne_zero
  have hsub : closedBall (0 : ℂ) (e ^ 2) ⊆ ball 0 1 := closedBall_subset_ball ht
  have hpc : ContinuousOn (fun x : ℝ × ℂ => ‖p x.2‖) (Icc 0 (e ^ 2) ×ˢ closedBall (0 : ℂ) (e ^ 2)) := ((hd.continuousOn.mono hsub).comp continuousOn_snd fun (x : ℝ × ℂ) (hx : x ∈ Icc 0 (e ^ 2) ×ˢ closedBall (0 : ℂ) (e ^ 2)) => hx.2).norm
  -- the largest scale at which the maximum is reached
  set S : Set (ℝ × ℂ) := (Icc 0 (e ^ 2) ×ˢ closedBall (0 : ℂ) (e ^ 2)) ∩ ({x | ‖x.2‖ ≤ x.1} ∩ {x | x ∈ Icc 0 (e ^ 2) ×ˢ closedBall (0 : ℂ) (e ^ 2) → e ^ 4 * x.1 ^ 2 ≤ ‖p x.2‖}) with hS
  have hSc : IsCompact S := by
    have k : IsCompact (Icc 0 (e ^ 2) ×ˢ closedBall (0 : ℂ) (e ^ 2)) := isCompact_Icc.prod (isCompact_closedBall _ _)
    have c1 : IsClosed ((Icc 0 (e ^ 2) ×ˢ closedBall (0 : ℂ) (e ^ 2)) ∩ {x : ℝ × ℂ | e ^ 4 * x.1 ^ 2 ≤ ‖p x.2‖}) := by
      have := (hpc.sub (f := fun x : ℝ × ℂ => ‖p x.2‖) (g := fun x : ℝ × ℂ => e ^ 4 * x.1 ^ 2) (by fun_prop)).preimage_isClosed_of_isClosed k.isClosed (isClosed_Ici (a := (0 : ℝ)))
      convert this using 2
      ext x; simp
    refine k.of_isClosed_subset ?_ inter_subset_left
    have e2 : S = ((Icc 0 (e ^ 2) ×ˢ closedBall (0 : ℂ) (e ^ 2)) ∩ {x : ℝ × ℂ | e ^ 4 * x.1 ^ 2 ≤ ‖p x.2‖}) ∩ {x | ‖x.2‖ ≤ x.1} := by
      ext x; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h3 h1⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨h1, h2, fun _ => h3⟩
    rw [e2]; exact c1.inter (isClosed_le (by fun_prop) (by fun_prop))
  have mS : ∀ {T : ℝ} {w : ℂ}, 0 ≤ T → T ≤ e ^ 2 → ‖w‖ ≤ T → e ^ 4 * T ^ 2 ≤ ‖p w‖ → (T, w) ∈ S := fun {T w} a1 a2 a3 a4 => ⟨⟨⟨a1, a2⟩, mem_closedBall_zero_iff.2 (a3.trans a2)⟩, a3, fun _ => a4⟩
  obtain ⟨⟨T, w₀⟩, hT, hmax⟩ := hSc.exists_isMaxOn ⟨(0, 0), mS le_rfl (by positivity) (by simp) (by simp)⟩ (f := Prod.fst) continuousOn_fst
  have hT1 : 0 ≤ T := hT.1.1.1
  have hT2 : T ≤ e ^ 2 := hT.1.1.2
  -- above this scale
  have key : ∀ T', T < T' → T' < 1 → ∀ w : ℂ, ‖w‖ ≤ T' → ‖p w‖ ≤ e ^ 4 * T' ^ 2 := fun T' a1 a2 w hw => by
    rcases le_or_gt T' (e ^ 2) with a3 | a3
    · by_contra! h
      exact absurd (hmax (mS (hT1.trans a1.le) a3 hw h.le)) (not_le.2 a1)
    · refine (hb w (mem_ball_zero_iff.2 (hw.trans_lt a2))).trans ?_
      have : (e ^ 2) ^ 2 ≤ T' ^ 2 := pow_le_pow_left₀ (by positivity) a3.le 2
      calc e ^ 8 = e ^ 4 * (e ^ 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hT0 : 0 < T := by
    refine hT1.lt_of_ne fun h0 => ?_
    -- otherwise `|p w| ≤ e⁴ |w|²`, and `p` is not injective at `0`
    have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ‖p w‖ ≤ e ^ 4 * ‖w‖ ^ 2 := fun w hw hw1 => key ‖w‖ (h0 ▸ norm_pos_iff.2 hw) hw1 w le_rfl
    have hdp := (hd.differentiableAt (isOpen_ball.mem_nhds b0))
    have hz : p 0 = 0 := by
      have l1 : Tendsto (fun w => ‖p w‖) (𝓝[≠] 0) (𝓝 ‖p 0‖) := (hdp.continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
      have l2 : Tendsto (fun w : ℂ => e ^ 4 * ‖w‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        have : Tendsto (fun w : ℂ => e ^ 4 * ‖w‖ ^ 2) (𝓝 0) (𝓝 (e ^ 4 * ‖(0 : ℂ)‖ ^ 2)) := (by fun_prop : Continuous fun w : ℂ => e ^ 4 * ‖w‖ ^ 2).tendsto 0
        rw [norm_zero, zero_pow two_ne_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have : ‖p 0‖ ≤ 0 := le_of_tendsto_of_tendsto l1 l2 (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds b0)] with w a1 a2 using h1 w a1 (mem_ball_zero_iff.1 a2))
      exact norm_le_zero_iff.1 this
    refine Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi b0 (HasDerivAt.deriv ?_)
    rw [hasDerivAt_iff_isLittleO, hz]
    simp only [sub_zero, smul_zero]
    have h2 : p =O[𝓝 0] fun w : ℂ => w ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (e ^ 4) ?_
      filter_upwards [isOpen_ball.mem_nhds b0] with w hw
      by_cases hw0 : w = 0
      · rw [hw0, hz]; simp
      · rw [norm_pow]; exact h1 w hw0 (mem_ball_zero_iff.1 hw)
    exact h2.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  refine ⟨T, hT0, hT2, ⟨w₀, hT.2.1, hT.2.2 hT.1⟩, fun T' a1 a2 w hw => ?_⟩
  rcases a1.eq_or_lt with rfl | a1
  · -- by continuity in the scale
    have l : Tendsto (fun s : ℝ => e ^ 4 * s ^ 2) (𝓝[>] T) (𝓝 (e ^ 4 * T ^ 2)) := ((by fun_prop : Continuous fun s : ℝ => e ^ 4 * s ^ 2).tendsto T).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto l ?_
    filter_upwards [Ioo_mem_nhdsGT a2] with s hs using key s hs.1 hs.2 w (hw.trans hs.1.le)
  · exact key T' a1 a2 w hw

/-- **the normal form of a quadratic-like map with modulus `≥ μ`** -/
theorem nf {μ : ℝ} (hμ : 0 < μ) : ∃ R ρ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ (g : ℂ → ℂ) (X Y : Set ℂ) (m : ℝ), QL g X Y → IsMod (Y \ closure X) m → μ ≤ m → 0 ∈ Kf g X →
    ∃ (ψ φ χ q : ℂ → ℂ) (W X' : Set ℂ), TnE.Co g ψ φ χ q W X' R ρ ∧ 0 ∈ Kf g W ∧ X' ⊆ Y ∧ ((∃ w : ℂ, ‖w‖ ≤ 1 ∧ ρ₂ ≤ ‖q w‖) ∧ ∃ w : ℂ, ‖w‖ ≤ 1 ∧ q w = 0) ∧ W ⊆ X ∧ Kf g X = Kf g W := by
  -- the constants
  set ε : ℝ := 1 / 2 * Real.exp (-(2 * π / μ)) with hε
  have ε0 : 0 < ε := by positivity
  set e : ℝ := (1 / (1 + ε)) ^ (1 / 8 : ℝ) with he
  have q0 : 0 < 1 / (1 + ε) := by positivity
  have q1 : 1 / (1 + ε) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have e0 : 0 < e := Real.rpow_pos_of_pos q0 _
  have e1 : e < 1 := Real.rpow_lt_one q0.le q1 (by norm_num)
  have e8 : e ^ 8 = 1 / (1 + ε) := by rw [he, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]; norm_num
  refine ⟨1 / e, e ^ 2, e ^ 4, by positivity, fun g X Y m hQ hm hμm h0 => ?_⟩
  have hXo := hQ.isOpen
  have hXY := hQ.subset
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, hcX, hcXY⟩ := id hQ
  obtain ⟨χ, hχ, hχm, hl, hr⟩ := h2.exists_inv
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ : MapsTo ψ (ball 0 1) X := fun t ht => h1.image ▸ mem_image_of_mem ψ ht
  have hφ : MapsTo φ (ball 0 1) Y := fun t ht => h2.image ▸ mem_image_of_mem φ ht
  have hχi : InjOn χ Y := fun x hx y hy exy => by rw [← hr x hx, exy, hr y hy]
  have hg0 : g 0 ∈ X := by simpa using h0 1
  have hχ0 : χ (g 0) = 0 := by rw [← h2.zero, hl 0 b0]
  -- the pair in the unit disk
  set p : ℂ → ℂ := fun t => χ (ψ t) with hp
  have pd : DifferentiableOn ℂ p (ball 0 1) := hχ.comp h1.diff fun t ht => hXY (hψ ht)
  have pi : InjOn p (ball 0 1) := fun x hx y hy exy => h1.inj hx hy (hχi (hXY (hψ hx)) (hXY (hψ hy)) exy)
  have pb : ∀ t ∈ ball (0 : ℂ) 1, ‖p t‖ ≤ e ^ 8 := fun t ht => by
    have hA : IsMod (ball 0 1 \ χ '' closure X) m := by
      obtain ⟨m0, E, hE, hon⟩ := hm
      refine ⟨m0, fun z => χ (E z), ⟨hχ.comp hE.diff fun z hz => (hE.maps hz).1, fun z hz => by rw [hE.period z hz], fun z hz w hw ezw => hE.inj z hz w hw (hχi (hE.maps hz).1 (hE.maps hw).1 ezw), fun z hz => ⟨hχm (hE.maps hz).1, ?_⟩⟩, ?_⟩
      · rintro ⟨x, hx, exz⟩
        exact (hE.maps hz).2 (hχi (hcXY hx) (hE.maps hz).1 exz ▸ hx)
      · rw [← image_image χ E, hon, hχi.image_sdiff_subset hcXY]
        congr 1
        exact Subset.antisymm hχm.image_subset fun u hu => ⟨φ u, hφ hu, hl u hu⟩
    have h4 := in_ball (hχm.image_subset.trans' (image_mono hcXY)) (hcX.image_of_continuousOn (hχ.continuousOn.mono hcXY))
      (IsConnected.image ⟨⟨_, subset_closure hg0⟩, (h1.image ▸ (convex_ball (0 : ℂ) 1).isPreconnected.image ψ h1.diff.continuousOn).closure⟩ χ (hχ.continuousOn.mono hcXY)) ⟨g 0, subset_closure hg0, hχ0⟩ hA (mem_image_of_mem χ (subset_closure (hψ ht)))
    have h5 : Real.exp (-(2 * π / μ)) ≤ Real.exp (-(2 * π / m)) := Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_left (by positivity) hμ hμm))
    rw [e8, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h4
    rw [hε]; linarith
  obtain ⟨T, T0, T1, ⟨w₀, w1, w2⟩, hT⟩ := scale pd pi e0 e1 pb
  have e2 : e ^ 2 < 1 := pow_lt_one₀ e0.le e1 two_ne_zero
  have e3 : e ^ 2 < e := by nlinarith
  have T1' : T < 1 := T1.trans_lt e2
  -- the filled Julia set is inside
  have hK : ∀ t : ℂ, ‖t‖ < 1 → ψ t ∈ Kf g X → ‖t‖ < T := by
    have step : ∀ t : ℂ, ‖t‖ < 1 → ψ t ∈ Kf g X → T ≤ ‖t‖ → ∃ t' : ℂ, ‖t'‖ < 1 ∧ ψ t' ∈ Kf g X ∧ ‖t‖ ≤ e ^ 2 * ‖t'‖ := fun t ht hK hTt => by
      have hgK : g (ψ t) ∈ Kf g X := HC.Kf_maps hK
      obtain ⟨t', ht', et⟩ : g (ψ t) ∈ ψ '' ball 0 1 := by rw [h1.image]; exact hgK 0
      have ht1 := mem_ball_zero_iff.1 ht'
      have hpt : p t' = t ^ 2 := by
        rw [hp]; simp only; rw [et, h3 t (mem_ball_zero_iff.2 ht), hl _ (HC.sq_mem_ball (mem_ball_zero_iff.2 ht))]
      refine ⟨t', ht1, et ▸ hgK, ?_⟩
      have h4 := hT (max T ‖t'‖) (le_max_left _ _) (max_lt T1' ht1) t' (le_max_right _ _)
      rw [hpt, norm_pow] at h4
      have h5 : ‖t‖ ≤ e ^ 2 * max T ‖t'‖ := by
        refine le_of_sq_le_sq ?_ (by positivity)
        calc ‖t‖ ^ 2 ≤ e ^ 4 * max T ‖t'‖ ^ 2 := h4
          _ = _ := by ring
      rcases le_total T ‖t'‖ with h6 | h6
      · rwa [max_eq_right h6] at h5
      · rw [max_eq_left h6] at h5; nlinarith
    intro t ht hKt
    by_contra! hTt
    have hn : ∀ n : ℕ, ∃ t' : ℂ, ‖t'‖ < 1 ∧ ψ t' ∈ Kf g X ∧ ‖t‖ ≤ (e ^ 2) ^ n * ‖t'‖ := fun n => by
      induction n with
      | zero => exact ⟨t, ht, hKt, by simp⟩
      | succ n ih =>
        obtain ⟨t', a1, a2, a3⟩ := ih
        have a4 : ‖t‖ ≤ ‖t'‖ := a3.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) e2.le))
        obtain ⟨t'', b1, b2, b3⟩ := step t' a1 a2 (hTt.trans a4)
        refine ⟨t'', b1, b2, a3.trans ?_⟩
        rw [pow_succ (e ^ 2) n, mul_assoc ((e ^ 2) ^ n)]; exact mul_le_mul_of_nonneg_left b3 (by positivity)
    obtain ⟨n, hn1⟩ := exists_pow_lt_of_lt_one (T0.trans_le hTt) e2
    obtain ⟨t', a1, -, a3⟩ := hn n
    have : (e ^ 2) ^ n * ‖t'‖ ≤ (e ^ 2) ^ n := mul_le_of_le_one_right (by positivity) a1.le
    linarith
  -- the change of scale
  have Tc : (T : ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  have T2c : (T : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 Tc
  have nT : ∀ w : ℂ, ‖(T : ℂ) * w‖ = T * ‖w‖ := fun w => by rw [norm_mul, norm_real, Real.norm_of_nonneg T0.le]
  have nT2 : ∀ w : ℂ, ‖(T : ℂ) ^ 2 * w‖ = T ^ 2 * ‖w‖ := fun w => by rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg T0.le]
  have T21 : T ^ 2 < 1 := pow_lt_one₀ T0.le T1' two_ne_zero
  have sR : ∀ w ∈ ball (0 : ℂ) (1 / e), (T : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [nT]
    calc T * ‖w‖ ≤ e ^ 2 * ‖w‖ := by gcongr
      _ < e ^ 2 * (1 / e) := by gcongr
      _ = e := by field_simp
      _ < 1 := e1
  have s1 : ∀ w ∈ ball (0 : ℂ) 1, (T : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [nT]; nlinarith [norm_nonneg w]
  have s2 : ∀ w ∈ ball (0 : ℂ) 1, (T : ℂ) ^ 2 * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢; rw [nT2]; nlinarith [norm_nonneg w, sq_nonneg T]
  have hR : 1 < 1 / e := (one_lt_div e0).2 e1
  have Pq : Pair (fun w => p (T * w) / (T : ℂ) ^ 2) (1 / e) (e ^ 2) := by
    refine ⟨hR, e2, (pd.comp (by fun_prop) sR).div_const _, fun x hx y hy exy => ?_, fun w hw => ?_⟩
    · exact mul_left_cancel₀ Tc (pi (sR x hx) (sR y hy) ((div_left_inj₀ T2c).1 exy))
    · have hw' := mem_ball_zero_iff.1 hw
      have hmx : max 1 ‖w‖ < 1 / e := max_lt hR hw'
      have hm0 : 0 < max 1 ‖w‖ := one_pos.trans_le (le_max_left _ _)
      have h4 := hT (T * max 1 ‖w‖) (le_mul_of_one_le_right T0.le (le_max_left _ _)) (by
        calc T * max 1 ‖w‖ ≤ e ^ 2 * max 1 ‖w‖ := by gcongr
          _ < e ^ 2 * (1 / e) := by gcongr
          _ = e := by field_simp
          _ < 1 := e1) (T * w) (by rw [nT]; gcongr; exact le_max_right _ _)
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg T0.le, div_le_iff₀ (by positivity)]
      refine h4.trans ?_
      have h5 : e * max 1 ‖w‖ ≤ 1 := by rw [lt_div_iff₀ e0] at hmx; linarith
      have h6 : (e * max 1 ‖w‖) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h5
      calc e ^ 4 * (T * max 1 ‖w‖) ^ 2 = e ^ 2 * T ^ 2 * (e * max 1 ‖w‖) ^ 2 := by ring
        _ ≤ e ^ 2 * T ^ 2 * 1 := by gcongr
        _ = _ := mul_one _
  set W : Set ℂ := (fun w => ψ (T * w)) '' ball 0 1 with hW
  set X' : Set ℂ := (fun w => φ (T ^ 2 * w)) '' ball 0 1 with hX'
  have uW : Unif (fun w => ψ (T * w)) W 0 := ⟨h1.diff.comp (by fun_prop) s1, fun x hx y hy exy => mul_left_cancel₀ Tc (h1.inj (s1 x hx) (s1 y hy) exy), rfl, by simp only [mul_zero]; exact h1.zero⟩
  have uX : Unif (fun w => φ (T ^ 2 * w)) X' (g 0) := ⟨h2.diff.comp (by fun_prop) s2, fun x hx y hy exy => mul_left_cancel₀ T2c (h2.inj (s2 x hx) (s2 y hy) exy), rfl, by simp only [mul_zero]; exact h2.zero⟩
  have hX'Y : X' ⊆ Y := by rintro _ ⟨w, hw, rfl⟩; exact hφ (s2 w hw)
  have hWq : ∀ w ∈ ball (0 : ℂ) 1, ψ (T * w) = φ (T ^ 2 * (p (T * w) / (T : ℂ) ^ 2)) := fun w hw => by
    rw [mul_div_cancel₀ _ T2c]; exact (hr _ (hXY (hψ (s1 w hw)))).symm
  have dyn : ∀ t ∈ ball (0 : ℂ) 1, g (ψ (T * t)) = φ (T ^ 2 * t ^ 2) := fun t ht => by rw [h3 _ (s1 t ht), mul_pow]
  have hcW : closure W ⊆ (fun w => φ (T ^ 2 * w)) '' closedBall 0 (e ^ 2) := by
    have hbs : closedBall (0 : ℂ) (e ^ 2) ⊆ ball 0 1 := closedBall_subset_ball e2
    refine closure_minimal ?_ ((isCompact_closedBall _ _).image_of_continuousOn (uX.diff.continuousOn.mono hbs)).isClosed
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨_, mem_closedBall_zero_iff.2 (Pq.bd w (ball_subset_ball hR.le hw)), (hWq w hw).symm⟩
  have hbs : closedBall (0 : ℂ) (e ^ 2) ⊆ ball 0 1 := closedBall_subset_ball e2
  have kW : IsCompact (closure W) := ((isCompact_closedBall _ _).image_of_continuousOn (uX.diff.continuousOn.mono hbs)).of_isClosed_subset isClosed_closure hcW
  have hχ2 : ∀ w ∈ ball (0 : ℂ) 1, χ (φ (T ^ 2 * w)) / (T : ℂ) ^ 2 = w := fun w hw => by rw [hl _ (s2 w hw), mul_div_cancel_left₀ _ T2c]
  have hWX : W ⊆ X := by rintro _ ⟨w, hw, rfl⟩; exact hψ (s1 w hw)
  have hKW : ∀ z ∈ Kf g X, z ∈ W := fun z hz => by
    obtain ⟨t, ht, rfl⟩ : z ∈ ψ '' ball 0 1 := by rw [h1.image]; exact hz 0
    have h4 := hK t (mem_ball_zero_iff.1 ht) hz
    refine ⟨t / T, ?_, by simp only; rw [mul_div_cancel₀ _ Tc]⟩
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg T0.le, div_lt_one T0]; exact h4
  have hKi : ∀ n, ∀ z ∈ Kf g X, g^[n] z ∈ Kf g X := fun n z hz k => by rw [← iterate_add_apply]; exact hz _
  refine ⟨fun w => ψ (T * w), fun w => φ (T ^ 2 * w), fun z => χ z / (T : ℂ) ^ 2, fun w => p (T * w) / (T : ℂ) ^ 2, W, X',
    ⟨⟨⟨_, _, uW, uX, dyn⟩, kW, hcW.trans (image_mono hbs)⟩, uW, uX, dyn, (hχ.mono hX'Y).div_const _, ?_, hχ2, ?_, fun w _ => rfl, Pq⟩, fun n => ?_, hX'Y, ⟨⟨w₀ / T, ?_, ?_⟩, ?_⟩, hWX, Subset.antisymm (fun z hz n => hKW _ (hKi n z hz)) fun z hz n => hWX (hz n)⟩
  · rintro _ ⟨w, hw, rfl⟩; simp only; rw [hχ2 w hw]; exact hw
  · rintro _ ⟨w, hw, rfl⟩; simp only; rw [hχ2 w hw]
  · obtain ⟨t, ht, et⟩ : g^[n] 0 ∈ ψ '' ball 0 1 := by rw [h1.image]; exact h0 n
    have h4 := hK t (mem_ball_zero_iff.1 ht) (by rw [et]; intro k; rw [← iterate_add_apply]; exact h0 _)
    refine ⟨t / T, ?_, by simp only; rw [mul_div_cancel₀ _ Tc, et]⟩
    rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg T0.le, div_lt_one T0]; exact h4
  · rw [norm_div, norm_real, Real.norm_of_nonneg T0.le, div_le_one T0]; exact w1
  · simp only
    rw [mul_div_cancel₀ _ Tc, norm_div, norm_pow, norm_real, Real.norm_of_nonneg T0.le, le_div_iff₀ (by positivity)]; exact w2
  · obtain ⟨t, ht, et⟩ : g 0 ∈ ψ '' ball 0 1 := by rw [h1.image]; exact hg0
    have h4 := hK t (mem_ball_zero_iff.1 ht) (by rw [et]; intro k; rw [← iterate_succ_apply]; exact h0 _)
    refine ⟨t / T, ?_, ?_⟩
    · rw [norm_div, norm_real, Real.norm_of_nonneg T0.le, div_le_one T0]; exact h4.le
    · simp only
      rw [mul_div_cancel₀ _ Tc, hp]; simp only; rw [et, hχ0, zero_div]

/-! ## 2. One straightening constant -/

/-- **pairs that stay away from the constants have straightenings with one `K` and one `δ`** -/
theorem uni_pair (R ρ : ℝ) {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) : ∃ K δ : ℝ, 0 < δ ∧ ∀ q : ℂ → ℂ, Pair q R ρ → (∃ w : ℂ, ‖w‖ ≤ 1 ∧ ρ₂ ≤ ‖q w‖) → (∃ w : ℂ, ‖w‖ ≤ 1 ∧ q w = 0) → q 0 ∈ Kp q → ∃ h y, Stn q ρ K δ h y := by
  by_contra! hcon
  have hex := fun k : ℕ => hcon k (1 / (k + 1)) (by positivity)
  choose q hq hw hz h0 hno using hex
  choose w w1 w2 using hw
  choose z z1 z2 using hz
  have hR := (hq 0).one_lt
  -- a limit pair
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨p, pd, plim⟩ := Ident.montel (𝒰 := 𝒰) (U := ball (0 : ℂ) R) isOpen_ball (F := q) fun x hx => by
    obtain ⟨r, r0, hr⟩ := isOpen_iff.1 isOpen_ball x hx
    exact ⟨r, r0, ρ, .of_forall fun j => ⟨(hq j).diff.mono hr, fun u hu => (hq j).bd u (hr hu)⟩⟩
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hpt : ∀ x ∈ ball (0 : ℂ) R, Tendsto (fun k => q k x) 𝒰 (𝓝 (p x)) := fun x hx => plim.tendsto_at hx
  have hbd : ∀ x ∈ ball (0 : ℂ) R, ‖p x‖ ≤ ρ := fun x hx => le_of_tendsto (hpt x hx).norm (.of_forall fun k => (hq k).bd x hx)
  have hlim : ∀ v : ℕ → ℂ, (∀ k, ‖v k‖ ≤ 1) → ∃ x ∈ ball (0 : ℂ) R, Tendsto (fun k => q k (v k)) 𝒰 (𝓝 (p x)) := fun v hv => by
    obtain ⟨x, hx, hvx⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (𝒰.map v) (le_principal_iff.2 (Ultrafilter.mem_map.2 (Filter.univ_mem' fun k => mem_closedBall_zero_iff.2 (hv k))))
    have hvx' : Tendsto v 𝒰 (𝓝 x) := hvx
    refine ⟨x, hsub hx, plim.tendsto_comp (pd.continuousOn x (hsub hx)) (hsub hx) (tendsto_nhdsWithin_iff.2 ⟨hvx', .of_forall fun k => hsub (mem_closedBall_zero_iff.2 (hv k))⟩)⟩
  obtain ⟨x₁, hx₁, l1⟩ := hlim w w1
  obtain ⟨x₂, hx₂, l2⟩ := hlim z z1
  have p1 : ρ₂ ≤ ‖p x₁‖ := ge_of_tendsto l1.norm (.of_forall w2)
  have p2 : p x₂ = 0 := tendsto_nhds_unique l2 (by simp only [z2]; exact tendsto_const_nhds)
  have pinj : InjOn p (ball 0 R) := fun a ha b hb eab => by
    by_contra hab
    have hUo : IsOpen (ball (0 : ℂ) R \ {b}) := isOpen_ball.sdiff isClosed_singleton
    have hUc : IsPreconnected (ball (0 : ℂ) R \ {b}) := Surf.isPreconnected_sdiff_point isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected b
    rcases Ident.hurwitz_ne (l := (𝒰 : Filter ℕ)) hUo hUc (plim.mono sdiff_subset) (pd.mono sdiff_subset) (hpt b hb) (fun x hx => by
      obtain ⟨r, r0, hr⟩ := isOpen_iff.1 hUo x hx
      exact ⟨r, r0, .of_forall fun j => ⟨(hq j).diff.mono (hr.trans sdiff_subset), fun u hu e => (hr hu).2 ((hq j).inj (hr hu).1 hb e)⟩⟩) with h | h
    · exact h a ⟨ha, hab⟩ eab
    · have hall : ∀ x ∈ ball (0 : ℂ) R, p x = p b := fun x hx => by
        by_cases hxb : x = b
        · rw [hxb]
        · exact h x ⟨hx, hxb⟩
      rw [hall x₁ hx₁, ← hall x₂ hx₂, p2, norm_zero] at p1; linarith
  have Pp : Pair p R ρ := ⟨hR, (hq 0).lt_one, pd, pinj, hbd⟩
  have hR' : 1 < (1 + R) / 2 := by linarith
  have hRR : (1 + R) / 2 < R := by linarith
  obtain ⟨K, δ, d, δ0, d0, hs⟩ := stn_near (Pp.mono le_rfl Pp.lt_one hRR.le hR')
  -- near the limit
  have hun : ∀ᶠ k in (𝒰 : Filter ℕ), ∀ x ∈ ball (0 : ℂ) ((1 + R) / 2), ‖q k x - p x‖ ≤ d := by
    have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall (0 : ℂ) ((1 + R) / 2))).1 (plim.mono (closedBall_subset_ball hRR))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 d d0] with k hk x hx
    have := hk x (ball_subset_closedBall hx)
    rw [dist_comm, dist_eq_norm] at this; exact this.le
  have hat : (𝒰 : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have ev1 : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), K ≤ k := hat (tendsto_natCast_atTop_atTop.eventually_ge_atTop K)
  have ev2 : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), 1 / ((k : ℝ) + 1) ≤ δ := hat (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const δ0)
  obtain ⟨k, k1, k2, k3⟩ := (hun.and (ev1.and ev2)).exists
  obtain ⟨h, y, D⟩ := hs (q k) ((hq k).mono le_rfl Pp.lt_one hRR.le hR') k1 (h0 k)
  exact hno k h y ⟨D.mem, ⟨geo_mono D.cj.qc k2, D.cj.zero, D.cj.dyn, D.cj.img⟩, D.hl, fun u hu => D.near u (hu.trans_le k3), fun u hu => D.step u (hu.trans_le k3), D.dyn⟩

/-- **a renormalization with modulus `≥ μ` is a copy of its straightening, with constants that depend on `μ` only** -/
theorem cpy_unif {μ : ℝ} (hμ : 0 < μ) : ∃ K δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {t t' : ℝ} {r : ℂ} {τ : M → M}, Po n t t' r → Tuned n t t' r τ → ∀ {x : M}, x ≠ q4 → ∀ {X Y : Set ℂ} {m : ℝ},
    QL (f (τ x : M))^[n] X Y → IsMod (Y \ closure X) m → μ ≤ m → 0 ∈ Kf (f (τ x : M))^[n] X → IsConnected (Kf (f (τ x : M))^[n] X) → ∃ h Φ, Cpy (τ x : M) n x K δ Y h Φ := by
  obtain ⟨R, ρ, ρ₂, h2, hnf⟩ := nf hμ
  obtain ⟨K, δ, δ0, hs⟩ := uni_pair R ρ h2
  refine ⟨K, δ, δ0, fun {n t t' r τ} P T {x} hx {X Y m} hQ hm hμm h0 hc => ?_⟩
  obtain ⟨ψ, φ, χ, q, W, X', S, h0W, hXY, ⟨hw, hz⟩, -, -⟩ := hnf _ X Y m hQ hm hμm h0
  have hn := Tn.npos P
  obtain ⟨U, V, hQU, hC⟩ := T.cls x (.inl hx)
  have k1 := Tn.kn_of hn hQU hC.1 hC.2.1
  have k3 : Kf (f (τ x : M))^[n] U = Kf (f (τ x : M))^[n] W := McL.mcM71 n _ _ _ _ _ hn hQU S.ql hC.1 hC.2.1 h0W
  have hCW : Cls x (f (τ x : M))^[n] W := by unfold Cls at hC ⊢; rwa [← k3]
  obtain ⟨h, y, D⟩ := hs q S.pair hw hz (S.zero h0W)
  have C := cpy_of P (by rw [← T.img]; exact ⟨_, ⟨x, rfl⟩, rfl⟩) (fun e => hx (T.inj (Subtype.ext (e.trans T.root.symm)))) S hCW D
  exact ⟨h, φ, { C with maps := fun u hu => hXY (S.ql.subset (C.maps u hu)) }⟩

end MLC.Mx

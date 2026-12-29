module

public import MLC.BoettP
public import MLC.PtE

@[expose] public section

/-! # Proper maps to a disk with one simple zero

**`exists_section`**: let `h` be holomorphic on an open set `U`, with compact sets `{|h| ≤ t}` for `t < κ`, and with one zero `c`, a simple one. Then `h` has a univalent inverse `ψ : B(0, κ) → U`, `ψ(0) = c`. -/

open Set Filter Topology Metric Complex Function

namespace MLC.Ar

theorem exists_section {h : ℂ → ℂ} {U : Set ℂ} {κ : ℝ} {c : ℂ} (hκ : 0 < κ) (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) (hK : ∀ t < κ, IsCompact (U ∩ {z | ‖h z‖ ≤ t})) (hc : c ∈ U) (h0 : h c = 0) (h1 : deriv h c ≠ 0)
    (hz : ∀ z ∈ U, h z = 0 → z = c) : ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 κ) ∧ InjOn ψ (ball 0 κ) ∧ MapsTo ψ (ball 0 κ) U ∧ ψ 0 = c ∧ ∀ w ∈ ball (0 : ℂ) κ, h (ψ w) = w := by
  have hκc : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  have hdi : ∀ {x y : ℂ}, (κ : ℂ) / x = κ / y → x = y := fun e => inv_injective (mul_left_cancel₀ hκc (by rwa [← div_eq_mul_inv, ← div_eq_mul_inv]))
  set A : Set ℂ := U ∩ h ⁻¹' (ball 0 κ) with hA
  have hAo : IsOpen A := hh.continuousOn.isOpen_inter_preimage hU isOpen_ball
  set U' : Set ℂ := A \ {c} with hU'
  have hU'o : IsOpen U' := hAo.sdiff isClosed_singleton
  have hne : ∀ z ∈ U', h z ≠ 0 := fun z hz' e => hz'.2 (hz z hz'.1.1 e)
  have hcA : c ∈ A := ⟨hc, by rw [mem_preimage, h0]; exact mem_ball_self hκ⟩
  have hn : ∀ z ∈ U', ‖(κ : ℂ) / h z‖ = κ / ‖h z‖ := fun z _ => by rw [norm_div, norm_real, Real.norm_of_nonneg hκ.le]
  -- near `c`
  have hca : AnalyticAt ℂ h c := hh.analyticAt (hU.mem_nhds hc)
  obtain ⟨O, hO, hOo, hcO⟩ : ∃ O, InjOn h O ∧ IsOpen O ∧ c ∈ O := by
    have h2 := hca.hasStrictDerivAt.hasStrictFDerivAt_equiv h1
    exact ⟨(h2.toOpenPartialHomeomorph h).source, (h2.toOpenPartialHomeomorph h).injOn, (h2.toOpenPartialHomeomorph h).open_source, h2.mem_toOpenPartialHomeomorph_source⟩
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ z ∈ A, ‖h z‖ < ε → z ∈ O := by
    by_contra! hcon
    choose z z1 z2 z3 using fun k : ℕ => hcon (min (κ / 2) (1 / ((k : ℝ) + 1))) (lt_min (by positivity) (by positivity))
    obtain ⟨z₀, hz₀, φ, hφ, hl⟩ := (hK (κ / 2) (by linarith)).tendsto_subseq (x := z) fun k => ⟨(z1 k).1, ((z2 k).trans_le (min_le_left _ _)).le⟩
    have h3 : Tendsto (fun k => h (z (φ k))) atTop (𝓝 (h z₀)) := (hh.continuousOn.continuousAt (hU.mem_nhds hz₀.1)).tendsto.comp hl
    have h4 : Tendsto (fun k => h (z (φ k))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun k => ((z2 _).trans_le (min_le_right _ _)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have h5 := hz _ hz₀.1 (tendsto_nhds_unique h3 h4)
    obtain ⟨k, hk⟩ := (hl.eventually (hOo.mem_nhds (h5 ▸ hcO))).exists
    exact z3 _ hk
  have hne' : U'.Nonempty := by
    obtain ⟨z, h2, h3⟩ := ((eventually_nhdsWithin_of_eventually_nhds (hAo.mem_nhds hcA)).and (self_mem_nhdsWithin (a := c) (s := {c}ᶜ))).exists
    exact ⟨z, h2, h3⟩
  have key := Btt.bijOn_of_proper (F := fun z => κ / h z) hU'o ((differentiableOn_const _).div (hh.mono fun z hz' => hz'.1.1) hne) (fun z hz' => by
      rw [mem_ofPred_eq, hn z hz', one_lt_div (norm_pos_iff.2 (hne z hz'))]; exact mem_ball_zero_iff.1 hz'.1.2) (fun a b ha => ?_) hne' ⟨κ / ε, ?_⟩
  · -- the inverse
    have hbij : BijOn h A (ball 0 κ) := by
      refine ⟨fun z hz' => hz'.2, fun z hz1 w hw1 e => ?_, fun w hw => ?_⟩
      · rcases eq_or_ne z c with rfl | hzc
        · exact (hz w hw1.1 (e.symm.trans h0)).symm
        rcases eq_or_ne w c with rfl | hwc
        · exact hz z hz1.1 (e.trans h0)
        exact key.injOn ⟨hz1, hzc⟩ ⟨hw1, hwc⟩ (by simp only [e])
      · rcases eq_or_ne w 0 with rfl | hw0
        · exact ⟨c, hcA, h0⟩
        obtain ⟨z, hz1, hz2⟩ := key.surjOn (show (κ : ℂ) / w ∈ {w : ℂ | 1 < ‖w‖} by
          rw [mem_ofPred_eq, norm_div, norm_real, Real.norm_of_nonneg hκ.le, one_lt_div (norm_pos_iff.2 hw0)]; exact mem_ball_zero_iff.1 hw)
        exact ⟨z, hz1.1, hdi hz2⟩
    have hhA := hh.mono (inter_subset_left : A ⊆ U)
    refine ⟨invFunOn h A, fun w hw => ?_, ?_, fun w hw => (invFunOn_mem (hbij.surjOn hw)).1, ?_, fun w hw => invFunOn_eq (hbij.surjOn hw)⟩
    · obtain ⟨z, hz1, rfl⟩ := hbij.surjOn hw
      have hd := Koebe.deriv_ne_zero_of_injOn hAo hhA hbij.injOn hz1
      exact (Chart.hasDerivAt_invFunOn hAo hhA hbij.injOn hz1 hd).differentiableAt.differentiableWithinAt
    · exact fun w hw w' hw' e => by rw [← invFunOn_eq (hbij.surjOn hw), e, invFunOn_eq (hbij.surjOn hw')]
    · have := hbij.injOn.leftInvOn_invFunOn hcA; rwa [h0] at this
  · -- compactness
    have ha0 : 0 < a := one_pos.trans ha
    rcases le_or_gt b 0 with hb | hb
    · convert isCompact_empty (X := ℂ)
      refine eq_empty_of_forall_notMem fun z hz' => ?_
      exact absurd (hz'.2.1.trans hz'.2.2) (not_le.2 (hb.trans_lt ha0))
    · have hKc := hK (κ / a) (div_lt_self hκ ha)
      have hcl : IsClosed (U ∩ {z | ‖h z‖ ≤ κ / a} ∩ {z | κ / b ≤ ‖h z‖}) := by
        have h2 : ContinuousOn (fun z => ‖h z‖) (U ∩ {z | ‖h z‖ ≤ κ / a}) := (hh.continuousOn.mono inter_subset_left).norm
        exact h2.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Ici
      have e : U' ∩ {z | a ≤ ‖(κ : ℂ) / h z‖ ∧ ‖(κ : ℂ) / h z‖ ≤ b} = U ∩ {z | ‖h z‖ ≤ κ / a} ∩ {z | κ / b ≤ ‖h z‖} := by
        ext z; constructor
        · rintro ⟨h2, h3, h4⟩
          have h5 := norm_pos_iff.2 (hne z h2)
          rw [hn z h2] at h3 h4
          exact ⟨⟨h2.1.1, by rw [mem_ofPred_eq, le_div_iff₀ ha0, mul_comm]; exact (le_div_iff₀ h5).1 h3⟩, by rw [mem_ofPred_eq, div_le_iff₀ hb, mul_comm]; exact (div_le_iff₀ h5).1 h4⟩
        · rintro ⟨⟨h2, h3⟩, h4⟩
          have h5 : 0 < ‖h z‖ := (div_pos hκ hb).trans_le h4
          have h6 : z ∈ U' := ⟨⟨h2, by rw [mem_preimage, mem_ball_zero_iff]; exact lt_of_le_of_lt h3 (div_lt_self hκ ha)⟩, fun e => by
            rw [mem_singleton_iff.1 e, h0, norm_zero] at h5; exact lt_irrefl _ h5⟩
          rw [mem_ofPred_eq, le_div_iff₀ ha0] at h3
          rw [mem_ofPred_eq, div_le_iff₀ hb] at h4
          exact ⟨h6, by rw [mem_ofPred_eq, hn z h6, le_div_iff₀ h5, div_le_iff₀ h5]; exact ⟨by linarith, by linarith⟩⟩
      rw [e]; exact hKc.of_isClosed_subset hcl inter_subset_left
  · rintro z ⟨h2, h3⟩ w ⟨h4, h5⟩ e
    have hs : ∀ v ∈ U', κ / ε < ‖(κ : ℂ) / h v‖ → v ∈ O := fun v hv h6 => by
      have h7 := norm_pos_iff.2 (hne v hv)
      rw [hn v hv, div_lt_div_iff_of_pos_left hκ hε h7] at h6
      exact hεO v hv.1 h6
    exact hO (hs z h2 h3) (hs w h4 h5) (hdi e)

end MLC.Ar

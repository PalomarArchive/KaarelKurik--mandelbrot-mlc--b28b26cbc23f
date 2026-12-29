module

public import MLC.ArZE

@[expose] public section

/-! # The blow-up at a point of differentiability

**`blow`**: `Φ` has the real derivative `α z + β z̄` at `x`; `k j` are univalent maps of a disk to disks of size `ε j → 0` near `x`; if `Φ ∘ k j` is holomorphic in the coordinates `Ψ j → Ψ₀`, then `Ψ₀` has derivatives of the same kind near the center of the disk. -/

open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar

lemma gd_rl {α β : ℂ} (hβ : β ≠ 0) (h : ‖β‖ < ‖α‖) (z : ℂ) : Gd (rl α β) z := ⟨α, β, hβ, h, (rl α β).hasFDerivAt⟩

lemma rl_injective {α β : ℂ} (h : ‖β‖ < ‖α‖) : Injective (rl α β) := fun a b e => by
  by_contra hab
  exact rl_ne h (sub_ne_zero.2 hab) (by rw [map_sub, e, sub_self])

theorem blow {Φ : ℂ → ℂ} {x α β : ℂ} (hβ : β ≠ 0) (hαβ : ‖β‖ < ‖α‖) (hΦ : HasFDerivAt Φ (rl α β) x) {ε : ℕ → ℝ} (ε0 : ∀ j, 0 < ε j) (hε : Tendsto ε atTop (𝓝 0))
    {p : ℂ} {ρ c C : ℝ} (hρ : 0 < ρ) (hc : 0 < c) {k : ℕ → ℂ → ℂ} (hk : ∀ j, DifferentiableOn ℂ (k j) (ball p ρ)) (hki : ∀ j, InjOn (k j) (ball p ρ)) (h1 : ∀ j, ‖k j p - x‖ ≤ C * ε j)
    (h2 : ∀ j, c * ε j ≤ ‖deriv (k j) p‖) (h3 : ∀ j, ‖deriv (k j) p‖ ≤ C * ε j) {Ψ : ℕ → ℂ ≃ₜ ℂ} {Ψ₀ : ℂ ≃ₜ ℂ} (j2 : ∀ z, Ly.Jt (fun j => (Ψ j).symm) Ψ₀.symm z)
    (hE : ∀ j, ∀ u ∈ ball p ρ, DifferentiableAt ℂ (fun w => Φ (k j ((Ψ j).symm w))) (Ψ j u)) : ∀ᶠ z in 𝓝 p, Gd Ψ₀ z := by
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have εc : ∀ j, (ε j : ℂ) ≠ 0 := fun j => by exact_mod_cast (ε0 j).ne'
  set r := ρ / 2 with hr
  have hr0 : 0 < r := half_pos hρ
  have e2 : 2 * r = ρ := by rw [hr]; ring
  have hsub : ball p r ⊆ ball p ρ := ball_subset_ball (by linarith)
  -- the normalized maps
  set h : ℕ → ℂ → ℂ := fun j u => (k j u - x) / ε j with hh
  have hkh : ∀ j u, k j u = x + ε j * h j u := fun j u => by simp only [hh]; have := εc j; field_simp; ring
  have hhd : ∀ j, DifferentiableOn ℂ (h j) (ball p ρ) := fun j => ((hk j).sub_const x).div_const _
  have hC0 : 0 ≤ C := by have := (norm_nonneg _).trans (h1 0); exact nonneg_of_mul_nonneg_left this (ε0 0)
  set C' := C + 8192 * r * C with hC'
  have hb : ∀ j, ∀ u ∈ ball p r, ‖h j u‖ ≤ C' := fun j u hu => by
    have a1 := (Quad.NT.koebe_two hr0 (e2.symm ▸ hk j) (e2.symm ▸ hki j) (mem_ball_self hr0) hu).2
    have a2 : ‖k j u - x‖ ≤ ‖k j u - k j p‖ + ‖k j p - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    simp only [hh]
    rw [norm_div, norm_real, Real.norm_of_nonneg (ε0 j).le, div_le_iff₀ (ε0 j)]
    have a3 : 8192 * r * ‖deriv (k j) p‖ ≤ 8192 * r * (C * ε j) := mul_le_mul_of_nonneg_left (h3 j) (by positivity)
    rw [hC']; nlinarith [h1 j]
  obtain ⟨g, hg, hgl⟩ := Ident.montel (𝒰 := 𝒰) (U := ball p r) isOpen_ball (F := h) fun u hu => by
    obtain ⟨r', hr', h'⟩ := Metric.isOpen_iff.1 isOpen_ball u hu
    exact ⟨r', hr', C', .of_forall fun j => ⟨(hhd j).mono (h'.trans hsub), fun w hw => hb j w (h' hw)⟩⟩
  have hp : p ∈ ball p r := mem_ball_self hr0
  have hgc : ContinuousOn g (ball p r) := hg.continuousOn
  have hgp : deriv g p ≠ 0 := by
    have a1 := ((hgl.deriv (.of_forall fun j => (hhd j).mono hsub) isOpen_ball).tendsto_at hp).norm
    have a2 : ∀ j, c ≤ ‖deriv (h j) p‖ := fun j => by
      have d := (((hk j).differentiableAt (isOpen_ball.mem_nhds (hsub hp))).hasDerivAt.sub_const x).div_const (ε j : ℂ)
      rw [show deriv (h j) p = _ from d.deriv, norm_div, norm_real, Real.norm_of_nonneg (ε0 j).le, le_div_iff₀ (ε0 j)]
      exact h2 j
    have a3 := ge_of_tendsto' a1 a2
    exact norm_pos_iff.1 (hc.trans_le a3)
  -- the maps in the coordinates `Ψ j`
  set V := Ψ₀ '' ball p r with hV
  have hVo : IsOpen V := Ψ₀.isOpenMap _ isOpen_ball
  have hVp : ∀ w ∈ V, Ψ₀.symm w ∈ ball p r := by rintro _ ⟨u, hu, rfl⟩; rwa [Ψ₀.symm_apply_apply]
  set e : ℕ → ℂ → ℂ := fun j w => (Φ (k j ((Ψ j).symm w)) - Φ x) / ε j with he
  have hin : ∀ w ∈ V, ∃ r' > 0, ∀ᶠ j in atTop, ∀ w' ∈ ball w r', (Ψ j).symm w' ∈ ball p r := fun w hw => by
    have a1 := (j2 w).eventually (isOpen_ball.mem_nhds (hVp w hw))
    obtain ⟨P, hP, q, hq, a2⟩ := eventually_prod_iff.1 a1
    obtain ⟨r', hr', a3⟩ := Metric.mem_nhds_iff.1 hq
    exact ⟨r', hr', hP.mono fun j hj w' hw' => a2 hj (a3 hw')⟩
  obtain ⟨δ, hδ, hlip⟩ : ∃ δ > 0, ∀ v : ℂ, ‖v‖ < δ → ‖Φ (x + v) - Φ x‖ ≤ (‖rl α β‖ + 1) * ‖v‖ := by
    have a1 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hΦ).def one_pos
    obtain ⟨δ, hδ, a2⟩ := Metric.eventually_nhds_iff_ball.1 a1
    refine ⟨δ, hδ, fun v hv => ?_⟩
    have a3 := a2 v (mem_ball_zero_iff.2 hv)
    calc ‖Φ (x + v) - Φ x‖ ≤ ‖Φ (x + v) - Φ x - rl α β v‖ + ‖rl α β v‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 * ‖v‖ + ‖rl α β‖ * ‖v‖ := add_le_add a3 ((rl α β).le_opNorm v)
      _ = _ := by ring
  have hsm : ∀ᶠ j in atTop, ε j * C' < δ := by
    have : Tendsto (fun j => ε j * C') atTop (𝓝 0) := by simpa using hε.mul_const C'
    exact this.eventually (gt_mem_nhds hδ)
  obtain ⟨E, hEd, hEl⟩ := Ident.montel (𝒰 := 𝒰) (U := V) hVo (F := e) fun w hw => by
    obtain ⟨r', hr', a1⟩ := hin w hw
    refine ⟨r', hr', (‖rl α β‖ + 1) * C', hU ?_⟩
    filter_upwards [a1, hsm] with j b1 b2
    refine ⟨fun w' hw' => ?_, fun w' hw' => ?_⟩
    · have b3 := hE j _ (hsub (b1 w' hw'))
      rw [(Ψ j).apply_symm_apply] at b3
      exact ((b3.sub_const _).div_const _).differentiableWithinAt
    · have b4 := hb j _ (b1 w' hw')
      have b5 : ‖(ε j : ℂ) * h j ((Ψ j).symm w')‖ ≤ ε j * C' := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (ε0 j).le]; exact mul_le_mul_of_nonneg_left b4 (ε0 j).le
      have b6 := (hlip _ (b5.trans_lt b2)).trans (mul_le_mul_of_nonneg_left b5 (by positivity))
      simp only [he]
      rw [hkh, norm_div, norm_real, Real.norm_of_nonneg (ε0 j).le, div_le_iff₀ (ε0 j)]
      linarith
  have key : ∀ u ∈ ball p r, E (Ψ₀ u) = rl α β (g u) := fun u hu => by
    have a1 : Tendsto (fun j => (Ψ j).symm (Ψ₀ u)) atTop (𝓝 u) := by have := (j2 (Ψ₀ u)).pt; rwa [Ψ₀.symm_apply_apply] at this
    have a2 : Tendsto (fun j => h j ((Ψ j).symm (Ψ₀ u))) 𝒰 (𝓝 (g u)) :=
      hgl.tendsto_comp ((hgc u hu)) hu (tendsto_nhdsWithin_iff.2 ⟨a1.mono_left hU, hU (a1.eventually (isOpen_ball.mem_nhds hu))⟩)
    have hεc : Tendsto (fun j => (ε j : ℂ)) 𝒰 (𝓝 0) := by
      have := ((continuous_ofReal.tendsto 0).comp hε).mono_left hU
      rwa [ofReal_zero] at this
    have a3 : Tendsto (fun j => (ε j : ℂ) * h j ((Ψ j).symm (Ψ₀ u))) 𝒰 (𝓝 0) := by simpa using hεc.mul a2
    have a4 := hΦ.hasFDerivWithinAt (s := univ) |>.lim (l := 𝒰) (c := fun j => (ε j)⁻¹) (v := g u) a3 (.of_forall fun _ => mem_univ _) (a2.congr fun j => by
      rw [real_smul, ofReal_inv, inv_mul_cancel_left₀ (εc j)])
    refine tendsto_nhds_unique (hEl.tendsto_at (mem_image_of_mem _ hu)) (a4.congr fun j => ?_)
    simp only [he]
    rw [hkh, real_smul, ofReal_inv, inv_mul_eq_div]
  -- near `p`
  have hga : AnalyticAt ℂ g p := hg.analyticAt (isOpen_ball.mem_nhds hp)
  obtain ⟨q₀, -, -, -, hinv⟩ := loc_inv hga hgp
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.mem_nhds_iff.1 ((hinv.and (hga.deriv.continuousAt.eventually_ne hgp)).and (isOpen_ball.mem_nhds hp))
  have hNi : InjOn g N := fun a ha b hb e => by rw [← (hN ha).1.1, e, (hN hb).1.1]
  have hWo : IsOpen (Ψ₀ '' N) := Ψ₀.isOpenMap _ hNo
  have hEi : InjOn E (Ψ₀ '' N) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    rw [key a (hN ha).2, key b (hN hb).2] at e
    rw [hNi ha hb (rl_injective hαβ e)]
  have hEW : DifferentiableOn ℂ E (Ψ₀ '' N) := hEd.mono (image_mono fun z hz => (hN hz).2)
  filter_upwards [hNo.mem_nhds hpN] with z hz
  have b1 : deriv E (Ψ₀ z) ≠ 0 := Koebe.deriv_ne_zero_of_injOn hWo hEW hEi (mem_image_of_mem _ hz)
  obtain ⟨q, q1, -, -, q2⟩ := loc_inv (hEW.analyticAt (hWo.mem_nhds (mem_image_of_mem _ hz))) b1
  rw [key z (hN hz).2] at q1
  have b2 : Gd (fun w => q (rl α β (g w))) z := Gd.comp (gd_rl hβ hαβ _) (hg.differentiableAt (isOpen_ball.mem_nhds (hN hz).2)).hasDerivAt (hN hz).1.2 q1 (inv_ne_zero b1)
  refine b2.congr ?_
  filter_upwards [Ψ₀.continuous.continuousAt.eventually q2, isOpen_ball.mem_nhds (hN hz).2] with w w1 w2
  rw [← key w w2, w1]

end MLC.Ar

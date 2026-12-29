module

public import MLC.ArP
public import MLC.FlR

@[expose] public section

/-! # Uniform nesting of the levels

* `fj_lsc`: points of the boundary of `K(f_c)` stay near `K(f_c')`, `c' → c` in `M` (Schottky);
* `ql_lsc`: the same for converging quadratic-like maps;
* `ql_full`: the filled set of a quadratic-like map is full. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

/-! ## 1. Lower semicontinuity -/

lemma fj_iff {c z : ℂ} : z ∈ FJ c ↔ Bornology.IsBounded (range fun n : ℕ => (f c)^[n] z) := Iff.rfl

lemma fj_iter {c z : ℂ} (n : ℕ) : (f c)^[n] z ∈ FJ c ↔ z ∈ FJ c := by
  rw [Str.FJ_eq, mem_ofPred_eq, mem_ofPred_eq, FinOrb.Gr_iter]
  simp

lemma fj_fix {c p : ℂ} (h : f c p = p) : p ∈ FJ c := by
  have h1 : (range fun n : ℕ => (f c)^[n] p) ⊆ {p} := by rintro _ ⟨n, rfl⟩; exact Function.iterate_fixed h n
  exact Bornology.isBounded_singleton.subset h1

/-- a fixed point of size between `1/2` and `2` -/
lemma exists_fixed {c : ℂ} (hc : c ∈ M) : ∃ p : ℂ, f c p = p ∧ 1 / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2 := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ, f c p = p ∧ 1 / 2 ≤ p.re := by
    obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (1 - 4 * c)
    rcases le_total 0 s.re with h | h
    · refine ⟨(1 + s) / 2, by unfold f; linear_combination (-1 / 4 : ℂ) * hs, ?_⟩
      simp; linarith
    · refine ⟨(1 - s) / 2, by unfold f; linear_combination (-1 / 4 : ℂ) * hs, ?_⟩
      simp; linarith
  have h1 := fj_fix hp.1
  refine ⟨p, hp.1, hp.2.trans (re_le_norm p), ?_⟩
  exact mem_closedBall_zero_iff.1 (Tn.fill_two hc (x := p) (by rw [hp.1, Tn.fill_eq]; rw [Str.FJ_eq] at h1; exact h1))

theorem fj_lsc {c : ℕ → ℂ} {c₀ z : ℂ} (hc : ∀ k, c k ∈ M) (hl : Tendsto c atTop (𝓝 c₀)) (hz : z ∈ frontier (FJ c₀)) (hz' : z ∈ FJ c₀) {O : Set ℂ} (hO : IsOpen O) (hzO : z ∈ O) : ∀ᶠ k in atTop, (O ∩ FJ (c k)).Nonempty := by
  have hc₀ : c₀ ∈ M := isCompact_M.isClosed.mem_of_tendsto hl (.of_forall hc)
  by_contra hcon
  obtain ⟨σ, hσ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 hO z hzO
  obtain ⟨S, hS⟩ := Bd.schottky.disk 6
  have hcn : ∀ n w, Tendsto (fun k => (f (c (σ k)))^[n] w) atTop (𝓝 ((f c₀)^[n] w)) := fun n w => by
    have h1 : Continuous fun a : ℂ => (f a)^[n] w := by
      induction n with
      | zero => exact continuous_const
      | succ n ih => simp only [iterate_succ_apply']; unfold f at ih ⊢; fun_prop
    exact (h1.tendsto c₀).comp (hl.comp hσ.tendsto_atTop)
  have h2 : ∀ n, ‖(f c₀)^[n] z‖ ≤ 2 := fun n => mem_closedBall_zero_iff.1 (Tn.fill_two hc₀ (by
    rw [← iterate_succ_apply' (f c₀), Tn.fill_eq]; have := (fj_iter (n + 1)).2 hz'; rwa [Str.FJ_eq] at this))
  have key : ∀ n, ∀ w ∈ ball z (δ / 2), ‖(f c₀)^[n] w‖ ≤ max S 0 * 2 := fun n w hw => by
    refine le_of_tendsto (hcn n w).norm ?_
    filter_upwards [(hcn n z).norm.eventually_lt_const (show ‖(f c₀)^[n] z‖ < 3 by linarith [h2 n])] with k hk
    obtain ⟨p, p1, p2, p3⟩ := exists_fixed (hc (σ k))
    have hp0 : p ≠ 0 := fun h => by rw [h, norm_zero] at p2; linarith
    have hpF := fj_fix p1
    have h0F : (0 : ℂ) ∈ FJ (c (σ k)) := by rw [Str.FJ_eq]; exact Btt.Gr_M (hc _)
    have hom : ∀ v ∈ ball z δ, (f (c (σ k)))^[n] v ∉ FJ (c (σ k)) := fun v hv h => hne k ⟨v, hδ hv, (fj_iter n).1 h⟩
    have h3 := hS (fun v => (f (c (σ k)))^[n] v / p) z δ δ0 ((Pseudo.f_iter_diff _ n).div_const p).differentiableOn (fun v hv =>
      ⟨div_ne_zero (fun h => hom v hv (by rw [h]; exact h0F)) hp0, fun h => hom v hv (by rw [(div_eq_one_iff_eq hp0).1 h]; exact hpF)⟩)
      (by rw [norm_div, div_le_iff₀ (by linarith)]; linarith) w hw
    rw [norm_div, div_le_iff₀ (by linarith)] at h3
    calc _ ≤ S * ‖p‖ := h3
      _ ≤ max S 0 * ‖p‖ := by gcongr; exact le_max_left _ _
      _ ≤ _ := by gcongr
  refine hz.2 (mem_interior.2 ⟨ball z (δ / 2), fun w hw => ?_, isOpen_ball, mem_ball_self (by positivity)⟩)
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := max S 0 * 2)).subset ?_
  rintro _ ⟨n, rfl⟩; exact mem_closedBall_zero_iff.2 (key n w hw)

/-- **points of the boundary of the filled set of a limit map are limits of points of the filled sets** -/
theorem ql_lsc {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {X Y : ℕ → Set ℂ} {X₀ Y₀ : Set ℂ} {z : ℕ → M} {y₀ : M} (hQ : ∀ n, QL (g n) (X n) (Y n)) (hc : ∀ n, Cls (z n) (g n) (X n)) (hQ₀ : QL g₀ X₀ Y₀)
    (h00 : 0 ∈ Kf g₀ X₀) (hz : Tendsto z atTop (𝓝 y₀)) (hC : ∀ C ⊆ X₀, IsCompact C → (∀ᶠ n in atTop, C ⊆ X n) ∧ TendstoUniformlyOn g g₀ atTop C)
    {w : ℂ} (hw : w ∈ frontier (Kf g₀ X₀)) {O : Set ℂ} (hO : IsOpen O) (hwO : w ∈ O) : ∀ᶠ n in atTop, (O ∩ Kf (g n) (X n)).Nonempty := by
  by_contra hcon
  obtain ⟨σ₁, hσ₁, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have h1 := hσ₁.tendsto_atTop
  obtain ⟨σ₂, B, D, H, H₀, hσ₂, o1, o2, -, c0, c1, c2, c3, c4⟩ := conj_lim (g := fun n => g (σ₁ n)) (z := fun n => z (σ₁ n)) (fun n => hQ _) (fun n => hc _) hQ₀ h00 (hz.comp h1)
    fun C h2 h3 => ⟨h1.eventually (hC C h2 h3).1, fun u hu => h1.eventually ((hC C h2 h3).2 u hu)⟩
  have hwK : w ∈ Kf g₀ X₀ := hQ₀.isCompact_Kf.isClosed.frontier_subset hw
  have hwD : w ∈ D := c0.sub (o2 hwK)
  have h2 : H₀ w ∈ FJ y₀ := (c3 w hwD).2 hwK
  have h3 : H₀ w ∈ frontier (FJ y₀) := ⟨subset_closure h2, fun h => hw.2 (mem_interior_iff_mem_nhds.2 (by
    filter_upwards [(c0.cont.continuousAt (c0.isOpen.mem_nhds hwD)).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 h), c0.isOpen.mem_nhds hwD] with x hx hxD
    exact (c3 x hxD).1 hx))⟩
  obtain ⟨O₁, q1, q2, q3⟩ := cover_img (O₀ := O ∩ D) c0.isOpen c0.cont c0.inj (c1.mono fun k hk => ⟨hk.cont, hk.inj⟩) c2 (isCompact_singleton (x := w)) (hO.inter c0.isOpen) (singleton_subset_iff.2 ⟨hwO, hwD⟩) inter_subset_right
  have h4 : Tendsto (fun k => (z (σ₁ (σ₂ k)) : ℂ)) atTop (𝓝 y₀) := (continuous_subtype_val.tendsto y₀).comp (hz.comp (h1.comp hσ₂.tendsto_atTop))
  obtain ⟨k, k1, k2, k3⟩ := ((fj_lsc (fun k => (z _).2) h4 h3 h2 q1 (q2 ⟨w, rfl, rfl⟩)).and (q3.and c4)).exists
  obtain ⟨u, hu, huF⟩ := k1
  obtain ⟨v, ⟨hvO, hvD⟩, rfl⟩ := k2 hu
  exact hne (σ₂ k) ⟨v, hvO, (k3 v hvD).1 huF⟩

/-- **the filled set of a quadratic-like map is full** -/
theorem ql_full {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) (h0 : 0 ∈ Kf g U) (hd : DifferentiableOn ℂ g U) : TauCeti.filledHull (Kf g U) ⊆ Kf g U := by
  have hU : IsOpen U := by obtain ⟨⟨ψ, _, h1, -⟩, -⟩ := id h; exact isOpen_unif h1
  have sU : IsSimplyConnected U := McL.QE.scU (McL.ql_qe h)
  have hK := h.isCompact_Kf
  set K := Kf g U
  have hHU : TauCeti.filledHull K ⊆ U := (TauCeti.filledHull_mono Kf_subset).trans (sU.filledHull_subset hU)
  have ho : ∀ s ⊆ U, IsOpen s → IsOpen (g '' s) := fun s hs hso => by
    rcases (hd.analyticOnNhd hU).is_constant_or_isOpen sU.isPathConnected.isConnected.isPreconnected with ⟨a, ha⟩ | h1
    · exfalso
      have h2 := McL.QE.proper (McL.ql_qe h) (C := {a}) (singleton_subset_iff.2 (ha 0 (h0 0) ▸ h.subset ((Kf_maps h0) 0))) isCompact_singleton
      rw [show U ∩ g ⁻¹' {a} = U from inter_eq_left.2 fun x hx => ha x hx] at h2
      exact NormedSpace.unbounded_univ ℝ ℂ (IsClopen.eq_univ ⟨h2.isClosed, hU⟩ ⟨0, h0 0⟩ ▸ h2.isBounded)
    · exact h1 s hs hso
  have hinv : MapsTo g (TauCeti.filledHull K) (TauCeti.filledHull K) := by
    intro a ha
    by_cases haB : a ∈ K
    · exact TauCeti.subset_filledHull (Kf_maps haB)
    set S := TauCeti.filledHull K \ K with hS
    have hSo : IsOpen S := hK.isClosed.isOpen_filledHull_sdiff
    have hSU : S ⊆ U := sdiff_subset.trans hHU
    have hSb : Bornology.IsBounded S := (TauCeti.isBounded_filledHull.2 hK.isBounded).subset sdiff_subset
    have hfr := hK.isClosed.frontier_filledHull_sdiff_subset
    have hcl : closure S ⊆ U := by rw [closure_eq_self_union_frontier]; exact union_subset hSU (hfr.trans Kf_subset)
    have hc : IsCompact (g '' closure S) := hSb.isCompact_closure.image_of_continuousOn (hd.continuousOn.mono hcl)
    refine TauCeti.subset_filledHull_of_frontier_subset (hc.isBounded.subset (image_mono subset_closure)) ?_ (mem_image_of_mem g (show a ∈ S from ⟨ha, haB⟩))
    intro y hy
    rw [(ho S hSU hSo).frontier_eq] at hy
    obtain ⟨x, hx, rfl⟩ := (closure_minimal (image_mono subset_closure) hc.isClosed) hy.1
    exact Kf_maps (hfr (by rw [hSo.frontier_eq]; exact ⟨hx, fun h => hy.2 (mem_image_of_mem g h)⟩))
  exact fun z hz n => hHU ((hinv.iterate n) hz)

end MLC.Ar

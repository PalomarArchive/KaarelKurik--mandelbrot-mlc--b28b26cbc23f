module

public import MLC.ArZI
public import MLC.PtE

@[expose] public section

/-! # Conjugacies between two sequences of maps with equal classes

* `stay_sub`, `sub_stay`: neighborhoods of the filled set of a limit, and points that stay long;
* **`conj_two`: `G (S k)` and `G (S' k)` of equal classes, `S k → s`, `S' k → s'`: conjugacies `χ'⁻¹ ∘ Θ k ∘ χ`, where `χ`, `χ'` are fixed univalent maps and `Θ k` are global quasiconformal maps with one constant.** -/

open Set Filter Topology Metric Complex Function MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen NoWanderingDomains

variable {B δ θ : ℝ} {S : ℕ → Co} {s : Co}

lemma stay_mono {g : ℂ → ℂ} {U : Set ℂ} {m n : ℕ} (h : m ≤ n) : Stay g U n ⊆ Stay g U m := fun _ hz k hk => hz k (hk.trans h)

lemma stay_sub (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {O : Set ℂ} (hO : IsOpen O) (hK : Kf (G s) (src s) ⊆ O) :
    ∃ n, ∀ᶠ k in atTop, Stay (G (S k)) (src (S k)) n ⊆ O := by
  obtain ⟨n, hn⟩ := stay_small (ql_G hθ hs) hO hK
  refine ⟨n + 1, ?_⟩
  by_contra hcon
  obtain ⟨φ, hφ, h1⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose w hw hwO using fun k => not_subset.1 (h1 k)
  obtain ⟨w₀, -, ψ, hψ, hwl⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq (x := w) fun k => mem_closedBall_zero_iff.2 (src_bdd hθ (hS _) (hw k 0 (Nat.zero_le _)))
  have h2 := orb_bwd hδ hθ (fun k => hS (φ (ψ k))) hs (hl.comp (hφ.comp hψ).tendsto_atTop) hwl n (.of_forall fun k j hj => hw (ψ k) j hj)
  have h3 : w₀ ∈ Oᶜ := hO.isClosed_compl.mem_of_tendsto hwl (.of_forall fun k => hwO _)
  exact h3 (hn n le_rfl h2)

lemma sub_stay (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (h0 : 0 ∈ Kf (G s) (src s)) (n : ℕ) :
    ∃ O, IsOpen O ∧ Kf (G s) (src s) ⊆ O ∧ ∀ᶠ k in atTop, O ⊆ Stay (G (S k)) (src (S k)) n := by
  have hQ := ql_G hθ hs
  obtain ⟨O, o1, o2, o3, o4⟩ := exists_open_between_and_isCompact_closure hQ.isCompact_Kf (stay_dom hQ h0 n).1 (kf_stay n)
  exact ⟨O, o1, o2, (HC.tube (l := atTop) o4 fun x hx => stay_joint hδ hS hs hl n (o3 hx)).mono fun k hk x hx => hk x (subset_closure hx)⟩

/-- conjugacies `χ'⁻¹ ∘ Θ k ∘ χ` between two sequences of maps; `mrk`: they carry the filled sets of renormalizations to those of the renormalizations of the same period -/
structure Two (S S' : ℕ → Co) (D D' : Set ℂ) (χ χ' : ℂ → ℂ) (Θ : ℕ → ℂ ≃ₜ ℂ) (K : ℝ) (n₃ : ℕ) : Prop where
  o : IsOpen D
  o' : IsOpen D'
  d : DifferentiableOn ℂ χ D
  d' : DifferentiableOn ℂ χ' D'
  i : InjOn χ D
  i' : InjOn χ' D'
  m : (0 : ℂ) ∈ D
  m' : (0 : ℂ) ∈ D'
  z : χ 0 = 0
  z' : χ' 0 = 0
  qc : ∀ k, IsQCGeometric (Θ k) K
  zero : ∀ k, Θ k 0 = 0
  dyn : ∀ k, ∀ z ∈ Stay (G (S k)) (src (S k)) n₃, z ∈ D ∧ G (S k) z ∈ D ∧ ∃ z' ∈ D', z' ∈ src (S' k) ∧ G (S' k) z' ∈ D' ∧ χ' z' = Θ k (χ z) ∧ χ' (G (S' k) z') = Θ k (χ (G (S k) z))
  bd : ∃ C, ∀ k, ∀ z ∈ Stay (G (S k)) (src (S k)) n₃, ‖Θ k (χ z)‖ ≤ C
  hol : ∀ k, ∀ᵐ w, w ∈ χ '' Kf (G (S k)) (src (S k)) → DifferentiableAt ℂ (Θ k) w
  mrk : ∃ n₄, ∀ (k P : ℕ) (E F E' F' : Set ℂ), 1 ≤ P → QL (G (S k))^[P] E F → QL (G (S' k))^[P] E' F' → 0 ∈ Kf (G (S k))^[P] E → IsConnected (Kf (G (S k))^[P] E) → 0 ∈ Kf (G (S' k))^[P] E' →
    F ⊆ Stay (G (S k)) (src (S k)) n₄ → (∀ z ∈ E, ∀ i < P, (G (S k))^[i] z ∈ Stay (G (S k)) (src (S k)) n₄) →
    F' ⊆ Stay (G (S' k)) (src (S' k)) n₄ → (∀ z ∈ E', ∀ i < P, (G (S' k))^[i] z ∈ Stay (G (S' k)) (src (S' k)) n₄) →
    ∀ z ∈ Kf (G (S k))^[P] E, ∃ z' ∈ D', z' ∈ Kf (G (S' k))^[P] E' ∧ χ' z' = Θ k (χ z)

theorem conj_two (hδ : 0 < δ) (hθ : θ < 1) {S' : ℕ → Co} {s' : Co} {y : ℕ → M} {y₀ : M} (hS : ∀ n, S n ∈ Box B δ θ) (hS' : ∀ n, S' n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hs' : s' ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (hl' : Tendsto S' atTop (𝓝 s'))
    (hc : ∀ n, Cls (y n) (G (S n)) (src (S n))) (hc' : ∀ n, Cls (y n) (G (S' n)) (src (S' n))) (hy : Tendsto y atTop (𝓝 y₀)) :
    ∃ (σ : ℕ → ℕ) (D D' : Set ℂ) (χ χ' : ℂ → ℂ) (Θ : ℕ → ℂ ≃ₜ ℂ) (K : ℝ) (n₃ : ℕ), StrictMono σ ∧ Two (fun k => S (σ k)) (fun k => S' (σ k)) D D' χ χ' Θ K n₃ := by
  have h0 : 0 ∈ Kf (G s) (src s) := (limclass TnE.lyu413 hδ hθ hS hs hl hy hc).1
  have h0' : 0 ∈ Kf (G s') (src s') := (limclass TnE.lyu413 hδ hθ hS' hs' hl' hy hc').1
  obtain ⟨σ₁, O, D, H, H₀, s1, o1, o2, o3, C₀, C, j, e₀, e, -, L, χ, h, v, c1, c2, c3⟩ := conj_lim' (fun n => ql_G hθ (hS n)) hc (ql_G hθ hs) h0 hy (box_cpt hδ hS hs hl)
  obtain ⟨σ₂, O', D', H', H₀', s2, o1', o2', o3', C₀', C', j', e₀', e', hsur, L', χ', h', v', c1', c2', c3'⟩ := conj_lim' (fun n => ql_G hθ (hS' (σ₁ n))) (fun n => hc' (σ₁ n)) (ql_G hθ hs') h0' (hy.comp s1.tendsto_atTop)
    (box_cpt hδ (fun n => hS' (σ₁ n)) hs' (hl'.comp s1.tendsto_atTop))
  have t1 : Tendsto (fun k => σ₁ (σ₂ k)) atTop atTop := (s1.comp s2).tendsto_atTop
  have hSl := hl.comp t1; have hSl' := hl'.comp t1
  have hD := C₀.isOpen; have hD' := C₀'.isOpen
  have hKD : Kf (G s) (src s) ⊆ D := o2.trans C₀.sub
  have hKD' : Kf (G s') (src s') ⊆ D' := o2'.trans C₀'.sub
  -- the neighborhoods
  obtain ⟨n', hn'⟩ := stay_sub hδ hθ (fun k => hS' (σ₁ (σ₂ k))) hs' hSl' hD' hKD'
  obtain ⟨P', p1, p2, p3⟩ := sub_stay hδ hθ (fun k => hS' (σ₁ (σ₂ k))) hs' hSl' h0' (n' + 1)
  obtain ⟨W', w1', w2', w3', w4'⟩ := exists_open_between_and_isCompact_closure (ql_G hθ hs').isCompact_Kf hD' hKD'
  obtain ⟨C₁, hC₁⟩ := (w4'.image_of_continuousOn (c1'.sub_const (χ' 0) |>.continuousOn.mono w3')).isBounded.exists_norm_le
  obtain ⟨O₁, q1, q2, q3⟩ := cover_img hD' C₀'.cont C₀'.inj (C'.mono fun k hk => ⟨hk.cont, hk.inj⟩) j' (ql_G hθ hs').isCompact_Kf (p1.inter (o1'.inter w1')) (subset_inter p2 (subset_inter o2' w2')) ((inter_subset_right.trans inter_subset_left).trans C₀'.sub)
  have hj2 : ∀ x ∈ D, Ly.Jt (fun k => H (σ₂ k)) H₀ x := fun x hx => (j x hx).at (s2.tendsto_atTop.comp tendsto_fst) tendsto_snd
  obtain ⟨Bn, b1, b2, b3, b4⟩ := small_img hD C₀.cont hj2 (ql_G hθ hs).isCompact_Kf hKD q1 (by
    rintro _ ⟨x, hx, rfl⟩
    exact q2 (hsur ((e₀ x (hKD hx)).2 hx)))
  obtain ⟨n, hn⟩ := stay_sub hδ hθ (fun k => hS (σ₁ (σ₂ k))) hs hSl (b1.inter o1) (subset_inter b2 o2)
  obtain ⟨n₅, hn₅⟩ := stay_sub hδ hθ (fun k => hS' (σ₁ (σ₂ k))) hs' hSl' o1' o2'
  have ev := ((((hn'.and p3).and (q3.and b4)).and (hn.and C')).and (s2.tendsto_atTop.eventually (C.and e))).and hn₅
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ev
  -- the maps
  set u : ℕ → ℂ := fun k => v (σ₂ k) + χ 0 with hu
  set u' : ℕ → ℂ := fun k => v' k + χ' 0 with hu'
  set Θ : ℕ → ℂ ≃ₜ ℂ := fun k => (((Homeomorph.addRight (u k)).trans (h (σ₂ k))).trans (h' k).symm).trans (Homeomorph.addRight (-(u' k))) with hΘ
  have hΘa : ∀ k w, Θ k w = (h' k).symm (h (σ₂ k) (w + u k)) - u' k := fun k w => (sub_eq_add_neg _ _).symm
  have hHu : ∀ k x, H (σ₂ k) x = h (σ₂ k) (χ x - χ 0 + u k) := fun k x => by rw [(c3 _).2.1]; congr 1; simp only [hu]; ring
  have hHu' : ∀ k x, H' k x = h' k (χ' x - χ' 0 + u' k) := fun k x => by rw [(c3' _).2.1]; congr 1; simp only [hu']; ring
  have rel : ∀ k x x', H (σ₂ k) x = H' k x' → χ' x' - χ' 0 = Θ k (χ x - χ 0) := fun k x x' e => by
    rw [hΘa, ← hHu, e, hHu', (h' k).symm_apply_apply]; ring
  have t2 : ∀ k, k₀ ≤ k + k₀ := fun k => Nat.le_add_left _ _
  refine ⟨fun k => σ₁ (σ₂ (k + k₀)), D, D', fun x => χ x - χ 0, fun x => χ' x - χ' 0, fun k => Θ (k + k₀), L * L', n + 1, (s1.comp s2).comp fun a b hab => Nat.add_lt_add_right hab k₀,
    hD, hD', c1.sub_const _, c1'.sub_const _, fun a ha b hb e => c2 ha hb (sub_left_injective e), fun a ha b hb e => c2' ha hb (sub_left_injective e), hKD h0, hKD' h0', sub_self _, sub_self _, fun k => ?_, fun k => ?_, fun k z hz => ?_, ⟨C₁, fun k z hz => ?_⟩, fun k => ?_, ⟨max n n₅, fun k P E F E' F' hP hQ hQ' h1 h2 h3 h4 h5 h6 h7 z hz => ?_⟩⟩
  · have h1 := isQCGeometric_comp_affine ((Str.symm_geometric (c3' (k + k₀)).1).comp (c3 (σ₂ (k + k₀))).1) one_ne_zero (u (k + k₀))
    have h2 := isQCGeometric_affine_comp h1 one_ne_zero (d := -u' (k + k₀))
    rw [mul_comm]
    refine (congrArg (fun g => IsQCGeometric g (L' * L)) (funext fun w => ?_)).mp h2
    simp [hΘa, sub_eq_add_neg]
  · obtain ⟨⟨-, -, a1⟩, a2, -⟩ := (hk₀ _ (t2 k)).1
    have := rel (k + k₀) 0 0 (a2.zero.trans a1.zero.symm)
    rw [sub_self, sub_self] at this; exact this.symm
  · obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩ := (hk₀ _ (t2 k)).1.1
    obtain ⟨a7, -⟩ := (hk₀ _ (t2 k)).1.2
    have z1 := a5 (stay_mono (Nat.le_succ n) hz)
    have z2 := a5 (fun i hi => by rw [← iterate_succ_apply]; exact hz (i + 1) (by omega) : G (S (σ₁ (σ₂ (k + k₀)))) z ∈ Stay _ _ n)
    obtain ⟨x', ⟨x1, x2, -⟩, x3⟩ := a3 (a4 z z1.1)
    have x4 := a2 x1
    refine ⟨b3 z1.1, b3 z2.1, x', C₀'.sub x2, x4 0 (Nat.zero_le _), a1 (fun i hi => by rw [← iterate_succ_apply]; exact x4 (i + 1) (by omega)), rel _ _ _ x3.symm, rel _ _ _ ?_⟩
    rw [a7.dyn z z1.2, a6.dyn x' x2, x3]
  · obtain ⟨⟨-, a3, a4⟩, a5, -⟩ := (hk₀ _ (t2 k)).1.1
    obtain ⟨x', ⟨-, -, x2⟩, x3⟩ := a3 (a4 z (a5 (stay_mono (Nat.le_succ n) hz)).1)
    rw [← rel (k + k₀) _ _ x3.symm]
    exact hC₁ _ (mem_image_of_mem _ (subset_closure x2))
  · obtain ⟨-, a7⟩ := (hk₀ _ (t2 k)).1.2
    obtain ⟨-, a5, -⟩ := (hk₀ _ (t2 k)).1.1
    obtain ⟨d1, d2, d3, -⟩ := c3 (σ₂ (k + k₀))
    obtain ⟨-, -, -, d4⟩ := c3' (k + k₀)
    have sh : ∀ {P : ℂ → Prop}, (∀ᵐ w, P w) → ∀ᵐ w, P (w + u (k + k₀)) := fun h => (measurePreserving_add_right volume (u (k + k₀))).quasiMeasurePreserving.ae h
    filter_upwards [sh d3, sh (Ly.ae_img d1 d4)] with w w1 w2
    rintro ⟨x, hx, rfl⟩
    have hxD : x ∈ D := b3 (a5 (kf_stay n hx)).1
    have e1 : χ x - χ 0 + u (k + k₀) = χ x + v (σ₂ (k + k₀)) := by simp only [hu]; ring
    simp only [e1] at w1 w2
    have w3 := w1 ⟨x, hx, rfl⟩
    have w4 := w2 (by rw [← d2]; exact (a7 x hxD).2 hx)
    have e2 : (Θ (k + k₀) : ℂ → ℂ) = fun w => (h' (k + k₀)).symm (h (σ₂ (k + k₀)) (w + u (k + k₀))) - u' (k + k₀) := funext fun w => hΘa _ w
    rw [e2]
    refine DifferentiableAt.sub_const (DifferentiableAt.comp (g := (h' (k + k₀)).symm) (f := fun w => h (σ₂ (k + k₀)) (w + u (k + k₀))) _ ?_ ?_) _
    · simp only [e1]; exact w4
    · refine DifferentiableAt.comp (g := h (σ₂ (k + k₀))) (f := fun w => w + u (k + k₀)) _ ?_ (by fun_prop)
      simp only [e1]; exact w3
  · obtain ⟨⟨⟨-, -⟩, a5, a6⟩, a7, -⟩ := (hk₀ _ (t2 k)).1
    have a8 := (hk₀ _ (t2 k)).2
    have g1 : ∀ w ∈ Stay (G (S (σ₁ (σ₂ (k + k₀))))) (src (S (σ₁ (σ₂ (k + k₀))))) (max n n₅), w ∈ O := fun w hw => (a5 (stay_mono (le_max_left _ _) hw)).2
    have g2 : ∀ w ∈ Stay (G (S' (σ₁ (σ₂ (k + k₀))))) (src (S' (σ₁ (σ₂ (k + k₀))))) (max n n₅), w ∈ O' := fun w hw => a8 (stay_mono (le_max_right _ _) hw)
    obtain ⟨r1, r2⟩ := ql_push a7.isOpen a7.cont a7.inj a7.zero a7.dyn hP hQ (fun w hw => C₀.sub (g1 w (h4 hw))) fun w hw i hi => g1 _ (h5 w hw i hi)
    obtain ⟨r3, r4⟩ := ql_push a6.isOpen a6.cont a6.inj a6.zero a6.dyn hP hQ' (fun w hw => C₀'.sub (g2 w (h6 hw))) fun w hw i hi => g2 _ (h7 w hw i hi)
    have hED : Kf (G (S (σ₁ (σ₂ (k + k₀)))))^[P] E ⊆ D := fun w hw => C₀.sub (g1 w (h4 (hQ.subset (hw 0))))
    have r5 := McL.mcM71 P _ _ _ _ _ hP r1 r3 (by rw [r2]; exact ⟨0, h1, a7.zero⟩) (by rw [r2]; exact h2.image _ (a7.cont.mono hED)) (by rw [r4]; exact ⟨0, h3, a6.zero⟩)
    have hz' : H (σ₂ (k + k₀)) z ∈ H' (k + k₀) '' Kf (G (S' (σ₁ (σ₂ (k + k₀)))))^[P] E' := by rw [← r4, ← r5, r2]; exact mem_image_of_mem _ hz
    obtain ⟨z', w1, w2⟩ := hz'
    exact ⟨z', C₀'.sub (g2 z' (h6 (hQ'.subset (w1 0)))), w1, rel _ _ _ w2.symm⟩

end MLC.Ar

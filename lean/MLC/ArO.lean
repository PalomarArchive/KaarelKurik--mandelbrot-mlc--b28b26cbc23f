module

public import MLC.ArN
public import MLC.ArK

@[expose] public section

/-! # Renormalizations near a limit map come from one copy

* `conj_lim`: **conjugacies of converging quadratic-like maps to polynomials converge**, on one pair of open sets;
* `copy_lim`: a uniform form of `pt_near`. -/

open Set Filter Topology Metric Complex Function MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.TnE
open NoWanderingDomains (IsQCGeometric)

/-- joint convergence at `z` -/
lemma jt_comp {h : ℕ → ℂ → ℂ} {h₀ : ℂ → ℂ} (hl : TendstoLocallyUniformly h h₀ atTop) (hc : Continuous h₀) {χ : ℕ → ℂ → ℂ} {χ₀ : ℂ → ℂ} {z : ℂ} (hχ : Ly.Jt χ χ₀ z) : Ly.Jt (fun k z => h k (χ k z)) (fun z => h₀ (χ₀ z)) z := by
  have h1 := (tendstoLocallyUniformly_iff_forall_tendsto.1 hl) (χ₀ z)
  have h2 : Tendsto (fun u : ℕ × ℂ => (u.1, χ u.1 u.2)) (atTop ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (χ₀ z)) := tendsto_fst.prodMk hχ
  have h3 := h1.comp h2
  have h4 : Tendsto (fun u : ℕ × ℂ => h₀ (χ u.1 u.2)) (atTop ×ˢ 𝓝 z) (𝓝 (h₀ (χ₀ z))) := (hc.tendsto _).comp hχ
  exact h4.congr_uniformity h3

lemma shift_inj {a x y v : ℂ} (ha : a ≠ 0) (h : (x - v) / a = (y - v) / a) : x = y := sub_left_inj.1 ((div_left_inj₀ ha).1 h)

/-- a point whose coordinate is in the disk is in the target -/
lemma in_tgt {g ψ φ χ' q χ : ℂ → ℂ} {W X' Y₀ : Set ℂ} {R ρ : ℝ} {v b x : ℂ} (S : TnE.Co g ψ φ χ' q W X' R ρ) (hX' : X' ⊆ Y₀) (c2 : InjOn χ Y₀) (hχ' : ∀ z, χ' z = (χ z - v) / b) (hb : b ≠ 0) (hx : x ∈ Y₀) (hn : ‖χ' x‖ < 1) : x ∈ X' := by
  have hb1 := mem_ball_zero_iff.2 hn
  have m1 : φ (χ' x) ∈ X' := by rw [← S.tgt.image]; exact mem_image_of_mem _ hb1
  have e := S.left _ hb1
  rw [hχ' (φ (χ' x))] at e
  have e3 : φ (χ' x) = x := c2 (hX' m1) hx (shift_inj hb (e.trans (hχ' x)))
  rw [← e3]; exact m1

/-- a point whose coordinate is `q w` is `ψ w` -/
lemma in_src {g ψ φ χ' q : ℂ → ℂ} {W X' : Set ℂ} {R ρ : ℝ} {w x : ℂ} (S : TnE.Co g ψ φ χ' q W X' R ρ) (hw : w ∈ Dk ρ) (hx : x ∈ X') (e : q w = χ' x) : x ∈ ψ '' Dk ρ := by
  have hb : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (S.pair.dk hw)
  exact ⟨w, hw, by rw [← S.φp hb, e, S.right _ hx]⟩

/-- the conjugacy maps the filled set onto that of the polynomial -/
lemma fj_co {g ψ φ χ' q : ℂ → ℂ} {W X' : Set ℂ} {R ρ L : ℝ} {y x : ℂ} (S : TnE.Co g ψ φ χ' q W X' R ρ) {h : ℂ ≃ₜ ℂ} (C : TnE.Cj q ρ L h y) (hx : x ∈ X') : h (χ' x) ∈ FJ y ↔ x ∈ Kf g W := by
  rw [← C.img, h.injective.mem_set_image, ← S.kf.1]
  refine ⟨fun ⟨u, hu, e⟩ => ?_, fun h => mem_image_of_mem _ h⟩
  rwa [← S.right x hx, ← e, S.right u (S.ql.subset (Kf_subset hu))]

/-- **conjugacies of converging quadratic-like maps converge**; they are global quasiconformal maps with one constant, in one coordinate `χ` up to translations -/
theorem conj_lim' {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {X Y : ℕ → Set ℂ} {X₀ Y₀ : Set ℂ} {z : ℕ → M} {y₀ : M} (hQ : ∀ n, QL (g n) (X n) (Y n)) (hc : ∀ n, Cls (z n) (g n) (X n)) (hQ₀ : QL g₀ X₀ Y₀)
    (h00 : 0 ∈ Kf g₀ X₀) (hz : Tendsto z atTop (𝓝 y₀)) (hC : ∀ C ⊆ X₀, IsCompact C → (∀ᶠ n in atTop, C ⊆ X n) ∧ TendstoUniformlyOn g g₀ atTop C) :
    ∃ (σ : ℕ → ℕ) (O D : Set ℂ) (H : ℕ → ℂ → ℂ) (H₀ : ℂ → ℂ), StrictMono σ ∧ IsOpen O ∧ Kf g₀ X₀ ⊆ O ∧ (IsCompact (closure O) ∧ closure O ⊆ X₀) ∧ Cnj g₀ O D ∅ y₀ H₀ ∧
      (∀ᶠ k in atTop, Cnj (g (σ k)) O D (D ∩ Kf (g (σ k)) (X (σ k))) (z (σ k)) (H k)) ∧ (∀ x ∈ D, Ly.Jt H H₀ x) ∧
      (∀ x ∈ D, H₀ x ∈ FJ y₀ ↔ x ∈ Kf g₀ X₀) ∧ (∀ᶠ k in atTop, ∀ x ∈ D, H k x ∈ FJ (z (σ k)) ↔ x ∈ Kf (g (σ k)) (X (σ k))) ∧ FJ y₀ ⊆ H₀ '' Kf g₀ X₀ ∧
      ∃ (L : ℝ) (χ : ℂ → ℂ) (h : ℕ → ℂ ≃ₜ ℂ) (v : ℕ → ℂ), DifferentiableOn ℂ χ D ∧ InjOn χ D ∧ ∀ k, IsQCGeometric (h k) L ∧ (∀ x, H k x = h k (χ x + v k)) ∧
        (∀ᵐ w, w ∈ (fun x => χ x + v k) '' Kf (g (σ k)) (X (σ k)) → DifferentiableAt ℂ (h k) w) ∧ ∀ᵐ w, w ∈ FJ (z (σ k)) → DifferentiableAt ℂ (h k).symm w := by
  obtain ⟨p, χ, a, R, ρ, q, ha, c1, c2, p0, hv, ⟨ψ₀, φ₀, χ₀, W₀, X₁, S₀, hW₀, hX₁, hχ₀⟩, hev⟩ := pairs' hQ hQ₀ h00 hC
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hac : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 ha.ne')
  have hρ := S₀.pair.lt_one
  have hR := S₀.pair.one_lt
  have hs := tendsto_add_atTop_nat N
  choose ψ φ χ' W X' S hW hX' hχ' using fun n => hN (n + N) (Nat.le_add_left _ _)
  have hKk : ∀ n, Kf (g (n + N)) (W n) = Kf (g (n + N)) (X (n + N)) := fun n => McM.mcm511 _ _ _ _ _ (hQ _) (S n).ql (hW n)
  have hK₀ : Kf g₀ W₀ = Kf g₀ X₀ := McM.mcm511 _ _ _ _ _ hQ₀ S₀.ql hW₀
  have k0 : ∀ n, 0 ∈ Kf (g (n + N)) (W n) := fun n => by rw [hKk]; exact (hc _).1
  -- the conjugacies
  obtain ⟨L, hL⟩ := e1 hρ
  have hh : ∀ n, ∃ h : ℂ ≃ₜ ℂ, TnE.Cj (q (n + N)) ρ L h (z (n + N)) ∧ Hl (q (n + N)) h := fun n => by
    obtain ⟨h, y', a1, a2⟩ := hL _ _ (S n).pair ((S n).zero (k0 n))
    have e : y' = z (n + N) := Ly.cls_inj (hQ _) ((TnE.cls_res (hQ _) (S n).ql (hW n)).2 ((S n).cls (k0 n) y'.2 a1 a2)) (hc _)
    exact ⟨h, e ▸ a1, a2⟩
  choose h hj hl using hh
  obtain ⟨h₀, y', d1, -⟩ := hL _ _ S₀.pair p0
  have hv' : Cv (fun n => q (n + N)) p R := fun u hu => hs.eventually (hv u hu)
  obtain ⟨σ, h', hσ, d2, d3⟩ := lim (y := fun n => (z (n + N) : ℂ)) (y' := y₀) (fun n => (S n).pair) S₀.pair hv' hj d1 (fun n => (z _).2) ((continuous_subtype_val.tendsto y₀).comp (hz.comp hs))
  -- the coordinates
  have hq0 : Tendsto (fun k => q (σ k + N) 0) atTop (𝓝 (p 0)) := (hv'.tendsto_at (mem_ball_self (by linarith))).comp hσ.tendsto_atTop
  have hcoo : ∀ n x, χ' n x = χ₀ x + (q (n + N) 0 - p 0) := fun n x => by rw [hχ', hχ₀, div_add' _ _ _ hac]; congr 1; ring
  have hXo : IsOpen X₁ := HC.isOpen_unif S₀.tgt
  have hjt : ∀ x ∈ X₁, Ly.Jt (fun k => χ' (σ k)) χ₀ x := fun x hx => by
    have l1 : Tendsto (fun u : ℕ × ℂ => χ₀ u.2) (atTop ×ˢ 𝓝 x) (𝓝 (χ₀ x)) := ((S₀.dχ.continuousOn.continuousAt (hXo.mem_nhds hx)).tendsto).comp tendsto_snd
    have l2 : Tendsto (fun u : ℕ × ℂ => q (σ u.1 + N) 0 - p 0) (atTop ×ˢ 𝓝 x) (𝓝 0) := by
      have := (hq0.sub_const (p 0)).comp (tendsto_fst (f := atTop) (g := 𝓝 x))
      rwa [sub_self] at this
    have l3 := l1.add l2
    rw [add_zero] at l3
    exact l3.congr fun u => (hcoo _ _).symm
  have hYo : IsOpen Y₀ := McL.QE.opV (show QE g₀ X₀ Y₀ 0 from hQ₀)
  -- points of the target in the coordinate
  have inX : ∀ n x, x ∈ Y₀ → ‖χ' n x‖ < 1 → x ∈ X' n := fun n x hx hn => in_tgt (S n) (hX' n) c2 (hχ' n) hac hx hn
  have hDb : Dk ρ ⊆ ball (0 : ℂ) 1 := fun w hw => mem_ball_zero_iff.2 (S₀.pair.dk hw)
  have hDo : IsOpen (Dk ρ) := isOpen_Dk
  -- the sets
  have hKc : IsCompact (Kf g₀ X₀) := hQ₀.isCompact_Kf
  have hO₁ : IsOpen (ψ₀ '' Dk ρ) := img_op S₀.src.diff.continuousOn S₀.src.inj hDb hDo
  have hKO₁ : Kf g₀ X₀ ⊆ ψ₀ '' Dk ρ := by rw [← hK₀]; exact S₀.kf.2
  have hO₁X : ψ₀ '' Dk ρ ⊆ W₀ := by rintro _ ⟨w, hw, rfl⟩; exact S₀.mψ (hDb hw)
  obtain ⟨O, o1, o2, o3, o4⟩ := exists_open_between_and_isCompact_closure hKc hO₁ hKO₁
  obtain ⟨D, e1, e2, e3, e4⟩ := exists_open_between_and_isCompact_closure o4 hXo ((o3.trans hO₁X).trans S₀.ql.subset)
  have hOD : O ⊆ D := subset_closure.trans e2
  have hDX : D ⊆ X₁ := subset_closure.trans e3
  have evD : ∀ᶠ k in atTop, ∀ x ∈ closure D, x ∈ X' (σ k) := tube e4 fun x hx => by
    have hx1 := e3 hx
    have m1 : ‖χ₀ x‖ < 1 := mem_ball_zero_iff.1 (S₀.mχ hx1)
    filter_upwards [(hjt x hx1).norm.eventually_lt_const m1, tendsto_snd.eventually (hYo.mem_nhds (hX₁ hx1))] with u u1 u2
    exact inX _ _ u2 u1
  have evO : ∀ᶠ k in atTop, ∀ x ∈ closure O, x ∈ ψ (σ k) '' Dk ρ := tube o4 fun x hx => by
    obtain ⟨w, hw, rfl⟩ := o3 hx
    have hx1 : ψ₀ w ∈ X₁ := S₀.ql.subset (S₀.mψ (hDb hw))
    obtain ⟨r, r0, hr⟩ := nhds_basis_closedBall.mem_iff.1 (hDo.mem_nhds hw)
    have hrR : closedBall w r ⊆ ball 0 R := hr.trans (hDb.trans (ball_subset_ball hR.le))
    obtain ⟨ε, ε0, hε⟩ := ball_img (l := atTop) (F := fun k => q (σ k + N)) (F₀ := p) (c := w) r0
      (.of_forall fun k => ⟨(S (σ k)).pair.diff.continuousOn.mono hrR, (S (σ k)).pair.inj.mono hrR⟩) (S₀.pair.diff.continuousOn.mono hrR) (S₀.pair.inj.mono hrR)
      fun u hu => (hσ.tendsto_atTop.eventually (hv' u hu)).mono fun k hk x hx => hk x (hrR hx)
    have m1 : ‖χ₀ (ψ₀ w)‖ < 1 := mem_ball_zero_iff.1 (S₀.mχ hx1)
    have m2 : χ₀ (ψ₀ w) = p w := S₀.eq w (hDb hw)
    filter_upwards [(hjt _ hx1).norm.eventually_lt_const m1, tendsto_snd.eventually (hYo.mem_nhds (hX₁ hx1)), (hjt _ hx1).eventually (ball_mem_nhds _ ε0), tendsto_fst.eventually hε] with u u1 u2 u3 u4
    rw [m2] at u3
    obtain ⟨w', hw', e⟩ := u4 u3
    exact in_src (S _) (hr (ball_subset_closedBall hw')) (inX _ _ u2 u1) e
  refine ⟨fun k => σ k + N, O, D, fun k x => h (σ k) (χ' (σ k) x), fun x => h' (χ₀ x), fun i j hij => Nat.add_lt_add_right (hσ hij) N, o1, o2, ⟨o4, o3.trans (hO₁X.trans hW₀)⟩,
    (cnj_of (T := ∅) S₀ d2 (.of_forall fun x hx => absurd hx (notMem_empty x))).mono e1 hDX (subset_closure.trans o3) hOD (empty_subset _), ?_, fun x hx => jt_comp d3 h'.continuous (hjt x (hDX hx)),
    fun x hx => by rw [← hK₀]; exact fj_co S₀ d2 (hDX hx), evD.mono fun k hk x hx => by rw [← hKk]; exact fj_co (S (σ k)) (hj _) (hk x (subset_closure hx)),
    by rw [← d2.img, ← S₀.kf.1, hK₀, image_image], L, χ₀, fun k => h (σ k), fun k => q (σ k + N) 0 - p 0, S₀.dχ.mono hDX, fun a ha b hb e => ?_, fun k => ⟨(hj _).qc, fun x => congrArg (h (σ k)) (hcoo _ _), ?_, (Hl.symm (hj _) (hl _)).mono fun w hw hw' => (hw hw').1⟩⟩
  · filter_upwards [evD, evO] with k k1 k2
    refine (cnj_of (S (σ k)) (hj _) (hl _)).mono e1 (fun x hx => k1 x (subset_closure hx)) (fun x hx => k2 x (subset_closure hx)) hOD ?_
    rintro x ⟨hx, hxK⟩
    refine ⟨k1 x (subset_closure hx), ?_⟩
    rw [mem_preimage, ← (S _).kf.1, hKk]
    exact mem_image_of_mem _ hxK
  · rw [← S₀.right a (hDX ha), ← S₀.right b (hDX hb), e]
  · have e : (fun x => χ₀ x + (q (σ k + N) 0 - p 0)) '' Kf (g (σ k + N)) (X (σ k + N)) = Kp (q (σ k + N)) := by
      rw [← (S _).kf.1, hKk]; exact image_congr fun x _ => (hcoo _ _).symm
    rw [e]; exact hl _

/-- **conjugacies of converging quadratic-like maps converge** -/
theorem conj_lim {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {X Y : ℕ → Set ℂ} {X₀ Y₀ : Set ℂ} {z : ℕ → M} {y₀ : M} (hQ : ∀ n, QL (g n) (X n) (Y n)) (hc : ∀ n, Cls (z n) (g n) (X n)) (hQ₀ : QL g₀ X₀ Y₀)
    (h00 : 0 ∈ Kf g₀ X₀) (hz : Tendsto z atTop (𝓝 y₀)) (hC : ∀ C ⊆ X₀, IsCompact C → (∀ᶠ n in atTop, C ⊆ X n) ∧ TendstoUniformlyOn g g₀ atTop C) :
    ∃ (σ : ℕ → ℕ) (O D : Set ℂ) (H : ℕ → ℂ → ℂ) (H₀ : ℂ → ℂ), StrictMono σ ∧ IsOpen O ∧ Kf g₀ X₀ ⊆ O ∧ (IsCompact (closure O) ∧ closure O ⊆ X₀) ∧ Cnj g₀ O D ∅ y₀ H₀ ∧
      (∀ᶠ k in atTop, Cnj (g (σ k)) O D (D ∩ Kf (g (σ k)) (X (σ k))) (z (σ k)) (H k)) ∧ (∀ x ∈ D, Ly.Jt H H₀ x) ∧
      (∀ x ∈ D, H₀ x ∈ FJ y₀ ↔ x ∈ Kf g₀ X₀) ∧ ∀ᶠ k in atTop, ∀ x ∈ D, H k x ∈ FJ (z (σ k)) ↔ x ∈ Kf (g (σ k)) (X (σ k)) := by
  obtain ⟨σ, O, D, H, H₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := conj_lim' hQ hc hQ₀ h00 hz hC
  exact ⟨σ, O, D, H, H₀, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## 2. The copy -/

/-- `g k ^ q` have restrictions of the classes `x k` near a restriction of `g₀ ^ q`, all in `O` -/
structure Lt (g₀ : ℂ → ℂ) (g : ℕ → ℂ → ℂ) (q : ℕ) (x : ℕ → M) (O E F : Set ℂ) (E' F' : ℕ → Set ℂ) (O₀ : Set ℂ) : Prop where
  ql₀ : QL g₀^[q] E F
  zero : 0 ∈ Kf g₀^[q] E
  conn : IsConnected (Kf g₀^[q] E)
  tgt : F ⊆ O
  orb : ∀ z ∈ E, ∀ j < q, g₀^[j] z ∈ O
  op : IsOpen O₀
  inn : Kf g₀^[q] E ⊆ O₀
  ev : ∀ᶠ k in atTop, QL (g k)^[q] (E' k) (F' k) ∧ Cls (x k) (g k)^[q] (E' k) ∧ F' k ⊆ O ∧ (∀ z ∈ E' k, ∀ j < q, (g k)^[j] z ∈ O) ∧ O₀ ⊆ E' k
  small : ∀ O', IsOpen O' → Kf g₀^[q] E ⊆ O' → ∀ᶠ k in atTop, Kf (g k)^[q] (E' k) ⊆ O'

lemma Lt.sub {g₀ : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {q : ℕ} {x : ℕ → M} {O E F : Set ℂ} {E' F' : ℕ → Set ℂ} {O₀ : Set ℂ} (h : Lt g₀ g q x O E F E' F' O₀) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Lt g₀ (fun k => g (σ k)) q (fun k => x (σ k)) O E F (fun k => E' (σ k)) (fun k => F' (σ k)) O₀ :=
  { h with ev := hσ.eventually h.ev, small := fun O' h1 h2 => hσ.eventually (h.small O' h1 h2) }

/-- embeddings that converge: the images of a neighborhood of `K` contain a fixed neighborhood of the image of `K` -/
lemma cover_img {H : ℕ → ℂ → ℂ} {H₀ : ℂ → ℂ} {D K O₀ : Set ℂ} (hD : IsOpen D) (hH₀ : ContinuousOn H₀ D) (hi₀ : InjOn H₀ D) (hH : ∀ᶠ k in atTop, ContinuousOn (H k) D ∧ InjOn (H k) D) (hj : ∀ x ∈ D, Ly.Jt H H₀ x)
    (hK : IsCompact K) (hO₀ : IsOpen O₀) (hKO : K ⊆ O₀) (hOD : O₀ ⊆ D) : ∃ O₁, IsOpen O₁ ∧ H₀ '' K ⊆ O₁ ∧ ∀ᶠ k in atTop, O₁ ⊆ H k '' O₀ := by
  obtain ⟨B, b1, b2, b3, b4⟩ := exists_open_between_and_isCompact_closure hK hO₀ hKO
  have hcB : closure B ⊆ D := b3.trans hOD
  refine ⟨H₀ '' B, img_op hH₀ hi₀ (subset_closure.trans hcB) b1, image_mono b2, ?_⟩
  have hT : IsCompact (H₀ '' closure B) := b4.image_of_continuousOn (hH₀.mono hcB)
  have hlu : TendstoLocallyUniformlyOn H H₀ atTop D := Ly.jt_loc hH₀ hj
  refine (tube hT (P := fun k w => w ∈ H k '' O₀) ?_).mono fun k hk w hw => hk w (image_mono subset_closure hw)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, r0, hr⟩ := nhds_basis_closedBall.mem_iff.1 (hO₀.mem_nhds (b3 hx))
  have hrD := hr.trans hOD
  obtain ⟨ε, ε0, hε⟩ := ball_img (l := atTop) (F := H) (F₀ := H₀) (c := x) r0 (hH.mono fun k hk => ⟨hk.1.mono hrD, hk.2.mono hrD⟩) (hH₀.mono hrD) (hi₀.mono hrD)
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall x r)).1 (hlu.mono hrD))
  filter_upwards [tendsto_fst.eventually hε, tendsto_snd.eventually (ball_mem_nhds _ ε0)] with u u1 u2
  exact image_mono (ball_subset_closedBall.trans hr) (u1 u2)

/-- the images of sets that shrink to `K` shrink to the image of `K` -/
lemma small_img {H : ℕ → ℂ → ℂ} {H₀ : ℂ → ℂ} {D K O₂ : Set ℂ} (hD : IsOpen D) (hH₀ : ContinuousOn H₀ D) (hj : ∀ x ∈ D, Ly.Jt H H₀ x) (hK : IsCompact K) (hKD : K ⊆ D) (hO : IsOpen O₂) (h : H₀ '' K ⊆ O₂) :
    ∃ B, IsOpen B ∧ K ⊆ B ∧ B ⊆ D ∧ ∀ᶠ k in atTop, ∀ x ∈ B, H k x ∈ O₂ := by
  obtain ⟨B, b1, b2, b3, b4⟩ := exists_open_between_and_isCompact_closure hK (hH₀.isOpen_inter_preimage hD hO) fun x hx => ⟨hKD hx, h (mem_image_of_mem H₀ hx)⟩
  refine ⟨B, b1, b2, fun x hx => (b3 (subset_closure hx)).1, ?_⟩
  refine (tube b4 (P := fun k x => H k x ∈ O₂) fun x hx => ?_).mono fun k hk x hx => hk x (subset_closure hx)
  exact (hj x (b3 hx).1).eventually (hO.mem_nhds (b3 hx).2)

local notation "𝕋" => Tn.TT Tn.dht

/-- **Renormalizations near those of a limit map in a copy come from the copy.** The maps `g k` tend to `g₀`, of class `pt 𝕋 w i x₀`, the image of `x₀ ≠ 1/4` under the tuning map of the word `w i`; if `g k ^ q` has a restriction of class `x k` near that of `g₀ ^ q`, then `g k` has class `pt 𝕋 w i (x k)`. -/
theorem copy_lim (w : List (𝕋).P) (i : (𝕋).P) {x₀ : M} (hx₀ : x₀ ≠ Tun.q4) {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} {X Y : ℕ → Set ℂ} {X₀ Y₀ : Set ℂ} {z x : ℕ → M} {y₀ : M} (hy₀ : (y₀ : ℂ) = pt 𝕋 w i x₀)
    (hQ : ∀ n, QL (g n) (X n) (Y n)) (hc : ∀ n, Cls (z n) (g n) (X n)) (hQ₀ : QL g₀ X₀ Y₀)
    (h00 : 0 ∈ Kf g₀ X₀) (hz : Tendsto z atTop (𝓝 y₀)) (hC : ∀ C ⊆ X₀, IsCompact C → (∀ᶠ n in atTop, C ⊆ X n) ∧ TendstoUniformlyOn g g₀ atTop C)
    (hL : ∀ O, IsOpen O → Kf g₀ X₀ ⊆ O → ∃ E F E' F' O₀, Lt g₀ g (per 𝕋 w i) x O E F E' F' O₀) : ∀ᶠ n in atTop, (z n : ℂ) = pt 𝕋 w i (x n) := by
  by_contra hcon
  obtain ⟨σ₁, hσ₁, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have h1 := hσ₁.tendsto_atTop
  obtain ⟨σ₂, O, D, H, H₀, hσ₂, o1, o2, ⟨o3, o4⟩, c0, c1, c2, -⟩ := conj_lim (g := fun n => g (σ₁ n)) (z := fun n => z (σ₁ n)) (fun n => hQ _) (fun n => hc _) hQ₀ h00 (hz.comp h1)
    fun C h2 h3 => ⟨h1.eventually (hC C h2 h3).1, fun u hu => h1.eventually ((hC C h2 h3).2 u hu)⟩
  have h2 : Tendsto (fun k => σ₁ (σ₂ k)) atTop atTop := h1.comp hσ₂.tendsto_atTop
  obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  have hq : 1 ≤ per 𝕋 w i := Tn.npos P
  obtain ⟨E, F, E', F', O₀, L⟩ := hL O o1 o2
  replace L := L.sub h2
  set q := per 𝕋 w i
  -- the limit
  have hFD := L.tgt.trans c0.sub
  obtain ⟨p1, p2⟩ := ql_push c0.isOpen c0.cont c0.inj c0.zero c0.dyn hq L.ql₀ hFD L.orb
  have hKE : Kf g₀^[q] E ⊆ F := Kf_subset.trans L.ql₀.subset
  have hKc : IsCompact (Kf g₀^[q] E) := L.ql₀.isCompact_Kf
  rw [hy₀] at p1 p2
  have hKn : Tun.Kn (pt 𝕋 w i x₀) q = H₀ '' Kf g₀^[q] E := by
    rw [← p2]
    refine Tn.kn_of hq p1 ?_ ?_
    · rw [p2]; exact ⟨0, L.zero, c0.zero⟩
    · rw [p2]; exact L.conn.image H₀ (c0.cont.mono (hKE.trans hFD))
  -- the neighborhoods
  obtain ⟨O₁, q1, q2, q3⟩ := cover_img (O₀ := O₀ ∩ D) c0.isOpen c0.cont c0.inj (c1.mono fun k hk => ⟨hk.cont, hk.inj⟩) c2 hKc (L.op.inter c0.isOpen) (subset_inter L.inn (hKE.trans hFD)) inter_subset_right
  obtain ⟨O₂, r1, r2, r3⟩ := pt_near w i hx₀ q1 (hKn.subset.trans q2)
  obtain ⟨B, s1, s2, s3, s4⟩ := small_img c0.isOpen c0.cont c2 hKc (hKE.trans hFD) r1 (hKn.symm.subset.trans r2)
  have hzl : Tendsto (fun k => (z (σ₁ (σ₂ k)) : ℂ)) atTop (𝓝 (pt 𝕋 w i x₀)) := by rw [← hy₀]; exact (continuous_subtype_val.tendsto y₀).comp (hz.comp h2)
  have h5 := h2.eventually (hC _ o4 o3).1
  obtain ⟨k, k1, k2, k3, k4, k5, k6, k7⟩ := (c1.and (L.ev.and (q3.and ((hzl.eventually r3).and (s4.and ((L.small B s1 s2).and h5)))))).exists
  obtain ⟨l1, l2, l3, l4, l5⟩ := k2
  have hF' := l3.trans k1.sub
  obtain ⟨m1, m2⟩ := ql_push k1.isOpen k1.cont k1.inj k1.zero k1.dyn hq l1 hF' l4
  have hE'D : E' (σ₁ (σ₂ k)) ⊆ D := l1.subset.trans hF'
  -- the class
  obtain ⟨x', hx'⟩ := Lg.exists_cls m1 (by rw [m2]; exact ⟨0, l2.1, k1.zero⟩)
  have hx2 : x' = x (σ₁ (σ₂ k)) := by
    refine Ly.cls_inj l1 (k1.pull hq l1 hF' l4 (fun w hw => ⟨hE'D (hw 0), fun n => ?_⟩) hx') l2
    refine k7 (subset_closure ?_)
    have e : (g (σ₁ (σ₂ k)))^[n] w = (g (σ₁ (σ₂ k)))^[n % q] (((g (σ₁ (σ₂ k)))^[q])^[n / q] w) := by
      rw [← iterate_mul, ← iterate_add_apply, Nat.mod_add_div]
    rw [e]; exact l4 _ (hw _) _ (Nat.mod_lt _ hq)
  refine hne (σ₂ k) ?_
  rw [← hx2]
  refine k4 _ _ m1 (k3.trans (image_mono (inter_subset_left.trans l5))) ?_ x' hx'
  rw [m2]; rintro _ ⟨w, hw, rfl⟩; exact k5 w (k6 hw)

end MLC.Ar

module

public import MLC.ArM

@[expose] public section

/-! # Conjugacies near the filled Julia set: transport of renormalizations

* `ball_img`: the image of a disk under embeddings that converge uniformly contains a fixed disk;
* `ql_push`: **a quadratic-like restriction of `G^q` goes under a topological conjugacy to `f_y` to a quadratic-like restriction of `f_y^q`**, with the image of the filled Julia set;
* `Cnj`, `Cnj.pull`, `cnj_of`: hybrid conjugacies on open sets, and the pull-back of a class. -/

open Set Filter Topology Metric Complex Function MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Gehr NoWanderingDomains

/-! ## 1. Embeddings of plane sets -/

variable {X : Set ℂ} {H : ℂ → ℂ}

lemma emb (hX : IsOpen X) (hc : ContinuousOn H X) (hi : InjOn H X) : IsOpenEmbedding (X.domRestrict H) :=
  .of_continuous_injective_isOpenMap hc.domRestrict (injOn_iff_injective.1 hi) fun s hs => by
    rw [domRestrict_eq, image_comp]
    exact IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (hX.isOpenMap_subtype_val _ hs) (hc.mono (Subtype.coe_image_subset _ _)) (hi.mono (Subtype.coe_image_subset _ _)) rfl

lemma img_sc (hX : IsOpen X) (hc : ContinuousOn H X) (hi : InjOn H X) {E : Set ℂ} (hE : E ⊆ X) (h : IsSimplyConnected E) : IsSimplyConnected (H '' E) := by
  have e1 : ((↑) : X → ℂ) '' (((↑) : X → ℂ) ⁻¹' E) = E := by rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 hE
  have e2 : H '' E = X.domRestrict H '' (((↑) : X → ℂ) ⁻¹' E) := by rw [domRestrict_eq, image_comp, e1]
  rw [e2, (emb hX hc hi).isEmbedding.isSimplyConnected_image, ← IsEmbedding.subtypeVal.isSimplyConnected_image, e1]
  exact h

lemma img_op (hc : ContinuousOn H X) (hi : InjOn H X) {E : Set ℂ} (hE : E ⊆ X) (h : IsOpen E) : IsOpen (H '' E) :=
  IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) h (hc.mono hE) (hi.mono hE) rfl

/-- **Embeddings of a disk that converge uniformly cover a fixed disk** -/
lemma ball_img {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {F₀ : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) (hF : ∀ᶠ k in l, ContinuousOn (F k) (closedBall c r) ∧ InjOn (F k) (closedBall c r))
    (h0 : ContinuousOn F₀ (closedBall c r)) (hi : InjOn F₀ (closedBall c r)) (hu : TendstoUniformlyOn F F₀ l (closedBall c r)) :
    ∃ ε > 0, ∀ᶠ k in l, ball (F₀ c) ε ⊆ F k '' ball c r := by
  have hcb : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hsb : sphere c r ⊆ closedBall c r := sphere_subset_closedBall
  have hS : IsCompact (F₀ '' sphere c r) := (isCompact_sphere c r).image_of_continuousOn (h0.mono hsb)
  have hn : F₀ c ∉ F₀ '' sphere c r := by
    rintro ⟨z, hz, e⟩
    rw [hi (hsb hz) hcb e, mem_sphere, dist_self] at hz; exact hr.ne hz
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hS.isClosed.isOpen_compl _ hn
  refine ⟨ε / 2, half_pos hε, ?_⟩
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)] with k ⟨k1, k2⟩ k3
  have hop : IsOpen (F k '' ball c r) := img_op k1 k2 ball_subset_closedBall isOpen_ball
  refine (convex_ball (F₀ c) (ε / 2)).isPreconnected.subset_of_closure_inter_subset hop ⟨F k c, by rw [mem_ball, dist_comm]; exact k3 c hcb, mem_image_of_mem _ (mem_ball_self hr)⟩ ?_
  rintro w ⟨hw, hwb⟩
  have hcl : closure (F k '' ball c r) ⊆ F k '' closedBall c r := closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall c r).image_of_continuousOn k1).isClosed
  obtain ⟨z, hz, rfl⟩ := hcl hw
  rcases (mem_closedBall.1 hz).lt_or_eq with h | h
  · exact mem_image_of_mem _ (mem_ball.2 h)
  · refine absurd (mem_image_of_mem F₀ (mem_sphere.2 h)) (h1 ?_)
    rw [mem_ball]
    have a1 := k3 z hz
    have a2 := mem_ball.1 hwb
    calc dist (F₀ z) (F₀ c) ≤ dist (F₀ z) (F k z) + dist (F k z) (F₀ c) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add a1 a2
      _ = ε := by ring

/-! ## 2. The push-forward of a restriction -/

variable {G g : ℂ → ℂ} {W E F K : Set ℂ} {y : ℂ} {q : ℕ}

lemma push_iter (hd : ∀ z ∈ W, H (G z) = f y (H z)) {z : ℂ} : ∀ j, (∀ i < j, G^[i] z ∈ W) → H (G^[j] z) = (f y)^[j] (H z)
  | 0, _ => rfl
  | j + 1, h => by rw [iterate_succ_apply', iterate_succ_apply', hd _ (h j j.lt_succ_self), push_iter hd j fun i hi => h i (hi.trans j.lt_succ_self)]

/-- **the push-forward** -/
theorem ql_push (hX : IsOpen X) (hc : ContinuousOn H X) (hi : InjOn H X) (h0 : H 0 = 0) (hd : ∀ z ∈ W, H (G z) = f y (H z)) (hq : 1 ≤ q) (hQ : QL G^[q] E F) (hF : F ⊆ X) (hE : ∀ z ∈ E, ∀ i < q, G^[i] z ∈ W) :
    QL (f y)^[q] (H '' E) (H '' F) ∧ Kf (f y)^[q] (H '' E) = H '' Kf G^[q] E := by
  have hQe : QE G^[q] E F 0 := hQ
  have hEF : E ⊆ F := hQ.subset
  have hEX := hEF.trans hF
  have hs : ∀ z ∈ E, H (G^[q] z) = (f y)^[q] (H z) := fun z hz => push_iter hd q (hE z hz)
  have hcF : closure E ⊆ F := hQ.2.2
  have hEc : IsCompact (closure E) := hQ.2.1
  have hcl : closure (H '' E) ⊆ H '' closure E := closure_minimal (image_mono subset_closure) (hEc.image_of_continuousOn (hc.mono (hcF.trans hF))).isClosed
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, -⟩ := id hQ
  have key : ∀ z ∈ E, ∃ t ∈ ball (0 : ℂ) 1, ψ t = z := fun z hz => by rwa [← h1.image] at hz
  have mE : ∀ t ∈ ball (0 : ℂ) 1, ψ t ∈ E := fun t ht => by rw [← h1.image]; exact mem_image_of_mem ψ ht
  have two : ∀ s ∈ ball (0 : ℂ) 1, ∀ t ∈ ball (0 : ℂ) 1, G^[q] (ψ s) = G^[q] (ψ t) → s = t ∨ s = -t := fun s hs' t ht e => by
    rw [h3 s hs', h3 t ht] at e
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (h2.inj (sq_mem_ball hs') (sq_mem_ball ht) e)
  constructor
  · refine ql_of_top ParaJ.riemann hq ⟨img_op hc hi hEX hQ.isOpen, img_op hc hi hF (McL.QE.opV hQe), img_sc hX hc hi hEX (McL.QE.scU hQe), img_sc hX hc hi hF (McL.QE.scV hQe),
      (hEc.image_of_continuousOn (hc.mono (hcF.trans hF))).of_isClosed_subset isClosed_closure hcl, hcl.trans (image_mono hcF), ?_, fun A hA hAc => ?_, ⟨0, hQ.zero_mem, h0⟩, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [← hs z hz]; exact mem_image_of_mem H (hQ.mapsTo hz)
    · -- proper
      have hA' : IsCompact (F ∩ H ⁻¹' A) := by
        have e := (emb hX hc hi).isEmbedding.isCompact_iff (s := ((↑) : X → ℂ) ⁻¹' (F ∩ H ⁻¹' A))
        have e1 : ((↑) : X → ℂ) '' (((↑) : X → ℂ) ⁻¹' (F ∩ H ⁻¹' A)) = F ∩ H ⁻¹' A := by rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 (inter_subset_left.trans hF)
        have e2 : X.domRestrict H '' (((↑) : X → ℂ) ⁻¹' (F ∩ H ⁻¹' A)) = A := by
          rw [domRestrict_eq, image_comp, e1]
          exact Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) fun a ha => by obtain ⟨z, hz, rfl⟩ := hA ha; exact ⟨z, ⟨hz, ha⟩, rfl⟩
        rw [e2] at e
        rw [← e1]; exact (e.2 hAc).image continuous_subtype_val
      have h5 := (McL.QE.proper hQe inter_subset_left hA').image_of_continuousOn (hc.mono (inter_subset_left.trans hEX))
      convert h5 using 1
      ext w
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hw⟩
        exact ⟨z, ⟨hz, hQ.mapsTo hz, by rw [mem_preimage, hs z hz]; exact hw⟩, rfl⟩
      · rintro ⟨z, ⟨hz, -, hw⟩, rfl⟩
        exact ⟨mem_image_of_mem H hz, by rw [mem_preimage, ← hs z hz]; exact hw⟩
    · -- the critical point
      rintro _ ⟨z, hz, rfl⟩ hdz
      obtain ⟨t, ht, rfl⟩ := key z hz
      by_contra hne
      have ht0 : t ≠ 0 := fun h => hne (by rw [h, h1.zero, h0])
      set B : Set ℂ := ball 0 1 ∩ ball t ‖t‖ with hB
      have hBo : IsOpen B := isOpen_ball.inter isOpen_ball
      have htB : t ∈ B := ⟨ht, mem_ball_self (norm_pos_iff.2 ht0)⟩
      have hBE : ψ '' B ⊆ E := by rintro _ ⟨s, hs', rfl⟩; exact mE s hs'.1
      have o1 : IsOpen (H '' (ψ '' B)) := img_op hc hi (hBE.trans hEX) (img_op h1.diff.continuousOn h1.inj inter_subset_left hBo)
      refine Koebe.deriv_ne_zero_of_injOn o1 (Pseudo.f_iter_diff y q).differentiableOn ?_ (mem_image_of_mem H (mem_image_of_mem ψ htB)) hdz
      rintro _ ⟨_, ⟨s, hs', rfl⟩, rfl⟩ _ ⟨_, ⟨s', hs'', rfl⟩, rfl⟩ e
      rw [← hs _ (mE s hs'.1), ← hs _ (mE s' hs''.1)] at e
      have e1 := hi (hF (hQ.mapsTo (mE s hs'.1))) (hF (hQ.mapsTo (mE s' hs''.1))) e
      rcases two s hs'.1 s' hs''.1 e1 with h | h
      · rw [h]
      · exfalso
        have a1 := mem_ball_iff_norm.1 hs'.2
        have a2 := mem_ball_iff_norm.1 hs''.2
        have a3 : ‖(2 : ℂ) * t‖ ≤ ‖s - t‖ + ‖s' - t‖ := by
          have : (2 : ℂ) * t = -((s - t) + (s' - t)) := by rw [h]; ring
          rw [this, norm_neg]; exact norm_add_le _ _
        rw [norm_mul, Complex.norm_ofNat] at a3
        linarith
    · -- the degree
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ ball (0 : ℂ) 1, φ u = v := by rwa [← h2.image] at hv
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
      refine (encard_le_encard (t := {H (ψ t), H (ψ (-t))}) ?_).trans (encard_insert_le _ _ |>.trans (by rw [encard_singleton]; norm_num))
      rintro _ ⟨⟨z, hz, rfl⟩, hw⟩
      obtain ⟨s, hs', rfl⟩ := key z hz
      rw [mem_preimage, mem_singleton_iff, ← hs _ hz] at hw
      have e1 := hi (hF (hQ.mapsTo hz)) (hF hv) hw
      rw [h3 s hs'] at e1
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h2.inj (sq_mem_ball hs') hu e1) with h | h <;> simp [h]
  · -- the filled Julia set
    have it : ∀ z, ∀ n, (∀ m < n, (G^[q])^[m] z ∈ E) → ((f y)^[q])^[n] (H z) = H ((G^[q])^[n] z) := fun z n => by
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun h => by rw [iterate_succ_apply', ih fun m hm => h m (hm.trans n.lt_succ_self), ← hs _ (h n n.lt_succ_self), ← iterate_succ_apply' (G^[q])]
    refine Subset.antisymm (fun w hw => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ := hw 0
      refine ⟨z, fun n => ?_, rfl⟩
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | n
        · exact hz
        have h5 := hw (n + 1)
        rw [it z (n + 1) ih] at h5
        obtain ⟨x, hx, e⟩ := h5
        have h6 : (G^[q])^[n + 1] z ∈ F := by rw [iterate_succ_apply']; exact hQ.mapsTo (ih n n.lt_succ_self)
        rwa [← hi (hEX hx) (hF h6) e]
    · rintro _ ⟨z, hz, rfl⟩ n
      rw [it z n fun m _ => hz m]; exact mem_image_of_mem H (hz n)

/-! ## 3. Hybrid conjugacies on open sets -/

/-- `H : X → ℂ` is a hybrid conjugacy from `G` on `W ⊆ X` to `f_y`; `K` is the set where it is conformal -/
structure Cnj (G : ℂ → ℂ) (W X K : Set ℂ) (y : ℂ) (H : ℂ → ℂ) : Prop where
  isOpen : IsOpen X
  sub : W ⊆ X
  zero : H 0 = 0
  dyn : ∀ z ∈ W, H (G z) = f y (H z)
  mqc : ∃ L, MQc X H L
  det : ∀ᵐ z, z ∈ X → DifferentiableAt ℝ H z ∧ 0 < (fderiv ℝ H z).det
  nul : ∀ P : ℂ → Prop, (∀ᵐ w, P w) → ∀ᵐ z, z ∈ X → P (H z)
  hol : ∀ᵐ z, z ∈ K → DifferentiableAt ℂ H z

lemma Cnj.cont (C : Cnj G W X K y H) : ContinuousOn H X := let ⟨_, h⟩ := C.mqc; h.cont
lemma Cnj.inj (C : Cnj G W X K y H) : InjOn H X := let ⟨_, h⟩ := C.mqc; h.inj

/-- **the class of a restriction and of its push-forward agree** -/
theorem Cnj.pull (C : Cnj G W X K y H) (hq : 1 ≤ q) (hQ : QL G^[q] E F) (hF : F ⊆ X) (hE : ∀ z ∈ E, ∀ i < q, G^[i] z ∈ W) (hK : Kf G^[q] E ⊆ K) {x : ℂ} (hx : Cls x (f y)^[q] (H '' E)) : Cls x G^[q] E := by
  obtain ⟨hQ', hKf⟩ := ql_push C.isOpen C.cont C.inj C.zero C.dyn hq hQ hF hE
  have hEX : E ⊆ X := hQ.subset.trans hF
  have hKE : Kf G^[q] E ⊆ E := Kf_subset
  have hs : ∀ z ∈ E, H (G^[q] z) = (f y)^[q] (H z) := fun z hz => push_iter C.dyn q (hE z hz)
  have hKm : MeasurableSet (Kf G^[q] E) := hQ.isCompact_Kf.measurableSet
  obtain ⟨h0, hcn, N, h, L, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hx
  rw [hKf] at h0 hcn a2 a8 a9
  have hinj := C.inj
  have z0 : (0 : ℂ) ∈ Kf G^[q] E := by
    obtain ⟨z, hz, e⟩ := h0
    rwa [← hinj (hEX (hKE hz)) (hEX hQ.zero_mem) (e.trans C.zero.symm)]
  -- connectedness
  have hcK : IsConnected (Kf G^[q] E) := by
    have e1 : ((↑) : X → ℂ) '' (((↑) : X → ℂ) ⁻¹' Kf G^[q] E) = Kf G^[q] E := by rw [Subtype.image_preimage_coe]; exact inter_eq_right.2 (hKE.trans hEX)
    have e2 : H '' Kf G^[q] E = X.domRestrict H '' (((↑) : X → ℂ) ⁻¹' Kf G^[q] E) := by rw [domRestrict_eq, image_comp, e1]
    refine ⟨⟨0, z0⟩, ?_⟩
    rw [← e1]
    refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
    have := hcn.isPreconnected
    rw [e2] at this
    exact (emb C.isOpen C.cont hinj).isInducing.isPreconnected_image.1 this
  obtain ⟨L₁, hL₁⟩ := C.mqc
  have hN' : IsOpen (E ∩ H ⁻¹' N) := (C.cont.mono hEX).isOpen_inter_preimage hQ.isOpen a1
  have hN'X : E ∩ H ⁻¹' N ⊆ X := inter_subset_left.trans hEX
  obtain ⟨L₂, hL₂⟩ := Str.comp (⟨a1, a3, a4, a5⟩ : MQc N h L) (Str.mono hL₁ hN' hN'X) fun z hz => hz.2
  have a6' := (ae_restrict_iff' a1.measurableSet).1 a6
  have hKm' : MeasurableSet (H '' Kf G^[q] E) := (hQ.isCompact_Kf.image_of_continuousOn (C.cont.mono (hKE.trans hEX))).measurableSet
  have a9' := (ae_restrict_iff' hKm').1 a9
  refine ⟨z0, hcK, E ∩ H ⁻¹' N, fun z => h (H z), L₂, hN', fun z hz => ⟨hKE hz, a2 (mem_image_of_mem H hz)⟩, hL₂.cont, hL₂.inj, hL₂.met, ?_, ?_, ?_, ?_⟩
  · refine (ae_restrict_iff' hN'.measurableSet).2 ?_
    filter_upwards [C.det, C.nul _ a6'] with z b1 b2 hz
    obtain ⟨c1, c2⟩ := b1 (hN'X hz)
    have c3 := b2 (hN'X hz) hz.2
    have c4 : DifferentiableAt ℝ h (H z) := by
      by_contra h4
      rw [fderiv_zero_of_not_differentiableAt h4, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_zero, LinearMap.det_zero''] at c3; exact lt_irrefl _ c3
    rw [show (fun z => h (H z)) = h ∘ H from rfl, fderiv_comp z c4 c1, Str.det_comp]
    exact mul_pos c3 c2
  · rintro z ⟨hz, hzN⟩ ⟨-, hz2⟩
    show h (H (G^[q] z)) = f x (h (H z))
    have h5 : H (G^[q] z) ∈ N := hz2
    rw [hs z hz] at h5 ⊢
    exact a7 _ hzN h5
  · rw [← a8, image_image]
  · refine (ae_restrict_iff' hKm).2 ?_
    filter_upwards [C.nul _ a9', C.hol] with z b1 b2 hz
    exact (b1 (hEX (hKE hz)) (mem_image_of_mem H hz)).comp z (b2 (hK hz))

lemma Cnj.mono (C : Cnj G W X K y H) {W' X' K' : Set ℂ} (hX : IsOpen X') (h1 : X' ⊆ X) (h2 : W' ⊆ W) (h3 : W' ⊆ X') (h4 : K' ⊆ K) : Cnj G W' X' K' y H :=
  ⟨hX, h3, C.zero, fun z hz => C.dyn z (h2 hz), let ⟨L, h⟩ := C.mqc; ⟨L, Str.mono h hX h1⟩, C.det.mono fun _ h hz => h (h1 hz), fun P hP => (C.nul P hP).mono fun _ h hz => h (h1 hz), C.hol.mono fun _ h hz => h (h4 hz)⟩

/-- the conjugacies from the coordinates of `TnE`, conformal on `T` in the coordinate -/
theorem cnj_of {ψ φ χ p : ℂ → ℂ} {W' X' T : Set ℂ} {R ρ L : ℝ} (S : TnE.Co G ψ φ χ p W' X' R ρ) {h : ℂ ≃ₜ ℂ} (C : TnE.Cj p ρ L h y) (Hh : ∀ᵐ x, x ∈ T → DifferentiableAt ℂ h x) :
    Cnj G (ψ '' TnE.Dk ρ) X' (X' ∩ χ ⁻¹' T) y (fun z => h (χ z)) := by
  have hXo : IsOpen X' := HC.isOpen_unif S.tgt
  have hχi : InjOn χ X' := fun a ha b hb e => by rw [← S.right a ha, ← S.right b hb, e]
  have hDb : TnE.Dk ρ ⊆ ball (0 : ℂ) 1 := fun w hw => mem_ball_zero_iff.2 (S.pair.dk hw)
  have hWX : W' ⊆ X' := S.ql.subset
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdχ : ∀ z ∈ X', HasDerivAt χ (deriv χ z) z ∧ deriv χ z ≠ 0 := fun z hz' =>
    ⟨(S.dχ.differentiableAt (hXo.mem_nhds hz')).hasDerivAt, Koebe.deriv_ne_zero_of_injOn hXo S.dχ hχi hz'⟩
  have hae : ∀ {P : ℂ → Prop}, (∀ᵐ w, P w) → ∀ᵐ z, z ∈ X' → P (χ z) := fun {P} hP => by
    have h1 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ((S.tgt.diff.restrictScalars ℝ).mono (inter_subset_right (s := {w | ¬ P w}))) (measure_mono_null inter_subset_left (ae_iff.1 hP))
    refine measure_mono_null ?_ h1
    intro z hz
    obtain ⟨hzV, hz⟩ := Classical.not_imp.1 hz
    exact ⟨χ z, ⟨hz, S.mχ hzV⟩, S.right z hzV⟩
  refine ⟨hXo, ?_, ?_, ?_, ?_, ?_, fun P hP => ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; exact hWX (S.mψ (hDb hw))
  · have := S.eq 0 b0
    rw [S.src.zero] at this
    show h (χ 0) = 0
    rw [this]; exact C.zero
  · rintro _ ⟨w, hw, rfl⟩
    show h (χ (G (ψ w))) = f y (h (χ (ψ w)))
    rw [S.dyn w (hDb hw), S.left _ (HC.sq_mem_ball (hDb hw)), S.eq w (hDb hw), C.dyn w hw]
  · obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric C.qc.1 C.qc
    obtain ⟨L₁, hL₁⟩ := Str.mqc_global hb
    exact Str.comp hL₁ (Str.of_hol hXo S.dχ hχi) (mapsTo_univ _ _)
  · filter_upwards [hae (TnE.ae_det C.qc)] with z h1 hz'
    obtain ⟨h2, h3⟩ := h1 hz'
    obtain ⟨h4, h5⟩ := hdχ z hz'
    obtain ⟨t1, -, t3⟩ := RingD.fderiv_hol h4
    refine ⟨h2.comp z t1, ?_⟩
    rw [show fderiv ℝ (fun z => h (χ z)) z = _ from (h2.hasFDerivAt.comp z t1.hasFDerivAt).fderiv, Str.det_comp, t3]
    have := norm_pos_iff.2 h5
    positivity
  · have h1 : ∀ᵐ w, P (h w) := TnE.ae_symm (D := h.symm) (P := P) (Str.symm_geometric C.qc) hP
    exact hae (P := fun w => P (h w)) h1
  · filter_upwards [hae Hh] with z h1 hz'
    exact (h1 hz'.1 hz'.2).comp z (hdχ z hz'.1).1.differentiableAt

end MLC.Ar

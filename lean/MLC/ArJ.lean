module

public import MLC.ArH
public import MLC.ArI

@[expose] public section

/-! # Area of the boundary of `M`, X: invariant properties depend only on the class

* `has_path`: an invariant property of curves holds at `f_y` if and only if it holds at a normalized conjugate of `f_y`;
* `has_class`: **for `y ∈ ∂M`, it holds at a normalized quadratic-like map of class `y` if and only if it holds at `f_y`**;
* `nul_class`: **for `y ∈ ∂M`, a set is null at a normalized quadratic-like map of class `y` if and only if it is null at `f_y`.** -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Ly MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains

variable {Φ : (ℂ → M → Prop) → Prop} {y : M} {N A V₁ : Set ℂ}

/-- **an invariant property is constant along the path** -/
theorem has_path (I : Inv y Φ) {b : BeltramiCoeff} {E : ℂ ≃ₜ ℂ} {R' : ℝ} (hy : (y : ℂ) ∈ frontier M) (hE : IsPrincipalSolution b E) (hb : ∀ z, R' < ‖z‖ → b.μ z = 0) (h0 : E 0 = 0) (hol : ∀ᵐ z, z ∈ FJ y → b.μ z = 0) (hN : IsOpen N)
    (hinv : ∀ᵐ z, z ∈ N → b.μ (f y z) * conj (2 * z) = b.μ z * (2 * z)) (hA : QL (f y) A V₁) (hAN : closure A ⊆ N) (hK : FJ y ⊆ A) :
    Has Φ y (Gm y (Ly.nmz y E)) (Ly.nmz y E '' A) ↔ Has Φ y (f y) A := by
  have hyM : (y : ℂ) ∈ M := y.2
  have h0N : (0 : ℂ) ∈ N := hAN (subset_closure hA.zero_mem)
  have hN0 := hN.mem_nhds h0N
  have hc := fam_cj hb hyM hol hN hinv
  have hloc : IsLocallyConstant fun t : unitInterval => Has Φ y (Gm y (Ly.nmz y (Fam hb t))) (Ly.nmz y (Fam hb t) '' A) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => eventually_iff_seq_eventually.2 fun t ht => ?_
    obtain ⟨j1, j2⟩ := jt_of_unif (fam_cont hb ht)
    obtain ⟨i1, i2⟩ := nmz_cont (fun n => hc (t n)) (hc t₀) hN h0N j1 j2
    exact (has_step I hy (fun n => (hc (t n)).nmz hyM hN0) ((hc t₀).nmz hyM hN0).1 ((hc t₀).nmz hyM hN0).2 hN hA hAN hK i1 i2).mono fun n h => propext h
  have h1 := hloc.apply_eq_of_preconnectedSpace 1 0
  have e0 : Ly.nmz (y : ℂ) (Homeomorph.refl ℂ) = Homeomorph.refl ℂ := by
    have h2 : deriv (deriv (Gm (y : ℂ) (Homeomorph.refl ℂ))) 0 = 2 := nrm_two (g := f y) ((FinOrb.differentiable_f (y : ℂ)).analyticAt 0) PrimCopy.f_nrm
    have h3 : deriv (deriv (Gm (y : ℂ) (Homeomorph.refl ℂ))) 0 / 2 ≠ 0 := by rw [h2]; norm_num
    ext1 z; rw [nmz_of h3, mulH_apply, h2]; norm_num
  simp only [fam_one hb hE h0, fam_zero hb, e0] at h1
  rw [h1]
  have e1 : (Homeomorph.refl ℂ : ℂ → ℂ) '' A = A := by simp
  rw [e1]; rfl

/-- **an invariant property depends only on the class** -/
theorem has_class (I : Inv y Φ) {g : ℂ → ℂ} {V' V : Set ℂ} (hy : (y : ℂ) ∈ frontier M) (hg : QL g V' V) (hn : Nrm g) (hc : Cls y g V') : Has Φ y g V' ↔ Has Φ y (f y) (ball 0 8) := by
  have hyM : (y : ℂ) ∈ M := y.2
  obtain ⟨H, O, G⟩ := glob hg hc
  obtain ⟨K, hH⟩ := G.qc
  set D := H.symm with hD
  have hDq : IsQCGeometric D K := symm_geometric hH
  have hD0 : D 0 = 0 := by rw [hD, Homeomorph.symm_apply_eq, G.zero]
  have hFO : FJ y ⊆ H '' O := by rw [← G.img]; exact image_mono G.sub
  have hOo : IsOpen (H '' O) := H.isOpenMap _ G.openO
  have hgm : ∀ z ∈ O, Gm y D z = g z := fun z hz => by
    rw [Gm, hD, H.symm_symm, ← G.dyn z hz, H.symm_apply_apply]
  -- the inverse straightening is conformal on the filled Julia set
  have hDh : ∀ᵐ w, w ∈ FJ y → DifferentiableAt ℂ D w := by
    have h1 : ∀ᵐ z, z ∈ Kf g V' → ∃ d, HasDerivAt D d (H z) := by
      filter_upwards [G.hol, ae_det hH] with z b1 b2 hz
      exact ⟨_, HasDerivAt.of_local_left_inverse H.symm.continuous.continuousAt (by rw [hD, H.symm_apply_apply]; exact (b1 hz).hasDerivAt) (deriv_ne (b1 hz) b2.2) (Eventually.of_forall H.apply_symm_apply)⟩
    filter_upwards [ae_symm hH h1] with w hw hwJ
    rw [H.apply_symm_apply] at hw
    exact (hw (G.iff.1 (by rwa [H.apply_symm_apply]))).choose_spec.differentiableAt
  -- the neighborhood
  have hfc : Continuous (f (y : ℂ)) := f_cont
  set N := H '' O ∩ (ball 0 4 ∩ f y ⁻¹' ball 0 4) with hN
  have hNo : IsOpen N := hOo.inter (isOpen_ball.inter (isOpen_ball.preimage hfc))
  have hF4 : FJ y ⊆ ball 0 4 := fun z hz => mem_ball_zero_iff.2 ((fj_bd hyM hz).trans_lt (by norm_num))
  have hFN : FJ y ⊆ N := fun z hz => ⟨hFO hz, hF4 hz, hF4 (fj_iff.2 hz)⟩
  have hql := PrimCopy.f_ql (PrimCopy.norm_two hyM)
  have hKf := PrimCopy.f_Kf (PrimCopy.norm_two hyM)
  obtain ⟨A, V₁, hA, hAN, hKA⟩ := hql.deep (by rw [hKf]; exact hyM) hNo (by rw [hKf]; exact hFN)
  rw [hKf] at hKA
  have hAN' : closure A ⊆ N := fun z hz => (hAN hz).1
  -- the truncation
  obtain ⟨E, b, R', a, hE, hb, ha, hE0, hDE⟩ := trunc hDq hD0 4
  have hDE' : ∀ z ∈ ball (0 : ℂ) 4, D z = a * E z := fun z hz => hDE z (mem_ball_zero_iff.1 hz).le
  have hEan : IsQCAnalytic E b := hE.isQCAnalytic
  have hmD : ∀ z ∈ ball (0 : ℂ) 4, mulH E ha z = D z := fun z hz => by rw [mulH_apply, hDE' z hz]
  have hmG : ∀ z ∈ N, Gm y (mulH E ha) (mulH E ha z) = g (D z) := fun z hz => by
    obtain ⟨⟨u, hu, rfl⟩, h2, h3⟩ := hz
    have : D (H u) = u := H.symm_apply_apply u
    rw [Gm, Homeomorph.symm_apply_apply, hmD _ h3, this, ← hgm u hu, Gm, hD, H.symm_symm]
  have hDN : IsOpen (D '' N) := D.isOpenMap _ hNo
  have hKD : Kf g V' ⊆ D '' N := fun z hz => ⟨H z, hFN (G.iff.2 hz), H.symm_apply_apply z⟩
  have hmg : EqOn (Gm y (mulH E ha)) g (D '' N) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← hmG z hz, hmD z hz.2.1]
  have hDO : D '' N ⊆ V' := by rintro _ ⟨z, ⟨⟨u, hu, rfl⟩, -⟩, rfl⟩; rw [hD, H.symm_apply_apply]; exact G.le hu
  have hgd : ∀ z ∈ N, DifferentiableAt ℂ (Gm y (mulH E ha)) (mulH E ha z) := fun z hz => by
    have h1 : D z ∈ D '' N := mem_image_of_mem _ hz
    rw [hmD z hz.2.1]
    exact (hg.diff.differentiableAt (hg.isOpen.mem_nhds (hDO h1))).congr_of_eventuallyEq (hmg.eventuallyEq_of_mem (hDN.mem_nhds h1))
  -- the conjugate by `E`
  have hEd : ∀ p ∈ N, DifferentiableAt ℂ (Gm y E) (E p) := fun p hp => by
    have h1 := hgd p hp
    have e : Gm y E = fun w => a⁻¹ * Gm y (mulH E ha) (a * w) := by
      funext w; rw [gm_mul]; dsimp only; rw [mul_div_cancel_left₀ _ ha, inv_mul_cancel_left₀ ha]
    rw [e]
    exact (DifferentiableAt.comp (g := Gm y (mulH E ha)) (f := fun w => a * w) _ h1 (by fun_prop)).const_mul _
  have hinv := coeff_inv hEan hEd
  have hol : ∀ᵐ z, z ∈ FJ y → b.μ z = 0 := by
    filter_upwards [hDh, hEan.2.2, ae_det (geometric hEan)] with z a1 a2 a3 hz
    have h1 : (E : ℂ → ℂ) =ᶠ[𝓝 z] fun u => a⁻¹ * D u := by
      filter_upwards [isOpen_ball.mem_nhds (hF4 hz)] with u hu; rw [hDE' u hu, inv_mul_cancel_left₀ ha]
    have h2 : DifferentiableAt ℂ E z := ((a1 hz).const_mul _).congr_of_eventuallyEq h1
    rw [dz_hol h2] at a2
    exact (mul_eq_zero.1 a2.symm).resolve_right (dz_ne_zero a3.2)
  have h1 := has_path I hy hE hb hE0 hol hNo hinv hA hAN' hKA
  -- the normalization
  have h0N : (0 : ℂ) ∈ N := hFN hyM
  have hN0 := hNo.mem_nhds h0N
  have hCE : Cj y N E := cj_of_inv hyM hEan hE0 hol hNo hinv
  have hga : AnalyticAt ℂ g 0 := hg.diff.analyticAt (hg.isOpen.mem_nhds hg.zero_mem)
  have h0D : (0 : ℂ) ∈ D '' N := ⟨0, h0N, hD0⟩
  have h2 : deriv (deriv (Gm y (mulH E ha))) 0 = 2 := by
    rw [← nrm_two hga hn]
    exact ((hmg.eventuallyEq_of_mem (hDN.mem_nhds h0D)).deriv).deriv_eq
  have h3 : deriv (deriv (Gm y E)) 0 / 2 = a := by
    rw [gm_mul, scale2 ha (hCE.an0 hN0), div_eq_iff ha] at h2
    rw [h2]; ring
  have h4 : Ly.nmz y E = mulH E ha := by
    obtain ⟨h, e⟩ := hCE.nmz_eq hN0
    rw [e]; ext1 z; rw [mulH_apply, mulH_apply, h3]
  obtain ⟨c1, c2⟩ := hCE.nmz hyM hN0
  rw [h4] at h1 c1 c2
  have k1 := c1.kf hA hAN' hKA
  have k2 : (mulH E ha) '' FJ y = Kf g V' := by
    rw [← G.img, image_image]
    refine (image_congr (g := fun z => z) fun z hz => ?_).trans (image_id' _)
    rw [hmD _ (hF4 (G.iff.2 hz)), hD, H.symm_apply_apply]
  have k3 : Kf (Gm y (mulH E ha)) (mulH E ha '' A) = Kf g V' := k1.trans k2
  have q1 := c1.ql hA hAN'
  have r1 : Has Φ y g V' ↔ Has Φ y (Gm y (mulH E ha)) (mulH E ha '' A) :=
    ⟨has_congr I hg hn hc q1 hDN hKD hmg.symm k3.symm, has_congr I q1 c2 (c1.cls hyM hA hAN' hKA) hg hDN (k3 ▸ hKD) hmg k3⟩
  have k4 : Kf (f y) A = Kf (f y) (ball 0 8) := (kf_f hA hKA).trans hKf.symm
  have q2 := PrimCopy.f_cls hyM (fj_conn hyM)
  have r2 : Has Φ y (f y) A ↔ Has Φ y (f y) (ball 0 8) :=
    ⟨has_congr I hA PrimCopy.f_nrm (q2.transfer k4 isOpen_univ (subset_univ _) fun _ _ => rfl) hql isOpen_univ (subset_univ _) (fun _ _ => rfl) k4, has_congr I hql PrimCopy.f_nrm q2 hA isOpen_univ (subset_univ _) (fun _ _ => rfl) k4.symm⟩
  rw [r1, h1, r2]

/-- **null depends only on the class** -/
theorem nul_class {g : ℂ → ℂ} {V' V : Set ℂ} (hy : (y : ℂ) ∈ frontier M) (hg : QL g V' V) (hn : Nrm g) (hc : Cls y g V') (S : Set M) : Nul S y g V' ↔ Nul S y (f y) (ball 0 8) :=
  has_class (inv_null hy S) hy hg hn hc

end MLC.Ar

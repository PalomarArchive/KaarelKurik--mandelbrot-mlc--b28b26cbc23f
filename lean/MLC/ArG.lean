module

public import MLC.LyB4
public import MLC.DhG
public import MLC.SdH

@[expose] public section

/-! # Area of the boundary of `M`, VII: conjugates of `f_y` by quasiconformal homeomorphisms

For a homeomorphism `E` of the plane, `Gm y E = E ∘ f_y ∘ E⁻¹`.
* `fold2`: a holomorphic map that is at most two-to-one near a critical point has a nonzero second derivative there;
* `Cj y N E`: `E` is `K`-quasiconformal, fixes `0`, is conformal almost everywhere on the filled Julia set, and `Gm y E` is holomorphic on `E (N)`, `N` a neighborhood of the filled Julia set. Then `Gm y E` has a quadratic-like restriction of class `y` (`Cj.ql`, `Cj.cls`);
* `coeff_inv`, `cj_of_inv`: the last condition says that the coefficient of `E` is `f_y`-invariant on `N`;
* `nmz`, `Cj.nmz_lim`: the normalized conjugates depend continuously on `E`. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Ly MLC.TnE MLC.Gehr MLC.BersR MLC.Mr MLC.Str MLC.Lit NoWanderingDomains
open MLC.FinOrb (Gr)

/-! ## 1. Local degree two -/

/-- **a holomorphic map that is at most two-to-one near a critical point has a nonzero second derivative there** -/
theorem fold2 {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (h1 : deriv G 0 = 0) (h2 : ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (0, 0, 0), G p.1 = G p.2.1 → G p.1 = G p.2.2 → p.1 = p.2.1 ∨ p.1 = p.2.2 ∨ p.2.1 = p.2.2) : deriv (deriv G) 0 ≠ 0 := by
  intro h3
  -- the order of vanishing is at least three
  set q : ℂ → ℂ := fun z => G z - G 0 with hq
  have hqa : AnalyticAt ℂ q 0 := hG.sub analyticAt_const
  have hdq : deriv q = deriv G := funext fun z => by rw [hq]; exact deriv_sub_const _
  have o1 : ((3 : ℕ) : ℕ∞) ≤ analyticOrderAt q 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hqa]
    intro i hi
    interval_cases i
    · rw [iteratedDeriv_zero, hq]; simp
    · rw [iteratedDeriv_one, hdq, h1]
    · rw [iteratedDeriv_succ, iteratedDeriv_one, hdq, h3]
  -- a test: three points with equal values
  have key : ∀ {P : ℂ → Prop} {p₁ p₂ p₃ : ℂ → ℂ}, (∃ᶠ s in 𝓝[≠] (0 : ℂ), P s) → Tendsto p₁ (𝓝[≠] 0) (𝓝 0) → Tendsto p₂ (𝓝[≠] 0) (𝓝 0) → Tendsto p₃ (𝓝[≠] 0) (𝓝 0) →
      (∀ᶠ s in 𝓝[≠] (0 : ℂ), G (p₁ s) = G (p₂ s) ∧ G (p₁ s) = G (p₃ s) ∧ p₁ s ≠ p₂ s ∧ p₁ s ≠ p₃ s ∧ p₂ s ≠ p₃ s) → False := fun {P p₁ p₂ p₃} hP t1 t2 t3 h4 => by
    obtain ⟨s, -, ⟨a1, a2, a3, a4, a5⟩, a6⟩ := (hP.and_eventually (h4.and ((t1.prodMk_nhds (t2.prodMk_nhds t3)).eventually h2))).exists
    rcases a6 a1 a2 with h | h | h
    · exact a3 h
    · exact a4 h
    · exact a5 h
  have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), True := by simpa using (inferInstance : (𝓝[≠] (0 : ℂ)).NeBot)
  have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hml : ∀ c : ℂ, Tendsto (fun s : ℂ => c * s) (𝓝[≠] 0) (𝓝 0) := fun c => by simpa using hid.const_mul c
  by_cases ht : analyticOrderAt q 0 = ⊤
  · -- a constant map
    have h4 : ∀ᶠ z in 𝓝 (0 : ℂ), G z = G 0 := (analyticOrderAt_eq_top.1 ht).mono fun z hz => sub_eq_zero.1 hz
    refine key hfr hid (hml 2) (hml 3) ?_
    filter_upwards [hid.eventually h4, (hml 2).eventually h4, (hml 3).eventually h4, self_mem_nhdsWithin] with s a1 a2 a3 (a4 : s ≠ 0)
    exact ⟨a1.trans a2.symm, a1.trans a3.symm, fun e => a4 (by linear_combination -e), fun e => a4 (by linear_combination -e / 2), fun e => a4 (by linear_combination -e)⟩
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
    have hn3 : 3 ≤ n := by rw [← hn] at o1; exact_mod_cast o1
    have hn0 : n ≠ 0 := by omega
    obtain ⟨u, hu, hu0, he⟩ := (hqa.analyticOrderAt_eq_natCast).1 hn.symm
    -- an `n`-th root of the unit
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (u 0) (Nat.pos_of_ne_zero hn0)
    have hr0 : r ≠ 0 := fun h => hu0 (by rw [← hr, h, zero_pow hn0])
    set v : ℂ → ℂ := fun z => r * exp (Complex.log (u z / u 0) / n) with hv
    have hsl : u 0 / u 0 ∈ slitPlane := by rw [div_self hu0]; exact one_mem_slitPlane
    have hva : AnalyticAt ℂ v 0 := analyticAt_const.mul (((hu.div analyticAt_const hu0).clog hsl).div analyticAt_const (Nat.cast_ne_zero.2 hn0)).cexp
    have hv0 : v 0 = r := by rw [hv]; simp [div_self hu0]
    have hvn : ∀ᶠ z in 𝓝 (0 : ℂ), v z ^ n = u z := by
      filter_upwards [hu.continuousAt.eventually_ne hu0] with z hz
      rw [hv]; dsimp only
      rw [mul_pow, hr, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn0), exp_log (div_ne_zero hz hu0), mul_div_cancel₀ _ hu0]
    set w : ℂ → ℂ := fun z => z * v z with hw
    have hwa : AnalyticAt ℂ w 0 := analyticAt_id.mul hva
    have hwd : HasStrictDerivAt w r 0 := by
      have a1 := hwa.hasStrictDerivAt
      have a2 : HasDerivAt w (1 * v 0 + 0 * deriv v 0) 0 := (hasDerivAt_id (0 : ℂ)).mul hva.differentiableAt.hasDerivAt
      rwa [a2.deriv, hv0, one_mul, zero_mul, add_zero] at a1
    have hw0 : w 0 = 0 := by rw [hw]; simp
    have hGw : ∀ᶠ z in 𝓝 (0 : ℂ), G z = w z ^ n + G 0 := by
      filter_upwards [he, hvn] with z a1 a2
      have a3 : G z - G 0 = (z - 0) ^ n * u z := a1
      rw [hw]; dsimp only; rw [mul_pow, a2]; rw [sub_zero] at a3; linear_combination a3
    set ψ := hwd.localInverse w r 0 hr0 with hψ
    have hψr := hwd.eventually_right_inverse hr0
    have hψc : Tendsto ψ (𝓝 0) (𝓝 0) := by
      have a1 := (hwd.to_localInverse hr0).hasDerivAt.continuousAt.tendsto
      have a2 : ψ (w 0) = 0 := (hwd.eventually_left_inverse hr0).self_of_nhds
      rw [hw0] at a1 a2
      rwa [← hψ, a2] at a1
    rw [hw0] at hψr
    obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω n := ⟨_, Complex.isPrimitiveRoot_exp n hn0⟩
    have hω1 : ω ≠ 1 := hω.ne_one (by omega)
    have hω0 : ω ≠ 0 := hω.ne_zero hn0
    have hω2 : ω ^ 2 ≠ 1 := fun h => absurd (Nat.le_of_dvd two_pos (hω.dvd_of_pow_eq_one 2 h)) (by omega)
    refine key hfr (hψc.comp hid) (hψc.comp (hml ω)) (hψc.comp (hml (ω ^ 2))) ?_
    filter_upwards [hid.eventually hψr, (hml ω).eventually hψr, (hml (ω ^ 2)).eventually hψr, (hψc.comp hid).eventually hGw, (hψc.comp (hml ω)).eventually hGw, (hψc.comp (hml (ω ^ 2))).eventually hGw, self_mem_nhdsWithin] with s a1 a2 a3 b1 b2 b3 (hs : s ≠ 0)
    have c1 : w (ψ s) = s := a1
    have c2 : w (ψ (ω * s)) = ω * s := a2
    have c3 : w (ψ (ω ^ 2 * s)) = ω ^ 2 * s := a3
    simp only [Function.comp] at b1 b2 b3 ⊢
    refine ⟨?_, ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · rw [b1, b2, c1, c2, mul_pow, hω.pow_eq_one, one_mul]
    · rw [b1, b3, c1, c3, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul, hω.pow_eq_one, one_pow, one_mul]
    · have := congrArg w e; rw [c1, c2] at this
      exact hω1 (mul_right_cancel₀ hs (by rw [one_mul]; exact this.symm))
    · have := congrArg w e; rw [c1, c3] at this
      exact hω2 (mul_right_cancel₀ hs (by rw [one_mul]; exact this.symm))
    · have := congrArg w e; rw [c2, c3] at this
      have h5 := mul_right_cancel₀ hs this
      exact hω1 (mul_left_cancel₀ hω0 (by rw [mul_one, ← sq]; exact h5.symm))

/-! ## 2. Conjugates -/

variable {y : ℂ} {N A V₁ : Set ℂ} {E : ℂ ≃ₜ ℂ}

/-- `E` is conformal on the filled Julia set of `f_y`, and the conjugate of `f_y` by `E` is holomorphic on `E (N)` -/
structure Cj (y : ℂ) (N : Set ℂ) (E : ℂ ≃ₜ ℂ) : Prop where
  qc : ∃ K, IsQCGeometric E K
  zero : E 0 = 0
  hol : ∀ᵐ z, z ∈ FJ y → dzbar E z = 0
  an : ∀ p ∈ N, DifferentiableAt ℂ (Gm y E) (E p)

lemma Cj.dt (C : Cj y N E) (hy : y ∈ M) : ∃ K, Dt y y E.symm E K := by
  obtain ⟨K, hK⟩ := C.qc
  refine ⟨K, hK, C.zero, C.hol, differentiableOn_id.congr fun z hz => ?_⟩
  have : Bc y y (E.symm z) = E.symm z := (Bo_spec hy (fjp.1 hz)).2
  rw [this, E.apply_symm_apply]; rfl

lemma Cj.symm_zero (C : Cj y N E) : E.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, C.zero]

lemma Cj.an0 (C : Cj y N E) (hN : N ∈ 𝓝 0) : AnalyticAt ℂ (Gm y E) 0 := by
  rw [analyticAt_iff_eventually_differentiableAt]
  have h1 : Tendsto E.symm (𝓝 0) (𝓝 0) := by simpa [C.symm_zero] using E.symm.continuous.tendsto 0
  filter_upwards [h1.eventually hN] with w hw
  simpa using C.an _ hw

lemma gm_eq {a b : ℂ} (h : Gm y E a = Gm y E b) : E.symm a = E.symm b ∨ E.symm a = -E.symm b :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel (E.injective h))

lemma Cj.two (C : Cj y N E) (hN : N ∈ 𝓝 0) : deriv (deriv (Gm y E)) 0 ≠ 0 := by
  refine fold2 (C.an0 hN) (gm_crit C.zero (C.an0 hN)) (.of_forall fun p h1 h2 => ?_)
  rcases gm_eq h1 with a | a
  · exact .inl (E.symm.injective a)
  rcases gm_eq h2 with b | b
  · exact .inr (.inl (E.symm.injective b))
  · exact .inr (.inr (E.symm.injective (neg_injective (a.symm.trans b))))

lemma disk_img (E : ℂ ≃ₜ ℂ) {V : Set ℂ} (h : Funnel.IsDisk V) : Funnel.IsDisk (E '' V) :=
  ⟨E.isOpenMap _ h.1, h.2.1.image _ E.continuous.continuousOn, by rw [← image_compl_eq E.bijective]; exact h.2.2.image _ E.continuous.continuousOn⟩

lemma f_cont : Continuous (f y) := by unfold f; fun_prop

/-- **the conjugate map is quadratic-like** -/
theorem Cj.ql (C : Cj y N E) (hA : QL (f y) A V₁) (hAN : closure A ⊆ N) : QL (Gm y E) (E '' A) (E '' V₁) := by
  have h0 : (0 : ℂ) ∈ A := hA.zero_mem
  have hN : N ∈ 𝓝 0 := mem_of_superset (hA.isOpen.mem_nhds h0) (subset_closure.trans hAN)
  have hAb : Bornology.IsBounded A := hA.2.1.isBounded.subset subset_closure
  have hVb : Bornology.IsBounded V₁ := by
    rw [← Primitive.ql_image hA]; exact (hA.2.1.image f_cont).isBounded.subset (image_mono subset_closure)
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := id hA
  have hcl : closure (E '' A) = E '' closure A := (E.image_closure A).symm
  have hG : ∀ z, Gm y E (E z) = E (f y z) := fun z => by rw [Gm, E.symm_apply_apply]
  refine Primitive.ql_of_proper MLC.Sd.riemannMapping (disk_img E (Primitive.isDisk_unif h1 hAb)) (disk_img E (Primitive.isDisk_unif h2 hVb)) ((hVb.isCompact_closure.image E.continuous).isBounded.subset (image_mono subset_closure))
    (by rw [hcl]; exact h4.image E.continuous) (by rw [hcl]; exact image_mono h5) ⟨0, h0, C.zero⟩ ?_ ?_ ?_ ?_ (div_ne_zero (C.two hN) two_ne_zero) (taylor2 (C.an0 hN) (gm_crit C.zero (C.an0 hN)))
  · rintro _ ⟨z, hz, rfl⟩; exact (C.an z (hAN (subset_closure hz))).differentiableWithinAt
  · rw [← Primitive.ql_image hA, image_image, image_image]; exact image_congr fun z _ => hG z
  · intro S hS hSc
    have a1 := Primitive.ql_proper hA (E ⁻¹' S) (fun z hz => by obtain ⟨w, hw, e⟩ := hS hz; rwa [← E.injective e]) (by rw [← E.image_symm]; exact hSc.image E.symm.continuous)
    convert a1.image E.continuous using 1
    ext z; constructor
    · rintro ⟨⟨w, hw, rfl⟩, h⟩; exact ⟨w, ⟨hw, by rw [mem_preimage, hG] at h; exact h⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by rw [mem_preimage, hG]; exact h⟩
  · rintro _ ⟨z, hz, rfl⟩ h
    have h6 : E (f y z) = E (f y 0) := by rw [← hG, h, ← hG, C.zero]
    have h7 : z ^ 2 = 0 := by have := E.injective h6; simp only [f] at this; linear_combination this
    rw [pow_eq_zero_iff two_ne_zero |>.1 h7, C.zero]

lemma Cj.cls (C : Cj y N E) (hy : y ∈ M) (hA : QL (f y) A V₁) (hAN : closure A ⊆ N) (hK : FJ y ⊆ A) : Cls y (Gm y E) (E '' A) :=
  gm_cls hy (C.dt hy).choose_spec (C.ql hA hAN) (image_mono hK)

lemma Cj.kf (C : Cj y N E) (hA : QL (f y) A V₁) (hAN : closure A ⊆ N) (hK : FJ y ⊆ A) : Kf (Gm y E) (E '' A) = E '' FJ y :=
  kf_gm ((C.ql hA hAN).2.1.isBounded.subset subset_closure) (image_mono hK)

/-! ## 3. Invariant coefficients -/

variable {b : BeltramiCoeff}

/-- the coefficient is invariant where the conjugate map is holomorphic -/
theorem coeff_inv (hE : IsQCAnalytic E b) (an : ∀ p ∈ N, DifferentiableAt ℂ (Gm y E) (E p)) : ∀ᵐ z, z ∈ N → b.μ (f y z) * conj (2 * z) = b.μ z * (2 * z) := by
  have hd := ae_det (geometric hE)
  filter_upwards [hd, ae_f (x := y) hd, hE.2.2, ae_f (x := y) hE.2.2] with z a1 a2 a3 a4 hz
  obtain ⟨b1, b2⟩ := Dh.wir_conj (A := E) (B := E) (g := f y) (G := Gm y E) (df z) (an z hz).hasDerivAt a1.1 a2.1 (.of_forall fun u => by simp only [Gm, E.symm_apply_apply])
  have h3 := dz_ne_zero a2.2
  refine mul_left_cancel₀ h3 ?_
  rw [a3, a4] at *
  linear_combination b2 - b.μ z * b1

/-- **an invariant coefficient gives a holomorphic conjugate map** -/
theorem cj_of_inv (hy : y ∈ M) (hE : IsQCAnalytic E b) (h0 : E 0 = 0) (hol : ∀ᵐ z, z ∈ FJ y → b.μ z = 0) (hN : IsOpen N) (hinv : ∀ᵐ z, z ∈ N → b.μ (f y z) * conj (2 * z) = b.μ z * (2 * z)) : Cj y N E := by
  have hq := geometric hE
  have hh : ∀ᵐ z, z ∈ FJ y → dzbar E z = 0 := by
    filter_upwards [hol, hE.2.2] with z a1 a2 hz using by rw [a2, a1 hz, zero_mul]
  obtain ⟨L, hL⟩ := mqc_global hE
  refine ⟨⟨_, hq⟩, h0, hh, gm_diff hq hh hN fun p hp hpJ => ?_⟩
  have hp0 : p ≠ 0 := fun h => hpJ (h ▸ hy)
  have hNo : IsOpen (HP p ∩ N) := (HP_open p).inter hN
  obtain ⟨L₂, hL₂⟩ := MLC.Str.comp (h := E) (s := f y) hL (of_hol hNo (fun w _ => (df w).differentiableAt.differentiableWithinAt) (fun a ha b hb e => HP_inj p ha.1 hb.1 (add_right_cancel e))) (mapsTo_univ _ _)
  have h1 := hol_quot hE hL₂ (by
    filter_upwards [ae_f (x := y) (ae_det hq), ae_f (x := y) hE.2.2, hinv] with z a1 a2 a3 hz
    obtain ⟨e1, e2⟩ := comp_right (F := E) (G := f y) a1.1 (df z)
    rw [e1, e2, a2]; linear_combination dz E (f y z) * a3 hz.2)
  exact h1.differentiableAt ((E.isOpenMap _ hNo).mem_nhds (mem_image_of_mem E ⟨mem_HP hp0, hp⟩))

/-! ## 4. Multiples and limits -/

lemma Cj.mul (C : Cj y N E) (hy : y ∈ M) {c : ℂ} (hc : c ≠ 0) : Cj y N (mulH E hc) := by
  have h1 := (C.dt hy).choose_spec.mul hc
  refine ⟨⟨_, h1.qc⟩, h1.zero, h1.hol, fun p hp => ?_⟩
  rw [gm_mul, mulH_apply]
  refine (DifferentiableAt.comp (g := Gm y E) (f := fun w => w / c) _ ?_ (by fun_prop)).const_mul c
  rw [mul_div_cancel_left₀ _ hc]; exact C.an p hp

lemma Cj.nmz_eq (C : Cj y N E) (hN : N ∈ 𝓝 0) : ∃ h, nmz y E = mulH E (c := deriv (deriv (Gm y E)) 0 / 2) h := ⟨_, nmz_of (div_ne_zero (C.two hN) two_ne_zero)⟩

lemma Cj.nmz (C : Cj y N E) (hy : y ∈ M) (hN : N ∈ 𝓝 0) : Cj y N (nmz y E) ∧ Nrm (Gm y (nmz y E)) := by
  obtain ⟨h, e⟩ := C.nmz_eq hN
  have h1 : Cj y N (Ly.nmz y E) := e ▸ C.mul hy h
  exact ⟨h1, nrm_of (h1.an0 hN) (gm_crit h1.zero (h1.an0 hN)) (nmz_two (div_ne_zero (C.two hN) two_ne_zero) (C.an0 hN))⟩

/-- uniform convergence of homeomorphisms gives joint convergence, also of the inverse maps -/
lemma jt_of_unif {E : ℕ → ℂ ≃ₜ ℂ} {E₀ : ℂ ≃ₜ ℂ} (h : TendstoUniformly (fun n => E n) E₀ atTop) : (∀ z, Jt (fun n => E n) E₀ z) ∧ ∀ z, Jt (fun n => (E n).symm) E₀.symm z := by
  refine ⟨(loc_iff E₀.continuous).1 h.tendstoLocallyUniformly, fun z => ?_⟩
  -- `E₀ (E n)⁻¹ w = w + o (1)`
  have h1 : Tendsto (fun u : ℕ × ℂ => E₀ ((E u.1).symm u.2)) (atTop ×ˢ 𝓝 z) (𝓝 z) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.1 h (ε / 2) (half_pos hε)).prod_mk (ball_mem_nhds z (half_pos hε))] with u hu
    have h2 := hu.1 ((E u.1).symm u.2)
    rw [(E u.1).apply_symm_apply] at h2
    have h3 := dist_triangle (E₀ ((E u.1).symm u.2)) u.2 z
    have h4 : dist u.2 z < ε / 2 := hu.2
    linarith
  have h2 := (E₀.symm.continuous.tendsto z).comp h1
  refine h2.congr fun u => ?_
  simp only [Function.comp, E₀.symm_apply_apply]

variable {Es : ℕ → ℂ ≃ₜ ℂ}

lemma cj_ev (hc : ∀ n, Cj y N (Es n)) (hN : IsOpen N) (h : ∀ z, Jt (fun n => (Es n).symm) E.symm z) {w : ℂ} (hw : E.symm w ∈ N) : ∀ᶠ u : ℕ × ℂ in atTop ×ˢ 𝓝 w, DifferentiableAt ℂ (Gm y (Es u.1)) u.2 := by
  have h2 : Tendsto (fun u : ℕ × ℂ => (Es u.1).symm u.2) (atTop ×ˢ 𝓝 w) (𝓝 (E.symm w)) := h w
  filter_upwards [h2.eventually (hN.mem_nhds hw)] with u hu
  simpa using (hc u.1).an _ hu

/-- **the normalized homeomorphisms converge** -/
theorem nmz_cont (hc : ∀ n, Cj y N (Es n)) (hE : Cj y N E) (hN : IsOpen N) (h0 : (0 : ℂ) ∈ N) (j1 : ∀ z, Jt (fun n => Es n) E z) (j2 : ∀ z, Jt (fun n => (Es n).symm) E.symm z) :
    (∀ z, Jt (fun n => Ly.nmz y (Es n)) (Ly.nmz y E) z) ∧ ∀ z, Jt (fun n => (Ly.nmz y (Es n)).symm) (Ly.nmz y E).symm z := by
  have hN0 := hN.mem_nhds h0
  obtain ⟨B, b1, b2, b3, b4, b5⟩ := jt_hol (gm_cont E) (gm_jt (y := y) (p := fun _ => y) tendsto_const_nhds j1 j2) (cj_ev hc hN j2 (w := 0) (by rwa [hE.symm_zero]))
  have b8 := ((b5.deriv b3 b1).deriv (b3.mono fun n hn => hn.deriv b1) b1).tendsto_at b2
  have h2 := hE.two hN0
  set a := 2 / deriv (deriv (Gm y E)) 0 with ha
  have hai : a⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero two_ne_zero h2)
  have e2 : 2 / a = deriv (deriv (Gm y E)) 0 := by rw [ha]; field_simp
  obtain ⟨c1, c2, -⟩ := nmz_lim (p := fun _ => y) (D := Es) hai (by rw [e2]; exact b8) (fun n => (hc n).an0 hN0) j1 j2
  obtain ⟨h, e⟩ := hE.nmz_eq hN0
  have e3 : Ly.nmz y E = mulH E hai := by
    rw [e]; ext1 z; rw [mulH_apply, mulH_apply, ha, inv_div]
  rw [e3]; exact ⟨c1, c2⟩

end MLC.Ar

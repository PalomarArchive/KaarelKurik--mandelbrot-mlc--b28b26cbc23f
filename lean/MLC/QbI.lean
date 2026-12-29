module

public import MLC.QbG
public import MLC.DhH
public import MLC.ArH

@[expose] public section

/-! # The rate of convergence, I: holomorphic paths of conjugates

* `nm`: a map normalized by its second derivative at `0`; `nm_iter`: renormalizations compose without conditions on the domains;
* `tdiff`: a function `J (t, w)`, continuous, holomorphic in `w`, and holomorphic along one curve `w = e t`, is holomorphic in `t`;
* `cj_hol`: if the coefficient of `D` is `g`-invariant on `N`, then `D ∘ g ∘ D⁻¹` is holomorphic on `D (N)`;
* `Pth`, `exists_pth`: the homeomorphisms `k t` with coefficient `t μ`, for `|t| < r`: `k 0 = id`, `k 1` is the given one;
* `Pth.hol`: **the normalized iterates of `k t ∘ g ∘ (k t)⁻¹` are holomorphic in `t`.** -/

open Set Filter Topology Metric Complex Function MeasureTheory NoWanderingDomains
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Str

/-! ## 1. Normalization by the second derivative -/

/-- the coefficient of `z²` at `0` -/
def cf (h : ℂ → ℂ) : ℂ := deriv (deriv h) 0 / 2

/-- the multiple of `h`, conjugate to `h`, with coefficient `1` -/
def nm (h : ℂ → ℂ) : ℂ → ℂ := fun z => cf h * h (z / cf h)

lemma cf_congr {h h' : ℂ → ℂ} (e : h =ᶠ[𝓝 0] h') : cf h = cf h' := by rw [cf, cf, e.deriv.deriv_eq]

lemma cf_sc {μ : ℂ} (hμ : μ ≠ 0) (h : ℂ → ℂ) : cf (sc μ h) = μ * cf h := by
  have e1 : deriv (sc μ h) = fun z => deriv h (μ * z) := funext fun z => by
    have : sc μ h = fun z => μ⁻¹ * (fun z => h (μ * z)) z := rfl
    rw [this, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, inv_mul_cancel_left₀ hμ]
  rw [cf, cf, e1, deriv_comp_mul_left, mul_zero, smul_eq_mul]; ring

lemma nm_sc {μ : ℂ} (hμ : μ ≠ 0) (h : ℂ → ℂ) : nm (sc μ h) = nm h := funext fun z => by
  have e : μ * (z / (μ * cf h)) = z / cf h := by rw [← mul_div_assoc, mul_div_mul_left _ _ hμ]
  rw [nm, cf_sc hμ, sc, e, nm]
  rw [mul_comm μ (cf h), mul_assoc, mul_inv_cancel_left₀ hμ]

lemma nm_eq (h : ℂ → ℂ) : nm h = sc (cf h)⁻¹ h := funext fun z => by rw [nm, sc, inv_inv, div_eq_inv_mul]

/-- **renormalizations compose** -/
lemma nm_iter {h : ℂ → ℂ} (hc : cf h ≠ 0) (q : ℕ) : nm (nm h)^[q] = nm h^[q] := by
  have e : (nm h)^[q] = sc (cf h)⁻¹ h^[q] := funext fun z => by rw [nm_eq, sc_iterate (inv_ne_zero hc)]; rfl
  rw [e, nm_sc (inv_ne_zero hc)]

lemma cf_one {h : ℂ → ℂ} (ha : AnalyticAt ℂ h 0) (hn : Nrm h) : cf h = 1 := by
  rw [cf, Ly.nrm_two ha hn]; norm_num

/-! ## 2. The derivative in the parameter -/

/-- **a function that is continuous, holomorphic in `w`, and holomorphic along the curve `(t, e t)`, is holomorphic in `t`** -/
theorem tdiff {J : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)} (hO : IsOpen O) (hc : ContinuousOn J O) (hw : ∀ p ∈ O, DifferentiableAt ℂ (fun w => J (p.1, w)) p.2) {e : ℂ → ℂ} {t₀ : ℂ} (he : DifferentiableAt ℂ e t₀) (hm : (t₀, e t₀) ∈ O)
    (hJ : DifferentiableAt ℂ (fun t => J (t, e t)) t₀) : DifferentiableAt ℂ (fun t => J (t, e t₀)) t₀ := by
  set w₀ := e t₀ with hw₀
  obtain ⟨ρ, hρ, hρO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hm)
  have hsub : ∀ t ∈ closedBall t₀ ρ, ∀ w ∈ closedBall w₀ ρ, (t, w) ∈ O := fun t ht w hw' => hρO (by rw [← closedBall_prod_same]; exact ⟨ht, hw'⟩)
  have h0 : t₀ ∈ closedBall t₀ ρ := mem_closedBall_self hρ.le
  -- the difference to the map of time `t₀` is small on the disk
  have hu : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ w ∈ closedBall w₀ ρ, ‖J (t, w) - J (t₀, w)‖ ≤ ε := fun ε hε => by
    have h1 : UniformContinuousOn J (closedBall (t₀, w₀) ρ) := (isCompact_closedBall _ _).uniformContinuousOn_of_continuous (hc.mono hρO)
    obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
    filter_upwards [ball_mem_nhds t₀ hδ, closedBall_mem_nhds t₀ hρ] with t t1 t2 w hw'
    rw [← dist_eq_norm]
    refine (h2 (t, w) (by rw [← closedBall_prod_same]; exact ⟨t2, hw'⟩) (t₀, w) (by rw [← closedBall_prod_same]; exact ⟨h0, hw'⟩) ?_).le
    rw [Prod.dist_eq, dist_self]; exact max_lt t1 hδ
  have hec : Tendsto e (𝓝 t₀) (𝓝 w₀) := he.continuousAt
  -- Schwarz's lemma for the difference
  have hs : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ‖(J (t, e t) - J (t₀, e t)) - (J (t, w₀) - J (t₀, w₀))‖ ≤ ε * ‖e t - w₀‖ := fun ε hε => by
    filter_upwards [hu (ε * ρ / 2) (by positivity), hec.eventually (ball_mem_nhds w₀ hρ), closedBall_mem_nhds t₀ hρ] with t t1 t2 t3
    have h1 : DifferentiableOn ℂ (fun w => J (t, w) - J (t₀, w)) (ball w₀ ρ) := fun w hw' => by
      have b1 := hw (t, w) (hsub t t3 w (ball_subset_closedBall hw'))
      have b2 := hw (t₀, w) (hsub t₀ h0 w (ball_subset_closedBall hw'))
      exact (b1.sub b2).differentiableWithinAt
    have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ε * ρ) h1 (fun w hw' => by
      rw [mem_closedBall, dist_eq_norm]
      have a1 := t1 w (ball_subset_closedBall hw')
      have a2 := t1 w₀ (mem_closedBall_self hρ.le)
      exact (norm_sub_le _ _).trans (by linarith)) t2
    rw [dist_eq_norm, dist_eq_norm, mul_div_cancel_right₀ _ hρ.ne'] at h2
    exact h2
  have h3 : HasDerivAt (fun t => (J (t, e t) - J (t₀, e t)) - (J (t, w₀) - J (t₀, w₀))) 0 t₀ := by
    rw [hasDerivAt_iff_isLittleO]
    have h4 : (fun t => (J (t, e t) - J (t₀, e t)) - (J (t, w₀) - J (t₀, w₀))) =o[𝓝 t₀] fun t => e t - w₀ := by
      rw [Asymptotics.isLittleO_iff]; exact fun ε hε => hs ε hε
    refine (h4.trans_isBigO he.hasDerivAt.isBigO_sub).congr_left fun t => ?_
    simp [← hw₀]
  have h5 : DifferentiableAt ℂ (fun t => J (t₀, e t)) t₀ := DifferentiableAt.comp (g := fun w => J (t₀, w)) (f := e) t₀ (hw _ hm) he
  refine (((hJ.sub h5).sub h3.differentiableAt).add_const (J (t₀, w₀))).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [Pi.sub_apply]; ring

/-! ## 3. Conjugates -/

/-- the conjugate of `g` by `D` -/
def cj (D : ℂ ≃ₜ ℂ) (g : ℂ → ℂ) : ℂ → ℂ := fun w => D (g (D.symm w))

section
variable {D : ℂ ≃ₜ ℂ} {g : ℂ → ℂ} {N : Set ℂ}

lemma cj_img (z : ℂ) : cj D g (D z) = D (g z) := by rw [cj, D.symm_apply_apply]

lemma cj_iter (n : ℕ) : (cj D g)^[n] = cj D g^[n] := by
  induction n with
  | zero => funext z; simp [cj]
  | succ n ih => funext z; rw [iterate_succ_apply', ih, cj, cj, cj, D.symm_apply_apply, iterate_succ_apply']

lemma inj_near (hN : IsOpen N) (hg : DifferentiableOn ℂ g N) {p : ℂ} (hp : p ∈ N) (hd : deriv g p ≠ 0) : ∃ W, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧ InjOn g W := by
  have h1 : HasStrictDerivAt g (deriv g p) p := (hg.analyticAt (hN.mem_nhds hp)).hasStrictDerivAt
  have h3 := h1.hasStrictFDerivAt_equiv hd
  have h2 := (h3.toOpenPartialHomeomorph g).open_source.mem_nhds h3.mem_toOpenPartialHomeomorph_source
  obtain ⟨W, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 (inter_mem h2 (hN.mem_nhds hp))
  exact ⟨W, w2, w3, w1.trans inter_subset_right, fun a ha b hb e => (h3.toOpenPartialHomeomorph g).injOn (w1 ha).1 (w1 hb).1 e⟩

/-- null sets have null preimages -/
lemma ae_hol (hN : IsOpen N) (hg : DifferentiableOn ℂ g N) (hd : ∀ z ∈ N, z ≠ 0 → deriv g z ≠ 0) {P : ℂ → Prop} (hP : ∀ᵐ x, P x) : ∀ᵐ z, z ∈ N → P (g z) := by
  have h1 : volume {z | z ∈ N \ {0} ∧ ¬ P (g z)} = 0 := by
    refine measure_null_of_locally_null _ fun p hp => ?_
    obtain ⟨W, w1, w2, w3, w4⟩ := inj_near hN hg hp.1.1 (hd p hp.1.1 hp.1.2)
    have hWo : IsOpen (W \ {0}) := w1.sdiff isClosed_singleton
    have h2 := Tn.pre_null (N := W \ {0}) (ψ := g) (Str.of_hol hWo (hg.mono (sdiff_subset.trans w3)) (w4.mono sdiff_subset)) (.of_forall fun z hz => by
      rw [(RingD.fderiv_hol (hg.differentiableAt (hN.mem_nhds (w3 hz.1))).hasDerivAt).2.2]
      exact pow_pos (norm_pos_iff.2 (hd z (w3 hz.1) hz.2)) 2) hP
    refine ⟨_, inter_mem_nhdsWithin _ (hWo.mem_nhds ⟨w2, hp.1.2⟩), measure_mono_null ?_ (ae_iff.1 h2)⟩
    rintro z ⟨z1, z2⟩ h; exact z1.2 (h z2)
  have h0 : ∀ᵐ z : ℂ, z ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1, h0] with z a1 a2 hz
  by_contra h; exact a1 ⟨⟨hz, a2⟩, h⟩

/-- **an invariant coefficient gives a holomorphic conjugate** -/
theorem cj_hol {b : BeltramiCoeff} (hE : IsQCAnalytic D b) (hN : IsOpen N) (hg : DifferentiableOn ℂ g N) (hd : ∀ z ∈ N, z ≠ 0 → deriv g z ≠ 0)
    (hinv : ∀ᵐ z, z ∈ N → b.μ (g z) * conj (deriv g z) = b.μ z * deriv g z) : DifferentiableOn ℂ (cj D g) (D '' N) := by
  obtain ⟨L, hL⟩ := mqc_global hE
  have hq := geometric hE
  have hDo : ∀ {W : Set ℂ}, IsOpen W → IsOpen (D '' W) := fun h => D.isOpenMap _ h
  have away : ∀ p ∈ N, p ≠ 0 → DifferentiableAt ℂ (cj D g) (D p) := fun p hp hp0 => by
    obtain ⟨W, w1, w2, w3, w4⟩ := inj_near hN hg hp (hd p hp hp0)
    obtain ⟨L₂, hL₂⟩ := Str.comp (h := D) (s := g) hL (Str.of_hol w1 (hg.mono w3) w4) (mapsTo_univ _ _)
    refine (hol_quot hE hL₂ ?_).differentiableAt ((hDo w1).mem_nhds (mem_image_of_mem D w2))
    filter_upwards [ae_hol hN hg hd (TnE.ae_det hq), ae_hol hN hg hd hE.2.2, hinv] with z a1 a2 a3 hz
    have hzN := w3 hz
    obtain ⟨e1, e2⟩ := comp_right (F := D) (G := g) (a1 hzN).1 (hg.differentiableAt (hN.mem_nhds hzN)).hasDerivAt
    rw [e1, e2, a2 hzN]; linear_combination dz D (g z) * a3 hzN
  rintro _ ⟨p, hp, rfl⟩
  rcases eq_or_ne p 0 with rfl | hp0
  swap
  · exact (away p hp hp0).differentiableWithinAt
  have h1 : DifferentiableOn ℂ (cj D g) (D '' N \ {D 0}) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hz'⟩
    exact (away z hz fun h => hz' (by rw [h]; rfl)).differentiableWithinAt
  have h2 : ContinuousAt (cj D g) (D 0) := by
    refine D.continuous.continuousAt.comp (ContinuousAt.comp (g := g) (f := D.symm) ?_ D.symm.continuous.continuousAt)
    rw [D.symm_apply_apply]; exact (hg.differentiableAt (hN.mem_nhds hp)).continuousAt
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff ((hDo hN).mem_nhds (mem_image_of_mem D hp))).1 ⟨h1, h2⟩) _ (mem_image_of_mem D hp)
end

/-! ## 4. The path -/

/-- `k t`, `|t| < r`, are `Q`-quasiconformal homeomorphisms that depend holomorphically on `t`, with `k 0 = id`; they are conformal a.e. on `K` and conjugate `g` to maps that are holomorphic on the image of `N` -/
structure PthK (Q : ℝ) (g : ℂ → ℂ) (N K : Set ℂ) (r : ℝ) (k : ℂ → ℂ ≃ₜ ℂ) : Prop where
  op : IsOpen N
  dg : DifferentiableOn ℂ g N
  start : k 0 = Homeomorph.refl ℂ
  zero : ∀ t ∈ ball (0 : ℂ) r, k t 0 = 0
  qc : ∀ t ∈ ball (0 : ℂ) r, IsQCGeometric (k t) Q
  diff : ∀ z, DifferentiableOn ℂ (fun t => k t z) (ball 0 r)
  cts : ∀ t ∈ ball (0 : ℂ) r, ∀ z, ContinuousAt (fun p : ℂ × ℂ => k p.1 p.2) (t, z)
  cti : ∀ t ∈ ball (0 : ℂ) r, ∀ z, ContinuousAt (fun p : ℂ × ℂ => (k p.1).symm p.2) (t, z)
  an : ∀ t ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (cj (k t) g) (k t '' N)
  conf : ∀ t ∈ ball (0 : ℂ) r, ∀ᵐ z, z ∈ K → DifferentiableAt ℂ (k t) z

/-- the case `Q = 3` -/
abbrev Pth (g : ℂ → ℂ) (N K : Set ℂ) (r : ℝ) (k : ℂ → ℂ ≃ₜ ℂ) : Prop := PthK 3 g N K r k

lemma qcg_mono {F : ℂ → ℂ} {K K' : ℝ} (h : IsQCGeometric F K) (hK : K ≤ K') : IsQCGeometric F K' :=
  ⟨h.1.trans hK, h.2.1, fun Q => (h.2.2 Q).trans (by gcongr)⟩

lemma normInf_le {b : BeltramiCoeff} {κ : ℝ} (hκ : 0 ≤ κ) (hb : ∀ z, ‖b.μ z‖ ≤ κ) : eLpNormEssSup b.μ volume ≤ ENNReal.ofReal κ ∧ b.normInf ≤ κ := by
  have h := eLpNormEssSup_le_of_ae_bound (μ := volume) (f := b.μ) (.of_forall hb)
  exact ⟨h, ENNReal.toReal_le_of_le_ofReal hκ h⟩

/-- **the path to a given homeomorphism**, of any length `r` with `r κ ≤ σ < 1`, if the coefficient is at most `κ` -/
theorem exists_pthK {b : BeltramiCoeff} {F₁ : ℂ → ℂ} {R' κ r σ : ℝ} {g : ℂ → ℂ} {N K : Set ℂ} (hE : IsPrincipalSolution b F₁) (hs : ∀ z, R' < ‖z‖ → b.μ z = 0) (hκ : 0 ≤ κ) (hr1 : 1 < r) (hrκ : r * κ ≤ σ) (hσ : σ < 1) (hb : ∀ z, ‖b.μ z‖ ≤ κ)
    (hK : ∀ z ∈ K, b.μ z = 0) (hN : IsOpen N) (hg : DifferentiableOn ℂ g N) (hd : ∀ z ∈ N, z ≠ 0 → deriv g z ≠ 0) (hinv : ∀ᵐ z, z ∈ N → b.μ (g z) * conj (deriv g z) = b.μ z * deriv g z) :
    ∃ k : ℂ → ℂ ≃ₜ ℂ, PthK ((1 + σ) / (1 - σ)) g N K r k ∧ ∀ z, k 1 z = F₁ z - F₁ 0 := by
  have hr0 : 0 < r := one_pos.trans hr1
  have hσ0 : 0 ≤ σ := (mul_nonneg hr0.le hκ).trans hrκ
  obtain ⟨-, hbn⟩ := normInf_le hκ hb
  have hn0 := b.normInf_nonneg
  have htk : ∀ t ∈ ball (0 : ℂ) r, ‖t‖ * κ ≤ σ := fun t ht => (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le hκ).trans hrκ
  have hlt : ∀ t ∈ ball (0 : ℂ) r, ‖t‖ * b.normInf < 1 := fun t ht => by
    have := mul_le_mul_of_nonneg_left hbn (norm_nonneg t)
    linarith [htk t ht]
  obtain ⟨F, hF, hFa⟩ := mrmt_holomorphic_dependence_principal b hs
  classical
  set k : ℂ → ℂ ≃ₜ ℂ := fun t => if h : t ∈ ball (0 : ℂ) r then (ph (hF t (hlt t h))).trans (Homeomorph.subRight (F t 0)) else Homeomorph.refl ℂ with hk
  have kF : ∀ t ∈ ball (0 : ℂ) r, ∀ z, k t z = F t z - F t 0 := fun t ht z => by simp only [hk, dite_eq_left ht]; rfl
  have kq : ∀ t (ht : t ∈ ball (0 : ℂ) r), IsQCAnalytic (k t) (b.scale t (hlt t ht)) := fun t ht => by
    simp only [hk, dite_eq_left ht]; exact qca_sub (hF t (hlt t ht)).isQCAnalytic _
  have bs : ∀ t (ht : t ∈ ball (0 : ℂ) r) z, (b.scale t (hlt t ht)).μ z = t * b.μ z := fun t ht z => rfl
  have bn : ∀ t (ht : t ∈ ball (0 : ℂ) r), eLpNormEssSup (b.scale t (hlt t ht)).μ volume ≤ ENNReal.ofReal σ ∧ (b.scale t (hlt t ht)).normInf ≤ σ := fun t ht =>
    normInf_le hσ0 fun z => by
      rw [bs t ht, norm_mul]; exact (mul_le_mul_of_nonneg_left (hb z) (norm_nonneg t)).trans (htk t ht)
  have kg : ∀ t ∈ ball (0 : ℂ) r, IsQCGeometric (k t) ((1 + σ) / (1 - σ)) := fun t ht => qcg_mono (geometric (kq t ht)) (by
    have h1 := (bn t ht).2
    have h2 := (b.scale t (hlt t ht)).normInf_lt_one
    have h3 := (b.scale t (hlt t ht)).normInf_nonneg
    rw [BeltramiCoeff.K]; exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith))
  -- continuity
  have un : ∀ (t : ℕ → ℂ) (t₀ : ℂ), (∀ n, t n ∈ ball (0 : ℂ) r) → t₀ ∈ ball (0 : ℂ) r → Tendsto t atTop (𝓝 t₀) → TendstoUniformly (fun n => k (t n)) (k t₀) atTop := fun t t₀ ht ht₀ hl => by
    have h1 := isPrincipalSolution_tendstoUniformly_of_ae_tendsto (bs := fun n => b.scale (t n) (hlt _ (ht n))) (b := b.scale t₀ (hlt _ ht₀)) (k := σ) hσ0 hσ (fun n => (bn _ (ht n)).1) (bn _ ht₀).1
      (fun n z hz => by rw [bs _ (ht n), hs z hz, mul_zero]) (fun z hz => by rw [bs _ ht₀, hs z hz, mul_zero]) (.of_forall fun z => by simp only [bs _ (ht _), bs _ ht₀]; exact hl.mul_const _) (fun n => hF _ (hlt _ (ht n))) (hF _ (hlt _ ht₀))
    rw [Metric.tendstoUniformly_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 (ε / 2) (half_pos hε)] with n hn z
    have h2 := hn z
    have h3 := hn 0
    rw [kF _ ht₀, kF _ (ht n)]
    calc dist (F t₀ z - F t₀ 0) (F (t n) z - F (t n) 0) ≤ dist (F t₀ z) (F (t n) z) + dist (F t₀ 0) (F (t n) 0) := dist_sub_sub_le _ _ _ _
      _ < ε := by linarith
  have sq : ∀ t₀ ∈ ball (0 : ℂ) r, ∀ z, ∀ p : ℕ → ℂ × ℂ, Tendsto p atTop (𝓝 (t₀, z)) → Tendsto (fun n => k (p n).1 (p n).2) atTop (𝓝 (k t₀ z)) ∧ Tendsto (fun n => (k (p n).1).symm (p n).2) atTop (𝓝 ((k t₀).symm z)) := fun t₀ ht₀ z p hp => by
    have p1 : Tendsto (fun n => (p n).1) atTop (𝓝 t₀) := (continuous_fst.tendsto _).comp hp
    have p2 : Tendsto (fun n => (p n).2) atTop (𝓝 z) := (continuous_snd.tendsto _).comp hp
    have p3 := p1.eventually (isOpen_ball.mem_nhds ht₀)
    set t : ℕ → ℂ := fun n => if (p n).1 ∈ ball (0 : ℂ) r then (p n).1 else t₀ with ht
    have e : ∀ᶠ n in atTop, t n = (p n).1 := p3.mono fun n hn => ite_eq_left hn
    have ht' : ∀ n, t n ∈ ball (0 : ℂ) r := fun n => by
      simp only [ht]; split_ifs with h
      exacts [h, ht₀]
    obtain ⟨j1, j2⟩ := jt_of_unif (un t t₀ ht' ht₀ (p1.congr' (e.mono fun n h => h.symm)))
    exact ⟨((j1 z).at tendsto_id p2).congr' (e.mono fun n h => by simp only [id, h]), ((j2 z).at tendsto_id p2).congr' (e.mono fun n h => by simp only [id, h])⟩
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
  have m1 : (1 : ℂ) ∈ ball (0 : ℂ) r := by rw [mem_ball_zero_iff, norm_one]; exact hr1
  refine ⟨k, ⟨hN, hg, ?_, fun t ht => by rw [kF t ht, sub_self], kg, fun z => ?_, fun t ht z => tendsto_of_seq_tendsto fun p hp => (sq t ht z p hp).1, fun t ht z => tendsto_of_seq_tendsto fun p hp => (sq t ht z p hp).2, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · ext1 z
    rw [kF 0 m0, Rd.princ_zero (fun z => by rw [bs 0 m0, zero_mul]) (hF 0 (hlt 0 m0)), Rd.princ_zero (fun z => by rw [bs 0 m0, zero_mul]) (hF 0 (hlt 0 m0)), sub_zero]; rfl
  · have h1 : ∀ z, DifferentiableOn ℂ (fun t => F t z) (ball 0 r) := fun z => ((hFa z).mono fun t ht => hlt t ht).differentiableOn
    exact ((h1 z).sub (h1 0)).congr fun t ht => kF t ht z
  · refine cj_hol (kq t ht) hN hg hd ?_
    filter_upwards [hinv] with z hz h; rw [bs t ht, bs t ht]; linear_combination t * hz h
  · filter_upwards [(kq t ht).2.2, TnE.ae_det (kg t ht)] with z a1 a2 hz
    exact hol_of_dz a2.1 (by rw [a1, bs t ht, hK z hz, mul_zero, zero_mul])
  · have e : b.scale 1 (hlt 1 m1) = b := by
      have : (b.scale 1 (hlt 1 m1)).μ = b.μ := funext fun z => by rw [bs 1 m1, one_mul]
      cases b; simp only [BeltramiCoeff.scale, BeltramiCoeff.mk.injEq]; exact this
    have h1 := hF 1 (hlt 1 m1)
    rw [e] at h1
    intro z; rw [kF 1 m1, isPrincipalSolution_unique h1 hE]

/-- **the path to a given homeomorphism**, of length `1 / (2 κ)` if the coefficient is at most `κ` -/
theorem exists_pth {b : BeltramiCoeff} {E : ℂ ≃ₜ ℂ} {R' κ : ℝ} {g : ℂ → ℂ} {N K : Set ℂ} (hE : IsPrincipalSolution b E) (h0 : E 0 = 0) (hs : ∀ z, R' < ‖z‖ → b.μ z = 0) (hκ : 0 < κ) (hκ1 : κ < 1 / 2) (hb : ∀ z, ‖b.μ z‖ ≤ κ)
    (hK : ∀ z ∈ K, b.μ z = 0) (hN : IsOpen N) (hg : DifferentiableOn ℂ g N) (hd : ∀ z ∈ N, z ≠ 0 → deriv g z ≠ 0) (hinv : ∀ᵐ z, z ∈ N → b.μ (g z) * conj (deriv g z) = b.μ z * deriv g z) :
    ∃ k : ℂ → ℂ ≃ₜ ℂ, Pth g N K (1 / (2 * κ)) k ∧ k 1 = E := by
  obtain ⟨k, P, h1⟩ := exists_pthK (r := 1 / (2 * κ)) (σ := 1 / 2) hE hs hκ.le (by rw [lt_div_iff₀ (by positivity)]; linarith) (le_of_eq (by field_simp)) (by norm_num) hb hK hN hg hd hinv
  have e : (1 + 1 / 2 : ℝ) / (1 - 1 / 2) = 3 := by norm_num
  rw [e] at P
  exact ⟨k, P, by ext1 z; rw [h1, h0, sub_zero]⟩

/-! ## 5. The iterates along the path -/

section
variable {Q : ℝ} {g : ℂ → ℂ} {N K : Set ℂ} {r : ℝ} {k : ℂ → ℂ ≃ₜ ℂ}

/-- the points whose first `q` iterates are in `N` -/
def Wn (g : ℂ → ℂ) (N : Set ℂ) (q : ℕ) : Set ℂ := {z | ∀ i < q, g^[i] z ∈ N}

lemma wn_open (hN : IsOpen N) (hg : DifferentiableOn ℂ g N) (q : ℕ) : IsOpen (Wn g N q) := isOpen_iff_eventually.2 fun z hz => by
  have h1 : ∀ᶠ w in 𝓝 z, ∀ i ∈ Finset.range q, g^[i] w ∈ N := (Finset.eventually_all _).2 fun i hi => by
    have hi' := Finset.mem_range.1 hi
    exact (an_iter hN hg i fun j hj => hz j (hj.trans hi')).continuousAt.eventually_mem (hN.mem_nhds (hz i hi'))
  filter_upwards [h1] with w hw i hi using hw i (Finset.mem_range.2 hi)

/-- the domain of the iterate along the path -/
def Dm (k : ℂ → ℂ ≃ₜ ℂ) (g : ℂ → ℂ) (N : Set ℂ) (r : ℝ) (q : ℕ) : Set (ℂ × ℂ) := {p | p.1 ∈ ball (0 : ℂ) r ∧ (k p.1).symm p.2 ∈ Wn g N q}

lemma PthK.dm_open (P : PthK Q g N K r k) (q : ℕ) : IsOpen (Dm k g N r q) := isOpen_iff_eventually.2 fun p hp => by
  filter_upwards [(continuous_fst.tendsto p).eventually (isOpen_ball.mem_nhds hp.1), (P.cti p.1 hp.1 p.2).eventually_mem ((wn_open P.op P.dg q).mem_nhds hp.2)] with u u1 u2 using ⟨u1, u2⟩

/-- the iterates are jointly holomorphic -/
theorem PthK.joint (P : PthK Q g N K r k) (q : ℕ) : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => cj (k p.1) g^[q] p.2) (Dm k g N r q) := by
  have hO := P.dm_open q
  have hw : ∀ p ∈ Dm k g N r q, DifferentiableAt ℂ (fun w => cj (k p.1) g^[q] w) p.2 := fun p hp => by
    rw [← cj_iter]
    refine (an_iter ((k p.1).isOpenMap _ P.op) (P.an p.1 hp.1) q fun i hi => ?_).differentiableAt
    rw [cj_iter]; exact mem_image_of_mem _ (hp.2 i hi)
  have hc : ContinuousOn (fun p : ℂ × ℂ => cj (k p.1) g^[q] p.2) (Dm k g N r q) := fun p hp => by
    have h1 : ContinuousAt (fun u : ℂ × ℂ => g^[q] ((k u.1).symm u.2)) p := ContinuousAt.comp (g := g^[q]) (f := fun u : ℂ × ℂ => (k u.1).symm u.2) (an_iter P.op P.dg q hp.2).continuousAt (P.cti p.1 hp.1 p.2)
    exact (ContinuousAt.comp (g := fun u : ℂ × ℂ => k u.1 u.2) (f := fun u : ℂ × ℂ => (u.1, g^[q] ((k u.1).symm u.2))) (P.cts p.1 hp.1 _) (continuousAt_fst.prodMk h1)).continuousWithinAt
  refine Btt.osgood hO hc (fun p hp => ?_) hw
  have hb := isOpen_ball.mem_nhds hp.1
  have e : k p.1 ((k p.1).symm p.2) = p.2 := (k p.1).apply_symm_apply _
  have := tdiff (J := fun p : ℂ × ℂ => cj (k p.1) g^[q] p.2) hO hc hw (e := fun t => k t ((k p.1).symm p.2)) (t₀ := p.1) ((P.diff _).differentiableAt hb) (by rw [e]; exact hp)
    (((P.diff (g^[q] ((k p.1).symm p.2))).differentiableAt hb).congr_of_eventuallyEq (.of_forall fun t => cj_img _))
  simpa only [e] using this

/-- the partial derivative of a holomorphic function -/
lemma an_pd {F : ℂ × ℂ → ℂ} {O : Set (ℂ × ℂ)} (hO : IsOpen O) (h : AnalyticOnNhd ℂ F O) : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => deriv (fun w => F (p.1, w)) p.2) O := by
  have h1 : AnalyticOnNhd ℂ (fun p => fderiv ℂ F p (0, 1)) O := fun p hp => ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp (h p hp).fderiv
  refine h1.congr hO fun p hp => ?_
  have h2 : HasDerivAt (fun w : ℂ => (p.1, w)) (0, 1) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((h p hp).differentiableAt.hasFDerivAt.comp_hasDerivAt p.2 h2).deriv.symm

/-- the coefficients of the iterates are holomorphic in `t` -/
lemma PthK.cf_diff (P : PthK Q g N K r k) {q : ℕ} (h0 : 0 ∈ Wn g N q) : DifferentiableOn ℂ (fun t => cf (cj (k t) g^[q])) (ball 0 r) := fun t ht => by
  have hm : (t, (0 : ℂ)) ∈ Dm k g N r q := ⟨ht, by show (k t).symm 0 ∈ _; rw [(k t).symm_apply_eq.2 (P.zero t ht).symm]; exact h0⟩
  have hO := P.dm_open q
  have h1 := an_pd hO (an_pd hO (P.joint q)) _ hm
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (s, (0 : ℂ))) t := differentiableAt_id.prodMk (differentiableAt_const _)
  exact ((DifferentiableAt.comp (f := fun s : ℂ => (s, (0 : ℂ))) t h1.differentiableAt h2).div_const 2).differentiableWithinAt

/-- **the normalized iterates are holomorphic in `t`** -/
theorem PthK.hol (P : PthK Q g N K r k) {q : ℕ} (h0 : 0 ∈ Wn g N q) {z : ℂ} (hc : ∀ t ∈ ball (0 : ℂ) r, cf (cj (k t) g^[q]) ≠ 0) (ho : ∀ t ∈ ball (0 : ℂ) r, (k t).symm (z / cf (cj (k t) g^[q])) ∈ Wn g N q) :
    DifferentiableOn ℂ (fun t => nm (cj (k t) g^[q]) z) (ball 0 r) := fun t ht => by
  have h1 := (P.cf_diff h0).differentiableAt (isOpen_ball.mem_nhds ht)
  have h2 : DifferentiableAt ℂ (fun s => (s, z / cf (cj (k s) g^[q]))) t := differentiableAt_id.prodMk ((differentiableAt_const z).div h1 (hc t ht))
  exact (h1.mul (DifferentiableAt.comp (f := fun s => (s, z / cf (cj (k s) g^[q]))) t (P.joint q _ ⟨ht, ho t ht⟩).differentiableAt h2)).differentiableWithinAt

/-- **Schwarz's lemma along the path** -/
theorem PthK.schwarz (P : PthK Q g N K r k) (hr : 1 < r) {q : ℕ} (h0 : 0 ∈ Wn g N q) {z : ℂ} {ε : ℝ} (H : ∀ t ∈ ball (0 : ℂ) r, cf (cj (k t) g^[q]) ≠ 0 ∧ (k t).symm (z / cf (cj (k t) g^[q])) ∈ Wn g N q ∧ ‖nm (cj (k t) g^[q]) z - nm g^[q] z‖ ≤ ε) :
    ‖nm (cj (k 1) g^[q]) z - nm g^[q] z‖ ≤ ε / r := by
  have e : cj (k 0) g^[q] = g^[q] := by rw [P.start]; rfl
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ε) (P.hol h0 (fun t ht => (H t ht).1) fun t ht => (H t ht).2.1) (fun t ht => by
    simp only [e]; rw [mem_closedBall, dist_eq_norm]; exact (H t ht).2.2) (z := 1) (by rw [mem_ball_zero_iff, norm_one]; exact hr)
  simp only [e] at h1
  rwa [dist_eq_norm, dist_eq_norm, sub_zero, norm_one, mul_one] at h1
end

end MLC.Ar

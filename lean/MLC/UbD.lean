module

public import MLC.UbB
public import MLC.UbC
public import MLC.MxG
public import MLC.MxTA
public import MLC.FunnelFacts

@[expose] public section

/-! # The planar pair of a quadratic-like map

`q` is a normal form (`TnE.Pair`): the quadratic-like map is `q(w) ↦ w²`. With the smooth extension `Q` of `q`, `F(z) = (Q⁻¹ z)²` is a map of the plane.
* `pair_q`: `F` is a planar pair over the disk `U` of radius `(1 + ρ)/2`, with `F⁻¹(U) = q({|w|² < (1 + ρ)/2})`;
* `pair_f`: the straightening `h` conjugates it to the pair of `f_y` over `h(U)`;
* `marked_q`: **if `y` lies in a primitive copy of period `n`, `F` has a primitive cycle of period `n`, and is marked**. -/

open Set Filter Topology Complex Metric
open scoped Real ContDiff

noncomputable section
namespace MLC.Ub
open MLC.Height MLC.PlanarPairs MLC.HC MLC.TnE MLC.Mx MLC.LitRen MLC.Wd NoWanderingDomains

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. The pair -/

variable {q : ℂ → ℂ} {R ρ : ℝ}

lemma rho_nonneg (P : Pair q R ρ) : 0 ≤ ρ := (norm_nonneg _).trans (P.bd 0 (mem_ball_self (one_pos.trans P.one_lt)))

/-- the map of the plane that belongs to an extension of `q` -/
def Fq (Q : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := (Q.symm z) ^ 2

/-- `Q` is a smooth extension of `q` -/
structure Exn (q : ℂ → ℂ) (Q : ℂ ≃ₜ ℂ) : Prop where
  smooth : ContDiff ℝ ∞ Q
  smooth' : ContDiff ℝ ∞ Q.symm
  eq : ∀ w ∈ closedBall (0 : ℂ) 1, Q w = q w

lemma exists_exn (P : Pair q R ρ) : ∃ Q, Exn q Q := by
  obtain ⟨Q, h1, h2, h3⟩ := exists_diffeo one_pos P.one_lt P.diff P.inj
  exact ⟨Q, h1, h2, h3⟩

section
variable {Q : ℂ ≃ₜ ℂ} (P : Pair q R ρ) (X : Exn q Q)
include P X

lemma Fq_q {w : ℂ} (hw : ‖w‖ ≤ 1) : Fq Q (q w) = w ^ 2 := by
  rw [Fq, ← X.eq w (mem_closedBall_zero_iff.2 hw), Q.symm_apply_apply]

/-- the preimage of the disk -/
lemma pre_iff (z : ℂ) : Fq Q z ∈ ball (0 : ℂ) ((1 + ρ) / 2) ↔ ∃ w : ℂ, ‖w‖ ^ 2 < (1 + ρ) / 2 ∧ q w = z := by
  have h1 := P.lt_one
  constructor
  · intro hz
    rw [Fq, mem_ball_zero_iff, norm_pow] at hz
    refine ⟨Q.symm z, hz, ?_⟩
    rw [← X.eq _ (mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (Q.symm z)])), Q.apply_symm_apply]
  · rintro ⟨w, hw, rfl⟩
    rwa [Fq_q P X (by nlinarith [norm_nonneg w]), mem_ball_zero_iff, norm_pow]

lemma hol_symm {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ Q.symm (q w) := by
  have hO : ball (0 : ℂ) 1 ∈ 𝓝 w := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have hR : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (hw.trans P.one_lt)
  have h1 : (Q : ℂ → ℂ) =ᶠ[𝓝 w] q := by filter_upwards [hO] with u hu using X.eq u (ball_subset_closedBall hu)
  have h2 : HasDerivAt Q (deriv q w) (Q.symm (q w)) := by
    rw [← X.eq w (mem_closedBall_zero_iff.2 hw.le), Q.symm_apply_apply]
    exact ((P.diff.differentiableAt (isOpen_ball.mem_nhds hR)).hasDerivAt).congr_of_eventuallyEq h1
  exact (h2.of_local_left_inverse Q.symm.continuous.continuousAt (Koebe.deriv_ne_zero_of_injOn isOpen_ball P.diff P.inj hR) (.of_forall Q.apply_symm_apply)).differentiableAt

lemma hol_Fq {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ (Fq Q) (q w) := (hol_symm P X hw).pow 2

lemma clos : closure (Fq Q ⁻¹' ball 0 ((1 + ρ) / 2)) ⊆ closedBall 0 ρ := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  obtain ⟨w, hw, rfl⟩ := (pre_iff P X z).1 hz
  have h1 := P.lt_one
  exact mem_closedBall_zero_iff.2 (P.bd w (mem_ball_zero_iff.2 (lt_trans (by nlinarith [norm_nonneg w]) P.one_lt)))

/-- **`F` is a planar pair** -/
theorem pair_q : PlanarPair (Fq Q) (ball 0 ((1 + ρ) / 2)) (q 0) := by
  have h1 := P.lt_one
  have h0 := rho_nonneg P
  have hr : 0 < (1 + ρ) / 2 := by linarith
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hQ0 : Q.symm (q 0) = 0 := by rw [← X.eq 0 (mem_closedBall_self zero_le_one), Q.symm_apply_apply]
  have hF0 : Fq Q (q 0) = 0 := by rw [Fq, hQ0]; simp
  have hc := clos P X
  have hder : ∀ z, fderiv ℝ (Fq Q) z = ((ContinuousLinearMap.toSpanSingleton ℂ (2 * Q.symm z)).restrictScalars ℝ).comp (fderiv ℝ Q.symm z) := fun z => by
    have h1 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * Q.symm z) (Q.symm z) := by simpa using hasDerivAt_pow 2 (Q.symm z)
    exact ((h1.hasFDerivAt.restrictScalars ℝ).comp z (X.smooth'.differentiable hn z).hasFDerivAt).fderiv
  refine ⟨?_, X.smooth'.pow 2, fun w hw => ?_, ?_, fun z hz => ?_, ?_, ⟨fun z => ((1 + ρ) / 2 : ℝ) * z, 0, ?_⟩, ?_, ?_, ?_⟩
  · have e : (fun w : ℂ => w ^ 2) = f 0 := by funext w; simp [f]
    have := (isProperMap_f 0).comp Q.symm.isProperMap
    rwa [← e] at this
  · rw [hF0] at hw
    obtain ⟨s, hs⟩ := IsSquare.exists_sq w (IsAlgClosed.isSquare w)
    have hs0 : s ≠ 0 := by rintro rfl; exact hw (by simpa using hs)
    have : Fq Q ⁻¹' {w} = Q '' {s, -s} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, mem_image, mem_insert_iff]
      constructor
      · intro h
        exact ⟨Q.symm z, sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← hs, ← h]; rfl), Q.apply_symm_apply z⟩
      · rintro ⟨v, hv, rfl⟩
        rw [Fq, Q.symm_apply_apply, hs]; rcases hv with rfl | rfl <;> ring
    rw [this, ncard_image_of_injective _ Q.injective, ncard_pair]
    intro h; exact hs0 (self_eq_neg.1 h)
  · rw [hder, hQ0]; ext; simp
  · rw [hder, det_comp, det_mul]
    refine mul_ne_zero ?_ fun h => ?_
    · have : Q.symm z ≠ 0 := fun h => hz (Q.symm.injective (h.trans hQ0.symm))
      simpa using this
    · have h2 := ((X.smooth.differentiable hn (Q.symm z)).hasFDerivAt).comp z (X.smooth'.differentiable hn z).hasFDerivAt
      have h3 : (Q ∘ Q.symm : ℂ → ℂ) = id := by funext x; simp
      rw [h3] at h2
      have h5 := congrArg ContinuousLinearMap.det (h2.unique (hasFDerivAt_id z))
      rw [det_comp, h, mul_zero, ContinuousLinearMap.det] at h5
      simp at h5
  · -- holomorphic near the critical point
    have h2 : Fq Q ⁻¹' ball 0 ((1 + ρ) / 2) ∈ 𝓝 (q 0) := (isOpen_ball.preimage (X.smooth'.pow 2).continuous).mem_nhds (show Fq Q (q 0) ∈ _ by rw [hF0]; exact mem_ball_self hr)
    filter_upwards [h2] with z hz
    obtain ⟨w, hw, rfl⟩ := (pre_iff P X z).1 hz
    exact hol_Fq P X (by nlinarith [norm_nonneg w])
  · have rc : (((1 + ρ) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨by fun_prop, fun z _ w _ h => mul_left_cancel₀ rc h, ?_, by simp⟩
    ext w; simp only [mem_image, mem_ball_zero_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩; rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]; nlinarith
    · intro h
      exact ⟨w / ((1 + ρ) / 2 : ℝ), by rwa [norm_div, norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr], mul_div_cancel₀ _ rc⟩
  · rw [hF0]; exact mem_ball_self hr
  · exact (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset isClosed_closure hc
  · exact hc.trans (closedBall_subset_ball (by linarith))

/-- `F` has dilatation one -/
lemma dil_q (N : ℕ) : DilLE (Fq Q) (ball 0 ((1 + ρ) / 2)) N 1 := by
  have H := pair_q P X
  have hs : Fq Q ⁻¹' ball 0 ((1 + ρ) / 2) ⊆ ball 0 ((1 + ρ) / 2) := subset_closure.trans H.sub
  have key : ∀ n : ℕ, ∀ z, (Fq Q)^[n] z ∈ ball (0 : ℂ) ((1 + ρ) / 2) → DifferentiableAt ℂ (Fq Q)^[n] z := by
    intro n
    induction n with
    | zero => exact fun z _ => differentiableAt_id
    | succ n ih =>
      intro z hz
      have h1 : Fq Q z ∈ ball (0 : ℂ) ((1 + ρ) / 2) := Cnj.first hs n _ hz
      obtain ⟨w, hw, rfl⟩ := (pre_iff P X z).1 h1
      have h2 := P.lt_one
      rw [Function.iterate_succ]
      exact (ih _ hz).comp _ (hol_Fq P X (by nlinarith [norm_nonneg w]))
  intro n _ z hz
  rw [fderiv_real (key n z hz).hasDerivAt, det_mul]
  have h1 : ‖(ContinuousLinearMap.toSpanSingleton ℂ (deriv (Fq Q)^[n] z)).restrictScalars ℝ‖ = ‖deriv (Fq Q)^[n] z‖ := by
    rw [ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]
  rw [h1, one_mul]

/-! ## 2. The pair of the polynomial -/

variable {K δ : ℝ} {h : ℂ ≃ₜ ℂ} {y : ℂ} (T : Stn q ρ K δ h y)
include T

lemma dyn_q {z : ℂ} (hz : Fq Q z ∈ ball (0 : ℂ) ((1 + ρ) / 2)) : h (Fq Q z) = f y (h z) := by
  obtain ⟨w, hw, rfl⟩ := (pre_iff P X z).1 hz
  have h1 := P.lt_one
  rw [Fq_q P X (by nlinarith [norm_nonneg w])]
  exact T.cj.dyn w hw

/-- **the straightening is a conjugacy of the pairs** -/
theorem cnj_q : Cnj (Fq Q) (f y) (ball 0 ((1 + ρ) / 2)) (h '' ball 0 ((1 + ρ) / 2)) h := by
  have H := pair_q P X
  have hs : Fq Q ⁻¹' ball 0 ((1 + ρ) / 2) ⊆ ball 0 ((1 + ρ) / 2) := subset_closure.trans H.sub
  have h1 := P.lt_one
  have dom : ∀ z, z ∈ ball (0 : ℂ) ((1 + ρ) / 2) ↔ h z ∈ h '' ball 0 ((1 + ρ) / 2) := fun z => (h.injective.mem_set_image).symm
  have dom' : ∀ z, Fq Q z ∈ ball (0 : ℂ) ((1 + ρ) / 2) ↔ f y (h z) ∈ h '' ball 0 ((1 + ρ) / 2) := fun z => by
    constructor
    · intro hz; rw [← dyn_q P X T hz]; exact mem_image_of_mem _ hz
    · rintro ⟨u, hu, he⟩
      obtain ⟨w, hw⟩ := IsSquare.exists_sq u (IsAlgClosed.isSquare u)
      have hw1 : ‖w‖ ^ 2 < (1 + ρ) / 2 := by rw [← norm_pow, ← hw]; exact mem_ball_zero_iff.1 hu
      have e1 := T.cj.dyn w hw1
      have e2 := T.cj.dyn (-w) (by rwa [norm_neg])
      rw [neg_sq, ← hw, he] at e2
      rw [← hw, he] at e1
      have sq : ∀ a b : ℂ, f y a = f y b → a = b ∨ a = -b := fun a b h => sq_eq_sq_iff_eq_or_eq_neg.1 (by simpa [f] using h)
      by_cases hw0 : w = 0
      · subst hw0
        have h3 : h z = 0 := by rcases sq _ _ e1 with h | h <;> simpa [T.cj.zero] using h
        rw [h.injective (h3.trans T.cj.zero.symm)]
        exact (pre_iff P X _).2 ⟨0, hw1, rfl⟩
      · have hR : ∀ w : ℂ, ‖w‖ ^ 2 < (1 + ρ) / 2 → w ∈ ball (0 : ℂ) R := fun w hw => mem_ball_zero_iff.2 (lt_trans (by nlinarith [norm_nonneg w]) P.one_lt)
        have hne : h (q w) ≠ h (q (-w)) := fun e => hw0 (self_eq_neg.1 (P.inj (hR w hw1) (hR (-w) (by rwa [norm_neg])) (h.injective e)))
        rcases sq _ _ e1 with h3 | h3
        · rw [h.injective h3]; exact (pre_iff P X _).2 ⟨w, hw1, rfl⟩
        · rcases sq _ _ e2 with h4 | h4
          · rw [h.injective h4]; exact (pre_iff P X _).2 ⟨-w, by rwa [norm_neg], rfl⟩
          · exact absurd (neg_injective (h3.symm.trans h4)) hne
  refine ⟨hs, fun z hz => ?_, dom, dom', fun z hz => dyn_q P X T hz⟩
  have h2 : f y (h (h.symm z)) ∈ h '' ball 0 ((1 + ρ) / 2) := by rwa [h.apply_symm_apply]
  have h3 := (dom _).1 (hs ((dom' _).2 h2))
  rwa [h.apply_symm_apply] at h3

/-! ## 3. The marking -/

lemma kp_sub {x : ℂ} (hx : x ∈ Kp q) : Fq Q x ∈ ball (0 : ℂ) ((1 + ρ) / 2) ∧ x ∈ ball (0 : ℂ) ((1 + ρ) / 2) := by
  have h1 := P.lt_one
  have hb : ∀ w ∈ ball (0 : ℂ) 1, ‖q w‖ < (1 + ρ) / 2 := fun w hw => (P.bd w (ball_subset_ball P.one_lt.le hw)).trans_lt (by linarith)
  obtain ⟨w, hw, rfl⟩ := hx
  refine ⟨(pre_iff P X _).2 ⟨w 0, ?_, rfl⟩, mem_ball_zero_iff.2 (hb _ (hw 0).1)⟩
  rw [← norm_pow, ← (hw 0).2]; exact hb _ (hw 1).1

variable {n : ℕ} {t t' : ℝ} {r : ℂ}

/-- **the primitive cycle and the marking of the pair**, if `y` lies in a primitive copy -/
theorem marked_q (Pr : Tun.Po n t t' r) (hs : ¬ SameOrb t t') (hy : y ∈ Tun.Co n t t' r) :
    PrimitiveCycle (Fq Q) (ball 0 ((1 + ρ) / 2)) (q 0) n (fun j => h ⁻¹' ((f y)^[j] '' Tun.Kn y n)) ∧
      ∃ a, ∀ N, Marked a (Fq Q) (ball 0 ((1 + ρ) / 2)) n (fun j => h ⁻¹' ((f y)^[j] '' Tun.Kn y n)) N := by
  have E : BaseFacts := Fbr.base
  have hCF := E.plane.collapse
  have h1 := P.lt_one
  have h0 := rho_nonneg P
  have hr : 0 < (1 + ρ) / 2 := by linarith
  have H := prim_pair Pr hs hy
  have H8 := Height.planarPair H.c_lt H.fix H.smooth H.smooth' (H.holo.eventually_analyticAt.mono fun _ h => h.differentiableAt) H.dom
  have C8 := cycle_of_primCyc H Pr.two_le
  simp only [Homeomorph.refl_apply] at H8 C8
  change PlanarPair (f y) _ _ at H8
  change PrimitiveCycle (f y) _ _ _ _ at C8
  set K' : ℕ → Set ℂ := fun j => (f y)^[j] '' Tun.Kn y n with hK'
  have Cj := cnj_q P X T
  have Hq := pair_q P X
  -- the cycle lies in the filled Julia set
  have hFJ : cyc n K' ⊆ FJ y := fun z hz => by
    refine Bornology.IsBounded.subset (isBounded_ball (x := (0 : ℂ)) (r := 8)) ?_
    rintro _ ⟨k, rfl⟩
    exact cycle_sub C8 (cycle_inv_iter C8 k hz)
  have hV : ∀ z ∈ cyc n K', f y z ∈ h '' ball 0 ((1 + ρ) / 2) ∧ z ∈ h '' ball 0 ((1 + ρ) / 2) := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := T.cj.img.symm.subset (hFJ hz)
    obtain ⟨h2, h3⟩ := kp_sub P X T hx
    exact ⟨(Cj.dom' x).1 h2, mem_image_of_mem _ h3⟩
  have hC : PrimitiveCycle (f y) (h '' ball 0 ((1 + ρ) / 2)) 0 n K' :=
    { C8 with sub := fun i hi z hz => hV z (mem_iUnion₂.2 ⟨i, hi, hz⟩) }
  have hC' : PrimitiveCycle (f y) (h '' ball 0 ((1 + ρ) / 2)) (h (q 0)) n K' := by rw [T.cj.zero]; exact hC
  refine ⟨Cj.cycle hC', ?_⟩
  -- the planar pair of the polynomial over `h(U)`
  have hD : Funnel.IsDisk (h '' ball 0 ((1 + ρ) / 2)) := by
    refine ⟨h.isOpenMap _ isOpen_ball, (isConnected_ball hr).image _ h.continuous.continuousOn, ?_⟩
    obtain ⟨ψ, a, hψ⟩ := Hq.disk
    rw [← image_compl_eq h.bijective]
    exact (Primitive.isDisk_unif hψ isBounded_ball).2.2.image _ h.continuous.continuousOn
  have hb : Bornology.IsBounded (h '' ball 0 ((1 + ρ) / 2)) := ((isCompact_closedBall (0 : ℂ) ((1 + ρ) / 2)).image h.continuous).isBounded.subset (image_mono ball_subset_closedBall)
  have hpre : f y ⁻¹' (h '' ball 0 ((1 + ρ) / 2)) = h '' (Fq Q ⁻¹' ball 0 ((1 + ρ) / 2)) := by
    ext z
    rw [← h.apply_symm_apply z, h.injective.mem_set_image, mem_preimage, mem_preimage]
    exact (Cj.dom' _).symm
  have hcl : closure (f y ⁻¹' (h '' ball 0 ((1 + ρ) / 2))) ⊆ h '' closedBall 0 ρ := by
    rw [hpre, ← h.image_closure]; exact image_mono (clos P X)
  have h0V : f y 0 ∈ h '' ball 0 ((1 + ρ) / 2) := by
    have := (Cj.dom' _).1 Hq.val
    rwa [T.cj.zero] at this
  have HV : PlanarPair (f y) (h '' ball 0 ((1 + ρ) / 2)) 0 :=
    { H8 with
      disk := by obtain ⟨ψ, hψ⟩ := Primitive.unif_of_isDisk E.riemann hD hb h0V; exact ⟨ψ, _, hψ⟩
      val := h0V
      bdd := ((isCompact_closedBall (0 : ℂ) ρ).image h.continuous).of_isClosed_subset isClosed_closure hcl
      sub := hcl.trans (image_mono (closedBall_subset_ball (by linarith))) }
  -- the stretch
  have S₀ := stretch_ball h0 (show ρ < (1 + ρ) / 2 by linarith)
  have S : Stretch (h '' ball 0 ((1 + ρ) / 2)) (h '' closedBall 0 ρ) fun s z => h (toBall ρ ((1 + ρ) / 2) s (h.symm z)) :=
    { compact := S₀.compact.image h.continuous
      cont := h.continuous.comp (S₀.cont.comp (continuous_fst.prodMk (h.symm.continuous.comp continuous_snd)))
      zero := fun z => by rw [S₀.zero, h.apply_symm_apply]
      fix := by
        rintro s _ ⟨z, hz, rfl⟩
        simp only [h.symm_apply_apply]; rw [S₀.fix s z hz]
      back := fun s z hz => by
        rw [h.injective.mem_set_image] at hz
        exact ⟨_, S₀.back s _ hz, h.apply_symm_apply z⟩
      inj := fun s a b hab => h.symm.injective (S₀.inj s (h.injective hab))
      onto := by
        rw [← S₀.onto]
        ext z; constructor
        · rintro ⟨u, rfl⟩; exact mem_image_of_mem _ (mem_range_self _)
        · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨h u, by simp only [h.symm_apply_apply]⟩
      proper := fun D hD hDc => by
        have e : (fun z => h (toBall ρ ((1 + ρ) / 2) 1 (h.symm z))) ⁻¹' D = h '' (toBall ρ ((1 + ρ) / 2) 1 ⁻¹' (h ⁻¹' D)) := by
          ext z; constructor
          · exact fun hz => ⟨h.symm z, hz, h.apply_symm_apply z⟩
          · rintro ⟨u, hu, rfl⟩
            change h (toBall ρ ((1 + ρ) / 2) 1 (h.symm (h u))) ∈ D
            rw [h.symm_apply_apply]; exact hu
        rw [e]
        refine (S₀.proper _ (fun u hu => ?_) (h.isCompact_preimage.2 hDc)).image h.continuous
        obtain ⟨v, hv, he⟩ := hD hu
        rwa [← h.injective he] }
  -- the marking of the polynomial, on the plane
  obtain ⟨a, D, k, k', -, z0, hDa, M⟩ := H.marked
  have M' := mark₁_plane hCF hDa ⟨0, fun w _ => rfl⟩ M
  rw [un_eq_cyc, un_eq_cyc, cyc_basin z0 hDa] at M'
  have M'' := fun N => remark_2_4 hCF z0 hDa HV hC S (subset_closure.trans hcl) M' N
  refine ⟨a, fun N => Cj.marked (fun z => Rd.wind_of_geo (Rd.Qc.symm ⟨K, T.cj.qc⟩) z one_pos) (M'' N)⟩

end

end MLC.Ub

module

public import MLC.UbF
public import MLC.Wr5E
public import MLC.ArI

@[expose] public section

/-! # Maps of one class are uniformly conjugate to one polynomial

* `quad_lvl`: `z² + c` is quadratic-like between two Green levels, with a modulus that depends on the level only;
* `conf_ext_unif`: a univalent map of the disk extends from a smaller disk to a homeomorphism of the plane, quasiconformal with a constant that depends on the size of the smaller disk only;
* `std`: **a quadratic-like map of class `x` and modulus `≥ ν` is `D ∘ f_x ∘ D⁻¹` on `D {G_x < δ}`, with `D` a `K`-quasiconformal homeomorphism of the plane that is conformal on the filled Julia set; `K` and `δ` depend on `ν` only.** -/

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.Annul MLC.Harnack MLC.Mx MLC.LitRen NoWanderingDomains
open MLC.HC (QL Kf Cls)
open MLC.FinOrb (Gr)
open MLC.CoverFacts (Om_bdd Om_pre)
open MLC.PrimCopy (f_cls f_Kf norm_two)
open MLC.Ck
open MLC.Delay (Om mem_Om isOpen_Om Gr_continuous)
open MLC.Funnel (Emb lvl Sep ModGE)

/-! ## 1. The polynomial between two Green levels -/

/-- the modulus of the ring `{2 ^ (-(s + 1)) < G < 2 ^ (-s)}` -/
def qm (s : ℝ) : ℝ := (2 : ℝ) ^ (-(s + 1)) / (2 * π)

lemma qm_pos (s : ℝ) : 0 < qm s := by unfold qm; positivity

lemma two_lvl (s : ℝ) : (2 : ℝ) ^ (-s) = 2 * (2 : ℝ) ^ (-(s + 1)) := by
  rw [neg_add, Real.rpow_add two_pos, Real.rpow_neg_one]; ring

/-- **`z² + c` is quadratic-like between two Green levels**, and the ring between them has the modulus `qm s` -/
theorem quad_lvl {c : ℂ} (hc : c ∈ M) (s : ℝ) : QL (f c) (Om c (s + 1)) (Om c s) ∧ ModGE (Om c s) (closure (Om c (s + 1))) (qm s) := by
  have h00 := Btt.Gr_M hc
  set u : ℝ := (2 : ℝ) ^ (-(s + 1)) with hu
  have u0 : 0 < u := by positivity
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hsu : (2 : ℝ) ^ (-s) = 2 * u := two_lvl s
  have hcl : closure (Om c (s + 1)) ⊆ {z | Gr c z ≤ u} := closure_minimal (fun z hz => show Gr c z ≤ u from (mem_Om.1 hz).le) (isClosed_le (Gr_continuous c) continuous_const)
  have hcs : closure (Om c (s + 1)) ⊆ Om c s := fun z hz => by
    rw [mem_Om, hsu]; have : Gr c z ≤ u := hcl hz; linarith
  have disk : ∀ s, Funnel.IsDisk (Om c s) := fun s => by
    obtain ⟨ψ, a, h⟩ := Tw.om_unif h00 s
    exact Primitive.isDisk_unif h (Om_bdd c s)
  have h0 : (0 : ℂ) ∈ Om c (s + 1) := by rw [mem_Om, h00]; positivity
  have pre : f c ⁻¹' Om c s = Om c (s + 1) := Om_pre c s
  refine ⟨Primitive.ql_of_proper Fbr.base.riemann (disk _) (disk _) (Om_bdd c s) (Om_bdd c (s + 1)).isCompact_closure hcs h0 (Pseudo.f_iter_diff c 1).differentiableOn ?_ ?_ ?_ one_ne_zero ?_, ?_⟩
  · refine Subset.antisymm (image_subset_iff.2 pre.ge) fun w hw => ?_
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = w - c := ⟨(w - c) ^ (1 / 2 : ℂ), by rw [← cpow_nat_mul]; norm_num⟩
    have e : f c z = w := by rw [f, hz]; ring
    exact ⟨z, by rw [← pre, mem_preimage, e]; exact hw, e⟩
  · intro C hC hCc
    have : Om c (s + 1) ∩ f c ⁻¹' C = f c ⁻¹' C := inter_eq_right.2 fun z hz => pre ▸ hC hz
    rw [this]
    refine Metric.isCompact_of_isClosed_isBounded (hCc.isClosed.preimage (by unfold f; fun_prop)) ((Om_bdd c (s + 1)).subset fun z hz => pre ▸ hC hz)
  · intro ζ _ e
    have : ζ ^ 2 = 0 := by simpa [f] using e
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  · refine Asymptotics.IsBigO.congr_left (f₁ := fun _ : ℂ => (0 : ℂ)) (Asymptotics.isBigO_zero _ _) fun z => ?_
    simp [f]
  · have hh : qm s = u / (2 * π) := rfl
    set h := qm s with hhd
    have hhu : 2 * π * h = u := by rw [hh]; field_simp
    have h0' : 0 < h := qm_pos s
    have gr : ∀ ζ : ℂ, 0 < ζ.im → Gr c (Wr5.Ef c ζ) = 2 * π * ζ.im := fun ζ hζ => Btt.Rb_gr hc _ (by positivity)
    have im1 : ∀ ζ : ℂ, (ζ + h * I).im = ζ.im + h := fun ζ => by simp
    have gr' : ∀ ζ : ℂ, 0 < ζ.im → Gr c (Wr5.Ef c (ζ + h * I)) = 2 * π * ζ.im + u := fun ζ hζ => by
      rw [gr _ (by rw [im1]; linarith), im1, ← hhu]; ring
    refine ⟨fun ζ => Wr5.Ef c (ζ + h * I), ⟨?_, fun ζ hζ => ?_, fun z hz w hw e => ?_, fun ζ hζ => ?_⟩, fun y hy a ha b hb hbC => ?_⟩
    · refine ((Str.X_hol hc).comp (g := Str.X c) (f := fun ζ : ℂ => -(2 * π * I) * (ζ + h * I)) (by fun_prop) fun ζ (hζ : ζ ∈ Funnel.S h) => ?_).congr fun ζ hζ => Wr5.ef_X hc (by rw [im1]; linarith [hζ.1])
      have : (-(2 * π * I) * (ζ + h * I)).re = 2 * π * (ζ.im + h) := by simp
      show 0 < (-(2 * π * I) * (ζ + h * I)).re
      rw [this]; exact mul_pos hπ (by linarith [hζ.1])
    · have h1 := (Wv.dynM hc).add (-(ζ + h * I).re) (-1) (show 0 < 2 * π * (ζ + h * I).im by rw [im1]; exact mul_pos hπ (by linarith [hζ.1]))
      show Wr5.Ef c (ζ + 1 + h * I) = Wr5.Ef c (ζ + h * I)
      unfold Wr5.Ef; rw [← h1]; congr 1
      · simp; ring
      · simp
    · obtain ⟨n, hn⟩ := Wr5.ef_fib hc (by rw [im1]; linarith [hz.1]) (by rw [im1]; linarith [hw.1]) e
      exact ⟨n, by linear_combination hn⟩
    · have h1 := gr' ζ hζ.1
      have h2 : 2 * π * ζ.im < u := by rw [← hhu]; exact mul_lt_mul_of_pos_left hζ.2 hπ
      have h3 : 0 < 2 * π * ζ.im := mul_pos hπ hζ.1
      refine ⟨by rw [mem_Om, h1, hsu]; linarith, fun h4 => ?_⟩
      have h5 : Gr c _ ≤ u := hcl h4
      rw [h1] at h5; linarith
    · -- the level separates
      set v := 2 * π * y + u with hv
      have v1 : u < v := by have := mul_pos hπ hy.1; linarith
      have v2 : v < 2 * u := by have : 2 * π * y < u := (by rw [← hhu]; exact mul_lt_mul_of_pos_left hy.2 hπ); linarith
      have hsub : {z | Gr c z = v} ⊆ lvl (fun ζ => Wr5.Ef c (ζ + h * I)) y := fun z (hz : Gr c z = v) => by
        obtain ⟨θ, t, ht, rfl⟩ := Wv.ray_pt hc (z := z) (fun h => by
          rw [Tn.fill_eq] at h; have h : Gr c z = 0 := h; linarith)
        rw [Btt.Rb_gr hc _ ht] at hz
        refine ⟨((-θ : ℝ) : ℂ) + (y : ℝ) * I, by simp, ?_⟩
        show Wr5.Ef c _ = _
        unfold Wr5.Ef; congr 1
        · simp
        · rw [hz, hv, ← hhu]; simp; ring
      set C := connectedComponentIn (lvl (fun ζ => Wr5.Ef c (ζ + h * I)) y)ᶜ a with hC
      have haC : a ∈ C := by
        by_contra h
        have : C = ∅ := connectedComponentIn_eq_empty fun h' => h (mem_connectedComponentIn h')
        rw [this] at hbC; exact hbC
      have a1 : Gr c a ≤ u := hcl ha
      have b1 : 2 * u ≤ Gr c b := by rw [mem_Om, hsu, not_lt] at hb; exact hb
      obtain ⟨z, hz, e⟩ := isPreconnected_connectedComponentIn.intermediate_value haC hbC (Gr_continuous c).continuousOn (show v ∈ Icc (Gr c a) (Gr c b) from ⟨by linarith, by linarith⟩)
      exact connectedComponentIn_subset _ _ hz (hsub e)

/-- the same in terms of `JQL` -/
theorem quad_jql (s : ℝ) (x : M) : ∃ A B, JQL (f x) A B ∧ ModGe A B (qm s / 2) ∧ B ⊆ Om x s ∧ A ⊆ Om x (s + 1) ∧ Cls x (f x) A ∧ Kf (f x) A = FJ x := by
  obtain ⟨h1, h2⟩ := quad_lvl x.2 s
  obtain ⟨A, B, a1, a2, a3, a4⟩ := Mx.jql_mod h1 (Om_bdd _ _) (qm_pos s) h2
  have hF : FJ (x : ℂ) ⊆ Om x (s + 1) := fun z hz => by
    rw [Str.FJ_eq] at hz; have hz : Gr x z = 0 := hz
    rw [mem_Om, hz]; positivity
  have e : Kf (f x) A = FJ x := by rw [a2]; exact Ar.kf_f h1 hF
  have h8 : Cls x (f x) A := by
    have := f_cls x.2 (Lg.fj_conn x.2)
    have e8 : Kf (f x) (ball 0 8) = FJ x := f_Kf (norm_two x.2)
    unfold Cls at this ⊢; rwa [e, ← e8]
  exact ⟨A, B, a1, a3, a4, fun z hz => by
    have hz' : f x z ∈ B := a1.ql.mapsTo hz
    rw [← Om_pre]; exact a4 hz', h8, e⟩

/-! ## 2. Uniform extension of univalent maps -/

lemma geo_refl : IsQCGeometric (fun z : ℂ => z) 1 := by
  obtain ⟨K, hK⟩ := Str.geometric_mul (one_ne_zero (α := ℂ))
  have e : ((Homeomorph.mulLeft₀ (1 : ℂ) one_ne_zero : ℂ ≃ₜ ℂ) : ℂ → ℂ) = fun z => z := by funext z; exact one_mul z
  rw [e] at hK
  obtain ⟨b, -, hb⟩ := isQCAnalytic_of_isQCGeometric hK.1 hK
  have h0 : b.μ =ᵐ[volume] 0 := by
    filter_upwards [hb.2.2] with z hz
    have h1 : fderiv ℝ (fun z : ℂ => z) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
    simp only [dzbar, dz, h1, ContinuousLinearMap.id_apply, I_mul_I] at hz
    norm_num at hz; exact hz.symm
  have h1 : b.normInf = 0 := by rw [BeltramiCoeff.normInf, eLpNormEssSup_congr_ae h0]; simp
  have := Str.geometric hb
  rwa [BeltramiCoeff.K, h1, add_zero, sub_zero, div_one] at this

/-- affine maps are quasiconformal with the constant `1` -/
lemma geo_aff {a : ℂ} (ha : a ≠ 0) (d : ℂ) : IsQCGeometric (fun z => a * z + d) 1 := by
  have := isQCGeometric_affine_comp (d := d) geo_refl ha
  convert this using 1
  funext z; rw [Function.comp, affineMap_apply]

/-- **a univalent map of the disk extends from a smaller disk to a homeomorphism of the plane**, with a constant that depends on the disk only -/
theorem conf_ext_unif {s : ℝ} (hs0 : 0 < s) (hs : s < 1) : ∃ K : ℝ, ∀ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) → InjOn φ (ball 0 1) → ∃ Φ : ℂ ≃ₜ ℂ, IsQCGeometric Φ K ∧ ∀ w ∈ ball (0 : ℂ) s, Φ w = φ w := by
  set q := (1 + s) / 2 with hq
  have q1 : q < 1 := by rw [hq]; linarith
  have q0 : 0 < q := by rw [hq]; linarith
  have q2 : s < q := by rw [hq]; linarith
  set ρ' := q / (1 - q) ^ 2 + 1 with hρ'
  have q3 : 0 < 1 - q := by linarith
  obtain ⟨K, H⟩ := TnE.extend' (ρ₀ := 0) (ρ := ρ') (R := q / s) (by positivity) (by positivity) ((one_lt_div hs0).2 q2)
  refine ⟨K, fun φ hd hi => ?_⟩
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd0 : deriv φ 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball hd hi b0
  have hm : ∀ t ∈ ball (0 : ℂ) (q / s), ‖(s : ℂ) * t‖ < q := fun t ht => by
    rw [mem_ball_zero_iff, lt_div_iff₀ hs0] at ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs0.le]; linarith
  have hm1 : ∀ t ∈ ball (0 : ℂ) (q / s), (s : ℂ) * t ∈ ball (0 : ℂ) 1 := fun t ht => mem_ball_zero_iff.2 ((hm t ht).trans q1)
  obtain ⟨Ω, c, hc, -, k1, k2, -⟩ := H (m := fun t => (deriv φ 0)⁻¹ * (φ (s * t) - φ 0)) (((hd.comp (f := fun t : ℂ => (s : ℂ) * t) (by fun_prop) hm1).sub_const _).const_mul _)
    (fun a ha b hb e => mul_left_cancel₀ hsc (hi (hm1 a ha) (hm1 b hb) (sub_left_injective (mul_left_cancel₀ (inv_ne_zero hd0) e)))) (fun t ht => by
      have h1 := Koebe.growth hd hi ((hm t ht).trans q1)
      have h2 : ‖(s : ℂ) * t‖ / (1 - ‖(s : ℂ) * t‖) ^ 2 ≤ q / (1 - q) ^ 2 := div_le_div₀ q0.le (hm t ht).le (by positivity) (pow_le_pow_left₀ q3.le (by linarith [hm t ht]) 2)
      rw [norm_mul, norm_inv, inv_mul_eq_div, div_lt_iff₀ (norm_pos_iff.2 hd0)]
      calc _ ≤ ‖deriv φ 0‖ * (‖(s : ℂ) * t‖ / (1 - ‖(s : ℂ) * t‖) ^ 2) := by rw [← mul_div_assoc]; exact h1
        _ ≤ ‖deriv φ 0‖ * (q / (1 - q) ^ 2) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ < ρ' * ‖deriv φ 0‖ := by rw [hρ', mul_comm]; exact mul_lt_mul_of_pos_right (lt_add_one _) (norm_pos_iff.2 hd0)) (by simp)
  have hcs : c / s ≠ 0 := div_ne_zero hc hsc
  refine ⟨((Homeomorph.mulLeft₀ (c / s) hcs).trans Ω).trans ((Homeomorph.mulLeft₀ (deriv φ 0) hd0).trans (Homeomorph.addRight (φ 0))), ?_, fun w hw => ?_⟩
  · have h1 := isQCGeometric_affine_comp (d := φ 0) (k1.comp (geo_aff hcs 0)) hd0
    rw [mul_one] at h1
    convert h1 using 1
    funext z
    simp [affineMap_apply]
  · have h1 := k2 (w / s) (by rw [norm_div, norm_real, Real.norm_of_nonneg hs0.le, div_lt_one hs0]; exact mem_ball_zero_iff.1 hw)
    have h2 : c * (w / s) = c / s * w := by ring
    rw [mul_div_cancel₀ _ hsc, h2] at h1
    show deriv φ 0 * Ω (c / s * w) + φ 0 = φ w
    rw [h1, mul_inv_cancel_left₀ hd0, sub_add_cancel]

/-! ## 3. The uniform straightening -/

/-- `g` is `D ∘ f_x ∘ D⁻¹` on `D {G_x < δ}` -/
structure Sd (g : ℂ → ℂ) (X : Set ℂ) (x : ℂ) (K δ : ℝ) (D : ℂ ≃ₜ ℂ) : Prop where
  qc : IsQCGeometric D K
  zero : D 0 = 0
  mem : ∀ v, Gr x v < δ → D v ∈ X
  dyn : ∀ v, Gr x v < δ → g (D v) = D (f x v)
  hol : ∀ᵐ v, v ∈ FJ x → DifferentiableAt ℂ D v

/-- **Maps of one class and of modulus `≥ ν` are uniformly conjugate to the polynomial of the class.** -/
theorem std {ν : ℝ} (hν : 0 < ν) : ∃ K δ : ℝ, 0 < δ ∧ ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y ν → ∀ x : M, Cls x g X → ∃ D : ℂ ≃ₜ ℂ, Sd g X x K δ D := by
  obtain ⟨R, ρ, ρ₂, h2, hnf⟩ := Mx.nf hν
  obtain ⟨K, δ, δ0, hst⟩ := Mx.uni_pair R ρ h2
  by_cases hex : ∃ q : ℂ → ℂ, TnE.Pair q R ρ
  swap
  · exact ⟨0, 1, one_pos, fun g X Y hQ ⟨m, hμm, hm⟩ x hx => by
      obtain ⟨ψ, φ, χ, q, W, X₀, S, -⟩ := hnf g X Y m hQ hm hμm hx.1
      exact (hex ⟨q, S.pair⟩).elim⟩
  obtain ⟨q₁, P₁⟩ := hex
  have ρ1 := P₁.lt_one
  have ρ0 := rho_nonneg P₁
  obtain ⟨K₁, hK₁⟩ := conf_ext_unif (s := (1 + ρ) / 2) (by linarith) (by linarith)
  refine ⟨K₁ * K, δ / 2, half_pos δ0, fun g X Y hQ ⟨m, hμm, hm⟩ x hx => ?_⟩
  obtain ⟨ψ, φ, χ, q, W, X₀, S, h0W, -, ⟨hw, hz⟩, hWX, hKW⟩ := hnf g X Y m hQ hm hμm hx.1
  have hCW : Cls x g W := by unfold Cls at hx ⊢; rwa [← hKW]
  obtain ⟨h, y, D⟩ := hst q S.pair hw hz (S.zero h0W)
  obtain rfl : y = x := Str.strUnique _ _ _ ⟨y, D.mem⟩ x S.ql (S.cls h0W D.mem D.cj D.hl) hCW |> congrArg Subtype.val
  have P := S.pair
  have hR := P.one_lt
  obtain ⟨Φ, c1, c2⟩ := hK₁ φ S.tgt.diff S.tgt.inj
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq : ∀ w : ℂ, ‖w‖ < 1 → q w ∈ ball (0 : ℂ) ((1 + ρ) / 2) := fun w hw => mem_ball_zero_iff.2 ((P.bd w (mem_ball_zero_iff.2 (hw.trans hR))).trans_lt (by linarith))
  have key : ∀ v, Gr x v < δ → ∃ w : ℂ, ‖w‖ < 1 ∧ h.symm v = q w ∧ h (w ^ 2) = f x v := fun v hv => by
    obtain ⟨w, w1, w2, w3⟩ := D.step (h.symm v) (by rwa [h.apply_symm_apply])
    exact ⟨w, w1, w2, by rwa [h.apply_symm_apply] at w3⟩
  have val : ∀ w : ℂ, ‖w‖ < 1 → Φ (q w) = ψ w := fun w hw => by rw [c2 _ (hq w hw), S.φp (mem_ball_zero_iff.2 hw)]
  refine ⟨h.symm.trans Φ, ?_, ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · exact c1.comp (Str.symm_geometric D.cj.qc)
  · have : h.symm 0 = q 0 := by rw [h.symm_apply_eq, D.cj.zero]
    rw [Homeomorph.trans_apply, this, val 0 (by simp), S.src.zero]
  · obtain ⟨w, w1, w2, -⟩ := key v (by linarith)
    rw [Homeomorph.trans_apply, w2, val w w1]; exact hWX (S.mψ (mem_ball_zero_iff.2 w1))
  · obtain ⟨w, w1, w2, w3⟩ := key v (by linarith)
    obtain ⟨w', w1', w2', -⟩ := key (f x v) (by rw [FinOrb.Gr_f]; linarith)
    have e : w ^ 2 = q w' := by rw [← w2', ← w3, h.symm_apply_apply]
    rw [Homeomorph.trans_apply, w2, val w w1, S.dyn w (mem_ball_zero_iff.2 w1), Homeomorph.trans_apply, w2', ← e, c2 _ (by rw [e]; exact hq w' w1')]
  · filter_upwards [TnE.Hl.symm D.cj D.hl] with v hv hvK
    have h1 : h.symm v ∈ ball (0 : ℂ) ((1 + ρ) / 2) := by
      obtain ⟨w, w1, w2, -⟩ := key v (by rw [Str.FJ_eq] at hvK; have : Gr x v = 0 := hvK; rw [this]; exact δ0)
      rw [w2]; exact hq w w1
    have h2 : DifferentiableAt ℂ Φ (h.symm v) := (S.tgt.diff.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) h1))).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds h1] with u hu using c2 u hu)
    exact h2.comp v (hv hvK).1

end MLC.Ub

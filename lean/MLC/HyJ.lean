module

public import MLC.HyI
public import MLC.PrimCopyB

@[expose] public section

/-! # Tools for the change of the slices

* `Dop.comp`: the domains of the renormalization operator compose; so if one step is defined at all maps of the horseshoe, all steps are;
* `der_comp`: the derivatives compose, between any three slices;
* `rop_res`: the operator does not see a restriction of the map to a smaller domain;
* `Rsy.unif`: the operators for `n` renormalizations are defined and bounded on balls of one size;
* `solve`: a zero of a function near the identity. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Composition -/

section
variable {U₁ U₂ U₃ : Set ℂ} {q q' : ℕ} {h : Tan U₁}

/-- **the domains of the operator compose** -/
lemma Dop.comp (o₁ : IsOpen U₁) (o₂ : IsOpen U₂) (z₁ : (0 : ℂ) ∈ U₁) (z₂ : (0 : ℂ) ∈ U₂) (z₃ : (0 : ℂ) ∈ U₃) (b₂ : Bornology.IsBounded U₂) (hq : 0 < q) (H : Dop q U₂ h) (H' : Dop q' U₃ (Rop q U₂ h)) : Dop (q * q') U₃ h := by
  have h1 := rn_eq b₂ z₂ o₁ z₁ hq H
  set R := Rop q U₂ h with hR
  set l := cf (fn h)^[q] with hl
  have hl0 : l ≠ 0 := H.1
  have e1 : cf (nm (fn h)^[q])^[q'] = cf (fn R)^[q'] := cf_congr (by
    filter_upwards [(wn_open o₂ (fn_diff R).1 q').mem_nhds (fun i hi => H'.crit z₃ i hi : (0 : ℂ) ∈ Wn (fn R) U₂ q')] with w hw
    exact iter_eqOn (fun w hw => h1 w (subset_closure hw)) q' fun j hj => hw j hj)
  have e2 : (nm (fn h)^[q])^[q'] = sc l⁻¹ (fn h)^[q * q'] := funext fun z => by rw [nm_eq, sc_iterate (inv_ne_zero hl0), iterate_mul]; rfl
  have e3 : cf (fn h)^[q * q'] = l * cf (fn R)^[q'] := by rw [← e1, e2, cf_sc (inv_ne_zero hl0), mul_inv_cancel_left₀ hl0]
  refine ⟨by rw [e3]; exact mul_ne_zero hl0 H'.1, fun z hz t ht => ?_⟩
  set w := z / cf (fn R)^[q'] with hw
  have hk : t / q < q' := Nat.div_lt_of_lt_mul ht
  have e4 : (fn h)^[q * (t / q)] (z / cf (fn h)^[q * q']) = (fn R)^[t / q] w / l := by
    have a1 : (nm (fn h)^[q])^[t / q] w = (fn R)^[t / q] w := iter_eqOn (fun w hw => h1 w (subset_closure hw)) _ fun j hj => H'.2 z hz j (hj.trans hk)
    rw [← a1, nm_eq, sc_iterate (inv_ne_zero hl0), inv_inv, mul_div_cancel_left₀ _ hl0, iterate_mul, e3, hw, ← div_eq_inv_mul, div_div, mul_comm l]
  rw [← Nat.mod_add_div t q, iterate_add_apply, e4]
  exact H.2 _ (subset_closure (H'.2 z hz _ hk)) _ (Nat.mod_lt _ hq)

/-- **the derivatives compose** -/
lemma der_comp (o₁ : IsOpen U₁) (o₂ : IsOpen U₂) (o₃ : IsOpen U₃) (z₁ : (0 : ℂ) ∈ U₁) (z₂ : (0 : ℂ) ∈ U₂) (z₃ : (0 : ℂ) ∈ U₃) (b₂ : Bornology.IsBounded U₂) (b₃ : Bornology.IsBounded U₃) (hq : 0 < q) (hq' : 0 < q') (H : Dop q U₂ h) {k : Tan U₂} (hk : Rop q U₂ h = k) (H' : Dop q' U₃ k) :
    Rop (q * q') U₃ h = Rop q' U₃ k ∧ ∀ v, fderiv ℂ (Rop (q * q') U₃ : Tan U₁ → Tan U₃) h v = fderiv ℂ (Rop q' U₃ : Tan U₂ → Tan U₃) k (fderiv ℂ (Rop q U₂ : Tan U₁ → Tan U₂) h v) := by
  subst hk
  have H'' := H.comp o₁ o₂ z₁ z₂ z₃ b₂ hq H'
  refine ⟨(rn_comp o₁ o₂ z₁ z₂ z₃ b₂ b₃ hq hq' H H' H'').symm, fun v => ?_⟩
  have d2 := rn_diff o₂ b₂ z₂ o₁ z₁ hq H
  have d1 : HasFDerivAt (Rop q' U₃ : Tan U₂ → Tan U₃) _ (Rop q U₂ h) := (rn_diff o₃ b₃ z₃ o₂ z₂ hq' H').hasFDerivAt
  have d := d1.comp h d2.hasFDerivAt
  rw [(d.congr_of_eventuallyEq ?_).fderiv]; · rfl
  filter_upwards [dn_open o₁ b₂ z₂ H, d2.continuousAt.eventually (dn_open o₂ b₃ z₃ H'), dn_open o₁ b₃ z₃ H''] with h' k1 k2 k3
  exact (rn_comp o₁ o₂ z₁ z₂ z₃ b₂ b₃ hq hq' k1 k2 k3).symm

end

/-! ## 2. Restriction -/

/-- **the operator does not see a restriction of the map** -/
lemma rop_res {U U' V' : Set ℂ} {q : ℕ} (o' : IsOpen U') (v' : IsOpen V') (hVU : V' ⊆ U') (zU : (0 : ℂ) ∈ U) (bU : Bornology.IsBounded U) (zV : (0 : ℂ) ∈ V') (hq : 0 < q) {h : Tan U'} {k : Tan V'} (hk : ∀ z ∈ closure V', fn k z = fn h z) (H : Dop q U k) :
    Dop q U h ∧ Rop q U h = Rop q U k := by
  have he : EqOn (fn k) (fn h) V' := fun z hz => hk z (subset_closure hz)
  have N := fun z hz => nm_congr v' (fn_diff k).1 he (H.crit zU) (z := z) (H.2 z hz)
  have hc := (N 0 (subset_closure zU)).1
  have hD : Dop q U h := ⟨by rw [hc]; exact H.1, fun z hz i hi => by
    rw [hc, iter_eqOn he i fun j hj => H.2 z hz j (hj.trans hi)]
    exact hVU (H.2 z hz i hi)⟩
  refine ⟨hD, tan_ext fun z hz => ?_⟩
  rw [rn_eq bU zU o' (hVU zV) hq hD z hz, rn_eq bU zU v' zV hq H z hz, (N z hz).2]

/-- the operator to a smaller domain -/
lemma rop_sub {U V U' : Set ℂ} {q : ℕ} (o' : IsOpen U') (z' : (0 : ℂ) ∈ U') (hVU : V ⊆ U) (zV : (0 : ℂ) ∈ V) (bU : Bornology.IsBounded U) (hq : 0 < q) {h : Tan U'} (H : Dop q U h) : Dop q V h ∧ ∀ z ∈ closure V, fn (Rop q V h) z = fn (Rop q U h) z := by
  have hc := closure_mono hVU
  have hD : Dop q V h := ⟨H.1, fun z hz => H.2 z (hc hz)⟩
  exact ⟨hD, fun z hz => by rw [rn_eq (bU.subset hVU) zV o' z' hq hD z hz, rn_eq bU (hVU zV) o' z' hq H z (hc hz)]⟩

/-! ## 3. Uniform domains -/

variable {b : ℕ}

/-- a local property that is inherited by smaller sizes holds with one size -/
lemma unif_of_loc {X : Type*} [TopologicalSpace X] [CompactSpace X] {P : ℝ → X → Prop} (hm : ∀ ε ε' x, 0 < ε' → ε' ≤ ε → P ε x → P ε' x) (h : ∀ x, ∃ ε > 0, ∀ᶠ x' in 𝓝 x, P ε x') : ∃ ε > 0, ∀ x, P ε x := by
  have := isCompact_univ.induction_on (p := fun s : Set X => ∃ ε > 0, ∀ x ∈ s, P ε x) ⟨1, one_pos, fun x hx => hx.elim⟩
    (fun s t hst ⟨ε, h1, h2⟩ => ⟨ε, h1, fun x hx => h2 x (hst hx)⟩)
    (fun s t ⟨ε, h1, h2⟩ ⟨ε', h1', h2'⟩ => ⟨min ε ε', lt_min h1 h1', fun x hx => hx.elim (fun hx => hm _ _ _ (lt_min h1 h1') (min_le_left _ _) (h2 x hx)) fun hx => hm _ _ _ (lt_min h1 h1') (min_le_right _ _) (h2' x hx)⟩)
    fun x _ => by obtain ⟨ε, h1, h2⟩ := h x; exact ⟨_, mem_nhdsWithin_of_mem_nhds h2, ε, h1, fun _ hx => hx⟩
  exact this.imp fun ε h => ⟨h.1, fun x => h.2 x (mem_univ x)⟩

/-- the operator is defined and bounded on the ball with radius `ε` around `F` -/
def Opb {V W : Set ℂ} (q : ℕ) (F : Tan V) (ε : ℝ) : Prop := ∀ h : Tan V, h ∈ ball F ε → Dop q W h ∧ ‖(Rop q W h : Tan W) - Rop q W F‖ ≤ 1

/-- **the operators for `n` renormalizations are defined and bounded on balls of one size** -/
lemma Rsy.unif {V U : (ℤ → (𝕋).P) → Set ℂ} [hV : Slc b V] [hU : Slc b U] {F : ∀ ω, Tan (V ω)} (H : Rsy b V F) (n : ℕ) (hD : ∀ ω : Seqz b, Dop (bq n ω.1) (U (Seqz.sft n ω).1) (F ω.1)) :
    ∃ ε > 0, ∀ ω : Seqz b, Opb (W := U (Seqz.sft n ω).1) (bq n ω.1) (F ω.1) ε := by
  refine unif_of_loc (fun ε ε' ω _ h1 h2 h hh => h2 h (ball_subset_ball h1 hh)) fun ω => ?_
  obtain ⟨o1, o2, o3⟩ := hU.op _ (Seqz.sft n ω).2
  obtain ⟨o4, -, o6⟩ := hV.op _ ω.2
  have c1 : ContinuousAt (Rop (bq n ω.1) (U (Seqz.sft n ω).1) : Tan (V ω.1) → Tan (U (Seqz.sft n ω).1)) (F ω.1) := (rn_diff o1 o2 o3 o4 o6 (bq_pos _ _) (hD ω)).continuousAt
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 ((dn_open o4 o2 o3 (hD ω)).and (Metric.tendsto_nhds.1 c1 (1 / 2) one_half_pos))
  obtain ⟨w, hw⟩ := slot_loc (b := b) (U := V)
  obtain ⟨w', hw'⟩ := hU.loc
  refine ⟨ε / 2, half_pos hε, ?_⟩
  have c2 : Tendsto (fun ω' => jn b F ω' (slot V ω)) (𝓝 ω) (𝓝 (F ω.1)) := by
    have := ((continuous_apply (slot V ω)).comp H.cont).tendsto ω
    rwa [comp_apply, jn_same] at this
  have c3 : ∀ᶠ ω' in 𝓝 ω, Ws (Seqz.sft n ω).1 w' (Seqz.sft n ω').1 := ((Seqz.sft n).continuous.tendsto ω).eventually ((Seqz.sft n ω).win w')
  filter_upwards [ω.win w, ω.win n, c3, c2.eventually (ball_mem_nhds _ (half_pos hε))] with ω' a1 a2 a3 a4
  have key : ∀ (i : Sl b V) (W : Set ℂ) (q : ℕ), i = slot V ω' → W = U (Seqz.sft n ω').1 → q = bq n ω'.1 → Opb (W := W) q (jn b F ω' i) (ε / 2) → Opb (W := U (Seqz.sft n ω').1) (bq n ω'.1) (F ω'.1) (ε / 2) := by
    rintro _ _ _ rfl rfl rfl h; rwa [jn_same] at h
  refine key (slot V ω) _ _ (hw _ _ a1).symm (hw' _ _ a3).symm (bq_loc a2).symm fun h hh => ?_
  have b1 := h1 h (ball_subset_ball' ((add_le_add le_rfl (mem_ball.1 a4).le).trans (add_halves ε).le) hh)
  have b2 := h1 _ (ball_subset_ball (half_le_self hε.le) a4)
  refine ⟨b1.1, ?_⟩
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ _).trans ((add_le_add b1.2.le b2.2.le).trans (add_halves (1 : ℝ)).le)

/-! ## 4. A zero of a function near the identity -/

lemma solve {φ : ℂ → ℂ} {s : ℝ} (h1 : ∀ t ∈ closedBall (0 : ℂ) s, ∀ t' ∈ closedBall (0 : ℂ) s, ‖φ t' - φ t - (t' - t)‖ ≤ 1 / 2 * ‖t' - t‖) (h0 : 2 * ‖φ 0‖ ≤ s) : ∃ t, ‖t‖ ≤ 2 * ‖φ 0‖ ∧ φ t = 0 := by
  set c := closedBall (0 : ℂ) (2 * ‖φ 0‖) with hc
  have hsub : c ⊆ closedBall 0 s := closedBall_subset_closedBall h0
  have h00 : (0 : ℂ) ∈ c := mem_closedBall_self (by positivity)
  have hm : MapsTo (fun t => t - φ t) c c := fun t ht => by
    have a1 := h1 0 (hsub h00) t (hsub ht)
    have a2 := mem_closedBall_zero_iff.1 ht
    rw [sub_zero] at a1
    show t - φ t ∈ c
    rw [mem_closedBall_zero_iff, show t - φ t = -(φ t - φ 0 - t) - φ 0 by ring]
    have := norm_sub_le (-(φ t - φ 0 - t)) (φ 0)
    rw [norm_neg] at this
    linarith
  have hC : ContractingWith (1 / 2) (hm.restrict _ _ _) := ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun t t' => by
    have := h1 t'.1 (hsub t'.2) t.1 (hsub t.2)
    show dist (t.1 - φ t.1) (t'.1 - φ t'.1) ≤ _ * dist t.1 t'.1
    rw [dist_eq_norm, dist_eq_norm, show t.1 - φ t.1 - (t'.1 - φ t'.1) = -(φ t.1 - φ t'.1 - (t.1 - t'.1)) by ring, norm_neg]
    simpa using this⟩
  have : CompleteSpace c := (isClosed_closedBall.isComplete).completeSpace_coe
  have : Nonempty c := ⟨⟨0, h00⟩⟩
  have hf := hC.fixedPoint_isFixedPt
  set t := ContractingWith.fixedPoint _ hC with ht
  have h2 : t.1 - φ t.1 = t.1 := congrArg Subtype.val hf
  exact ⟨t.1, mem_closedBall_zero_iff.1 t.2, by linear_combination -h2⟩

/-! ## 5. The periods and the shifts -/

lemma bq_add (ω : ℤ → (𝕋).P) (m n : ℕ) : bq m ω * bq n (fun i => ω (i + m)) = bq (m + n) ω := by
  rw [bq, bq, bq, Mx.lvl_add]
  congr 2
  funext k; congr 1; push_cast; ring

lemma Seqz.sft_sft (m n : ℤ) (ω : Seqz b) : Seqz.sft n (Seqz.sft m ω) = Seqz.sft (m + n) ω :=
  Subtype.ext (funext fun i => by simp only [Seqz.sft_apply]; congr 1; ring)

lemma Seqz.sft_zero (ω : Seqz b) : Seqz.sft 0 ω = ω := Subtype.ext (funext fun i => by rw [Seqz.sft_apply, add_zero])

lemma Seqz.bq_sft (ω : Seqz b) (m n : ℕ) : bq (m + n) ω.1 = bq m ω.1 * bq n (Seqz.sft m ω).1 := (bq_add ω.1 m n).symm

/-- the statements of `Hyp` for the maps of two sequences -/
structure Hyp.Stp (C c : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) (ℓ : ∀ ω, Tan (U ω) →L[ℂ] ℂ) (e : ∀ ω, Tan (U ω)) (ω ω' : ℤ → (𝕋).P) (q : ℕ) : Prop where
  dop : Dop q (U ω') (F ω)
  val : Rop q (U ω') (F ω) = F ω'
  st : ∀ v, ℓ ω v = 0 → ℓ ω' (fderiv ℂ (Rop q (U ω') : Tan (U ω) → _) (F ω) v) = 0 ∧ ‖fderiv ℂ (Rop q (U ω') : Tan (U ω) → _) (F ω) v‖ ≤ c * ‖v‖
  un : ∃ m : ℂ, fderiv ℂ (Rop q (U ω') : Tan (U ω) → _) (F ω) (e ω) = m • e ω' ∧ 1 ≤ c * ‖m‖

lemma Hyp.stp {n₀ : ℕ} {C ε r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : (ℤ → (𝕋).P) → M} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω, Tan (U ω) → ℂ} {ℓ : ∀ ω, Tan (U ω) →L[ℂ] ℂ} {e : ∀ ω, Tan (U ω)} (H : Hyp b n₀ C ε r U y F Λ ℓ e) {ω : ℤ → (𝕋).P} (hω : Bd b ω) {n : ℕ} (hn : n₀ ≤ n) :
    Hyp.Stp C (C * r ^ n) U F ℓ e ω (fun i => ω (i + n)) (bq n ω) := by
  have key : Hyp.Stp C (C * r ^ n) U F ℓ e (sh 0 ω) (sh (-n) ω) (qp ω (-n) 0) := by
    have hij : (-n : ℤ) + n₀ ≤ 0 := by omega
    have hr : (0 - (-n : ℤ)).toNat = n := by omega
    obtain ⟨h1, h2⟩ := H.ren ω hω (-n) 0 hij
    refine ⟨h1.self_of_nhds.1, h2, fun v hv => ?_, ?_⟩
    · have := H.st ω hω (-n) 0 hij v hv
      rwa [hr] at this
    · have := H.un ω hω (-n) 0 hij
      rwa [hr] at this
  have e0 : sh 0 ω = ω := funext fun i => by rw [sh, sub_zero]
  have e1 : sh (-n) ω = fun i => ω (i + n) := funext fun i => by rw [sh, sub_neg_eq_add]
  have e2 : qp ω (-n) 0 = bq n ω := by
    rw [qp, bq, show (0 - (-n : ℤ)).toNat = n by omega]
    congr 1
  rwa [e0, e1, e2] at key

end MLC.Ar

module

public import MLC.UwA

@[expose] public section

/-! # Universality, VI: explicit families

Let `u` be holomorphic on the disk of radius `5` with `|u| ≤ 1 / 100`. The family `z ^ 2 + z ^ 3 * u z + l`, `|l| < 3`. For constant `u` these are cubic polynomials.
* `sq_form`: `z ^ 2 + z ^ 3 * u z = w z ^ 2` with a map `w` that is univalent on the disk of radius `7 / 2`;
* `Sm.ql`, `Sm.good`: so these maps, and all near maps of the slice, are quadratic-like over a disk, with one domain for the estimates;
* `pf_dfam`: the family with `s * u` in place of `u`, `s ∈ [0, 1]`, is a deformation (`DFam`) of the quadratic family;
* **`pert_one`: so each such family contains the class of each boundary point and of each center of `M` for exactly one parameter `l`, `|l| < 3`**;
* `cls_conj`, `pert_real`: if `u` is real on the real axis, the parameters of the real classes are real;
* `pert_fam`: it is a `QFam` at each of these parameters;
* **`feigenbaum_pert`: the parameters `a k` of the period doubling cascade in such a family have ratios of distances that converge to the `δ` of the real quadratic family.** It is stated with Mathlib alone; `feigenbaum_cubic`: the real cubic families. -/

open Set Filter Topology Metric Complex Function MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly
open MLC.PrimCopy (f_ql f_cls norm_two f_Kf)

/-! ## 1. A square in a univalent coordinate -/

/-- the disk of the slice -/
abbrev B9 : Set ℂ := ball (0 : ℂ) (9 / 2)

/-- `z ^ 2 (1 + q z)`, `q` small, is the square of a univalent map -/
theorem sq_form {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q B9) (hb : ∀ z ∈ B9, ‖q z‖ ≤ 1 / 20) :
    ∃ w : ℂ → ℂ, DifferentiableOn ℂ w (ball 0 (7 / 2)) ∧ InjOn w (ball 0 (7 / 2)) ∧ w 0 = 0 ∧ (∀ z ∈ B9, w z ^ 2 = z ^ 2 * (1 + q z)) ∧ ball 0 (27 / 10) ⊆ w '' ball 0 (7 / 2) := by
  have hsl : ∀ z ∈ B9, 1 + q z ∈ slitPlane := fun z hz => by
    refine .inl ?_
    have := (abs_le.1 ((abs_re_le_norm (q z)).trans (hb z hz))).1
    rw [add_re, one_re]; linarith
  set s : ℂ → ℂ := fun z => exp (log (1 + q z) / 2) with hs
  have hsd : DifferentiableOn ℂ s B9 := ((((differentiableOn_const 1).add hq).clog hsl).div_const 2).cexp
  have hs2 : ∀ z ∈ B9, s z ^ 2 = 1 + q z := fun z hz => by
    rw [hs, sq]; simp only; rw [← Complex.exp_add, add_halves, exp_log (slitPlane_ne_zero (hsl z hz))]
  have hsr : ∀ z ∈ B9, 0 ≤ (s z).re := fun z hz => by
    have h1 : (log (1 + q z) / 2).im = arg (1 + q z) / 2 := by
      rw [show log (1 + q z) / 2 = ((1 / 2 : ℝ) : ℂ) * log (1 + q z) by push_cast; ring, im_ofReal_mul, log_im]; ring
    rw [hs]; simp only
    rw [exp_re, h1]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [neg_pi_lt_arg (1 + q z)]
    · linarith [arg_le_pi (1 + q z)]
  have hs1 : ∀ z ∈ B9, ‖s z - 1‖ ≤ 1 / 20 := fun z hz => by
    have h1 : (s z - 1) * (s z + 1) = q z := by linear_combination hs2 z hz
    have h2 : 1 ≤ ‖s z + 1‖ := by
      have := (le_abs_self _).trans (abs_re_le_norm (s z + 1))
      rw [add_re, one_re] at this; linarith [hsr z hz]
    have h3 := hb z hz
    rw [← h1, norm_mul] at h3
    nlinarith [norm_nonneg (s z - 1)]
  set p : ℂ → ℂ := fun z => z * (s z - 1) with hp
  have hpd : DifferentiableOn ℂ p B9 := differentiableOn_id.mul (hsd.sub_const 1)
  have hpb : ∀ z ∈ B9, ‖p z‖ ≤ ‖z‖ / 20 := fun z hz => by
    rw [hp]; simp only; rw [norm_mul]; nlinarith [hs1 z hz, norm_nonneg z]
  have hsub : ball (0 : ℂ) (7 / 2) ⊆ B9 := ball_subset_ball (by norm_num)
  have hlip : ∀ a ∈ ball (0 : ℂ) (7 / 2), ∀ b ∈ ball (0 : ℂ) (7 / 2), ‖p a - p b‖ ≤ 1 / 2 * ‖a - b‖ := fun a ha b hb' => by
    refine (convex_ball (0 : ℂ) (7 / 2)).norm_image_sub_le_of_norm_deriv_le (fun z hz => hpd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) (fun z hz => ?_) hb' ha
    have hcl : closedBall z (9 / 10) ⊆ B9 := fun v hv => by
      rw [mem_closedBall_iff_norm] at hv; rw [mem_ball_zero_iff] at hz ⊢
      have := norm_add_le (v - z) z; rw [sub_add_cancel] at this; linarith
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := p) (c := z) (C := 9 / 40) (by norm_num : (0 : ℝ) < 9 / 10) ((hpd.mono hcl).diffContOnCl_ball subset_rfl) fun v hv => by
      have h2 := hcl (sphere_subset_closedBall hv)
      have := hpb v h2
      rw [mem_ball_zero_iff] at h2; linarith
    norm_num at h1 ⊢; linarith
  refine ⟨fun z => z + p z, differentiableOn_id.add (hpd.mono hsub), fun a ha b hb' e => ?_, by simp [hp], fun z hz => ?_, fun v hv => ?_⟩
  · have h1 := hlip a ha b hb'
    have h2 : p a - p b = -(a - b) := by have e : a + p a = b + p b := e; linear_combination e
    rw [h2, norm_neg] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (a - b)]))
  · show (z + p z) ^ 2 = _
    rw [show z + p z = z * s z by rw [hp]; ring, mul_pow, hs2 z hz]
  · rw [mem_ball_zero_iff] at hv
    have hm : ∀ t ∈ closedBall (0 : ℂ) (3 / 5), v + t ∈ ball (0 : ℂ) (7 / 2) := fun t ht => by
      rw [mem_closedBall_zero_iff] at ht; rw [mem_ball_zero_iff]; linarith [norm_add_le v t]
    have hv0 : v ∈ ball (0 : ℂ) (7 / 2) := by simpa using hm 0 (mem_closedBall_self (by norm_num))
    obtain ⟨t, t1, t2, -⟩ := one_zero (G := fun t => t + p (v + t)) (a := 1) one_ne_zero (ε := 3 / 5) (by norm_num) (fun a ha b hb' => by
      have := hlip _ (hm a ha) _ (hm b hb')
      rw [add_sub_add_left_eq_sub] at this
      rw [norm_one, show a + p (v + a) - (b + p (v + b)) - 1 * (a - b) = p (v + a) - p (v + b) by ring]; exact this) (by
      simp only [add_zero, zero_add, norm_one]
      have := hpb v (hsub hv0); norm_num at this ⊢; linarith)
    exact ⟨v + t, hm t (ball_subset_closedBall t1), by simp only; linear_combination t2⟩

/-! ## 2. The maps are quadratic-like -/

/-- a map of the slice near a quadratic map with the parameter in the disk of radius `3` -/
structure Sm (k : Tan B9) : Prop where
  par : ‖fn k 0‖ < 3
  near : ∀ z ∈ B9, ‖fn k z - z ^ 2 - fn k 0‖ ≤ 1 / 90 * ‖z‖ ^ 3

lemma mem0 : (0 : ℂ) ∈ B9 := mem_ball_self (by norm_num)

variable {k : Tan B9}

/-- the source over the disk of radius `ρ` -/
def Er (k : Tan B9) (ρ : ℝ) : Set ℂ := {z ∈ B9 | fn k z ∈ ball (0 : ℂ) ρ}

lemma Sm.lt (H : Sm k) {ρ : ℝ} (hρ : ρ ≤ 4) {z : ℂ} (hz : z ∈ Er k ρ) : ‖z‖ < 11 / 4 := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 := H.near z hz.1
  have h2 := mem_ball_zero_iff.1 hz.1
  have h3 := mem_ball_zero_iff.1 hz.2
  have h4 : ‖z ^ 2‖ ≤ ‖fn k z‖ + ‖fn k 0‖ + ‖fn k z - z ^ 2 - fn k 0‖ := by
    have e : z ^ 2 = fn k z - fn k 0 - (fn k z - z ^ 2 - fn k 0) := by ring
    have h5 := norm_sub_le (fn k z - fn k 0) (fn k z - z ^ 2 - fn k 0)
    rw [← e] at h5
    linarith [norm_sub_le (fn k z) (fn k 0)]
  rw [norm_pow] at h4
  have := H.par
  nlinarith [sq_nonneg ‖z‖, mul_nonneg (sq_nonneg ‖z‖) (by linarith : (0 : ℝ) ≤ 9 / 2 - ‖z‖)]

lemma unif_disk {ρ : ℝ} (hρ : 0 < ρ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) ρ) : ∃ χ, Unif χ (ball 0 ρ) a := by
  have hr' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h1 : Unif (fun t => (ρ : ℂ) * t) (ball 0 ρ) 0 := by
    refine ⟨by fun_prop, fun s _ t _ h => mul_left_cancel₀ hr' h, ?_, by simp⟩
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [mem_ball_zero_iff] at ht ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      nlinarith
    · intro hz
      rw [mem_ball_zero_iff] at hz
      refine ⟨z / ρ, ?_, mul_div_cancel₀ _ hr'⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]; exact hz
  exact Primitive.unif_of_isDisk Fbr.base.riemann (Primitive.isDisk_unif h1 isBounded_ball) isBounded_ball ha

theorem Sm.ql (H : Sm k) {ρ : ℝ} (h3 : 3 ≤ ρ) (hρ : ρ ≤ 4) : QL (fn k) (Er k ρ) (ball 0 ρ) := by
  set l := fn k 0 with hl
  have hlp : ‖l‖ < 3 := H.par
  -- the quotient
  set d : ℂ → ℂ := fun z => fn k z - z ^ 2 - l with hd
  have hdd : DifferentiableOn ℂ d B9 := ((fn_diff k).1.sub (by fun_prop)).sub_const l
  set q : ℂ → ℂ := fun z => d z / z ^ 2 with hq
  have hqb : ∀ z ∈ B9, ‖q z‖ ≤ ‖z‖ / 90 := fun z hz => by
    rcases eq_or_ne z 0 with rfl | h0
    · simp [hq]
    · have h1 := H.near z hz
      have h2 : 0 < ‖z‖ := norm_pos_iff.2 h0
      rw [hq]; simp only
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity)]
      calc ‖d z‖ ≤ 1 / 90 * ‖z‖ ^ 3 := h1
        _ = ‖z‖ / 90 * ‖z‖ ^ 2 := by ring
  have hqd : DifferentiableOn ℂ q B9 := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds mem0)).1 ⟨(hdd.mono diff_subset).div (by fun_prop) fun z hz => pow_ne_zero 2 hz.2, ?_⟩
    have q0 : q 0 = 0 := by simp [hq]
    rw [ContinuousAt, q0]
    refine squeeze_zero_norm' (eventually_of_mem (isOpen_ball.mem_nhds mem0) hqb) ?_
    have : Continuous fun z : ℂ => ‖z‖ / 90 := by fun_prop
    simpa using this.tendsto 0
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := sq_form hqd fun z hz => (hqb z hz).trans (by have := mem_ball_zero_iff.1 hz; linarith)
  have hF : ∀ z ∈ B9, fn k z = f l (w z) := fun z hz => by
    rw [f, w4 z hz]
    rcases eq_or_ne z 0 with rfl | h0
    · simp [hl]
    · rw [hq, hd]; field_simp; ring
  -- the quadratic map
  have hlQ : l ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hlp.trans_le h3)
  obtain ⟨χ, hχ⟩ := unif_disk (by linarith) hlQ
  have hX : ∀ v, f l v ∈ closedBall (0 : ℂ) ρ → ‖v‖ < 27 / 10 := fun v hv => by
    rw [mem_closedBall_zero_iff] at hv
    have h1 : ‖v ^ 2‖ ≤ ‖f l v‖ + ‖l‖ := by rw [show v ^ 2 = f l v - l by rw [f]; ring]; exact norm_sub_le _ _
    rw [norm_pow] at h1
    by_contra hcon; nlinarith [not_lt.1 hcon]
  have hXc : closure (f l ⁻¹' ball 0 ρ) ⊆ f l ⁻¹' closedBall 0 ρ := closure_minimal (preimage_mono ball_subset_closedBall) (isClosed_closedBall.preimage (Tn.f_diff l).continuous)
  have h1 : QL (f l) (f l ⁻¹' ball 0 ρ) (ball 0 ρ)   := Tn.ql_of_sq (G := id) hχ differentiableOn_id (injOn_id _) (image_id _) (fun _ _ => rfl) ((Tn.pre_compact (isCompact_closedBall 0 ρ)).of_isClosed_subset isClosed_closure hXc)
    fun v hv => mem_ball_zero_iff.2 ((hX v (hXc hv)).trans_le (by linarith))
  obtain ⟨⟨ψ, φ, a1, a2, a3⟩, -, -⟩ := h1
  obtain ⟨b1, Φ, b2, b3, b4, b5⟩ := inv_R w1 w2
  have hψ : ∀ t ∈ ball (0 : ℂ) 1, ψ t ∈ f l ⁻¹' ball 0 ρ := fun t ht => a1.image ▸ mem_image_of_mem _ ht
  have hw : f l ⁻¹' ball 0 ρ ⊆ w '' ball 0 (7 / 2) := fun v hv => w5 (mem_ball_zero_iff.2 (hX v (ball_subset_closedBall hv)))
  have hs : ball (0 : ℂ) (7 / 2) ⊆ B9 := ball_subset_ball (by norm_num)
  have hmem : ∀ v ∈ f l ⁻¹' ball 0 ρ, Φ v ∈ Er k ρ := fun v hv => by
    have c1 := hs (b3 (hw hv))
    refine ⟨c1, ?_⟩
    rw [hF _ c1, b5 v (hw hv)]; exact hv
  have hEb : Er k ρ ⊆ closedBall 0 (11 / 4) := fun z hz => mem_closedBall_zero_iff.2 (H.lt hρ hz).le
  have hEc : closure (Er k ρ) ⊆ closedBall 0 (11 / 4) := closure_minimal hEb isClosed_closedBall
  refine ⟨⟨fun t => Φ (ψ t), φ, ⟨b2.comp a1.diff fun t ht => hw (hψ t ht), fun s hs' t ht e => a1.inj hs' ht ?_, ?_, ?_⟩, by rwa [show f l 0 = l by simp [f]] at a2, fun t ht => ?_⟩, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hEc, hEc.trans (closedBall_subset_ball (by linarith))⟩
  · have := congrArg w e
    rwa [b5 _ (hw (hψ s hs')), b5 _ (hw (hψ t ht))] at this
  · refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact hmem _ (hψ t ht)) fun z hz => ?_
    have c1 : z ∈ ball (0 : ℂ) (7 / 2) := mem_ball_zero_iff.2 ((H.lt hρ hz).trans (by norm_num))
    have c2 : w z ∈ f l ⁻¹' ball 0 ρ := by rw [mem_preimage, ← hF z hz.1]; exact hz.2
    rw [← a1.image] at c2
    obtain ⟨t, ht, e⟩ := c2
    exact ⟨t, ht, by simp only [e]; exact b4 z c1⟩
  · have := b4 0 (mem_ball_self (by norm_num))
    rw [w3] at this; simp only [a1.zero, this]
  · simp only
    rw [hF _ (hmem _ (hψ t ht)).1, b5 _ (hw (hψ t ht)), a3 t ht]

lemma Sm.cs_eq (H : Sm k) {ρ : ℝ} (h3 : 3 ≤ ρ) (hρ : ρ ≤ 4) : cs (fn k) B9 (ball 0 ρ) = Er k ρ :=
  (H.ql h3 hρ).isPreconnected.connectedComponentIn (H.ql h3 hρ).zero_mem

/-- the target of the restrictions -/
abbrev B4 : Set ℂ := ball (0 : ℂ) 4

lemma Sm.good (H : Sm k) : Good B9 B4 (closedBall 0 (11 / 4)) k := by
  have h := H.cs_eq (by norm_num : (3 : ℝ) ≤ 4) le_rfl
  refine ⟨by rw [h]; exact H.ql (by norm_num) le_rfl, by rw [h]; exact closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (H.lt le_rfl hz).le) isClosed_closedBall, fun z hz hk => ?_⟩
  rw [h]; exact ⟨closedBall_subset_ball (by norm_num) hz, hk⟩

/-! ## 3. The families -/

/-- the constants -/
def k1 : Tan B9 := (exists_tan isBounded_ball (F := fun _ => 1) diffContOnCl_const (by simpa using Asymptotics.isBigO_zero _ _)).choose

lemma k1_eq (z : closure B9) : k1.1 z = 1 := (exists_tan isBounded_ball (F := fun _ => 1) diffContOnCl_const (by simpa using Asymptotics.isBigO_zero _ _)).choose_spec z

/-- **the perturbations `z ^ 3 * u z`**: `u` is holomorphic on the disk of radius `5`, and `|u| ≤ 1 / 100` there -/
structure Pt (u : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ u (ball 0 5)
  le : ∀ z ∈ ball (0 : ℂ) 5, ‖u z‖ ≤ 1 / 100

variable {u : ℂ → ℂ}

lemma cl9 : closure B9 ⊆ ball (0 : ℂ) 5 := closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))

lemma Pt.ex (H : Pt u) : ∃ k : Tan B9, ∀ z : closure B9, k.1 z = (z : ℂ) ^ 3 * u z := by
  refine exists_tan isBounded_ball (F := fun z => z ^ 3 * u z) (DifferentiableOn.diffContOnCl ((by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z ^ 3) _).mul (H.diff.mono cl9))) ?_
  refine Asymptotics.IsBigO.of_bound (1 / 100) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 5)] with z hz
  have := H.le z hz
  rw [zero_pow three_ne_zero, zero_mul, sub_zero, norm_mul, mul_comm]
  gcongr

/-- the family `z ^ 2 + s * z ^ 3 * u z + l` in the slice, `k₀` the map `z ^ 3 * u z` -/
def pf (k₀ : Tan B9) (s : unitInterval) (l : ℂ) : Tan B9 := l • k1 + ((s : ℝ) : ℂ) • k₀

lemma pf_fn {k₀ : Tan B9} (hk : ∀ z : closure B9, k₀.1 z = (z : ℂ) ^ 3 * u z) (s : unitInterval) (l : ℂ) {z : ℂ} (hz : z ∈ closure B9) : fn (pf k₀ s l) z = z ^ 2 + s * (z ^ 3 * u z) + l := by
  have h1 : (pf k₀ s l).1 ⟨z, hz⟩ = l * k1.1 ⟨z, hz⟩ + ((s : ℝ) : ℂ) * k₀.1 ⟨z, hz⟩ := rfl
  rw [fn_of _ hz, h1, k1_eq, hk]; ring

/-- the maps near the family are `Sm` -/
lemma pf_near (H : Pt u) {k₀ : Tan B9} (hk : ∀ z : closure B9, k₀.1 z = (z : ℂ) ^ 3 * u z) (s : unitInterval) {l : ℂ} (hl : ‖l‖ < 3) : ∀ᶠ k in 𝓝 (pf k₀ s l), Sm k := by
  have e0 : fn (pf k₀ s l) 0 = l := by rw [pf_fn hk s l (subset_closure mem0)]; ring
  have hc : ContinuousAt (fun k : Tan B9 => ‖fn k 0‖) (pf k₀ s l) := (psi_an isOpen_ball (pf k₀ s l) 0 1 fun i hi => by
    obtain rfl : i = 0 := by omega
    exact mem0).continuousAt.norm
  filter_upwards [hc.eventually_lt_const (by simp only [e0]; exact hl), ball_mem_nhds (pf k₀ s l) (by norm_num : (0 : ℝ) < 1 / 100)] with k h1 h2
  refine ⟨h1, fun z hz => ?_⟩
  have h3 := Lg.cubic isOpen_ball (by norm_num : (0 : ℝ) < 9 / 2) subset_rfl (k - pf k₀ s l) hz
  have hz' := subset_closure hz
  have h0' := subset_closure mem0
  have e1 : ∀ {v} (hv : v ∈ closure B9), fn (k - pf k₀ s l) v = fn k v - fn (pf k₀ s l) v + v ^ 2 := fun {v} hv => by
    have h : (k - pf k₀ s l).1 ⟨v, hv⟩ = k.1 ⟨v, hv⟩ - (pf k₀ s l).1 ⟨v, hv⟩ := rfl
    rw [fn_of _ hv, fn_of _ hv, fn_of _ hv, h]; ring
  rw [e1 hz', e1 h0', e0, pf_fn hk s l hz'] at h3
  have h4 : ‖((s : ℝ) : ℂ) * (z ^ 3 * u z)‖ ≤ 1 / 100 * ‖z‖ ^ 3 := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    have a1 := H.le z (cl9 hz')
    calc (s : ℝ) * (‖z‖ ^ 3 * ‖u z‖) ≤ 1 * (‖z‖ ^ 3 * (1 / 100)) := by gcongr; exact s.2.2
      _ = _ := by ring
  have h5 : 2 * ‖k - pf k₀ s l‖ / (9 / 2) ^ 3 ≤ 1 / 1000 := by
    rw [mem_ball_iff_norm] at h2; rw [div_le_iff₀ (by norm_num)]; linarith
  have h6 : fn k z - z ^ 2 - fn k 0 = (fn k z - (z ^ 2 + ((s : ℝ) : ℂ) * (z ^ 3 * u z) + l) + z ^ 2 - z ^ 2 - (fn k 0 - l + 0 ^ 2)) + ((s : ℝ) : ℂ) * (z ^ 3 * u z) := by ring
  rw [h6]
  have h7 : (0 : ℝ) ≤ ‖z‖ ^ 3 := by positivity
  refine (norm_add_le _ _).trans ?_
  nlinarith [h3.trans (mul_le_mul_of_nonneg_right h5 h7)]

/-- the disk of parameters -/
abbrev B3 : Set ℂ := ball (0 : ℂ) 3

theorem pf_dfam (H : Pt u) {k₀ : Tan B9} (hk : ∀ z : closure B9, k₀.1 z = (z : ℂ) ^ 3 * u z) : DFam B4 B3 (pf k₀) where
  uo := isOpen_ball
  sub := ball_subset_ball (by norm_num)
  wo := isOpen_ball
  wc := (convex_ball _ _).isPreconnected
  cont s l _ := by
    have : Continuous (uncurry (pf k₀)) := by unfold pf uncurry; fun_prop
    exact this.continuousAt
  diff s l _ := by unfold pf; fun_prop
  good s l hl := ⟨closedBall 0 (11 / 4), isCompact_closedBall _ _, closedBall_subset_ball (by norm_num), (pf_near H hk s (mem_ball_zero_iff.1 hl)).mono fun k hk => hk.good⟩
  prop s₀ := by
    refine ⟨closedBall 0 (11 / 4), isCompact_closedBall _ _, closedBall_subset_ball (by norm_num), .of_forall fun s l hl h0 => ?_⟩
    have hS := (pf_near H hk s (mem_ball_zero_iff.1 hl)).self_of_nhds
    have h1 := h0 1
    rw [hS.cs_eq (by norm_num) le_rfl, iterate_one, pf_fn hk s l (subset_closure mem0)] at h1
    have h2 := hS.lt le_rfl h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero, add_zero, zero_add] at h2
    exact mem_closedBall_zero_iff.2 h2.le

/-- the quadratic family has each class once -/
lemma pf_zero (H : Pt u) {k₀ : Tan B9} (hk : ∀ z : closure B9, k₀.1 z = (z : ℂ) ^ 3 * u z) {l : ℂ} (hl : l ∈ B3) (y : M) : mrk B4 (pf k₀ 0) l y ↔ l = y := by
  have hS := (pf_near H hk 0 (mem_ball_zero_iff.1 hl)).self_of_nhds
  have he : EqOn (fn (pf k₀ 0 l)) (f l) (Er (pf k₀ 0 l) 4) := fun z hz => by rw [pf_fn hk 0 l (subset_closure hz.1)]; simp [f]
  have h1 := (hS.ql (by norm_num) le_rfl).congr he
  have hE : Er (pf k₀ 0 l) 4 ⊆ ball 0 8 := fun z hz => ball_subset_ball (by norm_num) hz.1
  have hEo := h1.isOpen
  have key : mrk B4 (pf k₀ 0) l y ↔ Cls y (f l) (Er (pf k₀ 0 l) 4) := by
    rw [mrk, hS.cs_eq (by norm_num) le_rfl]
    exact ⟨fun c => c.transfer (Kf_congr he).symm hEo Kf_subset he, fun c => c.transfer (Kf_congr he) hEo Kf_subset fun z hz => (he hz).symm⟩
  rw [key]
  constructor
  · intro h3
    have hM : l ∈ M := by
      show Bornology.IsBounded (range fun n => (f l)^[n] 0)
      refine (isBounded_ball (x := (0 : ℂ)) (r := 8)).subset ?_
      rintro _ ⟨n, rfl⟩; exact hE (h3.1 n)
    have hq2 := f_ql (norm_two hM)
    exact (congrArg Subtype.val (cls_inj (y := y) (y' := ⟨l, hM⟩) hq2 ((cls_sub hq2 h1 hE).2 h3) (f_cls hM (Lg.fj_conn hM)))).symm
  · rintro rfl
    exact (cls_sub (f_ql (norm_two y.2)) h1 hE).1 (f_cls y.2 (Lg.fj_conn y.2))

lemma pf_sg (H : Pt u) {k₀ : Tan B9} (hk : ∀ z : closure B9, k₀.1 z = (z : ℂ) ^ 3 * u z) (y : M) (n : ℕ) (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) : Sg B4 B3 (pf k₀) y n 0 := by
  have hyB : (y : ℂ) ∈ B3 := mem_ball_zero_iff.2 ((norm_two y.2).trans_lt (by norm_num))
  have hc := (pf_zero H hk hyB y).2 rfl
  refine ⟨y, hyB, hc, fun s hs h => (pf_zero H hk hs y).1 h, ?_⟩
  have h1 : ∀ᶠ l in 𝓝 (y : ℂ), ∀ i ∈ Finset.range n, (f l)^[i] 0 ∈ B9 := by
    refine (Filter.eventually_all_finset _).2 fun i _ => ?_
    have h2 : Continuous fun l : ℂ => (f l)^[i] 0 := by simpa only [LitRen.Zz_eval] using Polynomial.continuous_aeval (A := ℂ) (LitRen.Zz i)
    refine h2.continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
    have h3 := hc.1 i
    have h4 : EqOn (fn (pf k₀ 0 y)) (f y) (cs (fn (pf k₀ 0 y)) B9 B4) := fun z hz => by rw [pf_fn hk 0 y (subset_closure (cs_subset _ _ _ hz).1)]; simp [f]
    rw [← Kf_iterate_congr h4 hc.1 i] at h3
    exact (cs_subset _ _ _ h3).1
  have h2 : (fun l => (f l)^[n] 0) =ᶠ[𝓝 (y : ℂ)] pos (pf k₀) n 0 := by
    filter_upwards [h1] with l hl
    have : ∀ i ≤ n, (f l)^[i] 0 = (fn (pf k₀ 0 l))^[i] 0 := fun i => by
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        have h5 := hl i (Finset.mem_range.2 hi)
        rw [iterate_succ_apply', iterate_succ_apply', ← ih (by omega), pf_fn hk 0 l (subset_closure h5)]; simp [f]
    exact this n le_rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h5 : HasDerivAt (fun c : ℂ => (f c)^[m + 1] 0) (Polynomial.aeval (y : ℂ) (Polynomial.derivative (LitRen.Zz (m + 1)))) y := by
    have := Polynomial.hasDerivAt_aeval (LitRen.Zz (m + 1)) (y : ℂ)
    simpa only [LitRen.Zz_eval] using this
  rw [← h2.deriv_eq, h5.deriv]
  exact Qch.gleason m hy

/-- the maps of the family -/
def pt (u : ℂ → ℂ) (l z : ℂ) : ℂ := z ^ 2 + z ^ 3 * u z + l

/-- the domain of `pt u l` over the disk of radius `ρ` -/
def Ep (u : ℂ → ℂ) (l : ℂ) (ρ : ℝ) : Set ℂ := {z ∈ B9 | pt u l z ∈ ball (0 : ℂ) ρ}

lemma pt_eq (_ : Pt u) {k₀ : Tan B9} (hk : ∀ z : closure B9, k₀.1 z = (z : ℂ) ^ 3 * u z) (l : ℂ) {z : ℂ} (hz : z ∈ closure B9) : fn (pf k₀ 1 l) z = pt u l z := by
  rw [pf_fn hk 1 l hz, pt]; simp

/-- the maps of the family are quadratic-like -/
lemma Pt.ql (H : Pt u) {l : ℂ} (hl : l ∈ B3) {ρ : ℝ} (h3 : 3 ≤ ρ) (hρ : ρ ≤ 4) : QL (pt u l) (Ep u l ρ) (ball 0 ρ) := by
  obtain ⟨k₀, hk⟩ := H.ex
  have hS := (pf_near H hk 1 (mem_ball_zero_iff.1 hl)).self_of_nhds
  have hE : Er (pf k₀ 1 l) ρ = Ep u l ρ := by
    ext z; exact and_congr_right fun hz => by rw [pt_eq H hk l (subset_closure hz)]
  rw [← hE]
  exact (hS.ql h3 hρ).congr fun z hz => pt_eq H hk l (subset_closure hz.1)

lemma pf_mrk (H : Pt u) {k₀ : Tan B9} (hk : ∀ z : closure B9, k₀.1 z = (z : ℂ) ^ 3 * u z) : ∀ l ∈ B3, ∀ y : M, (mrk B4 (pf k₀ 1) l y ↔ Cls y (pt u l) (Ep u l 4)) := fun l hl y => by
  have hS := (pf_near H hk 1 (mem_ball_zero_iff.1 hl)).self_of_nhds
  have hE : Er (pf k₀ 1 l) 4 = Ep u l 4 := by
    ext z; exact and_congr_right fun hz => by rw [pt_eq H hk l (subset_closure hz)]
  have he : EqOn (fn (pf k₀ 1 l)) (pt u l) (Ep u l 4) := fun z hz => pt_eq H hk l (subset_closure hz.1)
  have hEo := (H.ql hl (by norm_num) le_rfl).isOpen
  rw [mrk, hS.cs_eq (by norm_num) le_rfl, hE]
  exact ⟨fun c => c.transfer (Kf_congr he).symm hEo Kf_subset he, fun c => c.transfer (Kf_congr he) hEo Kf_subset fun z hz => (he hz).symm⟩

/-- **each family `z ^ 2 + z ^ 3 * u z + l` contains the class of each boundary point and of each center of `M` for exactly one parameter `l`, `|l| < 3`** -/
theorem pert_one (H : Pt u) {y : M} (hy : y ∈ Idx) : ∃ l ∈ B3, Cls y (pt u l) (Ep u l 4) ∧ ∀ s ∈ B3, Cls y (pt u s) (Ep u s 4) → s = l := by
  obtain ⟨k₀, hk⟩ := H.ex
  obtain ⟨l, h1, h2, h3⟩ := (pf_dfam H hk).one (pf_sg H hk) 1 hy
  exact ⟨l, h1, (pf_mrk H hk l h1 y).1 h2, fun s hs h => h3 s hs ((pf_mrk H hk s hs y).2 h)⟩

/-! ## 4. Real families -/

local notation "σ" => starRingEnd ℂ
local notation "𝕋" => Tn.TT Tn.dht

lemma mp_conj : MeasurePreserving (fun z : ℂ => σ z) volume volume := Complex.conjLIE.measurePreserving

lemma ae_conj {P : ℂ → Prop} {N : Set ℂ} (hN : MeasurableSet N) (h : ∀ᵐ z ∂(volume.restrict N), P z) : ∀ᵐ z ∂(volume.restrict ((fun z => σ z) ⁻¹' N)), P (σ z) :=
  (mp_conj.restrict_preimage hN).quasiMeasurePreserving.ae h

lemma f_conj (y z : ℂ) : f (σ y) z = σ (f y (σ z)) := by simp [f]

lemma iter_conj {g g' : ℂ → ℂ} (h : ∀ z, g' z = σ (g (σ z))) (n : ℕ) (z : ℂ) : g'^[n] z = σ (g^[n] (σ z)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, h, Complex.conj_conj]

/-- **the class of the conjugate map** -/
theorem cls_conj {g g' : ℂ → ℂ} {X : Set ℂ} {y : ℂ} (hg : ∀ z, g' z = σ (g (σ z))) (hK : IsCompact (Kf g X)) (h : Cls y g X) : Cls (σ y) g' ((fun z => σ z) ⁻¹' X) := by
  have hKK : Kf g' ((fun z => σ z) ⁻¹' X) = (fun z => σ z) ⁻¹' Kf g X := by
    ext z
    refine forall_congr' fun n => ?_
    rw [mem_preimage, iter_conj hg, Complex.conj_conj]
  have hcc : Continuous fun z : ℂ => σ z := Complex.continuous_conj
  have him : ∀ A : Set ℂ, (fun z => σ z) ⁻¹' A = (fun z => σ z) '' A := fun A => by
    ext z; exact ⟨fun hz => ⟨σ z, hz, Complex.conj_conj z⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  obtain ⟨h0, h1, N, φ, H, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  have hd : ∀ z w : ℂ, dist (σ z) (σ w) = dist z w := fun z w => Complex.dist_conj_conj z w
  refine ⟨by rw [hKK]; simpa using h0, by rw [hKK, him]; exact h1.image _ hcc.continuousOn, (fun z => σ z) ⁻¹' N, fun z => σ (φ (σ z)), H, a1.preimage hcc, by rw [hKK]; exact preimage_mono a2,
    hcc.comp_continuousOn (a3.comp hcc.continuousOn fun z hz => hz), fun z hz w hw e => ?_, fun z hz => ?_, ?_, fun z hz hz' => ?_, ?_, ?_⟩
  · have e1 := a4 hz hw ((starRingEnd ℂ).injective e)
    exact (starRingEnd ℂ).injective e1
  · filter_upwards [a5 _ hz] with r hr a b ha hb
    rw [hd, hd]; exact hr _ _ (by rw [hd]; exact ha) (by rw [hd]; exact hb)
  · filter_upwards [ae_conj a1.measurableSet a6] with z hz
    have e1 : fderiv ℝ (fun z => σ (φ (σ z))) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ φ (σ z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) := by
      have e2 := Complex.conjCLE.comp_fderiv (f := fun z => φ (Complex.conjCLE z)) (x := z)
      have e3 := Complex.conjCLE.comp_right_fderiv (f := φ) (x := z)
      have e4 : fderiv ℝ (fun z => φ (Complex.conjCLE z)) z = (fderiv ℝ φ (σ z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := e3
      rw [e4] at e2; exact e2
    have e5 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := by
      have : LinearMap.det Complex.conjAe.toLinearMap = -1 := Complex.det_conjAe
      exact this
    have e6 : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B => LinearMap.det_comp _ _
    rw [e1, e6, e6, e5]; linarith
  · have hz2 : g (σ z) ∈ N := by have h2 : σ (g' z) ∈ N := hz'; rwa [hg, Complex.conj_conj] at h2
    simp only
    rw [hg, Complex.conj_conj, a7 _ hz hz2, f_conj, Complex.conj_conj]
  · ext z
    have e1 : Bornology.IsBounded (range fun n : ℕ => (f (σ y))^[n] z) ↔ Bornology.IsBounded (range fun n : ℕ => (f y)^[n] (σ z)) := by
      rw [isBounded_iff_forall_norm_le, isBounded_iff_forall_norm_le]
      simp only [forall_mem_range, iter_conj (f_conj y), RCLike.norm_conj]
    refine Iff.trans ?_ e1.symm
    have e2 : Bornology.IsBounded (range fun n : ℕ => (f y)^[n] (σ z)) ↔ σ z ∈ φ '' Kf g X := by rw [a8]; rfl
    rw [e2, hKK]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨σ w, hw, by simp⟩
    · rintro ⟨w, hw, e⟩; exact ⟨σ w, by simpa using hw, by simp [e]⟩
  · rw [hKK]
    filter_upwards [ae_conj hK.isClosed.measurableSet a9] with z hz
    have := hz.conj_conj
    rw [Complex.conj_conj] at this; exact this

/-- **if `u` is real on the real axis, the parameters of the real classes are real** -/
theorem pert_real (H : Pt u) (hu : ∀ z ∈ ball (0 : ℂ) 5, u (σ z) = σ (u z)) {y : M} (hy : y ∈ Idx) (hyr : σ (y : ℂ) = y) {l : ℂ} (hl : l ∈ B3) (hc : Cls y (pt u l) (Ep u l 4)) : l.im = 0 := by
  obtain ⟨s, -, -, h⟩ := pert_one H hy
  have hl' : σ l ∈ B3 := by rw [mem_ball_zero_iff] at hl ⊢; rwa [RCLike.norm_conj]
  have hpt : ∀ z ∈ ball (0 : ℂ) 5, σ (pt u l (σ z)) = pt u (σ l) z := fun z hz => by
    rw [pt, pt, hu z hz]; simp
  have hs : (fun z => σ z) ⁻¹' Ep u l 4 = Ep u (σ l) 4 := by
    ext z
    have e1 : σ z ∈ B9 ↔ z ∈ B9 := by rw [mem_ball_zero_iff, mem_ball_zero_iff, RCLike.norm_conj]
    show σ z ∈ B9 ∧ pt u l (σ z) ∈ ball (0 : ℂ) 4 ↔ z ∈ B9 ∧ pt u (σ l) z ∈ ball (0 : ℂ) 4
    rw [e1]
    refine and_congr_right fun hz => ?_
    rw [← hpt z (cl9 (subset_closure hz)), mem_ball_zero_iff, mem_ball_zero_iff, RCLike.norm_conj]
  have hq := H.ql hl (by norm_num) (le_refl (4 : ℝ))
  have h1 := cls_conj (g' := fun z => σ (pt u l (σ z))) (fun _ => rfl) hq.isCompact_Kf hc
  rw [hs, hyr] at h1
  have he : EqOn (fun z => σ (pt u l (σ z))) (pt u (σ l)) (Ep u (σ l) 4) := fun z hz => hpt z (cl9 (subset_closure hz.1))
  have h2 := h1.transfer (Kf_congr he).symm (H.ql hl' (by norm_num) (le_refl (4 : ℝ))).isOpen Kf_subset he
  exact Complex.conj_eq_iff_im.1 ((h _ hl' h2).trans (h _ hl hc).symm)

/-! ## 5. Universality -/

/-- the family at a parameter of the class `x` is a `QFam` -/
theorem pert_fam (H : Pt u) {x : M} {l : ℂ} (hl : l ∈ B3) (hx : Cls x (pt u l) (Ep u l 4)) :
    QFam x (fun t => pt u (l + t)) (Ep u l (39 / 10)) (ball 0 (39 / 10)) ∧ ∀ᶠ t in 𝓝 (0 : ℂ), l + t ∈ B3 ∧ ∀ y : M, HasCls (fun t => pt u (l + t)) (Ep u l (39 / 10)) t y → Cls y (pt u (l + t)) (Ep u (l + t) 4) := by
  have q1 := H.ql hl (ρ := 39 / 10) (by norm_num) (by norm_num)
  have hs : Ep u l (39 / 10) ⊆ Ep u l 4 := fun z hz => ⟨hz.1, ball_subset_ball (by norm_num) hz.2⟩
  have hnear : ∀ᶠ t in 𝓝 (0 : ℂ), l + t ∈ B3 ∧ ∀ y : M, HasCls (fun t => pt u (l + t)) (Ep u l (39 / 10)) t y → Cls y (pt u (l + t)) (Ep u (l + t) 4) := by
    have h1 : ContinuousAt (fun t : ℂ => l + t) 0 := by fun_prop
    filter_upwards [h1.eventually_mem (isOpen_ball.mem_nhds (by rw [add_zero]; exact hl)), ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 10)] with t h2 h3
    refine ⟨h2, fun y ⟨X', Y', c1, c2, c3⟩ => (cls_sub (H.ql h2 (by norm_num) le_rfl) c1 fun z hz => ?_).2 c3⟩
    obtain ⟨d1, d2⟩ := c2 hz
    refine ⟨d1, ?_⟩
    rw [mem_ball_zero_iff] at d2 h3 ⊢
    rw [show pt u (l + t) z = pt u l z + t by rw [pt, pt]; ring]
    linarith [norm_add_le (pt u l z) t]
  refine ⟨⟨by simpa using q1, by simpa using (cls_sub (H.ql hl (by norm_num) le_rfl) q1 hs).1 hx, fun z hz => ?_, .of_forall fun t => ?_, ?_⟩, hnear⟩
  · have h1 : AnalyticAt ℂ u z := H.diff.analyticAt (isOpen_ball.mem_nhds (cl9 (subset_closure hz.1)))
    have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => u p.2) (0, z) := AnalyticAt.comp (g := u) (f := Prod.snd) (x := ((0 : ℂ), z)) h1 analyticAt_snd
    exact ((analyticAt_snd.pow 2).add ((analyticAt_snd.pow 3).mul h2)).add (analyticAt_const.add analyticAt_fst)
  · have h1 : HasDerivAt u (deriv u 0) 0 := (H.diff.differentiableAt (ball_mem_nhds _ (by norm_num))).hasDerivAt
    have h2 := (((hasDerivAt_id (0 : ℂ)).pow 2).add (((hasDerivAt_id (0 : ℂ)).pow 3).mul h1)).add_const (l + t)
    have h3 := h2.deriv
    have e : pt u (l + t) = fun z : ℂ => z ^ 2 + z ^ 3 * u z + (l + t) := rfl
    rw [e]; simpa using h3
  · filter_upwards [(continuous_fst.tendsto ((0 : ℂ), (0 : ℂ))).eventually hnear, (continuous_snd.tendsto ((0 : ℂ), (0 : ℂ))).eventually hnear] with p p1 p2 y hy a b
    obtain ⟨s, -, -, h⟩ := pert_one H hy
    exact add_left_cancel ((h _ p1.1 (p1.2 y a)).trans (h _ p2.1 (p2.2 y b)).symm)

/-- `feigenbaum_pert`, with the limits of the parameters: they are in the class of the fixed point of the period doubling map -/
theorem feigenbaum_pert_fix : ∃ (c : ℕ → ℝ) (c' δ : ℝ), (∀ i, (𝕋).period i = 2 → ∀ x : M, (𝕋).comp [i] x = x → (x : ℂ) = c') ∧ (c 0 = 0 ∧ StrictAnti c ∧ Tendsto c atTop (𝓝 c') ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧ Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ)) ∧
    ∀ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 5) → (∀ z ∈ ball (0 : ℂ) 5, ‖u z‖ ≤ 1 / 100) → ∃ (a : ℕ → ℂ) (a' : ℂ), (‖a'‖ < 3 ∧ Cls (c' : ℂ) (pt u a') (Ep u a' 4)) ∧ (∀ k, ‖a k‖ < 3) ∧ Tendsto a atTop (𝓝 a') ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + z ^ 3 * u z + a k) 0 = 2 ^ k) ∧
      Tendsto (fun k => (a k - a (k + 1)) / (a (k + 1) - a (k + 2))) atTop (𝓝 (δ : ℂ)) ∧
      ((∀ z ∈ ball (0 : ℂ) 5, u (starRingEnd ℂ z) = starRingEnd ℂ (u z)) → ∀ k, (a k).im = 0) := by
  obtain ⟨c, c', δ, hfx, ⟨c0, c1, c2, c3, c4, c5⟩, H⟩ := feigenbaum_univ_fix
  refine ⟨c, c', δ, hfx, ⟨c0, c1, c2, c3, c4, c5⟩, fun u hu hb => ?_⟩
  have hP : Pt u := ⟨hu, hb⟩
  have hper : ∀ k n, (f (c k))^[n] 0 = 0 ↔ 2 ^ k ∣ n := fun k n => by
    rw [← c3 k]; exact isPeriodicPt_iff_minimalPeriod_dvd (f := fun z : ℂ => z ^ 2 + c k)
  have hcM : ∀ k, (c k : ℂ) ∈ M := fun k => per_mem (pow_pos two_pos k) ((hper k _).2 dvd_rfl)
  set y : ℕ → M := fun k => ⟨c k, hcM k⟩ with hy
  have hyI : ∀ k, y k ∈ Idx := fun k => .inr ⟨2 ^ k, pow_pos two_pos k, (hper k _).2 dvd_rfl⟩
  have hcl : Tendsto (fun k => (c k : ℂ)) atTop (𝓝 (c' : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp c2
  set x : M := ⟨c', isClosed_M.mem_of_tendsto hcl (.of_forall hcM)⟩ with hx
  have hyx : Tendsto y atTop (𝓝 x) := tendsto_subtype_rng.2 hcl
  choose a a1 a2 a3 using fun k => pert_one hP (hyI k)
  -- a parameter of the class of the limit
  obtain ⟨l, hl, hlx⟩ : ∃ l ∈ B3, Cls x (pt u l) (Ep u l 4) := by
    obtain ⟨k₀, hk⟩ := hP.ex
    have key := pf_mrk hP hk
    obtain ⟨l, h1, -, -, -, h2⟩ := (pf_dfam hP hk).sub_lim (x := fun _ => 1) tendsto_const_nhds a1 hyx fun k => (key _ (a1 k) _).2 (a2 k)
    exact ⟨l, h1, (key l h1 x).1 h2⟩
  obtain ⟨hF, hn⟩ := pert_fam hP hl hlx
  obtain ⟨t, t1, t2, t3, -⟩ := H _ _ _ hF
  have he : ∀ᶠ k in atTop, a k = l + t k := by
    filter_upwards [t2, t1.eventually hn] with k k1 k2
    exact (a3 k _ k2.1 (k2.2 (y k) k1.1)).symm
  refine ⟨a, l, ⟨mem_ball_zero_iff.1 hl, hlx⟩, fun k => mem_ball_zero_iff.1 (a1 k), ?_, fun k => ?_, ?_, fun hr k => pert_real hP hr (hyI k) (Complex.conj_ofReal _) (a1 k) (a2 k)⟩
  · have : Tendsto (fun k => l + t k) atTop (𝓝 l) := by simpa using t1.const_add l
    exact this.congr' (he.mono fun k hk => hk.symm)
  · have h6 : ∀ n, (pt u (a k))^[n] 0 = 0 ↔ 2 ^ k ∣ n := fun n => (Lg.cls_per (hP.ql (a1 k) (by norm_num) le_rfl) (a2 k) n).trans (hper k n)
    exact Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ((h6 _).2 dvd_rfl)) ((h6 _).1 iterate_minimalPeriod)
  · refine t3.congr' ?_
    filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he, (tendsto_add_atTop_nat 2).eventually he] with k k1 k2 k3
    rw [k1, k2, k3, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]

/-- **Feigenbaum's constant in the families `z ^ 2 + z ^ 3 * u z + l`.** There are real numbers `c k`, `δ` as in `feigenbaum`; for every `u`, holomorphic on the disk of radius `5` with `|u| ≤ 1 / 100`, there are parameters `a k` for which `0` has the exact period `2 ^ k`, and the ratios of their distances converge to the same `δ`. If `u` is real on the real axis, the `a k` are real. -/
theorem feigenbaum_pert : ∃ (c : ℕ → ℝ) (δ : ℝ), (c 0 = 0 ∧ StrictAnti c ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧ Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ)) ∧
    ∀ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 5) → (∀ z ∈ ball (0 : ℂ) 5, ‖u z‖ ≤ 1 / 100) → ∃ (a : ℕ → ℂ) (a' : ℂ), (∀ k, ‖a k‖ < 3) ∧ Tendsto a atTop (𝓝 a') ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + z ^ 3 * u z + a k) 0 = 2 ^ k) ∧
      Tendsto (fun k => (a k - a (k + 1)) / (a (k + 1) - a (k + 2))) atTop (𝓝 (δ : ℂ)) ∧
      ((∀ z ∈ ball (0 : ℂ) 5, u (starRingEnd ℂ z) = starRingEnd ℂ (u z)) → ∀ k, (a k).im = 0) := by
  obtain ⟨c, c', δ, -, ⟨c0, c1, -, c3⟩, h⟩ := feigenbaum_pert_fix
  refine ⟨c, δ, ⟨c0, c1, c3⟩, fun u hu hb => ?_⟩
  obtain ⟨a, a', -, h⟩ := h u hu hb
  exact ⟨a, a', h⟩

/-- **the cubic families `z ^ 2 + e * z ^ 3 + l`, `|e| ≤ 1 / 100`** -/
theorem feigenbaum_cubic : ∃ (c : ℕ → ℝ) (δ : ℝ), (c 0 = 0 ∧ StrictAnti c ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧ Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ)) ∧
    ∀ e : ℝ, |e| ≤ 1 / 100 → ∃ a : ℕ → ℝ, (∀ k, |a k| < 3) ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + e * z ^ 3 + a k) 0 = 2 ^ k) ∧ Tendsto (fun k => (a k - a (k + 1)) / (a (k + 1) - a (k + 2))) atTop (𝓝 δ) := by
  obtain ⟨c, δ, h, H⟩ := feigenbaum_pert
  refine ⟨c, δ, h, fun e he => ?_⟩
  obtain ⟨a, a', a1, -, a3, a4, a5⟩ := H (fun _ => e) (differentiableOn_const _) fun z _ => by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hr : ∀ k, (((a k).re : ℝ) : ℂ) = a k := fun k => Complex.ext (by simp) (by simp [a5 (fun z _ => (Complex.conj_ofReal e).symm) k])
  refine ⟨fun k => (a k).re, fun k => (abs_re_le_norm _).trans_lt (a1 k), fun k => ?_, ?_⟩
  · rw [← a3 k]; congr 1; funext z; rw [hr k]; ring
  · refine ((Complex.continuous_re.tendsto _).comp a4).congr fun k => ?_
    simp only [comp_apply]
    rw [← hr k, ← hr (k + 1), ← hr (k + 2)]
    norm_cast

end MLC.Ar

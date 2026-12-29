module

public import MLC.LyC3

@[expose] public section

/-! # Escaping maps, I: a vector field that moves the critical orbit

`G` is a map with a critical point `0` in `X`, whose critical orbit `ξ 0 = G 0, …, ξ S` leaves `X` at the time `S`. `E` is the velocity of a family of maps at `G`; then `v 0 = E 0`, `v (j + 1) = E (ξ j) + G' (ξ j) v j` is the velocity of
the critical orbit. A field `α` is compatible with the family if `α ∘ G = E + G' α`; the pull-back `pb` makes a field compatible on larger and larger sets.

* `Fld`: smooth fields with the right values on the critical orbit, compatible near `∂X`; `Fld.pb`: this class is invariant under pull-back;
* **`esc_field`**: if the initial field has `∂̄ = 0` near the points that do not escape and `‖∂̄‖ ≤ C` off `X`, then there is an invariant coefficient `ω` with `‖ω‖ ≤ C` everywhere, whose Cauchy transform is a compatible field. The bound does not depend on
the initial field inside `X`. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.Ly NoWanderingDomains

open Classical in
/-- pull-back of a vector field in a family with the velocity `E` -/
def pb (G E : ℂ → ℂ) (X : Set ℂ) (α : ℂ → ℂ) (z : ℂ) : ℂ := if z = 0 then 0 else if z ∈ X then (α (G z) - E z) / deriv G z else α z

/-- the map, its velocity and the critical orbit; `W` is a neighborhood of `∂X` -/
structure Orb (G E : ℂ → ℂ) (X W : Set ℂ) (S : ℕ) (ξ v : ℕ → ℂ) : Prop where
  oX : IsOpen X
  oW : IsOpen W
  z0 : (0 : ℂ) ∈ X
  bdW : closure X ⊆ X ∪ W
  W0 : (0 : ℂ) ∉ W
  dG : DifferentiableOn ℂ G X
  dE : DifferentiableOn ℂ E X
  c1 : deriv G 0 = 0
  c2 : deriv (deriv G) 0 ≠ 0
  cn : ∀ z ∈ X, z ≠ 0 → deriv G z ≠ 0
  e1 : deriv E 0 = 0
  /-- `W` leaves `X` at once -/
  out : ∀ z ∈ W, z ∈ X → G z ∉ X
  x0 : ξ 0 = G 0
  xs : ∀ j < S, ξ (j + 1) = G (ξ j)
  xX : ∀ j < S, ξ j ∈ X ∧ ξ j ≠ 0
  xS : ξ S ∉ closure X
  v0 : v 0 = E 0
  vs : ∀ j < S, v (j + 1) = E (ξ j) + deriv G (ξ j) * v j

/-- smooth fields with the values `v j` at `ξ j`, holomorphic near these points, compatible with the family in `W` -/
structure Fld (G E : ℂ → ℂ) (X W : Set ℂ) (S : ℕ) (ξ v : ℕ → ℂ) (R : ℝ) (α : ℂ → ℂ) : Prop where
  sm : ContDiff ℝ 1 α
  col : ∀ z ∈ W, z ∈ X → α (G z) = E z + deriv G z * α z
  val : ∀ j ≤ S, α (ξ j) = v j
  hol : ∀ j ≤ S, ∀ᶠ z in 𝓝 (ξ j), DifferentiableAt ℂ α z
  supp : ∀ z, R < ‖z‖ → α z = 0

variable {G E : ℂ → ℂ} {X W : Set ℂ} {S : ℕ} {ξ v : ℕ → ℂ} {R C : ℝ} {α : ℂ → ℂ}

lemma pb_zero : pb G E X α 0 = 0 := if_pos rfl

lemma pb_in {z : ℂ} (h0 : z ≠ 0) (hz : z ∈ X) : pb G E X α z = (α (G z) - E z) / deriv G z := by rw [pb, if_neg h0, if_pos hz]

lemma pb_out {z : ℂ} (h0 : z ≠ 0) (hz : z ∉ X) : pb G E X α z = α z := by rw [pb, if_neg h0, if_neg hz]

lemma smooth_of_hol {F : ℂ → ℂ} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w) : ContDiffAt ℝ 1 F z := by
  have h1 : AnalyticAt ℂ F z := Complex.analyticAt_iff_eventually_differentiableAt.2 h
  exact (h1.contDiffAt (n := 1)).restrict_scalars ℝ

namespace Orb
variable (O : Orb G E X W S ξ v)
include O

lemma ne0 {z : ℂ} (h : z ∉ X) : z ≠ 0 := fun e => h (e ▸ O.z0)

/-- near the points off `X` nothing changes -/
lemma pb_ev (F : Fld G E X W S ξ v R α) {z : ℂ} (hz : z ∉ X) : pb G E X α =ᶠ[𝓝 z] α := by
  by_cases hc : z ∈ closure X
  · have hW : z ∈ W := (O.bdW hc).resolve_left hz
    filter_upwards [O.oW.mem_nhds hW] with w hw
    have h0 : w ≠ 0 := fun e => O.W0 (e ▸ hw)
    by_cases hwX : w ∈ X
    · rw [pb_in h0 hwX, F.col w hw hwX, add_sub_cancel_left, mul_div_cancel_left₀ _ (O.cn w hwX h0)]
    · exact pb_out h0 hwX
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with w hw
    have hwX : w ∉ X := fun h => hw (subset_closure h)
    exact pb_out (O.ne0 hwX) hwX

lemma pb_ev_in {z : ℂ} (h0 : z ≠ 0) (hz : z ∈ X) : pb G E X α =ᶠ[𝓝 z] fun w => (α (G w) - E w) / deriv G w := by
  filter_upwards [O.oX.mem_nhds hz, isOpen_ne.mem_nhds h0] with w h1 h2 using pb_in h2 h1

lemma dG' : DifferentiableOn ℂ (deriv G) X := O.dG.deriv O.oX

/-- near `0` the pull-back is holomorphic -/
lemma pb_hol0 (F : Fld G E X W S ξ v R α) : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (pb G E X α) z := by
  have hn := O.oX.mem_nhds O.z0
  have hGa : AnalyticAt ℂ G 0 := O.dG.analyticAt hn
  have hEa : AnalyticAt ℂ E 0 := O.dE.analyticAt hn
  have hαa : AnalyticAt ℂ α (G 0) := by
    rw [← O.x0]; exact Complex.analyticAt_iff_eventually_differentiableAt.2 (F.hol 0 (Nat.zero_le _))
  set N : ℂ → ℂ := fun z => α (G z) - E z with hN
  have hNa : AnalyticAt ℂ N 0 := (hαa.comp hGa).sub hEa
  have hN0 : N 0 = 0 := by rw [hN]; simp only; rw [← O.x0, F.val 0 (Nat.zero_le _), O.v0, sub_self]
  have hN1 : deriv N 0 = 0 := by
    have h1 : HasDerivAt N (deriv α (G 0) * deriv G 0 - deriv E 0) 0 := (hαa.differentiableAt.hasDerivAt.comp 0 hGa.differentiableAt.hasDerivAt).sub hEa.differentiableAt.hasDerivAt
    rw [h1.deriv, O.c1, O.e1]; ring
  have hq : ∀ {H : ℂ → ℂ}, AnalyticAt ℂ H 0 → ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (dslope H 0) z := fun {H} hH => by
    obtain ⟨B, hB, hBo, h0⟩ := _root_.eventually_nhds_iff.1 (Complex.analyticAt_iff_eventually_differentiableAt.1 hH)
    have h1 : DifferentiableOn ℂ (dslope H 0) B := (differentiableOn_dslope (hBo.mem_nhds h0)).2 fun z hz => (hB z hz).differentiableWithinAt
    filter_upwards [hBo.mem_nhds h0] with z hz using h1.differentiableAt (hBo.mem_nhds hz)
  have h1 := hq hNa
  have h2 := hq hGa.deriv
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), dslope (deriv G) 0 z ≠ 0 := by
    refine h2.self_of_nhds.continuousAt.eventually_ne ?_
    rw [dslope_same]; exact O.c2
  have h4 : pb G E X α =ᶠ[𝓝 0] fun z => dslope N 0 z / dslope (deriv G) 0 z := by
    filter_upwards [hn] with z hz
    by_cases h0 : z = 0
    · rw [h0, pb_zero, dslope_same, hN1, zero_div]
    · rw [pb_in h0 hz, dslope_of_ne _ h0, dslope_of_ne _ h0, slope_def_field, slope_def_field, hN0, O.c1, sub_zero, sub_zero, sub_zero, div_div_div_cancel_right₀ h0]
  filter_upwards [h4.eventuallyEq_nhds, h1, h2, h3] with z a1 a2 a3 a4
  exact (a2.div a3 a4).congr_of_eventuallyEq a1

/-- the class of fields is invariant -/
theorem fld (F : Fld G E X W S ξ v R α) (hX : ∀ z ∈ X, ‖z‖ ≤ R) : Fld G E X W S ξ v R (pb G E X α) where
  sm := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases h0 : z = 0
    · rw [h0]; exact smooth_of_hol (O.pb_hol0 F)
    by_cases hz : z ∈ X
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (O.pb_ev_in h0 hz)
      have hn := O.oX.mem_nhds hz
      have h1 : ContDiffAt ℝ 1 G z := ((O.dG.analyticAt hn).contDiffAt (n := 1)).restrict_scalars ℝ
      have h2 : ContDiffAt ℝ 1 E z := ((O.dE.analyticAt hn).contDiffAt (n := 1)).restrict_scalars ℝ
      have h3 : ContDiffAt ℝ 1 (fun w => (deriv G w)⁻¹) z := (((O.dG'.analyticAt hn).inv (O.cn z hz h0)).contDiffAt (n := 1)).restrict_scalars ℝ
      simp only [div_eq_mul_inv]
      exact ((F.sm.contDiffAt.comp z h1).sub h2).mul h3
    · exact F.sm.contDiffAt.congr_of_eventuallyEq (O.pb_ev F hz)
  col z hW hz := by
    have h0 : z ≠ 0 := fun e => O.W0 (e ▸ hW)
    have h1 := O.out z hW hz
    rw [pb_out (O.ne0 h1) h1, pb_in h0 hz, mul_div_cancel₀ _ (O.cn z hz h0)]; ring
  val j hj := by
    rcases hj.eq_or_lt with rfl | hj
    · have h1 : ξ j ∉ X := fun h => O.xS (subset_closure h)
      rw [pb_out (O.ne0 h1) h1, F.val j le_rfl]
    · obtain ⟨h1, h2⟩ := O.xX j hj
      rw [pb_in h2 h1, ← O.xs j hj, F.val _ hj, O.vs j hj, add_sub_cancel_left, mul_div_cancel_left₀ _ (O.cn _ h1 h2)]
  hol j hj := by
    rcases hj.eq_or_lt with rfl | hj
    · have h1 : ξ j ∉ X := fun h => O.xS (subset_closure h)
      filter_upwards [(O.pb_ev F h1).eventuallyEq_nhds, F.hol j le_rfl] with z a1 a2 using a2.congr_of_eventuallyEq a1
    · obtain ⟨h1, h2⟩ := O.xX j hj
      have hn := O.oX.mem_nhds h1
      have hc : ContinuousAt G (ξ j) := (O.dG.differentiableAt hn).continuousAt
      have h3 := F.hol (j + 1) hj
      rw [O.xs j hj] at h3
      filter_upwards [(O.pb_ev_in (α := α) h2 h1).eventuallyEq_nhds, hc.eventually h3, hn, isOpen_ne.mem_nhds h2] with z a1 a2 a3 a4
      have hz := O.oX.mem_nhds a3
      exact (((a2.comp z (O.dG.differentiableAt hz)).sub (O.dE.differentiableAt hz)).div (O.dG'.differentiableAt hz) (O.cn z a3 a4)).congr_of_eventuallyEq a1
  supp z hz := by
    have h1 : z ∉ X := fun h => (hX z h).not_gt hz
    rw [pb_out (O.ne0 h1) h1, F.supp z hz]

lemma dz_out (F : Fld G E X W S ξ v R α) {z : ℂ} (hz : z ∉ X) : dzbar (pb G E X α) z = dzbar α z := by
  unfold dzbar; rw [(O.pb_ev F hz).fderiv_eq]

lemma dz_zero (F : Fld G E X W S ξ v R α) : dzbar (pb G E X α) 0 = 0 := dzbar_eq_zero_of_differentiableAt (O.pb_hol0 F).self_of_nhds

lemma dz_in (F : Fld G E X W S ξ v R α) {z : ℂ} (h0 : z ≠ 0) (hz : z ∈ X) : dzbar (pb G E X α) z = dzbar α (G z) * conj (deriv G z) / deriv G z := by
  have hn := O.oX.mem_nhds hz
  have hG := O.dG.differentiableAt hn
  have h1 : dzbar (pb G E X α) z = dzbar (fun w => (α (G w) - E w) / deriv G w) z := by unfold dzbar; rw [(O.pb_ev_in h0 hz).fderiv_eq]
  have hα : DifferentiableAt ℝ α (G z) := (F.sm.differentiable one_ne_zero) _
  have hGR : DifferentiableAt ℝ G z := hG.restrictScalars ℝ
  have hD : DifferentiableAt ℂ (fun w => (deriv G w)⁻¹) z := (O.dG'.differentiableAt hn).inv (O.cn z hz h0)
  have hE := O.dE.differentiableAt hn
  have hER : DifferentiableAt ℝ (fun w => -E w) z := (hE.restrictScalars ℝ).fun_neg
  have hc : DifferentiableAt ℝ (fun w => α (G w)) z := hα.comp z hGR
  have hs : DifferentiableAt ℝ (fun w => α (G w) + -E w) z := hc.fun_add hER
  have h2 : (fun w => (α (G w) - E w) / deriv G w) = fun w => (α (G w) + -E w) * (deriv G w)⁻¹ := by funext w; rw [div_eq_mul_inv, sub_eq_add_neg]
  rw [h1, h2, dzbar_mul hs (hD.restrictScalars ℝ), dzbar_add hc hER, dzbar_comp hGR hα, dzbar_eq_zero_of_differentiableAt hD, dzbar_eq_zero_of_differentiableAt hG, dz_eq_deriv_of_differentiableAt hG, dzbar_eq_zero_of_differentiableAt (f := fun w => -E w) hE.fun_neg]
  rw [div_eq_mul_inv]; ring

/-- the pull-backs of the initial field -/
theorem fldn (F : Fld G E X W S ξ v R α) (hX : ∀ z ∈ X, ‖z‖ ≤ R) (n : ℕ) : Fld G E X W S ξ v R ((pb G E X)^[n] α) := by
  induction n with
  | zero => exact F
  | succ n ih => rw [Function.iterate_succ_apply']; exact O.fld ih hX

/-- the equation of one step -/
lemma eq_step (F : Fld G E X W S ξ v R α) {z : ℂ} (hz : z ∈ X) : α (G z) = deriv G z * pb G E X α z + E z := by
  by_cases h0 : z = 0
  · rw [h0, O.c1, zero_mul, zero_add, ← O.x0, F.val 0 (Nat.zero_le _), O.v0]
  · rw [pb_in h0 hz, mul_div_cancel₀ _ (O.cn z hz h0), sub_add_cancel]

/-- **an invariant coefficient whose Cauchy transform moves the critical orbit**; it has the bound of the initial field off `X` -/
theorem esc_field (F : Fld G E X W S ξ v R α) (hX : ∀ z ∈ X, ‖z‖ ≤ R) (h1 : ∀ z ∉ X, ‖dzbar α z‖ ≤ C) (h2 : ∀ z, (∀ n, G^[n] z ∈ X) → dzbar α z = 0) :
    ∃ ω : ℂ → ℂ, Measurable ω ∧ (∀ z, ‖ω z‖ ≤ C) ∧ (∀ z, R < ‖z‖ → ω z = 0) ∧ (∀ z ∈ X, ω (G z) * conj (deriv G z) = ω z * deriv G z) ∧
      ∀ z ∈ X, cauchyTransform ω (G z) = deriv G z * cauchyTransform ω z + E z := by
  set a : ℕ → ℂ → ℂ := fun n => (pb G E X)^[n] α with ha
  have hF : ∀ n, Fld G E X W S ξ v R (a n) := O.fldn F hX
  have has : ∀ n, a (n + 1) = pb G E X (a n) := fun n => Function.iterate_succ_apply' _ _ _
  set w : ℕ → ℂ → ℂ := fun n => dzbar (a n) with hw
  have w1 : ∀ n, ∀ z ∉ X, w (n + 1) z = w n z := fun n z hz => by
    show dzbar (a (n + 1)) z = _; rw [has]; exact O.dz_out (hF n) hz
  have w2 : ∀ n, w (n + 1) 0 = 0 := fun n => by show dzbar (a (n + 1)) 0 = _; rw [has]; exact O.dz_zero (hF n)
  have w3 : ∀ n, ∀ z ∈ X, z ≠ 0 → w (n + 1) z = w n (G z) * conj (deriv G z) / deriv G z := fun n z hz h0 => by
    show dzbar (a (n + 1)) z = _; rw [has]; exact O.dz_in (hF n) h0 hz
  have w3n : ∀ n, ∀ z ∈ X, z ≠ 0 → ‖w (n + 1) z‖ = ‖w n (G z)‖ := fun n z hz h0 => by
    rw [w3 n z hz h0, norm_div, norm_mul, RCLike.norm_conj, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (O.cn z hz h0))]
  have w1' : ∀ n, ∀ z ∉ X, w n z = w 0 z := fun n z hz => by
    induction n with
    | zero => rfl
    | succ n ih => rw [w1 n z hz, ih]
  have hC : 0 ≤ C := by
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ∉ X := ⟨(R + 1 : ℝ), fun h => by
      have := hX _ h
      rw [norm_real, Real.norm_eq_abs] at this
      linarith [le_abs_self (R + 1)]⟩
    exact (norm_nonneg _).trans (h1 z hz)
  -- the coefficients are constant from a time on
  have key : ∀ z, ∃ l : ℂ, ‖l‖ ≤ C ∧ ∃ N, ∀ n ≥ N, w n z = l := fun z => by
    by_cases hz : ∀ n, G^[n] z ∈ X
    · refine ⟨0, by simpa using hC, 0, fun n _ => ?_⟩
      induction n generalizing z with
      | zero => exact h2 z hz
      | succ n ih =>
        by_cases h0 : z = 0
        · rw [h0, w2]
        · rw [w3 n z (hz 0) h0, ih (G z) (fun n => by rw [← Function.iterate_succ_apply]; exact hz (n + 1)) (Nat.zero_le _), zero_mul, zero_div]
    · push Not at hz
      obtain ⟨m, hm⟩ := hz
      induction m generalizing z with
      | zero => exact ⟨w 0 z, h1 z hm, 0, fun n _ => w1' n z hm⟩
      | succ m ih =>
        by_cases hzX : z ∈ X
        · by_cases h0 : z = 0
          · exact ⟨0, by simpa using hC, 1, fun n hn => by obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [h0, w2]⟩
          · obtain ⟨l, l1, N, l2⟩ := ih (G z) (by rwa [← Function.iterate_succ_apply])
            refine ⟨l * conj (deriv G z) / deriv G z, ?_, N + 1, fun n hn => ?_⟩
            · rw [norm_div, norm_mul, RCLike.norm_conj, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (O.cn z hzX h0))]; exact l1
            · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
              rw [w3 n z hzX h0, l2 n (by omega)]
        · exact ⟨w 0 z, h1 z hzX, 0, fun n _ => w1' n z hzX⟩
  choose ω ω1 N hN using key
  have hlim : ∀ z, Tendsto (fun n => w n z) atTop (𝓝 (ω z)) := fun z => tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (N z)] with n hn using (hN z n hn).symm)
  have hwm : ∀ n, Continuous (w n) := fun n => Dh.dzbar_cont (hF n).sm
  have hwc : ∀ n, HasCompactSupport (a n) := fun n => HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => (hF n).supp z (by simpa using hz)
  have hws : ∀ n z, R < ‖z‖ → w n z = 0 := fun n z hz => by
    have h3 : a n =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with u hu using (hF n).supp u hu
    show dzbar (a n) z = 0
    unfold dzbar; rw [h3.fderiv_eq]; simp
  have hωm : Measurable ω := measurable_of_tendsto_metrizable (fun n => (hwm n).measurable) (tendsto_pi_nhds.2 hlim)
  have hωs : ∀ z, R < ‖z‖ → ω z = 0 := fun z hz => tendsto_nhds_unique (hlim z) (tendsto_const_nhds.congr fun n => (hws n z hz).symm)
  -- one bound
  obtain ⟨B, hB⟩ : ∃ B, ∀ z, ‖w 0 z‖ ≤ B := by
    obtain ⟨B, _, h⟩ := Dh.bm_of (hwm 0) (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz => hws 0 z (by simpa using hz))
    exact ⟨B, h.bd⟩
  have hBn : ∀ n z, ‖w n z‖ ≤ B := fun n => by
    induction n with
    | zero => exact hB
    | succ n ih =>
      intro z
      by_cases h0 : z = 0
      · rw [h0, w2, norm_zero]; exact (norm_nonneg _).trans (hB 0)
      by_cases hz : z ∈ X
      · rw [w3n n z hz h0]; exact ih _
      · rw [w1 n z hz]; exact ih z
  have hcau : ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (cauchyTransform ω z)) := fun z => by
    have h3 : ∀ n, a n z = cauchyTransform (w n) z := fun n => (cauchyTransform_dzbar (hF n).sm (hwc n) z).symm
    simp only [h3, cauchyTransform]
    refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun ζ => ‖(closedBall (0 : ℂ) R).indicator (fun _ => (B : ℂ)) ζ / (ζ - z)‖) (fun n => ?_) ?_ (fun n => .of_forall fun ζ => ?_) (.of_forall fun ζ => (hlim ζ).div_const _))
    · exact ((hwm n).measurable.div (measurable_id.sub_const z)).aestronglyMeasurable
    · refine (integrable_div_sub_of_memLp_of_support (p := 4) (R := R) (by norm_num) (by norm_num) (om_mem (C := ‖(B : ℂ)‖) (R := R) (measurable_const.indicator measurableSet_closedBall) (fun ζ => norm_indicator_le_norm_self _ _) fun ζ hζ => ?_) (fun ζ hζ => ?_) z).norm <;>
      exact indicator_of_notMem (by simpa using hζ) _
    · rw [norm_div, norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hζ : ζ ∈ closedBall (0 : ℂ) R
      · rw [indicator_of_mem hζ, norm_real]; exact (hBn n ζ).trans (le_abs_self _)
      · rw [hws n ζ (by simpa using hζ), norm_zero]; exact norm_nonneg _
  refine ⟨ω, hωm, ω1, hωs, fun z hz => ?_, fun z hz => ?_⟩
  · by_cases h0 : z = 0
    · rw [h0, O.c1]; simp
    refine tendsto_nhds_unique ((hlim (G z)).mul_const _) (((hlim z).comp (tendsto_add_atTop_nat 1)).mul_const _ |>.congr fun n => ?_)
    simp only [Function.comp_apply]
    rw [w3 n z hz h0, div_mul_cancel₀ _ (O.cn z hz h0)]
  · refine tendsto_nhds_unique (hcau (G z)) ((((hcau z).comp (tendsto_add_atTop_nat 1)).const_mul (deriv G z)).add_const (E z) |>.congr fun n => ?_)
    simp only [Function.comp_apply]
    rw [has, ← O.eq_step (hF n) hz]

end Orb

/-! ## The initial field -/

/-- a smooth function with given constant values near finitely many points -/
lemma pts_bump {S : ℕ} {p : ℕ → ℂ} (hp : ∀ i < S, ∀ j < S, p i = p j → i = j) (v : ℕ → ℂ) {O : Set ℂ} (hO : IsOpen O) (h : ∀ j < S, p j ∈ O) :
    ∃ β : ℂ → ℂ, ContDiff ℝ 1 β ∧ (∀ j < S, ∀ᶠ z in 𝓝 (p j), β z = v j) ∧ ∃ B, IsCompact B ∧ B ⊆ O ∧ ∀ z ∉ B, β z = 0 := by
  induction S with
  | zero => exact ⟨fun _ => 0, contDiff_const, fun j hj => absurd hj (Nat.not_lt_zero _), ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  | succ S ih =>
    obtain ⟨β, b1, b2, B, b3, b4, b5⟩ := ih (fun i hi j hj => hp i (by omega) j (by omega)) fun j hj => h j (by omega)
    have h1 : ∀ᶠ z in 𝓝 (p S), z ∈ O ∩ (p '' Iio S)ᶜ := by
      refine (hO.inter ((finite_Iio S).image p).isClosed.isOpen_compl).mem_nhds ⟨h S S.lt_succ_self, ?_⟩
      rintro ⟨j, hj, e⟩
      exact (hp j (hj.trans S.lt_succ_self) S S.lt_succ_self e |>.symm ▸ hj : S < S).false
    obtain ⟨r, r0, hr⟩ := nhds_basis_closedBall.mem_iff.1 h1
    let χ : ContDiffBump (p S) := ⟨r / 2, r, half_pos r0, half_lt_self r0⟩
    refine ⟨fun z => ((1 - χ z : ℝ) : ℂ) * β z + (χ z : ℂ) * v S, ?_, fun j hj => ?_, B ∪ closedBall (p S) r, b3.union (isCompact_closedBall _ _), union_subset b4 fun z hz => (hr hz).1, fun z hz => ?_⟩
    · exact ((ofRealCLM.contDiff.comp (contDiff_const.sub χ.contDiff)).mul b1).add ((ofRealCLM.contDiff.comp χ.contDiff).mul contDiff_const)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · have h2 : p j ∉ closedBall (p S) r := fun h => (hr h).2 ⟨j, hj, rfl⟩
        filter_upwards [b2 j hj, isClosed_closedBall.isOpen_compl.mem_nhds h2] with z h3 h4
        rw [χ.zero_of_le_dist (not_le.1 h4).le, h3]; simp
      · filter_upwards [closedBall_mem_nhds (p j) (half_pos r0)] with z hz
        rw [χ.one_of_mem_closedBall hz]; simp
    · rw [mem_union, not_or] at hz
      show ((1 - χ z : ℝ) : ℂ) * β z + (χ z : ℂ) * v S = 0
      rw [b5 z hz.1, χ.zero_of_le_dist (not_le.1 hz.2).le]; simp

/-- the points that leave `closure X` after `m` steps in `X` -/
def Exi (G : ℂ → ℂ) (X : Set ℂ) : ℕ → Set ℂ
  | 0 => (closure X)ᶜ
  | m + 1 => X ∩ G ⁻¹' Exi G X m

lemma exi_open (hX : IsOpen X) (hG : ContinuousOn G X) : ∀ m, IsOpen (Exi G X m)
  | 0 => isClosed_closure.isOpen_compl
  | m + 1 => hG.isOpen_inter_preimage hX (exi_open hX hG m)

lemma exi_out {z : ℂ} : ∀ m, z ∈ Exi G X m → ∃ n, G^[n] z ∉ X
  | 0, h => ⟨0, fun h' => h (subset_closure h')⟩
  | m + 1, h => by
    obtain ⟨n, hn⟩ := exi_out (z := G z) m h.2
    exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

lemma Orb.exi (O : Orb G E X W S ξ v) : ∀ m ≤ S, ξ (S - m) ∈ Exi G X m
  | 0, _ => O.xS
  | m + 1, h => by
    have h1 := O.xs (S - (m + 1)) (by omega)
    have h2 := O.exi m (by omega)
    rw [show S - (m + 1) + 1 = S - m by omega] at h1
    exact ⟨(O.xX _ (by omega)).1, by rw [mem_preimage, ← h1]; exact h2⟩

lemma Orb.inj (O : Orb G E X W S ξ v) : ∀ i < S, ∀ j < S, ξ i = ξ j → i = j := by
  have key : ∀ i j, i < j → j < S → ξ i ≠ ξ j := fun i j hij hj e => by
    have h1 : ∀ k, j + k ≤ S → ξ (i + k) = ξ (j + k) := fun k => by
      induction k with
      | zero => exact fun _ => e
      | succ k ih => intro hk; rw [← add_assoc, ← add_assoc, O.xs _ (by omega), O.xs _ (by omega), ih (by omega)]
    have h2 := h1 (S - j) (by omega)
    rw [Nat.add_sub_cancel' hj.le] at h2
    exact O.xS (subset_closure (h2 ▸ (O.xX _ (by omega)).1))
  intro i hi j hj e
  rcases lt_trichotomy i j with h | h | h
  · exact absurd e (key i j h hj)
  · exact h
  · exact absurd e.symm (key j i h hi)

/-- **`esc_field` from a field `β₀` near `∂X` and near the escape point**: `β₀` is `0` off the closed set `F`, which is left by the orbits in `X` at once -/
theorem Orb.field (O : Orb G E X W S ξ v) {β₀ : ℂ → ℂ} {F : Set ℂ} (hX : ∀ z ∈ X, ‖z‖ ≤ R) (hF : IsClosed F) (hWs : W ⊆ F) (hFX : ∀ z ∈ X, z ∈ F → G z ∉ X) (hFR : ∀ z ∈ F, ‖z‖ ≤ R) (hξ : ∀ j < S, ξ j ∉ F) (hWF : ∀ z ∈ W, z ∈ X → G z ∉ F)
    (s1 : ContDiff ℝ 1 β₀) (s2 : ∀ z ∉ F, β₀ z = 0) (s3 : ∀ z ∈ W, z ∈ X → E z + deriv G z * β₀ z = 0) (s4 : ∀ᶠ z in 𝓝 (ξ S), β₀ z = v S) (s5 : ∀ z, ‖dzbar β₀ z‖ ≤ C) :
    ∃ ω : ℂ → ℂ, Measurable ω ∧ (∀ z, ‖ω z‖ ≤ C) ∧ (∀ z, R < ‖z‖ → ω z = 0) ∧ (∀ z ∈ X, ω (G z) * conj (deriv G z) = ω z * deriv G z) ∧
      ∀ z ∈ X, cauchyTransform ω (G z) = deriv G z * cauchyTransform ω z + E z := by
  -- the points of the orbit are in an open set off `F` and `W`, where the points escape
  set P : Set ℂ := (X ∩ ⋃ m, Exi G X m) ∩ Fᶜ with hP
  have hPo : IsOpen P := (O.oX.inter (isOpen_iUnion (exi_open O.oX O.dG.continuousOn))).inter hF.isOpen_compl
  have hξP : ∀ j < S, ξ j ∈ P := fun j hj => ⟨⟨(O.xX j hj).1, mem_iUnion.2 ⟨S - j, by have := O.exi (S - j) (Nat.sub_le _ _); rwa [Nat.sub_sub_self hj.le] at this⟩⟩, hξ j hj⟩
  obtain ⟨β, b1, b2, B, b3, b4, b5⟩ := pts_bump O.inj v hPo hξP
  have hβ0 : ∀ z ∉ P, β =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [b3.isClosed.isOpen_compl.mem_nhds fun h => hz (b4 h)] with w hw using b5 w hw
  have hdz : ∀ z ∉ P, dzbar (fun w => β₀ w + β w) z = dzbar β₀ z := fun z hz => by
    have : (fun w => β₀ w + β w) =ᶠ[𝓝 z] β₀ := by filter_upwards [hβ0 z hz] with w hw; rw [hw, add_zero]
    unfold dzbar; rw [this.fderiv_eq]
  have Fl : Fld G E X W S ξ v R fun z => β₀ z + β z := {
    sm := s1.add b1
    col := fun z hzW hz => by
      have h1 := O.out z hzW hz
      show β₀ (G z) + β (G z) = E z + deriv G z * (β₀ z + β z)
      rw [s2 _ (hWF z hzW hz), (hβ0 (G z) fun h => h1 h.1.1).self_of_nhds]
      rw [(hβ0 z fun h => h.2 (hWs hzW)).self_of_nhds, add_zero, add_zero, s3 z hzW hz]
    val := fun j hj => by
      show β₀ (ξ j) + β (ξ j) = v j
      rcases hj.eq_or_lt with rfl | hj
      · rw [s4.self_of_nhds, (hβ0 _ fun h => O.xS (subset_closure h.1.1)).self_of_nhds, add_zero]
      · rw [s2 _ (hξ j hj), (b2 j hj).self_of_nhds, zero_add]
    hol := fun j hj => by
      have h1 : ∃ c, ∀ᶠ z in 𝓝 (ξ j), β₀ z + β z = c := by
        rcases hj.eq_or_lt with rfl | hj
        · refine ⟨v j, ?_⟩
          filter_upwards [s4, hβ0 _ fun h => O.xS (subset_closure h.1.1)] with z a1 a2
          rw [a1, a2, add_zero]
        · refine ⟨v j, ?_⟩
          filter_upwards [hF.isOpen_compl.mem_nhds (hξ j hj), b2 j hj] with z a1 a2
          rw [s2 z a1, a2, zero_add]
      obtain ⟨c, hc⟩ := h1
      filter_upwards [hc.eventually_nhds] with z hz
      exact (differentiableAt_const c).congr_of_eventuallyEq hz
    supp := fun z hz => by
      show β₀ z + β z = 0
      rw [s2 z fun h => (hFR z h).not_gt hz, b5 z fun h => (hX z (b4 h).1.1).not_gt hz, add_zero] }
  refine O.esc_field Fl hX (fun z hz => ?_) fun z hz => ?_
  · rw [hdz z fun h => hz h.1.1]; exact s5 z
  · have hzP : z ∉ P := fun h => by
      obtain ⟨m, hm⟩ := mem_iUnion.1 h.1.2
      obtain ⟨n, hn⟩ := exi_out m hm
      exact hn (hz n)
    have hzF : z ∉ F := fun h => hFX z (hz 0) h (hz 1)
    have h1 : β₀ =ᶠ[𝓝 z] fun _ => 0 := by filter_upwards [hF.isOpen_compl.mem_nhds hzF] with w hw using s2 w hw
    rw [hdz z hzP]; unfold dzbar; rw [h1.fderiv_eq]; simp

end MLC.Ar

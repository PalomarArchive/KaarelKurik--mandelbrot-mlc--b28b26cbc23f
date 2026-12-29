module

public import MLC.UdG

@[expose] public section

/-! # The orbits of the renormalization stay in the domain, uniformly in the period

A primitive copy `w ++ [i'] ++ [i]` in a primitive copy `w ++ [i']`, with `p'` the period of the larger one and `q` the period of `i`. For the parameters `c = x + d s`, with `x` a point of the smaller copy with class in `∂M`, `d` its diameter,
the return `R_c` of the period `p' q` is the renormalization of the return `g_c` of the period `p'`.

* `ar_low`: the scaling factor of this renormalization is bounded below, because the small filled set of `x` is disjoint from its first images;
* **`stay`: for `|s| < κ₂` and `|z| < ρ₂` the first `q` points of the orbit of `z / ar` under `g_c` are in the source of the restriction of `g_c`**. The numbers `κ₂`, `ρ₂` do not depend on the periods `p'`, `q`.

The point is that an orbit cannot leave the source and be in the target at the next time; so if it leaves for some parameters it does so first at the time `q`; and at that time it is `R_c z / ar`, a bounded holomorphic function of `s` and `z`,
which is in the filled set for `s = z = 0`. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Ar (ar ren A_mul Ret_mul)

local notation "𝕋" => Tn.TT Tn.dht

lemma pt_snoc (w : List (𝕋).P) (i' i : (𝕋).P) (y : M) : pt 𝕋 (w ++ [i']) i y = pt 𝕋 w i' ((𝕋).τ i y) := by
  rw [HC.pt, HC.pt, (𝕋).comp_append (w ++ [i']) [i]]; rfl

lemma per_snoc (w : List (𝕋).P) (i' i : (𝕋).P) : per 𝕋 (w ++ [i']) i = per 𝕋 w i' * (𝕋).period i := by
  rw [per, per, wp_append (w ++ [i']) [i]]; simp [TuningData.wordPeriod]

/-- the diameter of the copy -/
def dm (w : List (𝕋).P) (i : (𝕋).P) : ℝ := diam ((𝕋).copy (w ++ [i]))
lemma dm_pos (w : List (𝕋).P) (i : (𝕋).P) : 0 < dm w i := Ar.copy_pos _
lemma dm_snoc (w : List (𝕋).P) (i' i : (𝕋).P) : dm (w ++ [i']) i ≤ dm w i' := diam_mono ((𝕋).copy_append_subset _ _) (Ar.copy_bdd _)

/-- the coordinate on the disk of parameters -/
def cp (w : List (𝕋).P) (i : (𝕋).P) (y : M) (s : ℂ) : ℂ := pt 𝕋 w i y + dm w i * s

lemma cp_zero (w : List (𝕋).P) (i : (𝕋).P) (y : M) : cp w i y 0 = pt 𝕋 w i y := by simp [cp]
lemma cp_diff (w : List (𝕋).P) (i : (𝕋).P) (y : M) : Differentiable ℂ (cp w i y) := by unfold cp; fun_prop
lemma cp_mem {w : List (𝕋).P} {i : (𝕋).P} {y : M} {s : ℂ} {κ : ℝ} (hs : s ∈ ball (0 : ℂ) κ) : cp w i y s ∈ ball (pt 𝕋 w i y) (κ * diam ((𝕋).copy (w ++ [i]))) := by
  rw [mem_ball_iff_norm, cp, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dm_pos w i).le, mul_comm]
  exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.1 hs) (dm_pos w i)

variable {J : Type} {b D θ L κ δ : ℝ} {Y : J → M} {X : ∀ j, HC.Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ}

/-- the chart `j` fits the disk around the point of class `y` of the copy `w ++ [i]` -/
def Fit (L κ δ : ℝ) (X : ∀ j, HC.Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (j : J) (w : List (𝕋).P) (i : (𝕋).P) (y : M) : Prop :=
  (∀ c ∈ ball (pt 𝕋 w i y) (κ * diam ((𝕋).copy (w ++ [i]))), c ∈ OO (X j) L (per 𝕋 w i) (cen 𝕋 w i)) ∧
    ∀ y' : M, dist y' y < δ → pt 𝕋 w i y' ∈ ball (pt 𝕋 w i y) (κ / 2 * diam ((𝕋).copy (w ++ [i]))) ∧
      Cls y' (fn (hR (per 𝕋 w i) (X j).U (pt 𝕋 w i y'))) (cs (fn (hR (per 𝕋 w i) (X j).U (pt 𝕋 w i y'))) (X j).U (X j).Q)

/-- the map in the chart -/
def Hm (X : ∀ j, HC.Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (j : J) (w : List (𝕋).P) (i : (𝕋).P) (y : M) (s : ℂ) : Tan (X j).U := hR (per 𝕋 w i) (X j).U (cp w i y s)

lemma per_pos (w : List (𝕋).P) (i : (𝕋).P) : 1 ≤ per 𝕋 w i := (𝕋).one_le_wordPeriod _

section
variable {j : J} {w : List (𝕋).P} {i : (𝕋).P} {y : M}

lemma Fit.oo (h : Fit L κ δ X j w i y) {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : cp w i y s ∈ OO (X j) L (per 𝕋 w i) (cen 𝕋 w i) := h.1 _ (cp_mem hs)

lemma Fit.fn_eq (h : Fit L κ δ X j w i y) {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) {z : ℂ} (hz : z ∈ closure (X j).U) : fn (Hm X j w i y s) z = Ret (per 𝕋 w i) (cp w i y s) z := fn_hR (per_pos _ _) (X j).E.bdd (h.oo hs).1 hz

lemma Fit.mem (h : Fit L κ δ X j w i y) {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : Hm X j w i y s ∈ closedBall (X j).h₀ (X j).r := mem_closedBall_iff_norm.2 (h.oo hs).2.2.1.le

lemma Fit.memW (h : Fit L κ δ X j w i y) {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : Hm X j w i y s ∈ (X j).W := (X j).ballW (h.mem hs)

lemma Fit.diff (h : Fit L κ δ X j w i y) : DifferentiableOn ℂ (Hm X j w i y) (ball 0 κ) := fun s hs =>
  by
  have h1 := hR_diff (per 𝕋 w i) (X j).U (h.oo hs).1
  exact (h1.comp s (cp_diff w i y s)).differentiableWithinAt

lemma Fit.cls (h : Fit L κ δ X j w i y) (hδ : 0 < δ) : Cls y (fn (Hm X j w i y 0)) (cs (fn (Hm X j w i y 0)) (X j).U (X j).Q) := by
  rw [Hm, cp_zero]; exact (h.2 y (by rwa [dist_self])).2

/-- the map moves with a bounded speed -/
lemma Fit.lip (hL : 0 < L) (h : Fit L κ δ X j w i y) {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : ‖Hm X j w i y s - Hm X j w i y 0‖ ≤ L / κ * ‖s‖ := by
  have hκ : 0 < κ := pos_of_mem_ball hs
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  refine tan_dist_le (by positivity) fun z hz => ?_
  rw [h.fn_eq hs hz, h.fn_eq h0 hz, cp_zero]
  have hd := dm_pos w i
  refine (One.ret_lip (r := κ * dm w i) (B := L / 2) (by positivity) (fun c hc => (h.1 c hc).1) (fun c hc => ((h.1 c hc).2.2.2.1 z (subset_closure ((X j).UUp hz))).le) (cp_mem hs)).trans (le_of_eq ?_)
  rw [cp, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le]
  field_simp

lemma zero_T {y : ℂ} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ} (E : Eqn y U Q T W Ψ) {h : Tan U} (hh : h ∈ W) : (0 : ℂ) ∈ T := interior_subset (E.trap h hh (subset_closure (E.ql h hh).zero_mem))

/-- **the scaling factor is bounded below** -/
lemma ar_low {r₀ : ℝ} {i' : (𝕋).P} (hr : ball 0 r₀ ⊆ (X j).Q) (h : Fit L κ δ X j (w ++ [i']) i y) {j' : J} (h' : Fit L κ δ X j' w i' ((𝕋).τ i y)) {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) :
    A (per 𝕋 w i') (cp (w ++ [i']) i y s) ≠ 0 ∧ cp (w ++ [i']) i y s ∈ OO (X j') L (per 𝕋 w i') (cen 𝕋 w i') ∧ r₀ ≤ ‖ar ((𝕋).period i) (Ret (per 𝕋 w i') (cp (w ++ [i']) i y s))‖ * (L / 2) := by
  set c := cp (w ++ [i']) i y s with hc
  have hc1 := h.oo hs
  have hκ : 0 < κ := pos_of_mem_ball hs
  have hc2 : c ∈ OO (X j') L (per 𝕋 w i') (cen 𝕋 w i') := by
    refine h'.1 c ?_
    have := cp_mem (w := w ++ [i']) (i := i) (y := y) hs
    rw [pt_snoc] at this
    exact ball_subset_ball (mul_le_mul_of_nonneg_left (dm_snoc w i' i) hκ.le) this
  have hA' := hc2.1
  refine ⟨hA', hc2, ?_⟩
  have hq2 := (𝕋).two_le_period i
  have hp' := per_pos w i'
  have h1 := hc1.2.2.2.2.2.1 (per 𝕋 w i') (Finset.mem_Ico.2 ⟨hp', by rw [per_snoc]; nlinarith⟩) 0 (zero_T (X j).E (h.memW hs))
  rw [zero_div] at h1
  have h2 : r₀ ≤ ‖A (per 𝕋 (w ++ [i']) i) c * (f c)^[per 𝕋 w i'] 0‖ := by
    by_contra! hlt
    exact h1.2 (subset_closure (hr (mem_ball_zero_iff.2 hlt)))
  rw [per_snoc, A_mul hp' (by omega) hA', mul_right_comm, mul_comm (A _ _ * _), norm_mul] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h3 := (hc2.2.2.2.1 0 ((X j').UUp' (X j').zeroU)).le
  rwa [Ret_apply, zero_div] at h3
end

/-- constants for finitely many charts -/
lemma Atlas.cst (At : Atlas J b D θ L κ δ Y X) : ∃ r₀ > 0, ∃ η > 0, ∀ j, ball 0 r₀ ⊆ (X j).Q ∧ closedBall 0 r₀ ⊆ (X j).U ∧ ∀ p, 1 ≤ p → ∀ a a' c c', c ∈ OO (X j) L p a → c' ∈ OO (X j) L p a' → ‖hR p (X j).U c' - hR p (X j).U c‖ ≤ η →
    ∀ u ∈ Kf (fn (hR p (X j).U c)) (cs (fn (hR p (X j).U c)) (X j).U (X j).Q), ∀ w, ‖w - u‖ ≤ η → w ∈ cs (fn (hR p (X j).U c')) (X j).U (X j).Q := by
  have := At.fin
  choose K hK hKr hKm using fun j => (X j).cpt (L := L)
  choose η hη hηs using fun j => (X j).E.thick (X j).zeroU (hK j) ((hKr j).trans (X j).ballW)
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ j, ball 0 r ⊆ (X j).Q ∧ closedBall 0 r ⊆ (X j).U ∧ r ≤ η j := eventually_all.2 fun j => by
    obtain ⟨ρ₀, h1, h2⟩ := Metric.isOpen_iff.1 (X j).E.openQ 0 (X j).zeroQ
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1), nhdsWithin_le_nhds (Iic_mem_nhds (hη j))] with r hr hr'
    exact ⟨(ball_subset_ball (le_of_lt hr)).trans h2, ((closedBall_subset_ball hr).trans h2).trans (X j).E.QU', hr'⟩
  obtain ⟨r, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨r, h3, r, h3, fun j => ⟨(h2 j).1, (h2 j).2.1, fun p hp a a' c c' hc hc' hd u hu w hw => ?_⟩⟩
  exact hηs j _ (hKm j p hp a c hc) _ (hKm j p hp a' c' hc') (hd.trans (h2 j).2.2) u hu w (hw.trans (h2 j).2.2)

/-- **The orbit stays in the source.** -/
theorem stay (At : Atlas J b D θ L κ δ Y X) : ∃ κ₂ > 0, κ₂ ≤ κ ∧ ∃ ρ₂ > 0, ∃ m₀ > 0, ∀ (w : List (𝕋).P) (i' i : (𝕋).P) (y : M) (j j' : J), Fit L κ δ X j (w ++ [i']) i y → Fit L κ δ X j' w i' ((𝕋).τ i y) → ∀ s ∈ ball (0 : ℂ) κ₂,
    m₀ ≤ ‖ar ((𝕋).period i) (Ret (per 𝕋 w i') (cp (w ++ [i']) i y s))‖ ∧ ∀ z ∈ ball (0 : ℂ) ρ₂, ∀ k ≤ (𝕋).period i,
      (Ret (per 𝕋 w i') (cp (w ++ [i']) i y s))^[k] (z / ar ((𝕋).period i) (Ret (per 𝕋 w i') (cp (w ++ [i']) i y s))) ∈
        cs (fn (hR (per 𝕋 w i') (X j').U (cp (w ++ [i']) i y s))) (X j').U (X j').Q := by
  obtain ⟨-, -, -, hL, hκ, hδ⟩ := At.pos
  obtain ⟨r₀, hr₀, η, hη, hcst⟩ := At.cst
  -- the bound for the point at the time `q`
  set B : ℝ := L / 2 * (L / 2) / r₀ with hB
  have hB0 : 0 < B := by positivity
  set κ₂ := min κ (min (η * κ / L) (η * κ / (4 * B))) with hκ₂
  set ρ₂ := min r₀ (η * r₀ / (4 * B)) with hρ₂
  have k0 : 0 < κ₂ := by positivity
  have k1 : κ₂ ≤ κ := min_le_left _ _
  have k2 : κ₂ ≤ η * κ / L := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : κ₂ ≤ η * κ / (4 * B) := (min_le_right _ _).trans (min_le_right _ _)
  have r0 : 0 < ρ₂ := by positivity
  have r1 : ρ₂ ≤ r₀ := min_le_left _ _
  have r2 : ρ₂ ≤ η * r₀ / (4 * B) := min_le_right _ _
  refine ⟨κ₂, k0, k1, ρ₂, r0, r₀ / (L / 2), by positivity, fun w i' i y j j' h h' => ?_⟩
  set p' := per 𝕋 w i' with hp'
  set q := (𝕋).period i with hq
  have hp1 : 1 ≤ p' := per_pos _ _
  have hq2 : 2 ≤ q := (𝕋).two_le_period i
  set c : ℂ → ℂ := cp (w ++ [i']) i y with hc
  set α : ℂ → ℂ := fun s => ar q (Ret p' (c s)) with hα
  have hU' := (X j').E.openU
  have low : ∀ s ∈ ball (0 : ℂ) κ, A p' (c s) ≠ 0 ∧ c s ∈ OO (X j') L p' (cen 𝕋 w i') ∧ r₀ ≤ ‖α s‖ * (L / 2) := fun s hs => ar_low (hcst j).1 h h' hs
  have hα0 : ∀ s ∈ ball (0 : ℂ) κ, α s ≠ 0 := fun s hs e => by
    have := (low s hs).2.2; rw [e, norm_zero, zero_mul] at this; linarith
  have hαe : ∀ s ∈ ball (0 : ℂ) κ, α s = A (per 𝕋 (w ++ [i']) i) (c s) / A p' (c s) := fun s hs => by
    rw [per_snoc, A_mul hp1 (by omega) (low s hs).1, mul_div_cancel_left₀ _ (low s hs).1]
  have hcd : Differentiable ℂ c := cp_diff _ _ _
  have hαd : ∀ s ∈ ball (0 : ℂ) κ, DifferentiableAt ℂ α s := fun s hs => by
    have h1 : DifferentiableAt ℂ (fun s => A (per 𝕋 (w ++ [i']) i) (c s) / A p' (c s)) s := ((A_diff _ _).comp s (hcd s)).div ((A_diff _ _).comp s (hcd s)) (low s hs).1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hs] with t ht using hαe t ht
  have hαi : ∀ s ∈ ball (0 : ℂ) κ, ‖(α s)⁻¹‖ ≤ L / 2 / r₀ := fun s hs => by
    rw [norm_inv, inv_le_comm₀ (norm_pos_iff.2 (hα0 s hs)) (by positivity), inv_div, div_le_iff₀ (by positivity)]
    exact (low s hs).2.2
  -- the point at the time `q`
  set Fq : ℂ → ℂ → ℂ := fun s z => Ret (per 𝕋 (w ++ [i']) i) (c s) z / α s with hFq
  have e1 : ∀ s ∈ ball (0 : ℂ) κ, ∀ z, (Ret p' (c s))^[q] (z / α s) = Fq s z := fun s hs z => by
    have := congrFun (Ret_mul hp1 (by omega : 1 ≤ q) (low s hs).1 (hα0 s hs)) z
    rw [hFq]; simp only
    rw [per_snoc, this, ren_apply, mul_div_cancel_left₀ _ (hα0 s hs)]
  have hFb : ∀ s ∈ ball (0 : ℂ) κ, ∀ z ∈ closedBall (0 : ℂ) r₀, ‖Fq s z‖ ≤ B := fun s hs z hz => by
    rw [hFq]; simp only
    rw [div_eq_mul_inv, norm_mul]
    calc _ ≤ L / 2 * (L / 2 / r₀) := mul_le_mul ((h.oo hs).2.2.2.1 z ((X j).UUp' ((hcst j).2.1 hz))).le (hαi s hs) (norm_nonneg _) (by positivity)
      _ = B := by rw [hB]; ring
  have mid : ∀ {g : ℂ → ℂ} {R : ℝ}, DifferentiableOn ℂ g (ball 0 R) → (∀ s ∈ ball (0 : ℂ) R, ‖g s‖ ≤ B) → ∀ s ∈ ball (0 : ℂ) R, ‖g s - g 0‖ ≤ 2 * B / R * ‖s‖ := fun {g R} hg hb s hs => by
    have hR0 : 0 < R := pos_of_mem_ball hs
    have h2 : MapsTo g (ball 0 R) (closedBall (g 0) (2 * B)) := fun t ht => by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb t ht, hb 0 (mem_ball_self hR0)])
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg h2 hs
    rwa [dist_eq_norm, dist_zero_right] at this
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  have hnear : ∀ s ∈ ball (0 : ℂ) κ₂, ∀ z ∈ ball (0 : ℂ) ρ₂, ‖Fq s z - Fq 0 0‖ ≤ η := fun s hs z hz => by
    have hs' := ball_subset_ball k1 hs
    have hz' : z ∈ closedBall (0 : ℂ) r₀ := ball_subset_closedBall (ball_subset_ball r1 hz)
    have h1 : ‖Fq s z - Fq 0 z‖ ≤ 2 * B / κ * ‖s‖ := mid (g := fun s => Fq s z) (fun s hs => (((One.Ret_diff (h.oo hs).1 z).comp s (hcd s)).div (hαd s hs) (hα0 s hs)).differentiableWithinAt) (fun s hs => hFb s hs z hz') s hs'
    have h2 : ‖Fq 0 z - Fq 0 0‖ ≤ 2 * B / r₀ * ‖z‖ := mid (g := fun z => Fq 0 z) (by
      have e : (fun z => Fq 0 z) = fun z => A (per 𝕋 (w ++ [i']) i) (c 0) * (f (c 0))^[per 𝕋 (w ++ [i']) i] (z / A (per 𝕋 (w ++ [i']) i) (c 0)) / α 0 := funext fun z => by rw [hFq]; simp only; rw [Ret_apply]
      rw [e]
      exact ((((Pseudo.f_iter_diff (c 0) _).comp (differentiable_id.div_const _)).const_mul _).div_const _).differentiableOn) (fun z hz => hFb 0 h00 z (ball_subset_closedBall hz)) z (ball_subset_ball r1 hz)
    have h3 : 2 * B / κ * ‖s‖ ≤ η / 2 := by
      calc 2 * B / κ * ‖s‖ ≤ 2 * B / κ * (η * κ / (4 * B)) := by gcongr; exact (mem_ball_zero_iff.1 hs).le.trans k3
        _ = η / 2 := by field_simp; norm_num
    have h4 : 2 * B / r₀ * ‖z‖ ≤ η / 2 := by
      calc 2 * B / r₀ * ‖z‖ ≤ 2 * B / r₀ * (η * r₀ / (4 * B)) := by gcongr; exact (mem_ball_zero_iff.1 hz).le.trans r2
        _ = η / 2 := by field_simp; norm_num
    linarith [norm_sub_le_norm_sub_add_norm_sub (Fq s z) (Fq 0 z) (Fq 0 0)]
  -- the maps of the larger copy
  set H : ℂ → Tan (X j').U := fun s => hR p' (X j').U (c s) with hH
  have hHW : ∀ s ∈ ball (0 : ℂ) κ, H s ∈ (X j').W := fun s hs => (X j').ballW (mem_closedBall_iff_norm.2 (low s hs).2.1.2.2.1.le)
  have hHe : ∀ s ∈ ball (0 : ℂ) κ, ∀ z ∈ closure (X j').U, fn (H s) z = Ret p' (c s) z := fun s hs z hz => fn_hR hp1 (X j').E.bdd (low s hs).1 hz
  have hHc : ∀ s ∈ ball (0 : ℂ) κ, ContinuousAt H s := fun s hs => ((hR_diff p' (X j').U (low s hs).1).comp s (hcd s)).continuousAt
  have hc0 : c 0 = pt 𝕋 w i' ((𝕋).τ i y) := by rw [hc, cp_zero, pt_snoc]
  have hK0 : 0 ∈ Kf (fn (H 0)) (cs (fn (H 0)) (X j').U (X j').Q) := by
    have := h'.cls hδ
    rw [Hm, cp_zero, ← hc0] at this
    exact this.1
  have hcsU : ∀ g : Tan (X j').U, cs (fn g) (X j').U (X j').Q ⊆ (X j').U := fun g z hz => (cs_subset _ _ _ hz).1
  have horb : ∀ k, (fn (H 0))^[k] 0 = (Ret p' (c 0))^[k] 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih, hHe 0 h00 _ (subset_closure (hcsU _ (hK0 k)))]
  have hd' : ∀ s ∈ ball (0 : ℂ) κ₂, ‖H s - H 0‖ ≤ η := fun s hs => by
    have hs' := ball_subset_ball k1 hs
    refine tan_dist_le hη.le fun z hz => ?_
    rw [hHe s hs' z hz, hHe 0 h00 z hz]
    have hdp := dm_pos w i'
    have hcm : c s ∈ ball (c 0) (κ * dm w i') := by
      have := cp_mem (w := w ++ [i']) (i := i) (y := y) hs'
      rw [← cp_zero] at this
      exact ball_subset_ball (mul_le_mul_of_nonneg_left (dm_snoc w i' i) hκ.le) this
    refine (One.ret_lip (r := κ * dm w i') (B := L / 2) (by positivity) (fun u hu => (h'.1 u (hc0 ▸ hu)).1) (fun u hu => ((h'.1 u (hc0 ▸ hu)).2.2.2.1 z (subset_closure ((X j').UUp hz))).le) hcm).trans ?_
    have h1 : ‖c s - c 0‖ ≤ dm w i' * κ₂ := by
      rw [hc, cp_zero, cp, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (dm_pos _ i).le]
      exact mul_le_mul (dm_snoc w i' i) (mem_ball_zero_iff.1 hs).le (norm_nonneg _) hdp.le
    calc 2 * (L / 2) / (κ * dm w i') * ‖c s - c 0‖ ≤ 2 * (L / 2) / (κ * dm w i') * (dm w i' * (η * κ / L)) := by gcongr; exact h1.trans (by gcongr)
      _ = η := by field_simp
  have hend : ∀ s ∈ ball (0 : ℂ) κ₂, ∀ z ∈ ball (0 : ℂ) ρ₂, Fq s z ∈ cs (fn (H s)) (X j').U (X j').Q := fun s hs z hz => by
    refine (hcst j').2.2 p' hp1 _ _ (c 0) (c s) (low 0 h00).2.1 (low s (ball_subset_ball k1 hs)).2.1 (hd' s hs) _ (fun n => by rw [← iterate_add_apply]; exact hK0 (n + q)) _ ?_
    change ‖Fq s z - (fn (H 0))^[q] 0‖ ≤ η
    have e2 := e1 0 h00 0
    rw [zero_div] at e2
    rw [horb, e2]
    exact hnear s hs z hz
  -- the points of the orbit
  set Wk : ℕ → ℂ × ℂ → ℂ := fun k u => (Ret p' (c u.1))^[k] (u.2 / α u.1) with hWk
  have hWc : ∀ k, ∀ u : ℂ × ℂ, u.1 ∈ ball (0 : ℂ) κ → ContinuousAt (Wk k) u := fun k u hu => by
    induction k with
    | zero => exact continuousAt_snd.div ((hαd u.1 hu).continuousAt.comp continuousAt_fst) (hα0 u.1 hu)
    | succ k ih =>
      have e : Wk (k + 1) = fun u => Ret p' (c u.1) (Wk k u) := funext fun u => iterate_succ_apply' _ _ _
      rw [e]
      exact (cont_Ret (low u.1 hu).1 (Wk k u)).comp (f := fun u : ℂ × ℂ => (c u.1, Wk k u)) ((hcd.continuous.continuousAt.comp continuousAt_fst).prodMk ih)
  set B₂ : Set (ℂ × ℂ) := ball 0 κ₂ ×ˢ ball 0 ρ₂ with hB₂
  have hpre : PreconnectedSpace B₂ := isPreconnected_iff_preconnectedSpace.1 (((convex_ball _ _).prod (convex_ball _ _)).isPreconnected)
  set P : Set B₂ := {u | ∀ k ≤ q, Wk k u ∈ cs (fn (H (u : ℂ × ℂ).1)) (X j').U (X j').Q} with hP
  have hPo : IsOpen P := isOpen_iff_mem_nhds.2 fun u hu => by
    have h1 : ∀ᶠ v in 𝓝 (u : ℂ × ℂ), ∀ k ∈ Finset.range (q + 1), Wk k v ∈ cs (fn (H v.1)) (X j').U (X j').Q := (Filter.eventually_all_finset _).2 fun k hk => by
      have hu1 := ball_subset_ball k1 u.2.1
      have h2 := (X j').E.cs_near (hHW _ hu1) (hu k (by have := Finset.mem_range.1 hk; omega))
      exact (((hHc _ hu1).comp continuousAt_fst).prodMk (hWc k _ hu1)).eventually h2
    filter_upwards [(continuous_subtype_val.tendsto u).eventually h1] with v hv k hk using hv k (Finset.mem_range.2 (by omega))
  have hPc : IsClosed P := IsSeqClosed.isClosed fun v u hv hvu => by
    have hu1 := ball_subset_ball k1 u.2.1
    have hvu' : Tendsto (fun n => ((v n : B₂) : ℂ × ℂ)) atTop (𝓝 (u : ℂ × ℂ)) := (continuous_subtype_val.tendsto u).comp hvu
    have hT : ∀ k ≤ q, Wk k u ∈ (X j').T := fun k hk => (X j').E.compT.isClosed.mem_of_tendsto ((hWc k _ hu1).tendsto.comp hvu')
      (.of_forall fun n => interior_subset ((X j').E.trap _ (hHW _ (ball_subset_ball k1 (v n).2.1)) (subset_closure (hv n k hk))))
    have hTU : (X j').T ⊆ (X j').U := (X j').E.subT.trans (X j').E.QU'
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · refine (X j').E.full_lim (X j').zeroU (h := fun n => H (v n : ℂ × ℂ).1) (.of_forall fun n => hHW _ (ball_subset_ball k1 (v n).2.1)) (hHW _ hu1) ((hHc _ hu1).tendsto.comp ((continuous_fst.tendsto _).comp hvu'))
        ((hWc k _ hu1).tendsto.comp hvu') (hTU (hT k hk.le)) (.of_forall fun n => hv n k hk.le) ?_
      rw [hHe _ hu1 _ (subset_closure (hTU (hT k hk.le)))]
      have : Ret p' (c (u : ℂ × ℂ).1) (Wk k u) = Wk (k + 1) u := (iterate_succ_apply' _ _ _).symm
      rw [this]; exact (X j').E.subT (hT (k + 1) hk)
    · change (Ret p' (c (u : ℂ × ℂ).1))^[q] ((u : ℂ × ℂ).2 / α (u : ℂ × ℂ).1) ∈ _
      rw [e1 _ hu1]; exact hend _ u.2.1 _ u.2.2
  have h0B : ((0 : ℂ), (0 : ℂ)) ∈ B₂ := ⟨mem_ball_self k0, mem_ball_self r0⟩
  have hPu : P = univ := IsClopen.eq_univ ⟨hPc, hPo⟩ ⟨⟨_, h0B⟩, fun k _ => by
    change (Ret p' (c 0))^[k] (0 / α 0) ∈ _
    rw [zero_div, ← horb]; exact hK0 k⟩
  refine fun s hs => ⟨?_, fun z hz k hk => (hPu ▸ mem_univ (⟨(s, z), hs, hz⟩ : B₂) : (⟨(s, z), hs, hz⟩ : B₂) ∈ P) k hk⟩
  rw [div_le_iff₀ (by positivity)]
  exact (low s (ball_subset_ball k1 hs)).2.2

end MLC.Ub

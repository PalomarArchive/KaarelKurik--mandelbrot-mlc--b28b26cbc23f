module

public import MLC.SnD
public import MLC.LgD

@[expose] public section

/-! # Escaping maps, II: uniform constants near a map, and the limit

* `Cfg`: a map `h₀` of a slice, a disk `Q'` between its source and its range, and a point `w` of `Q'` that `h₀` sends out of `Q'`;
* **`ev_field`**: for the maps `h` near `h₀` whose critical orbit leaves the source near `w`, with a velocity `≤ B` of the last point, the coefficients of `Orb.field` have one bound;
* **`esc_sol`**: if such maps `h n` converge to `h₀` with velocities `e n → e`, then the first order equation for `e` has a solution over `h₀`: the direction `e` is infinitesimally trivial. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate Manifold

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly NoWanderingDomains

variable {U Q Q' T : Set ℂ} {h₀ : Tan U} {w : ℂ}

/-- a smooth cut-off function -/
lemma cut_ex {C D : Set ℂ} (hC : IsClosed C) (h : C ⊆ interior D) : ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧ (∀ z ∈ C, χ z = 1) ∧ ∀ z ∉ D, χ z = 0 := by
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1) 𝓘(ℝ, ℂ) hC h
  exact ⟨χ, χ.contMDiff.contDiff, fun z hz => h1.self_of_nhdsSet z hz, h2⟩

/-- the values on a compact set stay in an open set -/
lemma ev_on (hU : IsOpen U) {C O : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) (hO : IsOpen O) (h : ∀ z ∈ C, fn h₀ z ∈ O) : ∀ᶠ k in 𝓝 h₀, ∀ z ∈ C, fn k z ∈ O := by
  obtain ⟨δ, hδ, h1⟩ := (hC.image_of_continuousOn ((fn_diff h₀).1.continuousOn.mono hCU)).exists_thickening_subset_open hO (image_subset_iff.2 h)
  filter_upwards [ball_mem_nhds h₀ hδ] with k hk z hz
  refine h1 (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩)
  rw [dist_eq_norm]
  exact (fn_sub_le _ _ (subset_closure (hCU hz))).trans_lt (by rwa [← dist_eq_norm])

/-- a lower bound of the derivatives on a compact set -/
lemma ev_der (hU : IsOpen U) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U) (h : ∀ z ∈ C, deriv (fn h₀) z ≠ 0) : ∃ c > 0, ∀ᶠ k in 𝓝 h₀, ∀ z ∈ C, c ≤ ‖deriv (fn k) z‖ := by
  have hd := (fn_diff h₀).1
  obtain ⟨c, hc, h1⟩ : ∃ c > 0, ∀ z ∈ C, c ≤ ‖deriv (fn h₀) z‖ := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun _ h => h.elim⟩
    · obtain ⟨z, hz, h1⟩ := hC.exists_isMinOn hne ((hd.deriv hU).continuousOn.mono hCU).norm
      exact ⟨_, norm_pos_iff.2 (h z hz), fun w hw => h1 hw⟩
  obtain ⟨r, hr, h2⟩ := hC.exists_cthickening_subset_open hU hCU
  refine ⟨c / 2, half_pos hc, ?_⟩
  filter_upwards [ball_mem_nhds h₀ (show 0 < c / 2 * r by positivity)] with k hk z hz
  have h3 : closedBall z r ⊆ U := (closedBall_subset_cthickening hz r).trans h2
  have h4 := norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun u => fn k u - fn h₀ u) (C := c / 2 * r) hr (((fn_diff k).1.sub hd).mono h3 |>.diffContOnCl_ball subset_rfl) fun u hu =>
    (fn_sub_le _ _ (subset_closure (h3 (sphere_subset_closedBall hu)))).trans (by rw [← dist_eq_norm]; exact (mem_ball.1 hk).le)
  rw [mul_div_cancel_right₀ _ hr.ne', deriv_fun_sub ((fn_diff k).1.differentiableAt (hU.mem_nhds (hCU hz))) (hd.differentiableAt (hU.mem_nhds (hCU hz)))] at h4
  have h5 := norm_sub_norm_le (deriv (fn h₀) z) (deriv (fn k) z)
  rw [norm_sub_rev] at h5
  linarith [h1 z hz]

/-- the source over the smaller disk `Q'` -/
def Xs (U Q Q' : Set ℂ) (h : Tan U) : Set ℂ := cs (fn h) U Q ∩ fn h ⁻¹' Q'

/-- a map `h₀` of a slice, a disk `Q'` between source and range, and a point `w ∈ Q'` that leaves `Q'` -/
structure Cfg (Q Q' T : Set ℂ) (h₀ : Tan U) (w : ℂ) : Prop where
  oU : IsOpen U
  sub : Q ⊆ U
  oQ : IsOpen Q'
  cT : IsCompact T
  TQ : T ⊆ Q'
  cl : closure Q' ⊆ Q
  good : ∀ᶠ h in 𝓝 h₀, Good U Q T h
  crit : fn h₀ 0 ∈ T
  mem : w ∈ Q'
  esc : w ∈ T → fn h₀ w ∉ closure Q'

/-- the critical orbit of `fn h` leaves the source at the time `S`; `v` is its velocity in the direction `e` -/
structure Eo (Q : Set ℂ) (h e : Tan U) (S : ℕ) (ξ v : ℕ → ℂ) : Prop where
  x0 : ξ 0 = fn h 0
  xs : ∀ j < S, ξ (j + 1) = fn h (ξ j)
  xX : ∀ j < S, ξ j ∈ cs (fn h) U Q
  v0 : v 0 = fn e 0 - 0 ^ 2
  vs : ∀ j < S, v (j + 1) = fn e (ξ j) - ξ j ^ 2 + deriv (fn h) (ξ j) * v j

lemma vel_le (e : Tan U) {z : ℂ} (hz : z ∈ closure U) : ‖fn e z - z ^ 2‖ ≤ ‖e‖ := by
  rw [fn_of _ hz, add_sub_cancel_right]; exact e.1.norm_coe_le_norm ⟨z, hz⟩

/-- **one bound for the invariant coefficients of all maps near `h₀` that escape near `w`** -/
theorem ev_field (c : Cfg Q Q' T h₀ w) (B : ℝ) : ∃ (C R ρ : ℝ), 0 < ρ ∧ ∀ᶠ h in 𝓝 h₀, ∀ (e : Tan U) (S : ℕ) (ξ v : ℕ → ℂ), ‖e‖ ≤ B → Eo Q h e S ξ v → ξ S ∈ ball w ρ → ‖v S‖ ≤ B →
    ∃ ω : ℂ → ℂ, Measurable ω ∧ (∀ z, ‖ω z‖ ≤ C) ∧ (∀ z, R < ‖z‖ → ω z = 0) ∧ (∀ z ∈ Xs U Q Q' h, ω (fn h z) * conj (deriv (fn h) z) = ω z * deriv (fn h) z) ∧
      ∀ z ∈ Xs U Q Q' h, cauchyTransform ω (fn h z) = deriv (fn h) z * cauchyTransform ω z + (fn e z - z ^ 2) := by
  obtain ⟨oU, sub, oQ, cT, TQ, cl, good, crit, mem, esc⟩ := c
  have G₀ := good.self_of_nhds
  have hQQ : Q' ⊆ Q := subset_closure.trans cl
  have TU : T ⊆ U := (TQ.trans hQQ).trans sub
  have hgd := (fn_diff h₀).1
  have hgT : ContinuousOn (fn h₀) T := hgd.continuousOn.mono TU
  have hfr : ∀ z ∈ frontier Q', z ∉ Q' := fun z hz => by rw [oQ.frontier_eq] at hz; exact hz.2
  set Y : Set ℂ := T ∩ fn h₀ ⁻¹' closure Q' with hY
  have hYc : IsCompact Y := cT.of_isClosed_subset (hgT.preimage_isClosed_of_isClosed cT.isClosed isClosed_closure) inter_subset_left
  set A : Set ℂ := T ∩ fn h₀ ⁻¹' frontier Q' with hA
  have hAc : IsCompact A := cT.of_isClosed_subset (hgT.preimage_isClosed_of_isClosed cT.isClosed isClosed_frontier) inter_subset_left
  have hAY : A ⊆ Y := fun z hz => ⟨hz.1, frontier_subset_closure hz.2⟩
  -- the disk around `w`
  obtain ⟨ρ, hρ, hD⟩ := nhds_basis_closedBall.mem_iff.1 ((oQ.inter hYc.isClosed.isOpen_compl).mem_nhds ⟨mem, fun h => esc h.1 h.2⟩)
  set D := closedBall w ρ with hDdef
  have hDc : IsCompact D := isCompact_closedBall _ _
  -- the collar
  have hd'c : ContinuousOn (deriv (fn h₀)) U := (hgd.deriv oU).continuousOn
  have o1 : IsOpen (U ∩ fn h₀ ⁻¹' (T ∪ D)ᶜ) := hgd.continuousOn.isOpen_inter_preimage oU (cT.union hDc).isClosed.isOpen_compl
  have o2 : IsOpen (U ∩ deriv (fn h₀) ⁻¹' {0}ᶜ) := hd'c.isOpen_inter_preimage oU isOpen_compl_singleton
  have hAO : A ⊆ (((U ∩ fn h₀ ⁻¹' (T ∪ D)ᶜ) ∩ (U ∩ deriv (fn h₀) ⁻¹' {0}ᶜ)) ∩ Dᶜ) ∩ (Q' ∩ {0}ᶜ) := fun z hz => by
    have h1 := TU hz.1
    have h2 := hfr _ hz.2
    have h0 : z ≠ 0 := by rintro rfl; exact h2 (TQ crit)
    refine ⟨⟨⟨⟨h1, ?_⟩, h1, ?_⟩, fun h => (hD h).2 (hAY hz)⟩, TQ hz.1, h0⟩
    · rintro (h | h)
      · exact h2 (TQ h)
      · exact h2 (hD h).1
    · exact ql_deriv G₀.ql (G₀.full z hz.1 (cl (frontier_subset_closure hz.2))) h0
  obtain ⟨F', f1, f2, f3⟩ := exists_compact_between hAc (((o1.inter o2).inter hDc.isClosed.isOpen_compl).inter (oQ.inter isOpen_compl_singleton)) hAO
  have hF'U : F' ⊆ U := fun z hz => (f3 hz).1.1.1.1
  have hFQ : F' ∪ D ⊆ Q' := union_subset (fun z hz => (f3 hz).2.1) fun z hz => (hD hz).1
  have hFc : IsCompact (F' ∪ D) := f1.union hDc
  have o3 : IsOpen (U ∩ fn h₀ ⁻¹' (F' ∪ D)ᶜ) := hgd.continuousOn.isOpen_inter_preimage oU hFc.isClosed.isOpen_compl
  obtain ⟨Cw, g1, g2, g3⟩ := exists_compact_between hAc (isOpen_interior.inter o3) fun z hz => ⟨f2 hz, TU hz.1, fun h => hfr _ hz.2 (hFQ h)⟩
  have hCw : Cw ⊆ F' := fun z hz => interior_subset (g3 hz).1
  -- the cut-off functions
  obtain ⟨χ, x1, x2, x3⟩ := cut_ex g1.isClosed fun z hz => (g3 hz).1
  let b : ContDiffBump w := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  have hχc : ContDiff ℝ 1 fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp x1
  have hbc : ContDiff ℝ 1 fun z => (b z : ℂ) := ofRealCLM.contDiff.comp b.contDiff
  obtain ⟨C₁, _, hC₁⟩ := Dh.bm_of (Dh.dzbar_cont hχc) (HasCompactSupport.intro f1 fun z hz => Dh.dzbar_supp fun h => hz ((closure_minimal (fun w hw => by by_contra hw'; exact hw (by simp [x3 w hw'])) f1.isClosed : tsupport _ ⊆ F') h))
  obtain ⟨C₂, _, hC₂⟩ := Dh.bm_of (Dh.dzbar_cont hbc) (HasCompactSupport.intro hDc fun z hz => Dh.dzbar_supp fun h => hz ((closure_minimal (fun w hw => by
    by_contra hw'; exact hw (by simp [b.zero_of_le_dist (not_le.1 hw').le])) hDc.isClosed : tsupport _ ⊆ D) h))
  obtain ⟨c₀, hc₀, e5⟩ := ev_der oU f1 hF'U fun z hz => (f3 hz).1.1.2.2
  obtain ⟨R, -, hR⟩ := (cT.union hFc).isBounded.subset_closedBall_lt 0 0
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁.bd 0)
  have hC₂0 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂.bd 0)
  have e0 : ∀ᶠ h in 𝓝 h₀, ∀ z ∈ ({0} : Set ℂ), fn h z ∈ Q' := ev_on oU isCompact_singleton (singleton_subset_iff.2 (cs_subset _ _ _ G₀.ql.zero_mem).1) oQ (by rintro z rfl; exact TQ crit)
  have e1 : ∀ᶠ h in 𝓝 h₀, ∀ z ∈ T \ interior Cw, fn h z ∈ (frontier Q')ᶜ := ev_on oU (cT.diff isOpen_interior) (sdiff_subset.trans TU) isClosed_frontier.isOpen_compl fun z hz h => hz.2 (g2 ⟨hz.1, h⟩)
  have e2 : ∀ᶠ h in 𝓝 h₀, ∀ z ∈ T ∩ D, fn h z ∈ (closure Q')ᶜ := ev_on oU (cT.inter hDc) (inter_subset_left.trans TU) isClosed_closure.isOpen_compl fun z hz h => (hD hz.2).2 ⟨hz.1, h⟩
  have e3 : ∀ᶠ h in 𝓝 h₀, ∀ z ∈ F', fn h z ∈ (T ∪ D)ᶜ := ev_on oU f1 hF'U (cT.union hDc).isClosed.isOpen_compl fun z hz => (f3 hz).1.1.1.2
  have e4 : ∀ᶠ h in 𝓝 h₀, ∀ z ∈ Cw, fn h z ∈ (F' ∪ D)ᶜ := ev_on oU g1 (hCw.trans hF'U) hFc.isClosed.isOpen_compl fun z hz => (g3 hz).2.2
  refine ⟨B / c₀ * C₁ + B * C₂, R, ρ / 2, half_pos hρ, ?_⟩
  filter_upwards [good, e0, e1, e2, e3, e4, e5] with h hG e0 e1 e2 e3 e4 e5 e S ξ v heB O hξS hvS
  have hZT : cs (fn h) U Q ⊆ T := subset_closure.trans hG.sub
  have hZo := hG.ql.isOpen
  have hZU : cs (fn h) U Q ⊆ U := hZT.trans TU
  have h0Z : (0 : ℂ) ∈ cs (fn h) U Q := hG.ql.zero_mem
  have hkd := (fn_diff h).1
  have hn : Nrm (fn h) := fn_nrm oU (hZU h0Z) h
  have hka : AnalyticAt ℂ (fn h) 0 := hkd.analyticAt (oU.mem_nhds (hZU h0Z))
  have hen := fn_nrm oU (hZU h0Z) e
  have hea : AnalyticAt ℂ (fn e) 0 := (fn_diff e).1.analyticAt (oU.mem_nhds (hZU h0Z))
  set X := Xs U Q Q' h with hX
  have hXZ : X ⊆ cs (fn h) U Q := inter_subset_left
  have hXT : X ⊆ T := hXZ.trans hZT
  have hclX : ∀ z ∈ closure X, z ∈ T ∧ fn h z ∈ closure Q' := fun z hz => by
    have h1 : z ∈ T := closure_minimal hXT cT.isClosed hz
    exact ⟨h1, (hkd.differentiableAt (oU.mem_nhds (TU h1))).continuousAt.continuousWithinAt.mem_closure hz fun u hu => hu.2⟩
  have hDX : ∀ z ∈ D, z ∉ closure X := fun z hz h1 => by
    obtain ⟨h2, h3⟩ := hclX z h1
    exact e2 z ⟨h2, hz⟩ h3
  have hSD : ξ S ∈ D := ball_subset_closedBall (ball_subset_ball (by linarith) hξS)
  have hξT : ∀ j ≤ S, ξ j ∈ T ∪ D := fun j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · exact .inr hSD
    · exact .inl (hZT (O.xX j hj))
  have hTDQ : T ∪ D ⊆ Q' := union_subset TQ fun z hz => (hD hz).1
  have hξX : ∀ j < S, ξ j ∈ X := fun j hj => ⟨O.xX j hj, by show fn h (ξ j) ∈ Q'; rw [← O.xs j hj]; exact hTDQ (hξT _ hj)⟩
  have hξ0 : ∀ j < S, ξ j ≠ 0 := fun j hj h0 => by
    have h1 : ∀ k, j + 1 + k ≤ S → ξ (j + 1 + k) = ξ k := fun k => by
      induction k with
      | zero => intro _; rw [add_zero, O.xs j hj, h0, O.x0]
      | succ k ih => intro hk; rw [← add_assoc, O.xs _ (by omega), O.xs _ (by omega), ih (by omega)]
    have h2 := h1 (S - (j + 1)) (by omega)
    rw [Nat.add_sub_cancel' hj] at h2
    exact hDX _ hSD (subset_closure (h2 ▸ hξX _ (by omega)))
  have hF'T : ∀ z ∈ F', fn h z ∉ T := fun z hz h1 => e3 z hz (.inl h1)
  have hF'0 : ∀ z ∈ F', deriv (fn h) z ≠ 0 := fun z hz h1 => by have := e5 z hz; rw [h1, norm_zero] at this; linarith
  have hF'D : ∀ z ∈ F', z ∉ D := fun z hz => (f3 hz).1.2
  have Or : Orb (fn h) (fun z => fn e z - z ^ 2) X (interior Cw) S ξ v := {
    oX := hkd.continuousOn.mono hZU |>.isOpen_inter_preimage hZo oQ
    oW := isOpen_interior
    z0 := ⟨h0Z, e0 0 rfl⟩
    bdW := fun z hz => by
      obtain ⟨h1, h2⟩ := hclX z hz
      by_cases h3 : fn h z ∈ Q'
      · exact .inl ⟨hG.full z h1 (hQQ h3), h3⟩
      · refine .inr ?_
        by_contra h4
        exact e1 z ⟨h1, h4⟩ (by rw [oQ.frontier_eq]; exact ⟨h2, h3⟩)
    W0 := fun h0 => (f3 (hCw (interior_subset h0))).2.2 rfl
    dG := hkd.mono (hXZ.trans hZU)
    dE := ((fn_diff e).1.sub (differentiable_pow 2).differentiableOn).mono (hXZ.trans hZU)
    c1 := hn.deriv.deriv
    c2 := by rw [nrm_two hka hn]; norm_num
    cn := fun z hz h0 => ql_deriv hG.ql (hXZ hz) h0
    e1 := by
      have := (hea.differentiableAt.hasDerivAt.sub (hasDerivAt_pow 2 (0 : ℂ))).deriv
      rw [show (fun z => fn e z - z ^ 2) = fn e - fun z => z ^ 2 from rfl, this, hen.deriv.deriv]; simp
    out := fun z hz _ h1 => hF'T z (hCw (interior_subset hz)) (hXT h1)
    x0 := O.x0
    xs := O.xs
    xX := fun j hj => ⟨hξX j hj, hξ0 j hj⟩
    xS := hDX _ hSD
    v0 := O.v0
    vs := O.vs }
  have hB0 : 0 ≤ B := (norm_nonneg _).trans heB
  set E : ℂ → ℂ := fun z => fn e z - z ^ 2 with hE
  set H : ℂ → ℂ := fun z => -(E z / deriv (fn h) z) with hH
  have hHd : ∀ z ∈ F', ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ H u := fun z hz => by
    have h1 := hF'U hz
    have h2 := hkd.deriv oU
    filter_upwards [oU.mem_nhds h1, (h2.differentiableAt (oU.mem_nhds h1)).continuousAt.eventually_ne (hF'0 z hz)] with u a1 a2
    exact ((((fn_diff e).1.sub (differentiable_pow 2).differentiableOn).differentiableAt (oU.mem_nhds a1)).div (h2.differentiableAt (oU.mem_nhds a1)) a2).neg
  have hχ0 : ∀ z ∉ F', (fun u => (χ u : ℂ) * H u) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [f1.isClosed.isOpen_compl.mem_nhds hz] with u hu
    rw [x3 u hu]; simp
  have hbs : ∀ z ∉ D, b z = 0 := fun z hz => b.zero_of_le_dist (not_le.1 hz).le
  have hs1 : ContDiff ℝ 1 fun z => (χ z : ℂ) * H z := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ F'
    · exact hχc.contDiffAt.mul (smooth_of_hol (hHd z hz))
    · exact contDiffAt_const.congr_of_eventuallyEq (hχ0 z hz)
  have hs2 : ContDiff ℝ 1 fun z => (b z : ℂ) * v S := hbc.mul contDiff_const
  have hR' : ∀ z ∈ T ∪ (F' ∪ D), ‖z‖ ≤ R := fun z hz => mem_closedBall_zero_iff.1 (hR hz)
  refine Or.field (β₀ := fun z => (χ z : ℂ) * H z + (b z : ℂ) * v S) (F := F' ∪ D) (fun z hz => hR' z (.inl (hXT hz))) hFc.isClosed (fun z hz => .inl (hCw (interior_subset hz))) ?_ (fun z hz => hR' z (.inr hz)) ?_
    (fun z hz _ => e4 z (interior_subset hz)) (hs1.add hs2) ?_ ?_ ?_ fun z => ?_
  · rintro z hz (h1 | h1) h2
    · exact hF'T z h1 (hXT h2)
    · exact hDX z h1 (subset_closure hz)
  · rintro j hj (h1 | h1)
    · refine e3 _ h1 ?_
      rw [← O.xs j hj]; exact hξT _ hj
    · exact hDX _ h1 (subset_closure (hξX j hj))
  · intro z hz
    rw [mem_union, not_or] at hz
    simp only [x3 z hz.1, hbs z hz.2]; simp
  · intro z hz _
    have h1 := interior_subset hz
    have h2 := hF'0 z (hCw h1)
    simp only [x2 z h1, hbs z (hF'D z (hCw h1)), hH]
    field_simp; simp
  · filter_upwards [isOpen_ball.mem_nhds hξS] with z hz
    have h1 : z ∈ D := ball_subset_closedBall (ball_subset_ball (by linarith) hz)
    simp only [x3 z fun h => hF'D z h h1, b.one_of_mem_closedBall (ball_subset_closedBall hz)]; simp
  · rw [dzbar_add (hs1.differentiable one_ne_zero z) (hs2.differentiable one_ne_zero z)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hz : z ∈ F'
      · have h1 := (hHd z hz).self_of_nhds
        rw [dzbar_mul (hχc.differentiable one_ne_zero z) (h1.restrictScalars ℝ), dzbar_eq_zero_of_differentiableAt h1, mul_zero, zero_add, norm_mul]
        refine mul_le_mul ?_ (hC₁.bd z) (norm_nonneg _) (by positivity)
        rw [hH, norm_neg, norm_div]
        exact div_le_div₀ hB0 ((vel_le e (subset_closure (hF'U hz))).trans heB) hc₀ (e5 z hz)
      · have h1 : dzbar (fun u => (χ u : ℂ) * H u) z = 0 := by unfold dzbar; rw [(hχ0 z hz).fderiv_eq]; simp
        rw [h1, norm_zero]; positivity
    · rw [dzbar_mul (hbc.differentiable one_ne_zero z) (differentiableAt_const _), dzbar_eq_zero_of_differentiableAt (differentiableAt_const (v S)), mul_zero, zero_add, norm_mul]
      exact mul_le_mul hvS (hC₂.bd z) (norm_nonneg _) hB0

/-- the first order equation for the direction `e` has a solution near the filled Julia set of `fn h₀` -/
def Fo (h₀ e : Tan U) (N : Set ℂ) : Prop := ∃ (ω : ℂ → ℂ) (B R : ℝ), Measurable ω ∧ (∀ z, ‖ω z‖ ≤ B) ∧ (∀ z, R < ‖z‖ → ω z = 0) ∧ (∀ᵐ z, z ∈ N → ω (fn h₀ z) * conj (deriv (fn h₀) z) = ω z * deriv (fn h₀) z) ∧
  ∀ z ∈ N, cauchyTransform ω (fn h₀ z) = deriv (fn h₀) z * cauchyTransform ω z + (fn e z - z ^ 2)

/-- **a sequence of escaping maps whose last points have bounded velocities gives a solution of the first order equation** -/
theorem esc_sol (c : Cfg Q Q' T h₀ w) {N : Set ℂ} (hN : IsOpen N) (hNc : IsCompact (closure N)) (hNX : closure N ⊆ Xs U Q Q' h₀) {h e : ℕ → Tan U} {e₀ : Tan U} (hh : Tendsto h atTop (𝓝 h₀)) (he : Tendsto e atTop (𝓝 e₀)) {S : ℕ → ℕ} {ξ v : ℕ → ℕ → ℂ}
    (H : ∀ n, Eo Q (h n) (e n) (S n) (ξ n) (v n)) (hw : Tendsto (fun n => ξ n (S n)) atTop (𝓝 w)) {B : ℝ} (hB : ∀ n, ‖v n (S n)‖ ≤ B) : Fo h₀ e₀ N := by
  obtain ⟨C, R, ρ, hρ, h1⟩ := ev_field c (max B (‖e₀‖ + 1))
  have oU := c.oU
  have G₀ := c.good.self_of_nhds
  have hZU : cs (fn h₀) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hNZ : closure N ⊆ cs (fn h₀) U Q := fun z hz => (hNX hz).1
  have hNU : N ⊆ U := subset_closure.trans (hNZ.trans hZU)
  have hQQ : Q' ⊆ Q := subset_closure.trans c.cl
  have h2 : ∀ᶠ k in 𝓝 h₀, closure N ⊆ Xs U Q Q' k := by
    filter_upwards [ev_on oU hNc (hNZ.trans hZU) c.oQ fun z hz => (hNX hz).2, c.good] with k a1 a2 z hz
    exact ⟨a2.full z (G₀.sub (subset_closure (hNZ hz))) (hQQ (a1 z hz)), a1 z hz⟩
  have h3 : ∀ᶠ n in atTop, ‖e n‖ ≤ max B (‖e₀‖ + 1) := (he.norm.eventually_le_const (show ‖e₀‖ < ‖e₀‖ + 1 by linarith)).mono fun n hn => hn.trans (le_max_right _ _)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hh.eventually (h1.and h2)).and (h3.and (hw.eventually_mem (ball_mem_nhds w hρ))))
  have hsh : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  choose ν ν1 ν2 ν3 ν4 ν5 using fun n => (hn₀ (n + n₀) (Nat.le_add_left _ _)).1.1 (e (n + n₀)) _ _ _ (hn₀ (n + n₀) (Nat.le_add_left _ _)).2.1 (H _) (hn₀ (n + n₀) (Nat.le_add_left _ _)).2.2 ((hB _).trans (le_max_left _ _))
  have hN' : ∀ n, N ⊆ Xs U Q Q' (h (n + n₀)) := fun n => subset_closure.trans (hn₀ (n + n₀) (Nat.le_add_left _ _)).1.2
  have hh' := hh.comp hsh
  have he' := he.comp hsh
  have hlu : TendstoLocallyUniformlyOn (fun n => fn (h (n + n₀))) (fn h₀) atTop N := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [Metric.tendsto_nhds.1 hh' ε hε] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (fn_sub_le _ _ (subset_closure (hNU hz))).trans_lt (by rwa [← dist_eq_norm])
  have hd₀ := (fn_diff h₀).1
  have h00 : ∀ᵐ z : ℂ, z ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℂ))
  obtain ⟨τ, ω, hτ, ω1, ω2, ω3, ω4, ω5⟩ := Dh.weakLim (fn h₀) (fun n => fn (h (n + n₀))) ν N C R hN (fun n => (fn_diff _).1.mono hNU) (hd₀.mono hNU) hlu
    (by filter_upwards [h00] with z hz hzN using ql_deriv G₀.ql (hNZ (subset_closure hzN)) hz) ν1 ν2 ν3 fun n => .of_forall fun z hz => ν4 n z (hN' n hz)
  refine ⟨ω, C, R, ω1, ω2, ω3, ω4, fun z hz => ?_⟩
  have hzU := hNU hz
  have hcω := cau_cont ω1 ω2 ω3
  have hτ' := hτ.tendsto_atTop
  have t1 : Tendsto (fun n => fn (h (τ n + n₀)) z) atTop (𝓝 (fn h₀ z)) := eval_lim oU (hh'.comp hτ') hzU tendsto_const_nhds
  have t2 : Tendsto (fun n => deriv (fn (h (τ n + n₀))) z) atTop (𝓝 (deriv (fn h₀) z)) :=
    ((hlu.deriv (.of_forall fun n => (fn_diff _).1.mono hNU) hN).tendsto_at hz).comp hτ'
  have t3 : Tendsto (fun n => fn (e (τ n + n₀)) z) atTop (𝓝 (fn e₀ z)) := eval_lim oU (he'.comp hτ') hzU tendsto_const_nhds
  have q1 := ω5.tendsto_comp hcω.continuousAt t1
  have q2 := (t2.mul (ω5.tendsto_comp hcω.continuousAt (tendsto_const_nhds (x := z)))).add (t3.sub_const (z ^ 2))
  exact tendsto_nhds_unique q1 (q2.congr fun n => (ν5 (τ n) z (hN' _ hz)).symm)

end MLC.Ar

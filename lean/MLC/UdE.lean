module

public import MLC.UdD

@[expose] public section

/-! # Parameter disks of definite size at primitive copies, IV: all classes in `∂M`

`notes-review/Unbounded-plan.md`, section 5, step 1.

**`disk_size`**: there are `ρ`, `κ`, `L` such that for every primitive copy, of any period, and every point `x` of it with class in `∂M`, the normalized returns are bounded by
`L` on `|z| ≤ ρ` for all parameters in the disk around `x` of radius `κ` times the diameter of the copy.

The radii of `disk_at` at two classes are comparable: near one class by `part_ge`, and in general because `∂M` is connected. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.HC.One

lemma Nor.mono {p : ℕ} {x : ℂ} {r r' ρ ρ' B B' : ℝ} (h : Nor p x r ρ B) (hr : r' ≤ r) (hρ : ρ' ≤ ρ) (hB : B ≤ B') : Nor p x r' ρ' B' := fun c hc =>
  ⟨(h c (ball_subset_ball hr hc)).1, fun z hz => ((h c (ball_subset_ball hr hc)).2 z (closedBall_subset_closedBall hρ hz)).trans hB⟩

lemma Nor.shift {p : ℕ} {x x' : ℂ} {r r' ρ B : ℝ} (h : Nor p x r ρ B) (hr : ‖x' - x‖ + r' ≤ r) : Nor p x' r' ρ B := fun c hc =>
  h c (ball_subset_ball' (by rw [dist_eq_norm]; linarith) hc)

end MLC.HC.One

namespace MLC.Ub
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize

local notation "𝕋" => Tn.TT Tn.dht

/-- the classes in `∂M` -/
abbrev FM : Type := {y : M // (y : ℂ) ∈ frontier M}

instance : CompactSpace FM := by
  have hM : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  exact isCompact_iff_compactSpace.1 (isClosed_frontier.preimage continuous_subtype_val).isCompact

instance : PreconnectedSpace FM := by
  have h : IsPreconnected {y : M | (y : ℂ) ∈ frontier M} := by
    refine (Topology.IsInducing.subtypeVal (t := M)).isPreconnected_image.1 ?_
    have : (Subtype.val '' {y : M | (y : ℂ) ∈ frontier M}) = frontier M := by
      ext c; exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hc => ⟨⟨c, Ly.frontier_sub hc⟩, hc, rfl⟩⟩
    rw [this]; exact Ly.frontier_conn
  exact isPreconnected_iff_preconnectedSpace.1 h

/-- **the distance from a point to a copy is maximal at the classes in `∂M`** -/
lemma far_bd (w : List (𝕋).P) {a : ℂ} {ρ : ℝ} (h : ∀ y : FM, dist ((𝕋).comp w y : ℂ) a ≤ ρ) (y : M) : dist ((𝕋).comp w y : ℂ) a ≤ ρ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : Continuous fun y : M => ((𝕋).comp w y : ℂ) := continuous_subtype_val.comp ((𝕋).continuous_comp w)
  have hcd : Continuous fun y : M => dist ((𝕋).comp w y : ℂ) a := hc.dist continuous_const
  obtain ⟨m, -, hm⟩ := (isCompact_univ (X := M)).exists_isMaxOn ⟨y, mem_univ _⟩ hcd.continuousOn
  refine (hm (mem_univ y)).trans ?_
  by_cases hfr : (m : ℂ) ∈ frontier M
  · exact h ⟨m, hfr⟩
  exfalso
  have hmi : (m : ℂ) ∈ interior M := by_contra fun h => hfr ⟨subset_closure m.2, h⟩
  classical
  set H : ℂ → ℂ := fun z => if hz : z ∈ M then ((𝕋).comp w ⟨z, hz⟩ : ℂ) else 0
  have hH : ∀ z (hz : z ∈ M), H z = ((𝕋).comp w ⟨z, hz⟩ : ℂ) := fun z hz => dite_eq_left hz
  have h1 : ContinuousOn H (interior M) := by
    refine ContinuousOn.mono ?_ interior_subset
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun z => (hH z.1 z.2).symm
  have h2 : InjOn H (interior M) := fun z hz z' hz' e => by
    rw [hH z (interior_subset hz), hH z' (interior_subset hz')] at e
    exact congrArg Subtype.val ((𝕋).comp_injective w (Subtype.ext e))
  have h3 := Ar.img_op h1 h2 subset_rfl isOpen_interior
  set c : ℂ := ((𝕋).comp w m : ℂ) with hcdef
  have h4 : H '' interior M ⊆ closedBall a (dist c a) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hH z (interior_subset hz)]; exact hm (mem_univ _)
  have h5 : c ∈ interior (closedBall a (dist c a)) := interior_maximal h4 h3 ⟨m, hmi, hH _ m.2⟩
  by_cases h0 : dist c a = 0
  · rw [h0, closedBall_zero, interior_singleton] at h5; exact h5
  · rw [interior_closedBall _ h0] at h5; exact lt_irrefl _ (mem_ball.1 h5)

/-- the hypotheses of the charts at a class in `∂M` -/
lemma lit8At (y : FM) : One.Lit8At 𝕋 (y : M) := by
  have A8 := lit8B
  exact ⟨fun g V' V => A8.lyu417 y g V' V y.2, A8.lyu413, A8.mcm511, A8.renorm, fun w i hi E V => A8.trans w i hi y E V y.2, A8.period⟩

/-- the domains of the parameters, for all large bounds -/
lemma size_base : ∃ L₀ : ℝ, ∀ L ≥ L₀, SizeBase 𝕋 (Omega 𝕋 L) (fun w i c => (Bpoly ((𝕋).wordPeriod (w ++ [i]))).eval c) L := by
  obtain ⟨h31, hQ, F, S, hT, hC⟩ := Mx.prim_facts
  have B := Fbr.base.plane.textbook
  have hcop := primitiveCopies B.disk B.collapse B.jordan B.arc B.conf McL.mcM71 Mx.conn_M' F S hT Btt.rays hC
  obtain ⟨b, hb, D, hD, H⟩ := Height.apriori_of_amplification h31
  have hB := returnBound hb hD.le (H 𝕋 hcop)
  exact ⟨_, fun L hL => sizeBase Mx.conn_M' F (lemniscateRiemann Fbr.base.riemann) fun w i hi y => (hB w i hi y).trans_le hL⟩

/-- **the disks of `disk_at` are as large as the copy, at one class** -/
theorem size_at : ∃ L : ℝ, ∀ y₀ : FM, ∃ ρ > 0, ∃ κ > 0, ∃ V ∈ 𝓝 (y₀ : M), ∀ w i, ¬ (𝕋).satellite i → ∀ y ∈ V, One.Nor (per 𝕋 w i) (pt 𝕋 w i y) (κ * diam ((𝕋).copy (w ++ [i]))) ρ L := by
  have := mlc_unconditional
  obtain ⟨b, hb, D, hD, θ, hθ, N8⟩ := new8T
  obtain ⟨L₀, hL₀⟩ := size_base
  set L := max L₀ (2 * (D ^ 2 / b ^ 2) + 1) with hLd
  have hL : 2 * (D ^ 2 / b ^ 2) < L := (lt_add_one _).trans_le (le_max_right _ _)
  have hd := fun y : FM => One.disk_at hb hD hθ hL (lit8At y) N8 (ne_zero_of_frontier y.2) (hL₀ L (le_max_left _ _)) Fbr.base.riemann
  choose ρ hρ r hr hV using hd
  refine ⟨L, fun y₀ => ?_⟩
  -- the classes whose images stay within a bounded multiple of the radius at `y₀`
  set Z : Set FM := {z | ∃ B : ℝ, ∀ᶠ m in 𝓝 (z : M), ∀ w i, ¬ (𝕋).satellite i → ‖pt 𝕋 w i m - pt 𝕋 w i y₀‖ ≤ B * r y₀ w i} with hZ
  have hy₀ : y₀ ∈ Z := by
    obtain ⟨V, hV1, hV2⟩ := hV y₀ 1 le_rfl
    refine ⟨1, ?_⟩
    filter_upwards [hV1] with m hm w i hi
    have := hV2 w i hi m hm
    rwa [div_one, ← one_mul (r y₀ w i)] at this
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun z ⟨B, hB⟩ => by
    filter_upwards [(continuous_subtype_val.tendsto z).eventually hB.eventually_nhds] with z' hz'
    exact ⟨B, hz'⟩
  have hZc : IsClosed Z := isClosed_of_closure_subset fun y hy => by
    obtain ⟨V, hV1, hV2⟩ := hV y 2 one_le_two
    have hV3 : ∀ᶠ m in 𝓝 (y : M), ∀ᶠ m' in 𝓝 m, m' ∈ V := eventually_eventually_nhds.2 hV1
    obtain ⟨z, hz1, B, hB⟩ := mem_closure_iff_nhds.1 hy {z : FM | ∀ᶠ m' in 𝓝 (z : M), m' ∈ V} ((continuous_subtype_val.tendsto y).eventually hV3)
    set C := connectedComponentIn {m : M | m ∈ V ∧ ∀ w i, ¬ (𝕋).satellite i → ‖pt 𝕋 w i m - pt 𝕋 w i y₀‖ ≤ B * r y₀ w i} (z : M) with hC
    have hCn : C ∈ 𝓝 (z : M) := connectedComponentIn_mem_nhds (hz1.and hB)
    have hCs := connectedComponentIn_subset {m : M | m ∈ V ∧ ∀ w i, ¬ (𝕋).satellite i → ‖pt 𝕋 w i m - pt 𝕋 w i y₀‖ ≤ B * r y₀ w i} (z : M)
    obtain ⟨x, hx1, hx2⟩ := Ar.exists_idx z.2
    obtain ⟨n, hn⟩ := ((hx1.mono_right nhdsWithin_le_nhds).eventually_mem hCn).exists
    obtain ⟨κ, hκ, hκ'⟩ := One.part_ge (B := L) hb hD hθ (lit8At z) N8 (ne_zero_of_frontier z.2) (hρ y) isPreconnected_connectedComponentIn (mem_of_mem_nhds hCn) hn (hx2 n)
    have key : ∀ w i, ¬ (𝕋).satellite i → r y w i ≤ 4 * B / κ * r y₀ w i := fun w i hi => by
      obtain ⟨h1, h2⟩ := hr y w i hi
      have h3 := hV2 w i hi z (mem_of_mem_nhds hz1)
      obtain ⟨m, hm, h4⟩ := hκ' w i hi (r y w i / 2) (by positivity) (h2.shift (by linarith))
      have h5 := (hCs hm).2 w i hi
      have h6 := (hCs (mem_of_mem_nhds hCn)).2 w i hi
      have h7 := norm_sub_le_norm_sub_add_norm_sub (pt 𝕋 w i m) (pt 𝕋 w i y₀) (pt 𝕋 w i z)
      rw [norm_sub_rev (pt 𝕋 w i y₀)] at h7
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      linarith
    refine ⟨4 * B / κ + B, ?_⟩
    filter_upwards [hV1] with m hm w i hi
    have h3 := hV2 w i hi z (mem_of_mem_nhds hz1)
    have h4 := hV2 w i hi m hm
    have h5 := (hCs (mem_of_mem_nhds hCn)).2 w i hi
    have h6 := key w i hi
    have h7 := norm_sub_le_norm_sub_add_norm_sub (pt 𝕋 w i m) (pt 𝕋 w i y) (pt 𝕋 w i y₀)
    have h8 := norm_sub_le_norm_sub_add_norm_sub (pt 𝕋 w i y) (pt 𝕋 w i z) (pt 𝕋 w i y₀)
    rw [norm_sub_rev (pt 𝕋 w i y) (pt 𝕋 w i z)] at h8
    linarith
  have hZu : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨y₀, hy₀⟩
  choose B hB using fun z : FM => (hZu ▸ mem_univ z : z ∈ Z)
  obtain ⟨t, ht⟩ := (isCompact_univ (X := FM)).elim_nhds_subcover (fun z => {m : FM | ∀ w i, ¬ (𝕋).satellite i → ‖pt 𝕋 w i m - pt 𝕋 w i y₀‖ ≤ B z * r y₀ w i}) fun z _ => (continuous_subtype_val.tendsto z).eventually (hB z)
  obtain ⟨B₀, hB0, hB₀⟩ : ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ z ∈ t, B z ≤ B₀ := by
    have h1 : ∀ᶠ e : ℝ in atTop, ∀ z ∈ t, B z ≤ e := (Filter.eventually_all_finset t).2 fun z _ => eventually_ge_atTop _
    obtain ⟨e, h2, h3⟩ := (h1.and (eventually_gt_atTop 0)).exists
    exact ⟨e, h3, h2⟩
  obtain ⟨V, hV1, hV2⟩ := hV y₀ 2 one_le_two
  refine ⟨ρ y₀, hρ y₀, 1 / (4 * B₀), by positivity, V, hV1, fun w i hi y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hr y₀ w i hi
  have h3 : diam ((𝕋).copy (w ++ [i])) ≤ 2 * (B₀ * r y₀ w i) := by
    have hfar : ∀ m : M, dist ((𝕋).comp (w ++ [i]) m : ℂ) (pt 𝕋 w i y₀) ≤ B₀ * r y₀ w i := far_bd (w ++ [i]) fun m => by
      obtain ⟨z, hz, hm⟩ := mem_iUnion₂.1 (ht.2 (mem_univ m))
      rw [dist_eq_norm]
      exact (hm w i hi).trans (mul_le_mul_of_nonneg_right (hB₀ z hz) h1.le)
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
    have := dist_triangle_right ((𝕋).comp (w ++ [i]) m : ℂ) ((𝕋).comp (w ++ [i]) m') (pt 𝕋 w i y₀)
    rw [Subtype.dist_eq]
    linarith [hfar m, hfar m']
  have h4 : 1 / (4 * B₀) * diam ((𝕋).copy (w ++ [i])) ≤ r y₀ w i / 2 := by
    calc 1 / (4 * B₀) * diam ((𝕋).copy (w ++ [i])) ≤ 1 / (4 * B₀) * (2 * (B₀ * r y₀ w i)) := by gcongr
      _ = r y₀ w i / 2 := by field_simp; norm_num
  exact h2.shift (by linarith [hV2 w i hi y hy])

/-- **Parameter disks of definite size at all primitive copies**, with constants that do not depend on the copy, on its period, or on the point. -/
theorem disk_size : ∃ L : ℝ, ∃ ρ > 0, ∃ κ > 0, ∀ w i, ¬ (𝕋).satellite i → ∀ y : M, (y : ℂ) ∈ frontier M → One.Nor (per 𝕋 w i) (pt 𝕋 w i y) (κ * diam ((𝕋).copy (w ++ [i]))) ρ L := by
  obtain ⟨L, H⟩ := size_at
  choose ρ hρ κ hκ V hV h using H
  obtain ⟨t, ht⟩ := (isCompact_univ (X := FM)).elim_nhds_subcover (fun z => {m : FM | (m : M) ∈ V z}) fun z _ => (continuous_subtype_val.tendsto z).eventually (hV z)
  obtain ⟨e, he, h1⟩ : ∃ e > 0, ∀ z ∈ t, e ≤ ρ z ∧ e ≤ κ z := by
    have : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ z ∈ t, e ≤ ρ z ∧ e ≤ κ z := (Filter.eventually_all_finset t).2 fun z _ =>
      nhdsWithin_le_nhds (inter_mem (Iic_mem_nhds (hρ z)) (Iic_mem_nhds (hκ z)))
    obtain ⟨e, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨e, h2, h1⟩
  refine ⟨L, e, he, e, he, fun w i hi y hy => ?_⟩
  obtain ⟨z, hz, hm⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (⟨y, hy⟩ : FM)))
  exact (h z w i hi y hm).mono (mul_le_mul_of_nonneg_right (h1 z hz).2 diam_nonneg) (h1 z hz).1 le_rfl

/-- **One parameter for each class on a disk of definite size.** The disk around a point `x` of a primitive copy, of radius `κ` times the diameter of the copy: the returns have
quadratic-like restrictions with one target, that of `R_x` has the class of `x`, and the class of the restriction determines the parameter. -/
theorem disk_isol : ∃ κ > 0, ∀ w i, ¬ (𝕋).satellite i → ∀ y : M, (y : ℂ) ∈ frontier M → One.Isol 𝕋 w i y (ball (pt 𝕋 w i y) (κ * diam ((𝕋).copy (w ++ [i])))) := by
  obtain ⟨L, ρ, hρ, κ, hκ, H⟩ := disk_size
  obtain ⟨η, hη, h⟩ := prim_isol hρ
  set t := min 1 (η / (2 * |L| + 1)) with ht
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  refine ⟨t * κ, by positivity, fun w i hi y hy => ?_⟩
  have hd : 0 < κ * diam ((𝕋).copy (w ++ [i])) := mul_pos hκ (Ar.copy_pos _)
  have hN := H w i hi y hy
  have hd' : diam ((𝕋).copy (w ++ [i])) ≠ 0 := (Ar.copy_pos _).ne'
  rw [mul_assoc]
  refine h w i hi y hy _ (convex_ball _ _).isPreconnected (mem_ball_self (by positivity)) fun c hc z hz => ?_
  refine (One.ret_lip (B := |L|) hd (fun c hc => (hN c hc).1) (fun c hc => ((hN c hc).2 z hz).trans (le_abs_self L)) (ball_subset_ball (mul_le_of_le_one_left hd.le (min_le_left _ _)) hc)).trans ?_
  have h1 := (mem_ball_iff_norm.1 hc).le
  calc 2 * |L| / (κ * diam ((𝕋).copy (w ++ [i]))) * ‖c - pt 𝕋 w i y‖ ≤ 2 * |L| / (κ * diam ((𝕋).copy (w ++ [i]))) * (t * (κ * diam ((𝕋).copy (w ++ [i])))) := by gcongr
    _ = 2 * |L| * t := by field_simp
    _ ≤ (2 * |L| + 1) * (η / (2 * |L| + 1)) := mul_le_mul (by linarith) (min_le_right _ _) ht0.le (by positivity)
    _ = η := by field_simp

end MLC.Ub

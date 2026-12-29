module

public import MLC.UdC
public import MLC.CpB
public import MLC.ArF
public import MLC.LzB

@[expose] public section

/-! # Parameter disks of definite size at primitive copies, III: the disks are as large as the copy

`notes-review/Unbounded-plan.md`, section 5, step 1.

* `sep_open`: a point of a compact set outside the component of another one can be separated from it by open sets;
* `Eqn.cls_lim`: the class of the restriction is continuous in the domain of an equation (from the trapping set only);
* `box_usc`: filled sets are upper semicontinuous in the compact space of pairs;
* `slice_cls`: along a connected part of a copy that stays in one chart, the return in the chart has the class of the point, if it has it at one point;
* `part_ge`: a part of a copy that is not one point is not small compared with a disk on which the returns are bounded;
* **`disk_size`**: the disks of `disk_at` have radius at least `κ` times the diameter of the copy, uniformly in all primitive copies and all classes in `∂M`. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.HC

/-! ## 1. Limits of classes in the domain of an equation -/

/-- **separation of components of a compact set** -/
lemma sep_open {Y : Set ℂ} (hY : IsCompact Y) {a x : ℂ} (ha : a ∈ Y) (hx : x ∈ Y) (h : x ∉ connectedComponentIn Y a) :
    ∃ O₁ O₂ : Set ℂ, IsOpen O₁ ∧ IsOpen O₂ ∧ Disjoint O₁ O₂ ∧ Y ⊆ O₁ ∪ O₂ ∧ a ∈ O₁ ∧ x ∈ O₂ := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  have h1 : (⟨x, hx⟩ : Y) ∉ connectedComponent (⟨a, ha⟩ : Y) := fun h' => h (by rw [connectedComponentIn_eq_image ha]; exact ⟨_, h', rfl⟩)
  rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at h1
  push Not at h1
  obtain ⟨⟨D, hD, haD⟩, hxD⟩ := h1
  have c1 : IsCompact (Subtype.val '' D : Set ℂ) := hD.isClosed.isCompact.image continuous_subtype_val
  have c2 : IsCompact (Subtype.val '' Dᶜ : Set ℂ) := hD.compl.isClosed.isCompact.image continuous_subtype_val
  obtain ⟨O₁, O₂, o1, o2, o3, o4, o5⟩ := SeparatedNhds.of_isCompact_isCompact c1 c2 (by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩; exact hv (Subtype.ext e ▸ hu))
  refine ⟨O₁, O₂, o1, o2, o5, fun z hz => ?_, o3 ⟨_, haD, rfl⟩, o4 ⟨_, hxD, rfl⟩⟩
  by_cases hzD : (⟨z, hz⟩ : Y) ∈ D
  · exact .inl (o3 ⟨_, hzD, rfl⟩)
  · exact .inr (o4 ⟨_, hzD, rfl⟩)

/-- a compact part of the source lies in a connected compact part that contains `0` -/
lemma QL.exhaust {g : ℂ → ℂ} {U' V : Set ℂ} (h : QL g U' V) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U') : ∃ C', IsCompact C' ∧ IsPreconnected C' ∧ C ⊆ C' ∧ C' ⊆ U' ∧ (0 : ℂ) ∈ C' := by
  obtain ⟨⟨ψ, -, hψ, -, -⟩, -⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := hψ.exists_inv
  have h1 : IsCompact (χ '' C) := hC.image_of_continuousOn (hχ.continuousOn.mono hCU)
  obtain ⟨r, hr0, hr1, hCr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ χ '' C ⊆ closedBall 0 r := by
    rcases (χ '' C).eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, le_rfl, one_pos, by rw [h0]; exact empty_subset _⟩
    · obtain ⟨t, ht, hmax⟩ := h1.exists_isMaxOn h0 continuous_norm.continuousOn
      obtain ⟨z, hz, rfl⟩ := ht
      exact ⟨‖χ z‖, norm_nonneg _, mem_ball_zero_iff.1 (hm (hCU hz)), fun s hs => mem_closedBall_zero_iff.2 (hmax hs)⟩
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  refine ⟨ψ '' closedBall 0 r, (isCompact_closedBall _ _).image_of_continuousOn (hψ.diff.continuousOn.mono hsub),
    (convex_closedBall (0 : ℂ) r).isPreconnected.image _ (hψ.diff.continuousOn.mono hsub), fun z hz => ⟨χ z, hCr ⟨z, hz, rfl⟩, hr z (hCU hz)⟩, ?_, ⟨0, mem_closedBall_self hr0, hψ.zero⟩⟩
  rw [← hψ.image]; exact image_mono hsub

section
variable {y : ℂ} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

lemma Eqn.QU' (E : Eqn y U Q T W Ψ) : Q ⊆ U := subset_closure.trans E.subQ

/-- the critical point does not escape under a limit of maps under which it does not -/
lemma Eqn.zero_lim (E : Eqn y U Q T W Ψ) {h : ℕ → Tan U} {k : Tan U} (hh : ∀ n, h n ∈ W) (hl : Tendsto h atTop (𝓝 k))
    (hc : ∀ n, 0 ∈ Kf (fn (h n)) (cs (fn (h n)) U Q) ∧ IsConnected (Kf (fn (h n)) (cs (fn (h n)) U Q))) : 0 ∈ Kf (fn k) (cs (fn k) U Q) := by
  have hTU : T ⊆ U := E.subT.trans E.QU'
  have hKT : ∀ n, Kf (fn (h n)) (cs (fn (h n)) U Q) ⊆ T := fun n z hz => interior_subset (E.trap _ (hh n) (subset_closure (hz 0)))
  have horb : ∀ n j, (fn (h n))^[j] 0 ∈ Kf (fn (h n)) (cs (fn (h n)) U Q) := fun n j => by
    induction j with
    | zero => exact (hc n).1
    | succ j ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
  have key : ∀ j, (fn k)^[j] 0 ∈ T := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih => exact E.compT.isClosed.mem_of_tendsto (Lg.iter_lim E.openU hl 0 j fun i hi => hTU (ih i hi)) (.of_forall fun n => hKT n (horb n j))
  have hcont : ContinuousOn (fn k) T := (fn_diff k).1.continuousOn.mono hTU
  set Y : Set ℂ := T ∩ fn k ⁻¹' T with hY
  have hYc : IsCompact Y := E.compT.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed E.compT.isClosed E.compT.isClosed) inter_subset_left
  have hYk : ∀ j, (fn k)^[j] 0 ∈ Y := fun j => ⟨key j, by have := key (j + 1); rwa [Function.iterate_succ_apply'] at this⟩
  intro j
  have h1 : (fn k)^[j] 0 ∈ connectedComponentIn Y 0 := by
    by_contra hno
    obtain ⟨O₁, O₂, o1, o2, o3, o4, o5, o6⟩ := sep_open hYc (hYk 0) (hYk j) hno
    -- the filled sets are eventually in the two open sets
    have hev : ∀ᶠ n in atTop, Kf (fn (h n)) (cs (fn (h n)) U Q) ⊆ O₁ ∪ O₂ := by
      by_contra hcon
      obtain ⟨φ, hφ, hs⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
      choose z hz hzO using fun n => not_subset.1 (hs n)
      obtain ⟨z₀, hz₀, χ, hχ, hlim⟩ := E.compT.tendsto_subseq fun n => hKT _ (hz n)
      have h2 := Lg.eval_lim E.openU (hl.comp (hφ.comp hχ).tendsto_atTop) (hTU hz₀) hlim
      have h3 : fn k z₀ ∈ T := E.compT.isClosed.mem_of_tendsto h2 (.of_forall fun n => hKT _ (Kf_maps (hz (χ n))))
      obtain ⟨n, hn⟩ := (hlim.eventually_mem ((o1.union o2).mem_nhds (o4 ⟨hz₀, h3⟩))).exists
      exact hzO _ hn
    have h4 := (Lg.iter_lim E.openU hl 0 j fun i _ => hTU (key i)).eventually_mem (o2.mem_nhds o6)
    obtain ⟨n, n1, n2⟩ := (hev.and h4).exists
    obtain ⟨u, -, hu1, hu2⟩ := (hc n).2.isPreconnected O₁ O₂ o1 o2 n1 ⟨0, (hc n).1, o5⟩ ⟨_, horb n j, n2⟩
    exact disjoint_left.1 o3 hu1 hu2
  have h2 : Y ⊆ {z ∈ U | fn k z ∈ Q} := fun z hz => ⟨hTU hz.1, E.subT hz.2⟩
  exact connectedComponentIn_mono 0 h2 h1

/-- **the class of the restriction is continuous in the domain of an equation** -/
theorem Eqn.cls_lim (L : Lyu413) (E : Eqn y U Q T W Ψ) (h0U : (0 : ℂ) ∈ U) {h : ℕ → Tan U} {k : Tan U} (hh : ∀ n, h n ∈ W) (hk : k ∈ W) (hl : Tendsto h atTop (𝓝 k)) {x : ℕ → M} {x₀ : M} (hx : Tendsto x atTop (𝓝 x₀))
    (hc : ∀ n, Cls (x n) (fn (h n)) (cs (fn (h n)) U Q)) : Cls x₀ (fn k) (cs (fn k) U Q) := by
  have hcsU : ∀ k : Tan U, cs (fn k) U Q ⊆ U := fun k z hz => (cs_subset _ _ _ hz).1
  have hun : ∀ C ⊆ closure U, TendstoUniformlyOn (fun n => fn (h n)) (fn k) atTop C := fun C hC => by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hl ε hε] with n hn z hz
    rw [dist_comm, dist_eq_norm]
    exact (fn_sub_le _ _ (hC hz)).trans_lt (by rwa [← dist_eq_norm])
  refine L x x₀ (fun n => fn (h n)) (fn k) _ _ _ _ hx (fun n => E.ql _ (hh n)) (fun n => fn_nrm E.openU h0U _) hc (E.ql k hk) (fn_nrm E.openU h0U _) (E.zero_lim hh hl fun n => ⟨(hc n).1, (hc n).2.1⟩)
    fun C hC hCc => ⟨?_, hun C (hC.trans ((hcsU k).trans subset_closure))⟩
  obtain ⟨C', c1, c2, c3, c4, c5⟩ := (E.ql k hk).exhaust hCc hC
  have h1 : IsCompact (fn k '' C') := c1.image_of_continuousOn ((fn_diff k).1.continuousOn.mono (c4.trans (hcsU k)))
  obtain ⟨δ, hδ, h2⟩ := h1.exists_thickening_subset_open E.openQ (by rintro _ ⟨z, hz, rfl⟩; exact (cs_subset _ _ _ (c4 hz)).2)
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hun C' (c4.trans ((hcsU k).trans subset_closure))) δ hδ] with n hn
  refine c3.trans (c2.subset_connectedComponentIn c5 fun z hz => ⟨hcsU k (c4 hz), h2 (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, by rw [dist_comm]; exact hn z hz⟩)⟩)

end

/-- **the filled sets are upper semicontinuous in the space of pairs** -/
lemma box_usc {B δ θ : ℝ} (hδ : 0 < δ) (hθ : θ < 1) {S : ℕ → Co} {s : Co} (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hlim : Tendsto S atTop (𝓝 s)) {O : Set ℂ} (hO : IsOpen O) (hK : Kf (G s) (src s) ⊆ O) :
    ∀ᶠ n in atTop, Kf (G (S n)) (src (S n)) ⊆ O := by
  have hθ' : Real.sqrt θ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hθ
  -- non-escaping points are well inside the source
  have hin : ∀ n, ∀ z ∈ Kf (G (S n)) (src (S n)), ∃ t ∈ closedBall (0 : ℂ) (Real.sqrt θ), ev (S n).1 t = z := by
    intro n z hz
    obtain ⟨t, ht, rfl⟩ := Kf_subset hz
    have h1 := Kf_subset (Kf_maps hz)
    rw [G_ev (hS n) ht] at h1
    obtain ⟨u, hu, hue⟩ := src_subset (hS n) h1
    have hu' : ‖u‖ ≤ θ := mem_closedBall_zero_iff.1 hu
    have h2 : u = t ^ 2 := (hS n).2.2.2.2.2.1 (mem_ball_zero_iff.2 (hu'.trans_lt hθ)) (sq_mem_ball ht) hue
    refine ⟨t, mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le ?_), rfl⟩
    rw [← norm_pow, ← h2]; exact hu'
  -- limits of non-escaping points are in the source
  have hsrc : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (z : ℕ → ℂ) (z₀ : ℂ), (∀ n, z n ∈ Kf (G (S (φ n))) (src (S (φ n)))) → Tendsto z atTop (𝓝 z₀) → z₀ ∈ src s := fun φ hφ z z₀ hz hz₀ => by
    choose t ht hte using fun n => hin _ _ (hz n)
    obtain ⟨t₀, ht₀, χ, hχ, htl⟩ := (isCompact_closedBall (0 : ℂ) (Real.sqrt θ)).tendsto_subseq ht
    have ht1 : ‖t₀‖ < 1 := (mem_closedBall_zero_iff.1 ht₀).trans_lt hθ'
    have h3 : Tendsto (fun n => ev (S (φ (χ n))).1 (t (χ n))) atTop (𝓝 (ev s.1 t₀)) := by
      refine ev_tendsto (M := B) (Eventually.of_forall fun n m => ((hS _).1 m).1) (fun m => ?_) htl ht1
      have h4 : Continuous fun s : Co => s.1 m := (continuous_apply m).comp continuous_fst
      exact (h4.tendsto s).comp (hlim.comp (hφ.comp hχ).tendsto_atTop)
    rw [← tendsto_nhds_unique (h3.congr fun n => hte _) (hz₀.comp hχ.tendsto_atTop)]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 ht1)
  by_contra hcon
  obtain ⟨φ, hφ, hs'⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose z hz hzO using fun n => not_subset.1 (hs' n)
  choose t ht hte using fun n => hin _ _ (hz n)
  -- the points are bounded
  obtain ⟨t₀, ht₀, χ, hχ, htl⟩ := (isCompact_closedBall (0 : ℂ) (Real.sqrt θ)).tendsto_subseq ht
  have ht1 : ‖t₀‖ < 1 := (mem_closedBall_zero_iff.1 ht₀).trans_lt hθ'
  have h3 : Tendsto (fun n => z (χ n)) atTop (𝓝 (ev s.1 t₀)) := by
    have h5 : Tendsto (fun n => ev (S (φ (χ n))).1 (t (χ n))) atTop (𝓝 (ev s.1 t₀)) := by
      refine ev_tendsto (M := B) (Eventually.of_forall fun n m => ((hS _).1 m).1) (fun m => ?_) htl ht1
      have h4 : Continuous fun s : Co => s.1 m := (continuous_apply m).comp continuous_fst
      exact (h4.tendsto s).comp (hlim.comp (hφ.comp hχ).tendsto_atTop)
    exact h5.congr fun n => hte _
  set z₀ := ev s.1 t₀
  have hSl : Tendsto (fun n => S (φ (χ n))) atTop (𝓝[Box B δ θ] s) := tendsto_nhdsWithin_iff.2 ⟨hlim.comp (hφ.comp hχ).tendsto_atTop, Eventually.of_forall fun n => hS _⟩
  have horb : ∀ k, (G s)^[k] z₀ ∈ src s ∧ Tendsto (fun n => (G (S (φ (χ n))))^[k] (z (χ n))) atTop (𝓝 ((G s)^[k] z₀)) := fun k => by
    induction k with
    | zero => exact ⟨mem_image_of_mem _ (mem_ball_zero_iff.2 ht1), h3⟩
    | succ k ih =>
      have h1 : Tendsto (fun n => (G (S (φ (χ n))))^[k + 1] (z (χ n))) atTop (𝓝 ((G s)^[k + 1] z₀)) := by
        simp only [Function.iterate_succ_apply']
        exact tendsto_G_seq hδ hs hSl ih.1 ih.2
      refine ⟨hsrc (φ ∘ χ) (hφ.comp hχ) _ _ (fun n => ?_) h1, h1⟩
      have : ∀ m, (G (S (φ (χ n))))^[m] (z (χ n)) ∈ Kf (G (S (φ (χ n)))) (src (S (φ (χ n)))) := fun m => by
        induction m with
        | zero => exact hz _
        | succ m ih => rw [Function.iterate_succ_apply']; exact Kf_maps ih
      exact this _
  obtain ⟨n, hn⟩ := (h3.eventually_mem (hO.mem_nhds (hK fun k => (horb k).1))).exists
  exact hzO _ hn

/-- two quadratic-like restrictions of one return, with the critical point not escaping, have the same filled set -/
lemma ret_kf {p : ℕ} (hp : 1 ≤ p) {c : ℂ} (hA : A p c ≠ 0) {E V E' V' : Set ℂ} (h : QL (Ret p c) E V) (h' : QL (Ret p c) E' V') (h0 : 0 ∈ Kf (Ret p c) E) (hc : IsConnected (Kf (Ret p c) E))
    (h0' : 0 ∈ Kf (Ret p c) E') : Kf (Ret p c) E = Kf (Ret p c) E' := by
  have hfp : sc (A p c) (Ret p c) = (f c)^[p] := by
    funext z
    rw [sc, Ret_apply, mul_div_cancel_left₀ _ hA, inv_mul_cancel_left₀ hA]
  have q := h.sc hA; have q' := h'.sc hA
  rw [hfp] at q q'
  have e : Kf (f c)^[p] (pre (A p c) E) = pre (A p c) (Kf (Ret p c) E) := by rw [← hfp, Kf_sc hA]
  have e' : Kf (f c)^[p] (pre (A p c) E') = pre (A p c) (Kf (Ret p c) E') := by rw [← hfp, Kf_sc hA]
  have h1 := McL.mcM71 p c _ _ _ _ hp q q' (by rw [e]; simpa [pre] using h0) (by rw [e, pre_eq hA]; exact ((Homeomorph.mulLeft₀ _ hA).isConnected_preimage).2 hc) (by rw [e']; simpa [pre] using h0')
  rw [e, e'] at h1
  ext z
  have h2 := Set.ext_iff.1 h1 ((A p c)⁻¹ * z)
  simpa only [pre, mem_ofPred_eq, mul_inv_cancel_left₀ hA] using h2

end MLC.HC

namespace MLC.HC.One

variable {T : TuningData} {b D θ L : ℝ} {y : M}

/-! ## 2. One chart along a connected part of a copy -/

lemma pt_cont (w : List T.P) (i : T.P) : Continuous fun y : M => pt T w i y := continuous_subtype_val.comp (T.continuous_comp _)

/-- in a chart, a return whose critical point does not escape has the filled set of any pair for the same return with the class of the point -/
lemma chart_kf (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {p : ℕ} (hp1 : 1 ≤ p) {a c : ℂ} (hc : c ∈ OO X L p a) (h0 : 0 ∈ Kf (fn (hR p X.U c)) (cs (fn (hR p X.U c)) X.U X.Q))
    {s : Co} (hs : s ∈ BoxD b D θ) {m : M} (hsc : Cls m (G s) (src s)) (hse : EqOn (G s) (Ret p c) (src s)) : Kf (fn (hR p X.U c)) (cs (fn (hR p X.U c)) X.U X.Q) = Kf (G s) (src s) := by
  have hcsU : cs (fn (hR p X.U c)) X.U X.Q ⊆ X.U := fun z hz => (cs_subset _ _ _ hz).1
  have heq : EqOn (fn (hR p X.U c)) (Ret p c) (cs (fn (hR p X.U c)) X.U X.Q) := fun z hz => fn_hR hp1 X.E.bdd hc.1 (subset_closure (hcsU hz))
  have hql := (X.E.ql _ (X.ballW (mem_closedBall_iff_norm.2 hc.2.2.1.le))).congr heq
  rw [Kf_congr heq] at h0 ⊢
  rw [Kf_congr hse]
  exact (ret_kf hp1 hc.1 ((ql_G hθ hs).congr hse) hql (Kf_congr hse ▸ hsc.1) (Kf_congr hse ▸ hsc.2.1) h0).symm

/-- in a chart, a return at a point of the copy has the class of the point as soon as its critical point does not escape -/
lemma chart_cls (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (A8 : Lit8At T y) (N8 : New8 T b D θ) (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {w : List T.P} {i : T.P} (hi : ¬ T.satellite i) {m : M}
    (hm : pt T w i m ∈ OO X L (per T w i) (cen T w i)) (h0 : 0 ∈ Kf (fn (hR (per T w i) X.U (pt T w i m))) (cs (fn (hR (per T w i) X.U (pt T w i m))) X.U X.Q)) :
    Cls m (fn (hR (per T w i) X.U (pt T w i m))) (cs (fn (hR (per T w i) X.U (pt T w i m))) X.U X.Q) := by
  have hp1 : 1 ≤ per T w i := by have := A8.three_le (w := w) hi; omega
  obtain ⟨s, hs, ⟨-, -, -, -, -, -, h5⟩, hcl⟩ := pair_a hb A8.period N8 (w := w) hi m
  have e2 := chart_kf hb hD hθ X hp1 hm h0 hs hcl h5
  refine hcl.transfer e2 (N := src s ∩ X.U) ((ql_G hθ hs).isOpen.inter X.E.openU) (subset_inter Kf_subset ?_) fun z hz => (h5 hz.1).trans (fn_hR hp1 X.E.bdd hm.1 (subset_closure hz.2)).symm
  rw [← e2]; exact Kf_subset.trans fun z hz => (cs_subset _ _ _ hz).1

/-- the points of the copy in a chart at which the return has their class form an open set, along sequences -/
lemma chart_open (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (A8 : Lit8At T y) (N8 : New8 T b D θ) (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {w : List T.P} {i : T.P} (hi : ¬ T.satellite i) {m : M}
    (hm : pt T w i m ∈ OO X L (per T w i) (cen T w i)) (hc : Cls m (fn (hR (per T w i) X.U (pt T w i m))) (cs (fn (hR (per T w i) X.U (pt T w i m))) X.U X.Q)) {u : ℕ → M} (hu : Tendsto u atTop (𝓝 m))
    (hum : ∀ n, pt T w i (u n) ∈ OO X L (per T w i) (cen T w i)) : ∃ n, Cls (u n) (fn (hR (per T w i) X.U (pt T w i (u n)))) (cs (fn (hR (per T w i) X.U (pt T w i (u n)))) X.U X.Q) := by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  have hp1 : 1 ≤ per T w i := by have := A8.three_le (w := w) hi; omega
  choose s hs hRep hcl using fun n => pair_a hb A8.period N8 (w := w) hi (u n)
  obtain ⟨s₀, hs₀, φ, hφ, hlim⟩ := (box_compact hδ hθ).tendsto_subseq hs
  have hcl₀ := limclass A8.lyu413 hδ hθ (fun n => hs (φ n)) hs₀ hlim (hu.comp hφ.tendsto_atTop) fun n => hcl (φ n)
  have hSl : Tendsto (s ∘ φ) atTop (𝓝[BoxD b D θ] s₀) := tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hs (φ n)⟩
  have he₀ : EqOn (G s₀) (Ret (per T w i) (pt T w i m)) (src s₀) := fun z hz => by
    have t1 : Tendsto (fun n => Ret (per T w i) (pt T w i (u (φ n))) z) atTop (𝓝 (Ret (per T w i) (pt T w i m) z)) :=
      (Ret_diff hm.1 z).continuousAt.tendsto.comp (((pt_cont w i).tendsto _).comp (hu.comp hφ.tendsto_atTop))
    refine tendsto_nhds_unique (tendsto_G_seq hδ hs₀ hSl hz tendsto_const_nhds) (t1.congr' ?_)
    filter_upwards [hSl.eventually (near_compact hδ hs₀ (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz) one_pos)] with n hn
    obtain ⟨-, -, -, -, -, -, h5⟩ := hRep (φ n)
    exact (h5 (hn.1 rfl)).symm
  have e1 := chart_kf hb hD hθ X hp1 hm hc.1 hs₀ hcl₀ he₀
  have hsub : Kf (G s₀) (src s₀) ⊆ X.Q := by
    rw [← e1]
    exact Kf_subset.trans (subset_closure.trans (((X.E.trap _ (X.ballW (mem_closedBall_iff_norm.2 hm.2.2.1.le))).trans interior_subset).trans X.E.subT))
  obtain ⟨n, hn⟩ := (box_usc hδ hθ (fun n => hs (φ n)) hs₀ hlim X.E.openQ hsub).exists
  refine ⟨φ n, chart_cls hb hD hθ A8 N8 X hi (hum _) ?_⟩
  obtain ⟨-, -, -, -, -, -, h5⟩ := hRep (φ n)
  have hcn := hcl (φ n)
  replace hn : Kf (G (s (φ n))) (src (s (φ n))) ⊆ X.Q := hn
  have hKe : ∀ z ∈ Kf (G (s (φ n))) (src (s (φ n))), G (s (φ n)) z = fn (hR (per T w i) X.U (pt T w i (u (φ n)))) z := fun z hz => (h5 (Kf_subset hz)).trans (fn_hR hp1 X.E.bdd (hum _).1 (subset_closure (X.E.QU' (hn hz)))).symm
  have hK1 := hcn.2.1.isPreconnected.subset_connectedComponentIn (F := {z ∈ X.U | fn (hR (per T w i) X.U (pt T w i (u (φ n)))) z ∈ X.Q}) hcn.1 fun z hz => ⟨X.E.QU' (hn hz), by rw [← hKe z hz]; exact hn (Kf_maps hz)⟩
  have hK2 : ∀ j, (fn (hR (per T w i) X.U (pt T w i (u (φ n)))))^[j] 0 ∈ Kf (G (s (φ n))) (src (s (φ n))) := fun j => by
    induction j with
    | zero => exact hcn.1
    | succ j ih => rw [Function.iterate_succ_apply', ← hKe _ ih]; exact Kf_maps ih
  exact fun j => hK1 (hK2 j)

/-- **the class of the return in a chart, along a connected part of the copy** -/
theorem slice_cls (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (A8 : Lit8At T y) (N8 : New8 T b D θ) (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {w : List T.P} {i : T.P} (hi : ¬ T.satellite i) {C : Set M}
    (hC : IsPreconnected C) (hCO : ∀ m ∈ C, pt T w i m ∈ OO X L (per T w i) (cen T w i)) {z : M} (hz : z ∈ C)
    (hc : Cls z (fn (hR (per T w i) X.U (pt T w i z))) (cs (fn (hR (per T w i) X.U (pt T w i z))) X.U X.Q)) :
    ∀ m ∈ C, Cls m (fn (hR (per T w i) X.U (pt T w i m))) (cs (fn (hR (per T w i) X.U (pt T w i m))) X.U X.Q) := by
  have hW : ∀ m ∈ C, hR (per T w i) X.U (pt T w i m) ∈ X.W := fun m hm => X.ballW (mem_closedBall_iff_norm.2 (hCO m hm).2.2.1.le)
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC
  set Z : Set C := {m | Cls m (fn (hR (per T w i) X.U (pt T w i m))) (cs (fn (hR (per T w i) X.U (pt T w i m))) X.U X.Q)} with hZ
  have h1 : IsClosed Z := IsSeqClosed.isClosed fun u m hu hum => by
    have hum' : Tendsto (fun n => (u n : M)) atTop (𝓝 (m : M)) := (continuous_subtype_val.tendsto _).comp hum
    have hl : Tendsto (fun n => hR (per T w i) X.U (pt T w i (u n))) atTop (𝓝 (hR (per T w i) X.U (pt T w i m))) :=
      (hR_diff (per T w i) X.U (hCO m m.2).1).continuousAt.tendsto.comp (((pt_cont w i).tendsto _).comp hum')
    exact X.E.cls_lim A8.lyu413 X.zeroU (fun n => hW _ (u n).2) (hW _ m.2) hl hum' hu
  have h2 : IsClosed Zᶜ := IsSeqClosed.isClosed fun u m hu hum hmZ => by
    obtain ⟨n, hn⟩ := chart_open hb hD hθ A8 N8 X hi (hCO m m.2) hmZ ((continuous_subtype_val.tendsto _).comp hum) fun n => hCO _ (u n).2
    exact hu n hn
  have h3 : Z = univ := IsClopen.eq_univ ⟨h1, isClosed_compl_iff.1 h2⟩ ⟨⟨z, hz⟩, hc⟩
  exact fun m hm => (h3 ▸ mem_univ (⟨m, hm⟩ : C) : (⟨m, hm⟩ : C) ∈ Z)

/-! ## 3. A part of a copy is not small compared with a disk on which the returns are bounded -/

/-- the returns move slowly in a disk on which they are bounded -/
lemma ret_lip {p : ℕ} {x c z : ℂ} {r B : ℝ} (hr : 0 < r) (hA : ∀ c ∈ ball x r, A p c ≠ 0) (hB : ∀ c ∈ ball x r, ‖Ret p c z‖ ≤ B) (hc : c ∈ ball x r) : ‖Ret p c z - Ret p x z‖ ≤ 2 * B / r * ‖c - x‖ := by
  have h1 : DifferentiableOn ℂ (fun c => Ret p c z) (ball x r) := fun c hc => (Ret_diff (hA c hc) z).differentiableWithinAt
  have h2 : MapsTo (fun c => Ret p c z) (ball x r) (closedBall (Ret p x z) (2 * B)) := fun c hc => by
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by have := hB c hc; have := hB x (mem_ball_self hr); linarith)
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball h1 h2 hc
  rwa [dist_eq_norm, dist_eq_norm] at this

theorem part_ge (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (A8 : Lit8At T y) (N8 : New8 T b D θ) (hy : (y : ℂ) ≠ 0) {ρ B : ℝ} (hρ : 0 < ρ) {C : Set M} (hC : IsPreconnected C) (hyC : y ∈ C) {y' : M} (hy' : y' ∈ C) (hne : y' ≠ y) :
    ∃ κ > 0, ∀ w i, ¬ T.satellite i → ∀ r > 0, Nor (per T w i) (pt T w i y) r ρ B → ∃ m ∈ C, κ * r ≤ ‖pt T w i m - pt T w i y‖ := by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  set L := 2 * (D ^ 2 / b ^ 2) + 1 with hLd
  have hL : 2 * (D ^ 2 / b ^ 2) < L := by linarith
  have hL0 : 0 < L := by positivity
  by_contra hcon
  push Not at hcon
  choose w i hi r hr hN hsm using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨a, X, m, ε, hε, hbd, hclose, hcov⟩ := family hb hD hθ hL A8 N8 hy
  choose S hS hRep hcls using fun n => pair_a hb A8.period N8 (w := w n) (hi n) y
  obtain ⟨s, hs, φ, hφ, hlim⟩ := (box_compact hδ hθ).tendsto_subseq hS
  have hs' := limclass A8.lyu413 hδ hθ (fun n => hS (φ n)) hs hlim tendsto_const_nhds fun n => hcls (φ n)
  obtain ⟨l, hl1, hl2⟩ := hcov s hs hs'
  have hp1 : ∀ n, 1 ≤ per T (w n) (i n) := fun n => by have := A8.three_le (w := w n) (hi n); omega
  obtain ⟨g, hg1, -, hg3, h9⟩ := catch_limit hb hD hθ hL (X l) (hε l).2
    (p := fun n => per T (w (φ n)) (i (φ n))) (fun n => hp1 _)
    (c := fun n => pt T (w (φ n)) (i (φ n)) y) (a := fun n => cen T (w (φ n)) (i (φ n)))
    (fun n => (mem_closedBall_zero_iff.1 (M_subset (T.comp _ y).2)).trans_lt (by norm_num))
    (fun n => hS (φ n)) hs hlim (fun n => hRep (φ n)) hl1 (half_lt_self (hε l).1) hl2 (half_pos (hε l).1).le
  have hsl : Tendsto (S ∘ φ) atTop (𝓝[BoxD b D θ] s) := tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hS (φ n)⟩
  have h10 := hsl.eventually (near_compact hδ hs (X l).compUp hl1 one_pos)
  -- the size of the disk that stays in the chart
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ∑ k : Fin (m l), (2 * ((m l : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 ≤ 1 / 2 := by
    have h1 : Continuous fun η : ℝ => ∑ k : Fin (m l), (2 * ((m l : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h2
    obtain ⟨η, h3, h4⟩ := (((h2.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨η, h4, h3⟩
  set κ := min 1 (η / (2 * |B| + 1)) with hκ
  have hκ0 : 0 < κ := lt_min one_pos (by positivity)
  have hlarge : ∀ᶠ n in atTop, 1 / ((φ n : ℝ) + 1) < κ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop |>.eventually_lt_const hκ0
  obtain ⟨N, hN'⟩ := eventually_atTop.1 (h9.and (h10.and hlarge))
  -- the two maps in the slice
  have key : ∀ n ≥ N, pt T (w (φ n)) (i (φ n)) y ∈ OO (X l) L (per T (w (φ n)) (i (φ n))) (cen T (w (φ n)) (i (φ n))) ∧ pt T (w (φ n)) (i (φ n)) y' ∈ OO (X l) L (per T (w (φ n)) (i (φ n))) (cen T (w (φ n)) (i (φ n))) ∧
      Cls y (fn (hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) y))) (cs (fn (hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) y))) (X l).U (X l).Q) ∧
      Cls y' (fn (hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) y'))) (cs (fn (hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) y'))) (X l).U (X l).Q) ∧
      ‖hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) y') - hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) y)‖ ≤ L / κ * (1 / ((φ n : ℝ) + 1)) := fun n hn => by
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hN' n hn
    set w₁ := w (φ n); set i₁ := i (φ n); set p := per T w₁ i₁ with hp; set x := pt T w₁ i₁ y with hx
    have hi₁ : ¬ T.satellite i₁ := hi (φ n)
    have hr₁ : 0 < r (φ n) := hr (φ n)
    have hκr : 0 < κ * r (φ n) := by positivity
    have hsubr : ball x (κ * r (φ n)) ⊆ ball x (r (φ n)) := ball_subset_ball (mul_le_of_le_one_left hr₁.le (min_le_left _ _))
    have hx1 := hclose l _ k2
    have hA0 : A p x ≠ 0 := k1.1
    simp only [show ∀ k, tc (hR p (X l).U x) k = rc p k x from tc_hR (hp1 _) (X l).E.openU (X l).E.bdd (X l).zeroU hA0] at hx1
    have hst : ball x (κ * r (φ n)) ⊆ OO (X l) L p (cen T w₁ i₁) := by
      refine stay_chart (X l) hρ hη0.le hη (A8.three_le (w := w₁) hi₁) (hbd l w₁ i₁ hi₁) k1 hx1 (convex_ball _ _).isPreconnected (mem_ball_self hκr) fun c hc z hz => ?_
      refine (ret_lip (B := |B|) hr₁ (fun c hc => (hN (φ n) c hc).1) (fun c hc => ((hN (φ n) c hc).2 z hz).trans (le_abs_self B)) (hsubr hc)).trans ?_
      have h1 : ‖c - x‖ ≤ κ * r (φ n) := (mem_ball_iff_norm.1 hc).le
      calc 2 * |B| / r (φ n) * ‖c - x‖ ≤ 2 * |B| / r (φ n) * (κ * r (φ n)) := by gcongr
        _ = 2 * |B| * κ := by field_simp
        _ ≤ (2 * |B| + 1) * (η / (2 * |B| + 1)) := mul_le_mul (by linarith) (min_le_right _ _) hκ0.le (by positivity)
        _ = η := by field_simp
    have hCb : ∀ m ∈ C, pt T w₁ i₁ m ∈ ball x (κ * r (φ n)) := fun m hm => by
      rw [mem_ball_iff_norm]
      exact (hsm (φ n) m hm).trans (by gcongr)
    -- the class at `y`, as in `near_chart`
    have hc1 : Cls y (fn (hR p (X l).U x)) (cs (fn (hR p (X l).U x)) (X l).U (X l).Q) := by
      have hW := weak_of_closure (X l) (A8.three_le (w := w₁) hi₁) (subset_closure k1)
      have hsub : (X l).U ⊆ src (S (φ n)) := (X l).UUp'.trans k3.1
      obtain ⟨-, -, -, -, hA, -, h5⟩ := hRep (φ n)
      have he : EqOn (fn (hR p (X l).U x)) (G (S (φ n))) (X l).U := fun z hz => by
        rw [fn_hR (hp1 _) (X l).E.bdd hA (subset_closure hz), h5 (hsub hz)]
      have hKe := (X l).E.Kf_eq A8.mcm511 ((X l).ballW (mem_closedBall_iff_norm.2 hW.near)) (ql_G hθ (hS (φ n))) hsub he
      have hcU : cs (fn (hR p (X l).U x)) (X l).U (X l).Q ⊆ (X l).U := fun z hz => (cs_subset _ _ _ hz).1
      exact (hcls (φ n)).transfer hKe (X l).E.openU (hKe ▸ Kf_subset.trans hcU) fun z hz => (he hz).symm
    have hcl := slice_cls (L := L) hb hD hθ A8 N8 (X l) hi₁ hC (fun m hm => hst (hCb m hm)) hyC hc1
    refine ⟨k1, hst (hCb _ hy'), hc1, hcl _ hy', ?_⟩
    refine tan_dist_le (by positivity) fun z hz => ?_
    have hA' : ∀ c ∈ ball x (κ * r (φ n)), A p c ≠ 0 := fun c hc => (hst hc).1
    rw [fn_hR (hp1 _) (X l).E.bdd (hA' _ (hCb _ hy')) hz, fn_hR (hp1 _) (X l).E.bdd (hA' _ (mem_ball_self hκr)) hz]
    refine (ret_lip (B := L / 2) hκr hA' (fun c hc => ((hst hc).2.2.2.1 z (subset_closure ((X l).UUp hz))).le) (hCb _ hy')).trans ?_
    have h1 := (hsm (φ n) y' hy').le
    calc 2 * (L / 2) / (κ * r (φ n)) * ‖pt T w₁ i₁ y' - x‖ ≤ 2 * (L / 2) / (κ * r (φ n)) * (1 / ((φ n : ℝ) + 1) * r (φ n)) := by gcongr
      _ = L / κ * (1 / ((φ n : ℝ) + 1)) := by field_simp
  -- the limit has both classes
  have hsh := tendsto_add_atTop_nat N
  have l1 := hg3.comp hsh
  have l2 : Tendsto (fun n => hR (per T (w (φ (n + N))) (i (φ (n + N)))) (X l).U (pt T (w (φ (n + N))) (i (φ (n + N))) y')) atTop (𝓝 g) := by
    have h1 : Tendsto (fun n => L / κ * (1 / ((φ (n + N) : ℝ) + 1))) atTop (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hφ.tendsto_atTop.comp hsh)).const_mul (L / κ)
      rwa [mul_zero] at this
    have h2 := squeeze_zero_norm (fun n => (key (n + N) (Nat.le_add_left _ _)).2.2.2.2) h1
    simpa using h2.add l1
  have hgW : g ∈ (X l).W := (X l).ballW hg1
  have hWn : ∀ {c : ℂ} {p : ℕ} {a : ℂ}, c ∈ OO (X l) L p a → hR p (X l).U c ∈ (X l).W := fun h => (X l).ballW (mem_closedBall_iff_norm.2 h.2.2.1.le)
  have c1 := (X l).E.cls_lim A8.lyu413 (X l).zeroU (fun n => hWn (key (n + N) (Nat.le_add_left _ _)).1) hgW l1 (tendsto_const_nhds (x := y)) fun n => (key (n + N) (Nat.le_add_left _ _)).2.2.1
  have c2 := (X l).E.cls_lim A8.lyu413 (X l).zeroU (fun n => hWn (key (n + N) (Nat.le_add_left _ _)).2.1) hgW l2 (tendsto_const_nhds (x := y')) fun n => (key (n + N) (Nat.le_add_left _ _)).2.2.2.1
  exact hne (Str.strUnique _ _ _ _ _ ((X l).E.ql g hgW) c2 c1)

end MLC.HC.One

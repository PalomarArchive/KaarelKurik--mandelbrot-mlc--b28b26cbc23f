module

public import MLC.ArZW
public import MLC.MxTD
public import MLC.TnEA

@[expose] public section

/-! # Small copies of bounded type: words, centers, uniform smallness

* `ext_word`: a word with periods `≤ b` is the beginning of a sequence with periods `≤ b`;
* `copy_small`: long words with periods `≤ b` have small copies, uniformly; this is a compactness argument on top of `itin_eq`;
* `comp_center`: tuning maps send centers to centers;
* **`copy_far`: the distance from a point to a copy is maximal in the closure of the centers of the copy**, by invariance of domain. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-! ## 1. Words -/

lemma ext_word {w : List (𝕋).P} (hw : w ≠ []) (hb : ∀ i ∈ w, (𝕋).period i ≤ b) : ∃ l : ℕ → (𝕋).P, (∀ k, (𝕋).period (l k) ≤ b) ∧ (𝕋).pre l w.length = w := by
  refine ⟨fun k => w.getD k (w.head hw), fun k => ?_, List.ext_getElem (by simp) fun k h1 h2 => ?_⟩
  · rcases lt_or_ge k w.length with h | h
    · show (𝕋).period (w.getD k _) ≤ b
      rw [List.getD_eq_getElem _ _ h]; exact hb _ (List.getElem_mem h)
    · show (𝕋).period (w.getD k _) ≤ b
      rw [List.getD_eq_default _ _ h]; exact hb _ (List.head_mem hw)
  · simp [TuningData.pre, List.getElem?_eq_getElem h2]

/-- the beginnings of a sequence that begins with `w ++ v` -/
lemma pre_app {w v : List (𝕋).P} {l : ℕ → (𝕋).P} (h : (𝕋).pre l (w ++ v).length = w ++ v) : (𝕋).pre l w.length = w := by
  rw [List.length_append, (𝕋).pre_add] at h
  exact (List.append_inj h (by simp)).1

lemma pre_le {l : ℕ → (𝕋).P} {m n : ℕ} (h : m ≤ n) : (𝕋).copy ((𝕋).pre l n) ⊆ (𝕋).copy ((𝕋).pre l m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [(𝕋).pre_add]; exact (𝕋).copy_append_subset _ _

/-- **long words have small copies**, uniformly for periods `≤ b` -/
theorem copy_small (b : ℕ) {η : ℝ} (hη : 0 < η) : ∃ N, ∀ w : List (𝕋).P, (∀ i ∈ w, (𝕋).period i ≤ b) → N ≤ w.length → ∀ y ∈ (𝕋).copy w, ∀ y' ∈ (𝕋).copy w, dist y y' < η := by
  by_contra! hcon
  choose w hb hN y hy y' hy' hd using fun N => hcon (N + 1)
  have hne : ∀ k, w k ≠ [] := fun k h => by have := hN k; rw [h] at this; simp at this
  choose l hlb hlw using fun k => ext_word (hne k) (hb k)
  choose x hx _ using fun k => Mx.exists_feig (l k) (hlb k)
  obtain ⟨φ, x₀, ι, hφ, h1, -, -, h2⟩ := itin_cpt hx hlb
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨z, z'⟩, -, ψ, hψ, hl⟩ := (isCompact_univ (X := M × M)).tendsto_subseq (x := fun k => (y (φ k), y' (φ k))) fun _ => mem_univ _
  have hψt := hψ.tendsto_atTop
  have l1 : Tendsto (fun k => y (φ (ψ k))) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun k => y' (φ (ψ k))) atTop (𝓝 z') := (continuous_snd.tendsto _).comp hl
  have key : ∀ m, ∀ᶠ k in atTop, (𝕋).copy (w (φ (ψ k))) ⊆ (𝕋).copy ((𝕋).pre ι m) := fun m => by
    filter_upwards [hψt.eventually (h2 m), hψt.eventually_ge_atTop m] with k k1 k2
    have e : (𝕋).pre ι m = (𝕋).pre (l (φ (ψ k))) m := List.map_congr_left fun j hj => (k1 j (List.mem_range.1 hj)).symm
    have h3 : m ≤ (w (φ (ψ k))).length := by have := hN (φ (ψ k)); have := hφ.le_apply (x := ψ k); omega
    rw [e]
    calc (𝕋).copy (w (φ (ψ k))) = (𝕋).copy ((𝕋).pre (l (φ (ψ k))) (w (φ (ψ k))).length) := by rw [hlw]
      _ ⊆ _ := pre_le h3
  have hcl : ∀ m, IsClosed ((𝕋).copy ((𝕋).pre ι m)) := fun m => (isCompact_range ((𝕋).continuous_comp _)).isClosed
  have hz : (𝕋).Itin z ι := fun m => (hcl m).mem_of_tendsto l1 ((key m).mono fun k hk => hk (hy _))
  have hz' : (𝕋).Itin z' ι := fun m => (hcl m).mem_of_tendsto l2 ((key m).mono fun k hk => hk (hy' _))
  have h3 := l1.dist l2
  rw [itin_eq hz hz', dist_self] at h3
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds hη)).exists
  exact absurd (hd (φ (ψ k))) (not_le.2 hk)

/-! ## 2. Centers -/

lemma center_off {c : ℂ} {q : ℕ} (hq : 0 < q) (h : (f c)^[q] 0 = 0) : c ∈ interior M := by
  refine Hyp.att_int ⟨q, hq, 0, h, ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have h1 : HasDerivAt (f c) 0 0 := by simpa using hasDerivAt_f' c 0
  have h2 : HasDerivAt (f c)^[q] (deriv (f c)^[q] (f c 0)) (f c 0) := ((Pseudo.f_iter_diff c q) _).hasDerivAt
  have h3 := (h2.comp (0 : ℂ) h1).deriv
  rw [← iterate_succ] at h3
  rw [h3]; simp

/-- **tuning maps send centers to centers** -/
theorem comp_center (v : List (𝕋).P) {y : M} {q : ℕ} (hq : 0 < q) (h : (f (y : ℂ))^[q] 0 = 0) : ∃ n, 0 < n ∧ (f ((𝕋).comp v y : M))^[n] 0 = 0 := by
  rcases List.eq_nil_or_concat v with rfl | ⟨w, i, rfl⟩
  · exact ⟨q, hq, h⟩
  rw [List.concat_eq_append]
  obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  have hyq : y ≠ Tun.q4 := by
    rintro rfl
    exact TnE.quart (center_off hq h)
  obtain ⟨U, V, hQ, hc⟩ := T.cls y (.inl hyq)
  refine ⟨_, Nat.mul_pos (Tn.npos P) hq, ?_⟩
  rw [iterate_mul]
  exact cls_per hQ hc h

/-! ## 3. The farthest point of a copy -/

/-- **a bound for the distance from `a` to the centers of a copy is a bound for the whole copy** -/
theorem copy_far (w : List (𝕋).P) {a : ℂ} {ρ : ℝ} (h : ∀ y : M, (∃ q, 0 < q ∧ (f (y : ℂ))^[q] 0 = 0) → dist ((𝕋).comp w y : ℂ) a ≤ ρ) (y : M) : dist ((𝕋).comp w y : ℂ) a ≤ ρ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : Continuous fun y : M => ((𝕋).comp w y : ℂ) := continuous_subtype_val.comp ((𝕋).continuous_comp w)
  have hcd : Continuous fun y : M => dist ((𝕋).comp w y : ℂ) a := hc.dist continuous_const
  obtain ⟨m, -, hm⟩ := (isCompact_univ (X := M)).exists_isMaxOn ⟨y, mem_univ _⟩ hcd.continuousOn
  refine (hm (mem_univ y)).trans ?_
  by_cases hfr : (m : ℂ) ∈ frontier M
  · obtain ⟨z, q, h1, h2⟩ := centers hfr
    exact le_of_tendsto ((hcd.tendsto m).comp h1) (.of_forall fun j => h _ ⟨q j, (h2 j).1, (h2 j).2.1⟩)
  exfalso
  have hmi : (m : ℂ) ∈ interior M := by_contra fun h => hfr ⟨subset_closure m.2, h⟩
  classical
  set H : ℂ → ℂ := fun z => if hz : z ∈ M then ((𝕋).comp w ⟨z, hz⟩ : ℂ) else 0
  have hH : ∀ z (hz : z ∈ M), H z = ((𝕋).comp w ⟨z, hz⟩ : ℂ) := fun z hz => dif_pos hz
  have h1 : ContinuousOn H (interior M) := by
    refine ContinuousOn.mono ?_ interior_subset
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr fun z => (hH z.1 z.2).symm
  have h2 : InjOn H (interior M) := fun z hz z' hz' e => by
    rw [hH z (interior_subset hz), hH z' (interior_subset hz')] at e
    exact congrArg Subtype.val ((𝕋).comp_injective w (Subtype.ext e))
  have h3 := img_op h1 h2 subset_rfl isOpen_interior
  set c : ℂ := ((𝕋).comp w m : ℂ) with hcdef
  have h4 : H '' interior M ⊆ closedBall a (dist c a) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hH z (interior_subset hz)]; exact hm (mem_univ _)
  have h5 : c ∈ interior (closedBall a (dist c a)) := interior_maximal h4 h3 ⟨m, hmi, hH _ m.2⟩
  by_cases h0 : dist c a = 0
  · rw [h0, closedBall_zero, interior_singleton] at h5; exact h5
  · rw [interior_closedBall _ h0] at h5; exact lt_irrefl _ (mem_ball.1 h5)

end MLC.Ar

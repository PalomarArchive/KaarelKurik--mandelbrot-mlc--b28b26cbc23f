module

public import MLC.MxI
public import MLC.MxK
public import MLC.SurfacePairB

@[expose] public section

/-! # From the height at a little Julia set to a quadratic-like restriction

Steps (c), (d) of L4, `notes-review/DL-ql-short.md`, 3.5.

`Rt`: a little Julia set `K₀` of period `m`, and an invariant compact set `L` (the bushes of the next level), of which the part `B` is in `K₀`. The ring is `V ∖ (K₀ ∪ L)`. It is not invariant under `f`, but `f^m` takes no point of its complement into it.

* `Rt.lift`: the inverse branch of `f^m` along the ring, of degree two at `K₀`;
* `Rt.funnels`, `Rt.exists_pull`: the hypotheses of `Funnel.lemma_6_4` for `F = f^m` and one set (`p = 1`);
* `ql_of_ring`: **a height `≥ ν` gives a quadratic-like restriction of `f^m` with a modulus that depends on `ν` only**. Other little Julia sets of the same bush may touch `K₀`. -/

open Set Filter Topology Metric Complex Function
open scoped Real

noncomputable section
namespace MLC.Mx
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts MLC.FunnelFacts MLC.HC

/-- the return data of a little Julia set `K₀ = f⁻¹(K₁)` -/
structure Rt (c : ℂ) (m : ℕ) (V L B K₀ K₁ : Set ℂ) : Prop where
  pos : 0 < m
  opn : IsOpen V
  bdd : Bornology.IsBounded V
  pull : ∀ z, f c z ∈ V → z ∈ V
  cptL : IsCompact L
  inv : ∀ z ∈ L, f c z ∈ L
  zero : (0 : ℂ) ∈ L
  opB : IsClosed (L \ B)
  BL : B ⊆ L
  BK : B ⊆ K₀
  invB : ∀ z ∈ L \ B, (f c)^[m] z ∈ L \ B
  cK : Pt.Cont K₀
  sub : K₀ ⊆ V
  zK : (0 : ℂ) ∈ K₀
  pre : K₀ = f c ⁻¹' K₁
  cyc : (f c)^[m] '' K₀ = K₀
  inj : ∀ i < m, InjOn (f c)^[i] K₁
  ne : ∀ i, 1 ≤ i → i < m → (0 : ℂ) ∉ (f c)^[i] '' K₀
  off : Disjoint K₀ (L \ B)

namespace Rt
variable {c : ℂ} {m : ℕ} {V L B K₀ K₁ : Set ℂ} (T : Rt c m V L B K₀ K₁)

/-- the ring at the image `i` -/
def Om' (c : ℂ) (V L K₀ : Set ℂ) (i : ℕ) : Set ℂ := V \ ((f c)^[i] '' K₀ ∪ L)

include T

lemma im1 : f c '' K₀ = K₁ := by
  rw [T.pre]; refine image_preimage_eq _ fun w => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w - c) two_pos
  exact ⟨z, by simp only [f]; rw [hz]; ring⟩

omit T in
lemma im_succ (i : ℕ) : f c '' ((f c)^[i] '' K₀) = (f c)^[i + 1] '' K₀ := by rw [← image_comp, ← iterate_succ']

lemma cL : c ∈ L := by have := T.inv 0 T.zero; simpa [f] using this

lemma back (i : ℕ) (u : ℂ) (h : f c u ∈ Om' c V L K₀ (i + 1)) : u ∈ Om' c V L K₀ i :=
  ⟨T.pull u h.1, fun h1 => h.2 (h1.imp (fun h2 => im_succ i ▸ mem_image_of_mem _ h2) fun h2 => T.inv u h2)⟩

lemma inj1 {i : ℕ} (h1 : 1 ≤ i) (h2 : i < m) : InjOn (f c) ((f c)^[i] '' K₀) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [iterate_succ, image_comp, T.im1]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
  rw [← iterate_succ_apply' (f c), ← iterate_succ_apply' (f c)] at e
  rw [T.inj (k + 1) h2 hx hy e]

lemma crit0 {ζ : ℂ} (hζ : ζ ∈ K₀) (h : (f c)^[m] ζ = (f c)^[m] 0) : ζ = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := T.pos; omega⟩
  rw [iterate_succ_apply, iterate_succ_apply] at h
  have h1 := T.inj k (by omega) (T.im1 ▸ mem_image_of_mem _ hζ) (T.im1 ▸ mem_image_of_mem _ T.zK) h
  simpa [f] using h1

variable {P : ℂ → ℂ} {H : ℝ} (A : AC K₀ (V \ (K₀ ∪ L)) P H)
include A

/-- the inverse branches along the images `1 ≤ i < m` -/
lemma lift1 : ∀ k i, 1 ≤ i → i + k = m → ∃ E, TM ((f c)^[i] '' K₀) (Om' c V L K₀ i) E H ∧ ∀ z ∈ S H, (f c)^[k] (E z) = P z := fun k => by
  induction k with
  | zero =>
    intro i _ hi
    obtain rfl : i = m := by omega
    refine ⟨P, ?_, fun z _ => rfl⟩
    rw [Om', T.cyc]; exact TM.of_AC A
  | succ k ih =>
    intro i h1 hi
    obtain ⟨E, e1, e2⟩ := ih (i + 1) (by omega) (by omega)
    have hc := fun i => (Pseudo.f_iter_diff c i).continuous
    obtain ⟨E', e3, e4⟩ := stepOne (AlignM.double_f c).toDouble e1 (K₁ := (f c)^[i] '' K₀) (Y := Om' c V L K₀ i) (T.cK.cpt.image (hc i)) (T.cK.cpt.image (hc _)).isClosed
      (fun u hu => im_succ i ▸ mem_image_of_mem _ hu) (fun y hy => by rw [← im_succ i] at hy; exact hy) (T.inj1 h1 (by omega)) (T.ne i h1 (by omega)) (T.back i) fun h => h.2 (.inr (T.inv 0 T.zero))
    exact ⟨E', e3, fun z hz => by rw [iterate_succ_apply, e4 z hz, e2 z hz]⟩

/-- **the inverse branch of `f^m`**, of degree two at `K₀` -/
theorem lift : ∃ E, TM K₀ (V \ (K₀ ∪ L)) E (H / 2) ∧ (∀ z ∈ S (H / 2), (f c)^[m] (E z) = P (2 * z)) ∧ DifferentiableOn ℂ E (S (H / 2)) := by
  have hm := T.pos
  obtain ⟨E₁, e1, e2⟩ := T.lift1 A (m - 1) 1 le_rfl (by omega)
  have d0 : Disjoint K₀ (V \ (K₀ ∪ L)) := disjoint_left.2 fun x hx h => h.2 (.inl hx)
  have hb : ∀ u, f c u ∈ Om' c V L K₀ 1 → u ∈ V \ (K₀ ∪ L) := fun u hu => by have := T.back 0 u hu; rwa [Om', iterate_zero, image_id] at this
  obtain ⟨E, e3, e4⟩ := stepTwo (AlignM.double_f c).toDouble e1 A d0 (disjoint_left.2 fun x hx h => h.2 (.inl hx)) (fun u hu => mem_image_of_mem _ hu)
    (fun u hu => by rw [iterate_one, T.im1] at hu; rw [T.pre]; exact hu) hb fun h => h.2 (.inr (T.inv 0 T.zero))
  have two : ∀ z ∈ S (H / 2), 2 * z ∈ S H := fun z hz => by
    have : (2 * z).im = 2 * z.im := by simp
    exact ⟨by rw [this]; linarith [hz.1], by rw [this]; linarith [hz.2]⟩
  have e5 : ∀ z ∈ S (H / 2), (f c)^[m] (E z) = P (2 * z) := fun z hz => by
    rw [← e2 _ (two z hz), ← e4 z hz, ← iterate_succ_apply]; congr 1; omega
  refine ⟨E, e3, e5, Surf.holo_of_comp (Ω' := univ) (isOpen_S _) isOpen_univ e3.cont (fun _ _ => mem_univ _) (Pseudo.f_iter_diff c m).differentiableOn (P := fun z => P (2 * z)) (A.diff.comp (by fun_prop) two) (fun z hz => ?_) e5⟩
  have h1 := ((A.diff.differentiableAt ((isOpen_S H).mem_nhds (two z hz))).hasDerivAt).comp z ((hasDerivAt_id z).const_mul 2)
  have h2 : deriv (fun z => P (2 * z)) z = deriv P (2 * z) * (2 * 1) := h1.deriv
  rw [h2]; exact mul_ne_zero (A.deriv_ne _ (two z hz)) (by norm_num)

/-! ## The hypotheses of `Funnel.lemma_6_4` -/

omit A in
lemma U_eq : (V \ (L \ B)) \ ⋃ j ∈ Iio 1, (fun _ : ℕ => K₀) j = V \ (K₀ ∪ L) := by
  ext x; simp only [Set.mem_sdiff, mem_iUnion, mem_Iio, mem_union, exists_prop]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : x ∉ K₀ := fun h => h3 ⟨0, one_pos, h⟩
    exact ⟨h1, fun h => h.elim h4 fun h5 => h2 ⟨h5, fun h6 => h4 (T.BK h6)⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h => h2 (.inr h.1)⟩, fun ⟨_, _, h⟩ => h2 (.inl h)⟩

omit A in
lemma pull_m (i : ℕ) (z : ℂ) (h : (f c)^[i] z ∈ V) : z ∈ V := by
  induction i generalizing z with
  | zero => exact h
  | succ i ih => exact T.pull z (ih _ (by rwa [iterate_succ_apply] at h))

theorem funnels : Funnels (f c)^[m] ((f c)^[m] ⁻¹' (V \ (L \ B))) (V \ (L \ B)) 1 (fun _ => K₀) (fun _ => H) (fun _ => P) := by
  have hc := (Pseudo.f_iter_diff c m).continuous
  have A' : AC K₀ ((V \ (L \ B)) \ ⋃ j ∈ Iio 1, (fun _ : ℕ => K₀) j) P H := by rw [T.U_eq]; exact A
  have hU := T.opn.sdiff T.opB
  have hd : Disjoint K₀ ((V \ (L \ B)) \ ⋃ j ∈ Iio 1, (fun _ : ℕ => K₀) j) := by rw [T.U_eq]; exact disjoint_left.2 fun x hx h => h.2 (.inl hx)
  have ho : IsOpen ((V \ (L \ B)) \ ⋃ j ∈ Iio 1, (fun _ : ℕ => K₀) j) := by rw [T.U_eq]; exact T.opn.sdiff (T.cK.cpt.union T.cptL).isClosed
  exact {
    p_pos := one_pos
    cont := hc.continuousOn
    sub := fun z hz => ⟨T.pull_m m z hz.1, fun h => hz.2 (T.invB z h)⟩
    dom := fun i _ z hz => by
      have h1 : (f c)^[m] z ∈ K₀ := T.cyc ▸ mem_image_of_mem _ hz
      exact ⟨T.sub h1, disjoint_left.1 T.off h1⟩
    step := fun _ _ => T.cyc
    cyc := rfl
    h_pos := fun _ _ => A.h_pos
    holo := fun _ _ => A.diff
    period := fun _ _ => A.period
    maps := fun _ _ => A'.maps
    cover := fun _ _ => A'.covering ho
    collar := fun _ _ => A'.collar T.cK.cpt T.cK.conn hd
    disj := fun i hi j hj hij => absurd (show i = j by omega) hij }

theorem exists_pull : ∃ J, Pull Rot (f c)^[m] ((f c)^[m] ⁻¹' (V \ (L \ B))) 1 (fun _ => H) (fun _ => P) 1 (fun _ z => z) (fun _ => J) (fun _ => H / 2) := by
  obtain ⟨E, e1, e2, e3⟩ := T.lift A
  have hh := A.h_pos
  have two : ∀ z ∈ S (H / 2), 2 * z ∈ S H := fun z hz => by
    have : (2 * z).im = 2 * z.im := by simp
    exact ⟨by rw [this]; linarith [hz.1], by rw [this]; linarith [hz.2]⟩
  obtain ⟨J, j1, j2⟩ := A.lift_LM (disjoint_left.2 fun x hx h => h.2 (.inl hx)) (half_pos hh) e1.cont e1.maps e1.period e1.low e1.inj e1.onto ⟨1, one_pos, e3.mono inter_subset_left⟩
  have d2 : ((deg 0 : ℕ) : ℝ) = 2 := by simp [deg]
  have d2' : ((deg 0 : ℕ) : ℂ) = 2 := by simp [deg]
  have hL : ∀ z ∈ S (H / 2), P (2 * z) ∈ V \ (L \ B) := fun z hz => ⟨(A.maps (two z hz)).1, fun h => (A.maps (two z hz)).2 (.inr h.1)⟩
  refine ⟨J, fun i hi => ?_, fun i hi => j1.toHol (holo_lift A e3 j1.cont j1.maps j2), fun i hi => j1.inj, fun i hi => j1.onto, fun i hi z hz l hl => ?_, fun i hi z hz => ?_⟩ <;> obtain rfl : i = 0 := by omega
  · exact ⟨by rw [d2], 0, by ext z; simp⟩
  · obtain rfl : l = 0 := by omega
    rw [d2] at hz
    rw [iterate_zero, id_eq, j2 z hz, mem_preimage, e2 z hz]; exact hL z hz
  · rw [d2] at hz
    rw [Nat.sub_zero, iterate_one, j2 z hz, e2 z hz, d2']

end Rt

/-- **a definite height gives a quadratic-like restriction with a definite modulus** -/
theorem ql_of_ring (ν : ℝ) (hν : 0 < ν) : ∃ μ > 0, ∀ {c : ℂ} {m : ℕ} {V L B K₀ K₁ : Set ℂ} {P : ℂ → ℂ} {H : ℝ}, Rt c m V L B K₀ K₁ → AC K₀ (V \ (K₀ ∪ L)) P H → ν ≤ H → QLIn c m μ V := by
  obtain ⟨s, hs, δ, δ0, -, κν, hκ, hR⟩ := lemma_6_4 qcFacts_rot hν
  refine ⟨δ / 2 / 2, by positivity, fun {c m V L B K₀ K₁ P H} T A hH => ?_⟩
  obtain ⟨J, hJ⟩ := T.exists_pull A
  have hF := T.funnels A
  have R := hR _ _ _ _ _ _ _ _ _ _ _ hF hJ le_rfl hκ.le (fun _ _ => hH) 0 T.zK
  have hcomp := component_eq qcFacts_rot hF hJ one_pos hs.1 (by linarith [hs.2]) (x := 0) T.zK
  rw [Nat.sub_zero] at hcomp
  set W := D K₀ P s with hW
  set W' := connectedComponentIn (pre (f c)^[m] ((f c)^[m] ⁻¹' (V \ (L \ B))) 1 W) 0 with hW'
  have hsub : W ⊆ V := by
    rintro x (h | ⟨z, hz, rfl⟩)
    · exact T.sub h
    · exact (A.maps (S_mono (by linarith [hs.2]) hz)).1
  have hb := T.bdd.subset hsub
  have hg := Pseudo.f_iter_diff c m
  have pr := R.proper
  rw [iterate_one] at pr
  have d2 : ((deg 0 : ℕ) : ℝ) = 2 := by simp [deg]
  have d2' : ((deg 0 : ℕ) : ℂ) = 2 := by simp [deg]
  have h0F : (f c)^[m] 0 ∈ K₀ := T.cyc ▸ mem_image_of_mem _ T.zK
  have hcr : ∀ ζ ∈ W', (f c)^[m] ζ = (f c)^[m] 0 → ζ = 0 := fun ζ hζ he => by
    rw [hcomp] at hζ
    rcases hζ with hζ | ⟨z, hz, rfl⟩
    · exact T.crit0 hζ he
    · exfalso
      rw [d2] at hz
      have z1 : z ∈ S (H / 2) := S_mono (by linarith [hs.2]) hz
      have h1 := hJ.cov 0 one_pos z (by rw [d2]; exact z1)
      rw [Nat.sub_zero, iterate_one, d2'] at h1
      have h2 : (f c)^[m] (cv (fun _ => P) (fun _ => J) (fun _ z => z) 0 z) = P (2 * z) := h1
      have : (2 * z).im = 2 * z.im := by simp
      have h3 := (A.maps (x := 2 * z) ⟨by rw [this]; linarith [z1.1], by rw [this]; linarith [z1.2]⟩).2
      exact h3 (.inl (by rw [← h2, he]; exact h0F))
  have hne : HC.A m c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2 fun j hj he => by
    obtain ⟨j1, j2⟩ := Finset.mem_Ico.1 hj
    exact T.ne j j1 j2 ⟨0, T.zK, he⟩)
  have hQ := Primitive.ql_of_proper Fbr.base.riemann R.disk' R.disk hb R.compact R.sub (R.core T.zK) hg.differentiableOn pr.image pr.proper hcr hne (iter_expand T.pos c)
  have h0K : (0 : ℂ) ∈ Kf (f c)^[m] W' := fun n => R.core (by
    induction n with
    | zero => exact T.zK
    | succ n ih => rw [iterate_succ_apply']; exact T.cyc ▸ mem_image_of_mem _ ih)
  have hKc : IsConnected (Kf (f c)^[m] W') := ⟨⟨0, h0K⟩, McL.QE.conn hQ hg.continuous (Pseudo.isOpenMap_iter c m) h0K⟩
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := jql_mod hQ hb (half_pos δ0) R.mod_ge
  exact ⟨X, Y, a1, by rwa [a2], by rwa [a2], a3, a4.trans hsub⟩

end MLC.Mx

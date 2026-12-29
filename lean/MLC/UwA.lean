module

public import MLC.UvD
public import MLC.LtB

@[expose] public section

/-! # Universality, V: families that contain each class once

A family `h x l` of maps of a slice: `l` runs through a domain `W` of the plane, `x` through a connected space (a deformation). It is holomorphic in `l`, all maps have a quadratic-like restriction over `Q`, and the parameters `l` of the maps with connected filled Julia set stay in a compact part of `W` (`DFam`).
* `iso`: the parameters `l` with a given class are isolated;
* `DFam.center`: if at one `x` the class of a center occurs for exactly one `l`, and the critical orbit closes there with a simple zero, then this holds at every `x` (a count of zeros that does not change with `x`; Hurwitz's theorem);
* `exists_ht`: the heights of the classes near a boundary point along a curve of a slice;
* **`DFam.one`: so at every `x` the class of each boundary point and of each center of `M` occurs for exactly one `l`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly

/-! ## 1. Parameters are isolated -/

/-- a relatively closed subset of a domain, given locally by one holomorphic equation, that stays in a compact part of the domain, is discrete -/
theorem iso {W K : Set ℂ} {P : ℂ → Prop} (hW : IsOpen W) (hWc : IsPreconnected W) (hK : IsCompact K) (hKW : K ⊆ W) (hPK : ∀ l ∈ W, P l → l ∈ K) (hcl : ∀ l ∈ W, (∃ᶠ s in 𝓝 l, P s) → P l)
    (hloc : ∀ l ∈ W, P l → ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ l ∧ ∀ᶠ s in 𝓝 l, (P s ↔ ψ s = 0)) {l : ℂ} (hl : l ∈ W) (h : P l) : ∀ᶠ s in 𝓝[≠] l, ¬ P s := by
  set A : Set ℂ := {s | ∀ᶠ t in 𝓝 s, P t} with hA
  have key : ∀ l ∈ W, P l → (∃ᶠ s in 𝓝[≠] l, P s) → l ∈ A := fun l hl h hf => by
    obtain ⟨ψ, h1, h2⟩ := hloc l hl h
    rcases h1.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
    · filter_upwards [h2, h3] with s a b using a.2 b
    · refine absurd hf (not_frequently.2 ?_)
      filter_upwards [h3, h2.filter_mono nhdsWithin_le_nhds] with s a b c using a (b.1 c)
  by_contra hcon
  have hlA : l ∈ A := key l hl h ((not_eventually.1 hcon).mono fun s hs => not_not.1 hs)
  have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun s hs => eventually_eventually_nhds.2 hs
  have hWA : W ⊆ A := by
    refine hWc.subset_of_closure_inter_subset hAo ⟨l, hl, hlA⟩ ?_
    rintro s ⟨hs, hsW⟩
    have hf : ∃ᶠ t in 𝓝 s, t ∈ A := mem_closure_iff_frequently.1 hs
    refine key s hsW (hcl s hsW (hf.mono fun t ht => ht.self_of_nhds)) fun hn => ?_
    have h4 : ∀ᶠ t in 𝓝 s, ∀ᶠ t' in 𝓝 t, t' ≠ s → ¬ P t' := eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 hn)
    obtain ⟨t, t1, t2⟩ := (hf.and_eventually h4).exists
    have h5 : ∀ᶠ t' in 𝓝[≠] t, t' = s ∧ t' ≠ t := by
      filter_upwards [(t1.and t2).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t' a b
      exact ⟨by by_contra hne; exact a.2 hne a.1, b⟩
    obtain ⟨t', a, b⟩ := h5.exists
    have h6 : ∀ᶠ u in 𝓝[≠] t, u ≠ t' := (((continuousAt_id (x := t)).eventually_ne (Ne.symm b)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨u, c, d⟩ := (h5.and h6).exists
    exact d (c.1.trans a.symm)
  have hWK : W = K := Subset.antisymm (fun s hs => hPK s hs (hWA hs).self_of_nhds) hKW
  have hcl : IsClopen W := ⟨hWK ▸ hK.isClosed, hW⟩
  rcases isClopen_iff.1 hcl with h0 | h0
  · rw [h0] at hl; exact hl
  · exact noncompact_univ ℂ (h0 ▸ hWK ▸ hK)

/-! ## 2. Deformations of families -/

variable {X : Type*} [TopologicalSpace X]

/-- **a deformation, with the parameter `x`, of a holomorphic family of maps, with the parameter `l ∈ W`** -/
structure DFam {U : Set ℂ} (Q W : Set ℂ) (h : X → ℂ → Tan U) : Prop where
  uo : IsOpen U
  sub : Q ⊆ U
  wo : IsOpen W
  wc : IsPreconnected W
  cont : ∀ x, ∀ l ∈ W, ContinuousAt (uncurry h) (x, l)
  diff : ∀ x, ∀ l ∈ W, DifferentiableAt ℂ (h x) l
  good : ∀ x, ∀ l ∈ W, ∃ T, IsCompact T ∧ T ⊆ Q ∧ ∀ᶠ k in 𝓝 (h x l), Good U Q T k
  prop : ∀ x₀, ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ᶠ x in 𝓝 x₀, ∀ l ∈ W, 0 ∈ Kf (fn (h x l)) (cs (fn (h x l)) U Q) → l ∈ K

variable {U Q W : Set ℂ} {h : X → ℂ → Tan U}

/-- the classes of the maps with parameters near a sequence -/
lemma DFam.lim (D : DFam Q W h) {x : ℕ → X} {l : ℕ → ℂ} {w : ℕ → M} {x₀ : X} {l₀ : ℂ} {w₀ : M} (hl₀ : l₀ ∈ W) (hx : Tendsto x atTop (𝓝 x₀)) (hl : Tendsto l atTop (𝓝 l₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (hc : ∀ n, mrk Q (h (x n)) (l n) (w n)) : mrk Q (h x₀) l₀ w₀ := by
  obtain ⟨T, t1, t2, t3⟩ := D.good x₀ l₀ hl₀
  have h1 : Tendsto (fun n => h (x n) (l n)) atTop (𝓝 (h x₀ l₀)) := (D.cont x₀ l₀ hl₀).tendsto.comp (hx.prodMk_nhds hl)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.eventually t3)
  have hs := tendsto_add_atTop_nat N
  exact Good.cls_lim D.uo D.sub t1 t2 t3.self_of_nhds (fun n => hN (n + N) (Nat.le_add_left _ _)) (h1.comp hs) (hw.comp hs) fun n => hc (n + N)

/-- compactness -/
lemma DFam.sub_lim (D : DFam Q W h) {x : ℕ → X} {l : ℕ → ℂ} {w : ℕ → M} {x₀ : X} {w₀ : M} (hx : Tendsto x atTop (𝓝 x₀)) (hlW : ∀ n, l n ∈ W) (hw : Tendsto w atTop (𝓝 w₀)) (hc : ∀ n, mrk Q (h (x n)) (l n) (w n)) :
    ∃ l₀ ∈ W, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (l ∘ φ) atTop (𝓝 l₀) ∧ mrk Q (h x₀) l₀ w₀ := by
  obtain ⟨K, k1, k2, k3⟩ := D.prop x₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually k3)
  obtain ⟨l₀, h1, φ, h2, h3⟩ := k1.tendsto_subseq fun n => hN (n + N) (Nat.le_add_left _ _) _ (hlW _) (hc (n + N)).1
  have hφ : StrictMono fun n => φ n + N := fun a b hab => Nat.add_lt_add_right (h2 hab) N
  exact ⟨l₀, k2 h1, _, hφ, h3, D.lim (k2 h1) (hx.comp hφ.tendsto_atTop) h3 (hw.comp hφ.tendsto_atTop) fun n => hc _⟩

/-- the critical orbit -/
def pos (h : X → ℂ → Tan U) (n : ℕ) (x : X) (l : ℂ) : ℂ := (fn (h x l))^[n] 0

/-- the local equation of the class of a center -/
lemma DFam.loc (D : DFam Q W h) {x₀ : X} {l₀ : ℂ} (hl₀ : l₀ ∈ W) {y : M} {n : ℕ} (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) (hc : mrk Q (h x₀) l₀ y) :
    ∀ᶠ p : X × ℂ in 𝓝 (x₀, l₀), p.2 ∈ W ∧ (mrk Q (h p.1) p.2 y ↔ pos h n p.1 p.2 = 0) ∧ DifferentiableAt ℂ (pos h n p.1) p.2 ∧ ContinuousAt (uncurry (pos h n)) p ∧ ‖pos h n p.1 p.2‖ ≤ 1 := by
  obtain ⟨T, t1, t2, t3⟩ := D.good x₀ l₀ hl₀
  have h1 := Good.local_eq D.uo D.sub t1 t2 t3 hc hn hy
  have h2 : AnalyticAt ℂ (fun k : Tan U => (fn k)^[n] 0) (h x₀ l₀) := psi_an D.uo _ _ n fun i _ => (cs_subset _ _ _ (hc.1 i)).1
  have h0 : (fn (h x₀ l₀))^[n] 0 = 0 := h1.self_of_nhds.1 hc
  have h3 : ∀ᶠ k in 𝓝 (h x₀ l₀), ‖(fn k)^[n] 0‖ < 1 := h2.continuousAt.norm.eventually_lt_const (by simp only [h0, norm_zero]; exact one_pos)
  have hW : ∀ᶠ p : X × ℂ in 𝓝 (x₀, l₀), p.2 ∈ W := (continuous_snd.tendsto (x₀, l₀)).eventually (D.wo.mem_nhds hl₀)
  filter_upwards [hW, (D.cont x₀ l₀ hl₀).eventually (h1.and (h2.eventually_analyticAt.and h3))] with p p0 ⟨p1, p2, p3⟩
  exact ⟨p0, p1, p2.differentiableAt.comp p.2 (D.diff p.1 p.2 p0), ContinuousAt.comp (f := uncurry h) (g := fun k : Tan U => (fn k)^[n] 0) p2.continuousAt (D.cont p.1 p.2 p0), p3.le⟩

/-- the class `y`, of a center of period `n`, occurs for one `l`, and with a simple zero -/
def Sg (Q W : Set ℂ) (h : X → ℂ → Tan U) (y : M) (n : ℕ) (x : X) : Prop := ∃ l ∈ W, mrk Q (h x) l y ∧ (∀ s ∈ W, mrk Q (h x) s y → s = l) ∧ deriv (pos h n x) l ≠ 0

/-- a box in which the local equation holds -/
lemma DFam.box (D : DFam Q W h) {x₀ : X} {l₀ : ℂ} (hl₀ : l₀ ∈ W) {y : M} {n : ℕ} (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) (hc : mrk Q (h x₀) l₀ y) :
    ∃ δ > 0, ∀ᶠ x in 𝓝 x₀, ∀ s ∈ ball l₀ δ, s ∈ W ∧ (mrk Q (h x) s y ↔ pos h n x s = 0) ∧ DifferentiableAt ℂ (pos h n x) s ∧ ContinuousAt (uncurry (pos h n)) (x, s) ∧ ‖pos h n x s‖ ≤ 1 := by
  have h1 := D.loc hl₀ hn hy hc
  rw [nhds_prod_eq] at h1
  obtain ⟨p, hp, q, hq, H⟩ := eventually_prod_iff.1 h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 hq
  exact ⟨δ, hδ, hp.mono fun x hx s hs => H hx (h2 s hs)⟩

/-- the parameters with the class of a center are isolated -/
lemma DFam.iso_center (D : DFam Q W h) (x : X) {y : M} {n : ℕ} (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) {l : ℂ} (hl : l ∈ W) (hc : mrk Q (h x) l y) : ∀ᶠ s in 𝓝[≠] l, ¬ mrk Q (h x) s y := by
  obtain ⟨K, k1, k2, k3⟩ := D.prop x
  refine iso D.wo D.wc k1 k2 (fun l hl h => k3.self_of_nhds l hl h.1) (fun l hl hf => ?_) (fun l hl hc => ?_) hl hc
  · obtain ⟨s, h1, h2⟩ := exists_seq_forall_of_frequently hf
    exact D.lim hl tendsto_const_nhds h1 tendsto_const_nhds h2
  · obtain ⟨δ, hδ, h1⟩ := D.box hl hn hy hc
    have h2 := h1.self_of_nhds
    refine ⟨pos h n x, DifferentiableOn.analyticAt (s := ball l δ) (fun s hs => (h2 s hs).2.2.1.differentiableWithinAt) (ball_mem_nhds l hδ), ?_⟩
    filter_upwards [ball_mem_nhds l hδ] with s hs using (h2 s hs).2.1

/-- the class persists -/
lemma DFam.persist (D : DFam Q W h) {x₀ : X} {l₀ : ℂ} (hl₀ : l₀ ∈ W) {y : M} {n : ℕ} (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) (hc : mrk Q (h x₀) l₀ y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∃ s ∈ ball l₀ ε, s ∈ W ∧ mrk Q (h x) s y := by
  obtain ⟨δ, hδ, h1⟩ := D.box hl₀ hn hy hc
  have h2 := h1.self_of_nhds
  have h0 := (h2 l₀ (mem_ball_self hδ)).2.1.1 hc
  have h3 := HC.hurwitz (l := 𝓝 x₀) (F := pos h n) (g := pos h n x₀) hδ (h1.mono fun x hx s hs => (hx s hs).2.2.1.differentiableWithinAt)
    (fun s hs => by have := (h2 s hs).2.2.2.1.tendsto; rw [nhds_prod_eq] at this; exact this) (fun s hs => (h2 s hs).2.2.1.differentiableWithinAt) h0
    (fun hz => by
      obtain ⟨s, a, b, c⟩ := ((D.iso_center x₀ hn hy hl₀ hc).and ((hz.and (ball_mem_nhds l₀ hδ)).filter_mono nhdsWithin_le_nhds)).exists
      exact a ((h2 s c).2.1.2 b)) (lt_min hε hδ)
  filter_upwards [h1, h3] with x a ⟨s, b, c⟩
  have hs := ball_subset_ball (min_le_right ε δ) b
  exact ⟨s, ball_subset_ball (min_le_left ε δ) b, (a s hs).1, (a s hs).2.1.2 c⟩

variable [FirstCountableTopology X]

/-- if the class occurs for one `l₀` only, it occurs near `l₀` only, for all near `x` -/
lemma DFam.only (D : DFam Q W h) {x₀ : X} {l₀ : ℂ} {y : M} (hu : ∀ s ∈ W, mrk Q (h x₀) s y → s = l₀) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 x₀, ∀ s ∈ W, mrk Q (h x) s y → s ∈ ball l₀ ε := by
  by_contra hcon
  obtain ⟨x, h1, h2⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at h2
  choose s s1 s2 s3 using h2
  obtain ⟨l, l1, φ, l2, l3, l4⟩ := D.sub_lim h1 s1 tendsto_const_nhds s2
  rw [hu l l1 l4] at l3
  obtain ⟨n, hn⟩ := (l3.eventually_mem (ball_mem_nhds l₀ hε)).exists
  exact s3 _ hn

lemma DFam.sg_open (D : DFam Q W h) {y : M} {n : ℕ} (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) {x₀ : X} (H : Sg Q W h y n x₀) : ∀ᶠ x in 𝓝 x₀, Sg Q W h y n x := by
  obtain ⟨l₀, hl₀, hc, hu, hd⟩ := H
  obtain ⟨δ, hδ, h1⟩ := D.box hl₀ hn hy hc
  have h2 := h1.self_of_nhds
  set F : X → ℂ → ℂ := fun x s => pos h n x (l₀ + s) with hF
  have hb : ∀ {s : ℂ} {r : ℝ}, s ∈ ball (0 : ℂ) r → l₀ + s ∈ ball l₀ r := fun hs => by simpa using hs
  have hdF : ∀ {x s}, DifferentiableAt ℂ (pos h n x) (l₀ + s) → HasDerivAt (F x) (deriv (pos h n x) (l₀ + s)) s := fun hs => hs.hasDerivAt.comp_const_add l₀ _
  have hF1 : ∀ᶠ x in 𝓝 x₀, DifferentiableOn ℂ (F x) (ball 0 δ) ∧ ∀ s ∈ ball (0 : ℂ) δ, ‖F x s‖ ≤ 1 := h1.mono fun x hx => ⟨fun s hs => (hdF (hx _ (hb hs)).2.2.1).differentiableAt.differentiableWithinAt, fun s hs => (hx _ (hb hs)).2.2.2.2⟩
  have hlu := unif_of_pt hF1 hF1.self_of_nhds.1 fun s hs => by
    have h3 : ContinuousAt (fun x => (x, l₀ + s)) x₀ := by fun_prop
    exact (ContinuousAt.comp (f := fun x => (x, l₀ + s)) (g := uncurry (pos h n)) (h2 _ (hb hs)).2.2.2.1 h3).tendsto
  have e0 : deriv (F x₀) 0 = deriv (pos h n x₀) l₀ := by
    have := (hdF (x := x₀) (s := 0) (by rw [add_zero]; exact (h2 l₀ (mem_ball_self hδ)).2.2.1)).deriv
    rwa [add_zero] at this
  have ha : 0 < ‖deriv (F x₀) 0‖ := norm_pos_iff.2 (e0 ▸ hd)
  obtain ⟨ρ, hρ, h3⟩ := near_lin hδ (hF1.mono fun x hx => hx.1) hlu (half_pos ha)
  set a := deriv (F x₀) 0
  have hρ' : 0 < min ρ δ := lt_min hρ hδ
  filter_upwards [h1, h3, D.persist hl₀ hn hy hc hρ', D.only hu hρ'] with x k1 k2 ⟨l, k3, k4, k5⟩ k6
  have hm : ∀ {s}, s ∈ ball l₀ (min ρ δ) → s - l₀ ∈ ball (0 : ℂ) ρ ∧ l₀ + (s - l₀) = s := fun {s} hs => ⟨by
    rw [mem_ball_zero_iff, ← mem_ball_iff_norm]; exact ball_subset_ball (min_le_left _ _) hs, by ring⟩
  have hlδ : l ∈ ball l₀ δ := ball_subset_ball (min_le_right _ _) k3
  refine ⟨l, k4, k5, fun s hs hsy => ?_, fun h0 => ?_⟩
  · have hs' := k6 s hs hsy
    have z1 : F x (s - l₀) = 0 := by simp only [hF, (hm hs').2]; exact (k1 s (ball_subset_ball (min_le_right _ _) hs')).2.1.1 hsy
    have z2 : F x (l - l₀) = 0 := by simp only [hF, (hm k3).2]; exact (k1 l hlδ).2.1.1 k5
    have h4 := k2 _ (hm k3).1 _ (hm hs').1
    rw [z1, z2, zero_sub, zero_sub, sub_neg_eq_add, neg_add_eq_sub, ← mul_sub, norm_mul, norm_sub_rev (l - l₀)] at h4
    by_contra hne
    have h5 : 0 < ‖s - l₀ - (l - l₀)‖ := norm_pos_iff.2 (by rw [sub_sub_sub_cancel_right]; exact sub_ne_zero.2 hne)
    nlinarith [mul_pos ha h5]
  · have d1 : HasDerivAt (F x) 0 (l - l₀) := by
      have := hdF (x := x) (s := l - l₀) (by rw [(hm k3).2]; exact (k1 l hlδ).2.2.1)
      rwa [(hm k3).2, h0] at this
    have d2 := d1.sub ((hasDerivAt_id (l - l₀)).const_mul a)
    rw [mul_one, zero_sub] at d2
    have d3 := d2.le_of_lip' (C := ‖a‖ / 2) (by positivity) (by
      filter_upwards [isOpen_ball.mem_nhds (hm k3).1] with s hs using k2 _ (hm k3).1 s hs)
    rw [norm_neg] at d3; linarith

lemma DFam.sg_closed (D : DFam Q W h) {y : M} {n : ℕ} (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) : IsClosed {x | Sg Q W h y n x} := by
  refine IsSeqClosed.isClosed fun x x₀ hx hl => ?_
  choose l l1 l2 l3 l4 using hx
  obtain ⟨l₀, hl₀, φ, hφ, hlim, hc⟩ := D.sub_lim hl l1 tendsto_const_nhds l2
  have hxφ := hl.comp hφ.tendsto_atTop
  refine ⟨l₀, hl₀, hc, fun s hs hsy => ?_, ?_⟩
  · by_contra hne
    have hd : 0 < dist s l₀ / 2 := half_pos (dist_pos.2 hne)
    obtain ⟨j, ⟨t, j1, j2, j3⟩, j4⟩ := ((hxφ.eventually (D.persist hs hn hy hsy hd)).and (hlim.eventually_mem (ball_mem_nhds l₀ hd))).exists
    rw [l3 _ t j2 j3] at j1
    have a1 := mem_ball.1 j1
    have a2 := mem_ball.1 j4
    simp only [comp_apply] at a1 a2
    linarith [dist_triangle_left s l₀ (l (φ j))]
  · obtain ⟨δ₁, hδ₁, h1⟩ := D.box hl₀ hn hy hc
    have h2 := h1.self_of_nhds
    obtain ⟨δ₂, hδ₂, h3⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (D.iso_center x₀ hn hy hl₀ hc))
    set δ := min δ₁ δ₂ with hδdef
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hxφ.eventually h1)
    set z : ℕ → X := fun j => x (φ (j + N)) with hz
    set m : ℕ → ℂ := fun j => l (φ (j + N)) with hm
    have hzl : Tendsto z atTop (𝓝 x₀) := hxφ.comp (tendsto_add_atTop_nat N)
    have hml : Tendsto m atTop (𝓝 l₀) := hlim.comp (tendsto_add_atTop_nat N)
    have hN' : ∀ j, ∀ s ∈ ball l₀ δ₁, s ∈ W ∧ (mrk Q (h (z j)) s y ↔ pos h n (z j) s = 0) ∧ DifferentiableAt ℂ (pos h n (z j)) s ∧ ContinuousAt (uncurry (pos h n)) (z j, s) ∧ ‖pos h n (z j) s‖ ≤ 1 := fun j => hN (j + N) (Nat.le_add_left _ _)
    have hb : ∀ {u : ℂ}, u ∈ ball (0 : ℂ) 1 → l₀ + δ * u ∈ ball l₀ δ := fun {u} hu => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have := mem_ball_zero_iff.1 hu; nlinarith
    have hb1 : ∀ {u : ℂ}, u ∈ ball (0 : ℂ) 1 → l₀ + δ * u ∈ ball l₀ δ₁ := fun hu => ball_subset_ball (min_le_left _ _) (hb hu)
    have hdr : ∀ {x' u}, DifferentiableAt ℂ (pos h n x') (l₀ + δ * u) → HasDerivAt (fun u => pos h n x' (l₀ + δ * u)) (deriv (pos h n x') (l₀ + δ * u) * δ) u := fun {x' u} hd => by
      have := (((hasDerivAt_id u).const_mul (δ : ℂ)).const_add l₀)
      rw [mul_one] at this
      exact hd.hasDerivAt.comp u this
    have e0 : l₀ + δ * (0 : ℂ) = l₀ := by ring
    have key := simple_lim (F := fun j u => pos h n (z j) (l₀ + δ * u)) (F₀ := fun u => pos h n x₀ (l₀ + δ * u)) (C := 1)
      (fun j u hu => (hdr (hN' j _ (hb1 hu)).2.2.1).differentiableAt.differentiableWithinAt) (fun u hu => (hdr (h2 _ (hb1 hu)).2.2.1).differentiableAt.differentiableWithinAt)
      (fun j u hu => (hN' j _ (hb1 hu)).2.2.2.2) (fun u hu => (h2 _ (hb1 hu)).2.2.2.1.tendsto.comp (hzl.prodMk_nhds tendsto_const_nhds)) ?_
      (fun u hu hu0 => ?_) (by simp only [e0]; exact (h2 l₀ (mem_ball_self hδ₁)).2.1.1 hc)
    · intro h0
      refine key ?_
      have := (hdr (x' := x₀) (u := 0) (by rw [e0]; exact (h2 l₀ (mem_ball_self hδ₁)).2.2.1)).deriv
      rw [this, e0, h0, zero_mul]
    · filter_upwards [hml.eventually_mem (ball_mem_nhds l₀ (half_pos hδ))] with j hj
      have hzero : ∀ u ∈ ball (0 : ℂ) 1, pos h n (z j) (l₀ + δ * u) = 0 → l₀ + δ * u = m j := fun u hu h0 => l3 _ _ (hN' j _ (hb1 hu)).1 ((hN' j _ (hb1 hu)).2.1.2 h0)
      refine ⟨⟨fun u hu u' hu' a b => mul_left_cancel₀ hδc (add_left_cancel ((hzero u hu a).trans (hzero u' hu' b).symm)), fun u hu h0 => ?_⟩, fun u hu h0 => ?_⟩
      · rw [(hdr (hN' j _ (hb1 hu)).2.2.1).deriv, hzero u hu h0]
        exact mul_ne_zero (l4 _) hδc
      · rw [← hzero u hu h0, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at hj
        by_contra hcon; nlinarith [not_lt.1 hcon]
    · by_contra hne
      have h4 : l₀ + δ * u ≠ l₀ := by simpa using ⟨hδ.ne', hne⟩
      exact h3 _ (ball_subset_ball (min_le_right _ _) (hb hu)) h4 ((h2 _ (hb1 hu)).2.1.2 hu0)

/-- **the number of parameters with the class of a center does not change in a deformation** -/
theorem DFam.center [PreconnectedSpace X] (D : DFam Q W h) {y : M} {n : ℕ} (hn : 1 ≤ n) (hy : (f y)^[n] 0 = 0) {x₀ : X} (H : Sg Q W h y n x₀) (x : X) : Sg Q W h y n x := by
  have h1 : IsClopen {x | Sg Q W h y n x} := ⟨D.sg_closed hn hy, isOpen_iff_mem_nhds.2 fun x hx => D.sg_open hn hy hx⟩
  exact (h1.eq_univ ⟨x₀, H⟩ ▸ mem_univ x : x ∈ {x | Sg Q W h y n x})

omit [TopologicalSpace X] [FirstCountableTopology X]

/-! ## 3. Classes of boundary points -/

/-- **the classes near a boundary point `y₀` along a curve of a slice, as zeros of functions that converge to the one for `y₀`** -/
theorem exists_ht {y₀ : M} {γ : ℂ → Tan U} (hy : (y₀ : ℂ) ∈ frontier M) (hU : IsOpen U) (hQU : Q ⊆ U) (hd : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ γ t) (hG : ∃ T, IsCompact T ∧ T ⊆ Q ∧ ∀ᶠ k in 𝓝 (γ 0), Good U Q T k) (hc : mrk Q γ 0 y₀) :
    ∃ δ > 0, ∃ (m : M → ℂ → ℂ) (r : ℝ), (∀ᶠ w in 𝓝[Idx] y₀, DifferentiableOn ℂ (m w) (ball 0 δ) ∧ ∀ s ∈ ball (0 : ℂ) δ, ‖m w s‖ ≤ r ∧ (m w s = 0 ↔ mrk Q γ s w)) ∧ ∀ s ∈ ball (0 : ℂ) δ, Tendsto (fun w => m w s) (𝓝[Idx] y₀) (𝓝 (m y₀ s)) := by
  obtain ⟨T, t1, t2, t3⟩ := hG
  have hq := t3.self_of_nhds.ql
  have h0U : (0 : ℂ) ∈ U := (cs_subset _ _ _ hq.zero_mem).1
  have hn := fn_nrm hU h0U (γ 0)
  obtain ⟨N₀, n1, n2, n3⟩ := graphs_all matingF uniqLine hy hq hn hc
  have hQo : IsOpen Q := by obtain ⟨⟨-, φ, -, h2, -⟩, -⟩ := hq; exact isOpen_unif h2
  have hKQ : Kf (fn (γ 0)) (cs (fn (γ 0)) U Q) ⊆ Q := fun z hz => t2 (t3.self_of_nhds.sub (subset_closure (Kf_subset hz)))
  obtain ⟨U', Q', h', ψ, φ, R, S, -, b1, -, b3⟩ := exists_slice hq hn hc (n1.inter hQo) (subset_inter n2 hKQ)
  have hs : U' ⊆ N₀ ∩ Q ∩ cs (fn (γ 0)) U Q := subset_closure.trans b1
  have hQU' : Q' ⊆ U' := subset_closure.trans S.subQ
  obtain ⟨T₁, e, ρ, r, Λ, -, -, G⟩ := n3 U' Q' h' (fun z hz => ⟨(hs hz).1.1, (hs hz).2⟩) (fun z hz => b3 z (subset_closure hz)) S
  have hUU : U' ⊆ U := fun z hz => (cs_subset _ _ _ (hs hz).2).1
  have hQQ : Q' ⊆ Q := fun z hz => (hs (hQU' hz)).1.2
  obtain ⟨p, hp⟩ := PrimCopy.exists_res hUU
  obtain ⟨T', t1', t2', t3'⟩ := good_near S
  have h0 : p (γ 0) = h' := tan_ext fun z hz => by rw [hp _ z hz, b3 z hz]
  have hcl := cls_res hUU hQQ hp t3 (h0 ▸ t3')
  have hγ : ContinuousAt γ 0 := hd.self_of_nhds.continuousAt
  have hball : ∀ᶠ t in 𝓝 (0 : ℂ), p (γ t) ∈ ball h' ρ := (p.continuous.continuousAt.comp hγ).eventually_mem (by rw [comp_apply, h0]; exact ball_mem_nhds h' G.hρ)
  obtain ⟨δ, hδ, hD⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and (hball.and (hγ.eventually hcl)))
  refine ⟨δ, hδ, fun w s => Λ w (p (γ s)), r, ?_, fun s hs => G.lim _ (hD s hs).2.1⟩
  filter_upwards [G.graph] with w hw
  refine ⟨fun s hs => ?_, fun s hs => ⟨(hw.2 _ (hD s hs).2.1).1.le, (Gr.zero G hw (hD s hs).2.1).trans ((hD s hs).2.2 w).symm⟩⟩
  exact ((hw.1 _ (hD s hs).2.1).differentiableAt.comp s (p.differentiableAt.comp s (hD s hs).1)).differentiableWithinAt

variable [TopologicalSpace X]

/-- the family from a parameter on -/
lemma DFam.ht (D : DFam Q W h) (x : X) {y₀ : M} (hy : (y₀ : ℂ) ∈ frontier M) {l₀ : ℂ} (hl₀ : l₀ ∈ W) (hc : mrk Q (h x) l₀ y₀) :
    ∃ δ > 0, ball l₀ δ ⊆ W ∧ ∃ (m : M → ℂ → ℂ) (r : ℝ), (∀ᶠ w in 𝓝[Idx] y₀, DifferentiableOn ℂ (m w) (ball 0 δ) ∧ ∀ s ∈ ball (0 : ℂ) δ, ‖m w s‖ ≤ r ∧ (m w s = 0 ↔ mrk Q (h x) (l₀ + s) w)) ∧ ∀ s ∈ ball (0 : ℂ) δ, Tendsto (fun w => m w s) (𝓝[Idx] y₀) (𝓝 (m y₀ s)) := by
  have hct : Tendsto (fun s : ℂ => l₀ + s) (𝓝 0) (𝓝 l₀) := by simpa using (continuous_const_add l₀).tendsto (0 : ℂ)
  obtain ⟨δ, hδ, m, r, h1, h2⟩ := exists_ht (γ := fun s => h x (l₀ + s)) hy D.uo D.sub ((hct.eventually_mem (D.wo.mem_nhds hl₀)).mono fun s hs => DifferentiableAt.comp (g := h x) (f := fun s : ℂ => l₀ + s) s (D.diff x _ hs) (by fun_prop)) (by simpa using D.good x l₀ hl₀) (by simpa [mrk] using hc)
  obtain ⟨δ', hδ', h3⟩ := Metric.isOpen_iff.1 D.wo l₀ hl₀
  have hs : ball (0 : ℂ) (min δ δ') ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
  exact ⟨min δ δ', lt_min hδ hδ', (ball_subset_ball (min_le_right _ _)).trans h3, m, r, h1.mono fun w hw => ⟨hw.1.mono hs, fun s h => hw.2 s (hs h)⟩, fun s h => h2 s (hs h)⟩

/-- the parameters with the class of a boundary point are isolated -/
lemma DFam.iso_bd (D : DFam Q W h) (x : X) {y : M} (hy : (y : ℂ) ∈ frontier M) {l : ℂ} (hl : l ∈ W) (hc : mrk Q (h x) l y) : ∀ᶠ s in 𝓝[≠] l, ¬ mrk Q (h x) s y := by
  obtain ⟨K, k1, k2, k3⟩ := D.prop x
  refine iso D.wo D.wc k1 k2 (fun l hl h => k3.self_of_nhds l hl h.1) (fun l hl hf => ?_) (fun l hl hc => ?_) hl hc
  · obtain ⟨s, h1, h2⟩ := exists_seq_forall_of_frequently hf
    exact D.lim hl tendsto_const_nhds h1 tendsto_const_nhds h2
  · obtain ⟨δ, hδ, -, m, r, h1, -⟩ := D.ht x hy hl hc
    obtain ⟨h2, h3⟩ := h1.self_of_nhdsWithin (.inl hy)
    have hm : ∀ {s : ℂ}, s ∈ ball l δ → s - l ∈ ball (0 : ℂ) δ := fun hs => by rwa [mem_ball_zero_iff, ← mem_ball_iff_norm]
    refine ⟨fun s => m y (s - l), DifferentiableOn.analyticAt (s := ball l δ) (h2.comp (by fun_prop) fun s hs => hm hs) (ball_mem_nhds l hδ), ?_⟩
    filter_upwards [ball_mem_nhds l hδ] with s hs
    have := (h3 _ (hm hs)).2
    rw [add_sub_cancel] at this; exact this.symm

/-- near classes occur at near parameters -/
lemma DFam.near_bd (D : DFam Q W h) (x : X) {y : M} (hy : (y : ℂ) ∈ frontier M) {l : ℂ} (hl : l ∈ W) (hc : mrk Q (h x) l y) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w in 𝓝[Idx] y, ∃ s ∈ ball l ε, s ∈ W ∧ mrk Q (h x) s w := by
  obtain ⟨δ, hδ, h0, m, r, h1, h2⟩ := D.ht x hy hl hc
  have h3 := h1.self_of_nhdsWithin (.inl hy)
  have hlu := unif_of_pt (h1.mono fun w hw => ⟨hw.1, fun s hs => (hw.2 s hs).1⟩) h3.1 h2
  have hz := HC.hurwitz (l := 𝓝[Idx] y) (F := m) (g := m y) hδ (h1.mono fun w hw => hw.1) (fun s hs => ?_) h3.1 ((h3.2 0 (mem_ball_self hδ)).2.2 (by simpa using hc)) (fun hz => ?_) (lt_min hε hδ)
  · filter_upwards [h1, hz] with w a ⟨s, b, c⟩
    have hs := ball_subset_ball (min_le_right ε δ) b
    refine ⟨l + s, by simpa using ball_subset_ball (min_le_left ε δ) b, h0 (by simpa using hs), (a.2 s hs).2.1 c⟩
  · refine tendsto_comp_of_locally_uniform_limit (F := fun q : M × ℂ => m q.1) (g := Prod.snd) (h3.1.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt tendsto_snd fun u hu => ?_
    obtain ⟨t, t1, t2⟩ := hlu u hu s hs
    rw [isOpen_ball.nhdsWithin_eq hs] at t1
    exact ⟨t, t1, tendsto_fst.eventually t2⟩
  · have hct : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := tendsto_nhdsWithin_iff.2 ⟨((by simpa using (continuous_const_add l).tendsto (0 : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝 0) (𝓝 l))).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with s hs using by simpa using hs⟩
    obtain ⟨s, a, b, c⟩ := ((hct.eventually (D.iso_bd x hy hl hc)).and ((hz.and (ball_mem_nhds (0 : ℂ) hδ)).filter_mono nhdsWithin_le_nhds)).exists
    exact a ((h3.2 s c).2.1 b)

/-- **in a deformation of the quadratic family, or of another family that contains the class of each center exactly once, with a simple zero, each map of the deformation has the class of each boundary point and of each center of `M` for exactly one parameter** -/
theorem DFam.one [FirstCountableTopology X] [PreconnectedSpace X] (D : DFam Q W h) {x₀ : X} (H : ∀ (y : M) (n : ℕ), 1 ≤ n → (f y)^[n] 0 = 0 → Sg Q W h y n x₀) (x : X) {y : M} (hy : y ∈ Idx) : ∃ l ∈ W, mrk Q (h x) l y ∧ ∀ s ∈ W, mrk Q (h x) s y → s = l := by
  have hcen : ∀ {y : M} {n : ℕ}, 1 ≤ n → (f y)^[n] 0 = 0 → ∃ l ∈ W, mrk Q (h x) l y ∧ ∀ s ∈ W, mrk Q (h x) s y → s = l := fun {y n} hn hy => by
    obtain ⟨l, h1, h2, h3, -⟩ := D.center hn hy (H y n hn hy) x
    exact ⟨l, h1, h2, h3⟩
  rcases hy with hy | ⟨n, hn, hy⟩
  swap
  · exact hcen hn hy
  obtain ⟨w, n, w1, w2⟩ := centers hy
  have hw : Tendsto w atTop (𝓝[Idx] y) := tendsto_nhdsWithin_iff.2 ⟨w1, Eventually.of_forall fun j => .inr ⟨n j, (w2 j).1, (w2 j).2.1⟩⟩
  choose l l1 l2 l3 using fun j => hcen (w2 j).1 (w2 j).2.1
  obtain ⟨l₀, h1, -, -, -, h2⟩ := D.sub_lim (x := fun _ => x) tendsto_const_nhds l1 w1 l2
  refine ⟨l₀, h1, h2, fun s hs hsy => ?_⟩
  by_contra hne
  have hd : 0 < dist s l₀ / 2 := half_pos (dist_pos.2 hne)
  obtain ⟨j, ⟨a, a1, a2, a3⟩, b, b1, b2, b3⟩ := ((hw.eventually (D.near_bd x hy hs hsy hd)).and (hw.eventually (D.near_bd x hy h1 h2 hd))).exists
  rw [l3 j a a2 a3] at a1
  rw [l3 j b b2 b3] at b1
  linarith [dist_triangle_left s l₀ (l j), mem_ball.1 a1, mem_ball.1 b1]

end MLC.Ar

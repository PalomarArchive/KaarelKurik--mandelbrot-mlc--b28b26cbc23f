module

public import MLC.MxO

@[expose] public section

/-! # The class is trivial

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.3.

* `cells`: among many bounded points two are near each other;
* `fixp`: a strict contraction with a bounded orbit in a closed set has a fixed point there;
* `Sy.width`: two different half-planes: the second has width `≤ 1` in the strip of the first;
* `Sy.exists_top`: the height is bounded on the lifted petals (not uniformly). -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-! ## 1. Generalities -/

/-- hyperbolic balls are in compact Euclidean balls -/
lemma dd_cpt (ρ : ℝ) : ∃ r < 1, ∀ x : ℂ, ‖x‖ < 1 → dd 0 x ≤ ρ → ‖x‖ ≤ r := by
  refine ⟨(Real.exp ρ - 1) / (Real.exp ρ + 1), by rw [div_lt_one (by positivity)]; linarith, fun x hx h => ?_⟩
  have h1 := exp_dd (a := 0) (by simp) hx
  rw [pd_zero] at h1
  have h2 := Real.exp_le_exp.2 h
  rw [h1, div_le_iff₀ (by linarith)] at h2
  rw [le_div_iff₀ (by positivity)]; linarith

lemma dd_nhds {x : ℂ} (hx : ‖x‖ < 1) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, ‖y‖ < 1 ∧ dd x y < ε := by
  have h1 : ContinuousAt (fun y => dd x y) x := by
    have := dd_continuousOn.continuousAt (x := (x, x)) ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball1.2 hx, mem_ball1.2 hx⟩)
    exact ContinuousAt.comp (f := fun y => (x, y)) (g := fun z : ℂ × ℂ => dd z.1 z.2) this (by fun_prop)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball1.2 hx), h1.eventually (gt_mem_nhds (show dd x x < ε by rwa [dd_self]))] with y h2 h3 using ⟨mem_ball1.1 h2, h3⟩

/-- **pigeonhole** -/
theorem cells (ρ δ : ℝ) (hδ : 0 < δ) : ∃ M : ℕ, ∀ (q : ℕ) [NeZero q] (f : ℕ → ℂ) (A : ℕ), (∀ n, A ≤ n → n ≤ A + M * q → ‖f n‖ < 1 ∧ dd 0 (f n) ≤ ρ) →
    ∃ n n', A ≤ n ∧ n < n' ∧ n' ≤ A + M * q ∧ (n : ZMod q) = n' ∧ dd (f n) (f n') < δ := by
  obtain ⟨r, r1, hr⟩ := dd_cpt ρ
  have hK := isCompact_closedBall (0 : ℂ) r
  have hx : ∀ x ∈ closedBall (0 : ℂ) r, ‖x‖ < 1 := fun x hx => (mem_closedBall_zero_iff.1 hx).trans_lt r1
  obtain ⟨t, t1⟩ := hK.elim_nhds_subcover' (fun x _ => {y | ‖y‖ < 1 ∧ dd x y < δ / 2}) fun x h => dd_nhds (hx x h) (half_pos hδ)
  refine ⟨t.card, fun q _ f A hf => ?_⟩
  have hc : ∀ n, A ≤ n → n ≤ A + t.card * q → ∃ c ∈ t, dd (c : ℂ) (f n) < δ / 2 := fun n h1 h2 => by
    obtain ⟨h3, h4⟩ := hf n h1 h2
    have h5 := t1 (mem_closedBall_zero_iff.2 (hr _ h3 h4))
    rw [mem_iUnion₂] at h5
    obtain ⟨c, c1, c2⟩ := h5
    exact ⟨c, c1, c2.2⟩
  classical
  have hne : t.Nonempty := by
    obtain ⟨c, c1, -⟩ := hc A le_rfl (Nat.le_add_right _ _); exact ⟨c, c1⟩
  obtain ⟨c₀, -⟩ := hne
  have : Nonempty (closedBall (0 : ℂ) r) := ⟨c₀⟩
  choose! g g1 g2 using hc
  obtain ⟨n, hn, n', hn', h1, h2⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.Icc A (A + t.card * q)) (t := t ×ˢ (Finset.univ : Finset (ZMod q))) (f := fun n => (g n, (n : ZMod q)))
    (by rw [Finset.card_product, Finset.card_univ, ZMod.card, Nat.card_Icc]; omega) (fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn; exact Finset.mem_product.2 ⟨g1 n h1 h2, Finset.mem_univ _⟩)
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.1 hn
  obtain ⟨b1, b2⟩ := Finset.mem_Icc.1 hn'
  obtain ⟨e1, e2⟩ := Prod.mk.inj h2
  have key : dd (f n) (f n') < δ := by
    have h3 := g2 n a1 a2
    have h4 := g2 n' b1 b2
    rw [← e1] at h4
    have h5 := dd_tri (hf n a1 a2).1 (hx _ (g n).2) (hf n' b1 b2).1
    rw [dd_comm (f n) (g n : ℂ)] at h5; linarith
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · exact ⟨n, n', a1, h3, b2, e2, key⟩
  · exact ⟨n', n, b1, h3, a2, e2.symm, by rwa [dd_comm]⟩

/-- **the fixed point** -/
theorem fixp {Φ : ℂ → ℂ} (h1 : Self Φ) (h2 : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y → dd (Φ x) (Φ y) < dd x y) {E : Set ℂ} (hE : ∀ x ∈ closure E, ‖x‖ < 1 → x ∈ E) (hm : MapsTo Φ E E) {x : ℂ} (hx : x ∈ E) (hx1 : ‖x‖ < 1) {R : ℝ}
    (hb : ∀ n : ℕ, dd 0 (Φ^[n] x) ≤ R) : ∃ y ∈ E, ‖y‖ < 1 ∧ Φ y = y := by
  obtain ⟨r, r1, hr⟩ := dd_cpt R
  have o1 : ∀ n : ℕ, ‖Φ^[n] x‖ < 1 := fun n => by
    induction n with
    | zero => exact hx1
    | succ n ih => rw [Function.iterate_succ_apply']; exact h1.lt ih
  obtain ⟨O, hO, O0⟩ : ∃ O : Set ℂ, (∀ y ∈ O, ∃ n : ℕ, Φ^[n] x = y) ∧ ∀ n : ℕ, Φ^[n] x ∈ O := ⟨{y | ∃ n : ℕ, Φ^[n] x = y}, fun _ h => h, fun n => ⟨n, rfl⟩⟩
  have Os : closure O ⊆ closedBall 0 r := closure_minimal (fun y hy => by obtain ⟨n, rfl⟩ := hO y hy; exact mem_closedBall_zero_iff.2 (hr _ (o1 n) (hb n))) isClosed_closedBall
  have Ob : ∀ y ∈ closure O, ‖y‖ < 1 := fun y hy => (mem_closedBall_zero_iff.1 (Os hy)).trans_lt r1
  have Oc : IsCompact (closure O) := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Os
  have OE : O ⊆ E := fun y hy => by obtain ⟨n, rfl⟩ := hO y hy; exact hm.iterate n hx
  have cΦ : ContinuousOn Φ (closure O) := h1.1.continuousOn.mono fun y hy => mem_ball1.2 (Ob y hy)
  have Om : MapsTo Φ (closure O) (closure O) := fun y hy => by
    have h3 := ((cΦ y hy).mono subset_closure).mem_closure_image hy
    refine closure_mono ?_ h3
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, rfl⟩ := hO z hz
    rw [← Function.iterate_succ_apply' Φ n x]; exact O0 (n + 1)
  obtain ⟨F, hF⟩ : ∃ F : ℂ × ℂ → ℝ, ∀ x y, F (x, y) = dd x y := ⟨fun z => dd z.1 z.2, fun _ _ => rfl⟩
  have Fc : ContinuousOn F (ball 0 1 ×ˢ ball 0 1) := dd_continuousOn.congr fun z _ => hF z.1 z.2
  have h3 : ContinuousOn (fun y : ℂ => (y, Φ y)) (closure O) := continuousOn_id.prodMk cΦ
  have h4 : MapsTo (fun y : ℂ => (y, Φ y)) (closure O) (ball 0 1 ×ˢ ball 0 1) := fun y hy => ⟨mem_ball1.2 (Ob y hy), mem_ball1.2 (Ob _ (Om hy))⟩
  obtain ⟨y, y1, y2⟩ := Oc.exists_isMinOn ⟨x, subset_closure (O0 0)⟩ (Fc.comp h3 h4)
  refine ⟨y, hE y (closure_mono OE y1) (Ob y y1), Ob y y1, ?_⟩
  by_contra hne
  have h5 := h2 y (Φ y) (Ob y y1) (Ob _ (Om y1)) fun e => hne e.symm
  have h6 : F (y, Φ y) ≤ F (Φ y, Φ (Φ y)) := isMinOn_iff.1 y2 (Φ y) (Om y1)
  rw [hF, hF] at h6
  exact absurd h6 (not_le.2 h5)

/-- a quadratic function that is positive far out -/
lemma quad_nonneg {A B C : ℝ} (h : ∀ T, ∃ t > T, 0 < A * t ^ 2 + B * t + C) : 0 ≤ A := by
  by_contra! hA
  obtain ⟨t, t1, t2⟩ := h (max 1 ((|B| + |C|) / -A))
  have t3 : 1 < t := (le_max_left _ _).trans_lt t1
  have t4 := (le_max_right _ _).trans_lt t1
  rw [div_lt_iff₀ (by linarith)] at t4
  nlinarith [le_abs_self B, le_abs_self C, abs_nonneg B, abs_nonneg C]

lemma quad_nonpos {A B C : ℝ} (h : ∀ t > 0, A * t ^ 2 + B * t + C ≤ 0) : A ≤ 0 := by
  by_contra! hA
  set t := max 1 ((|B| + |C| + 1) / A)
  have t3 : 1 ≤ t := le_max_left _ _
  have t4 : (|B| + |C| + 1) / A ≤ t := le_max_right _ _
  rw [div_le_iff₀ hA] at t4
  have := h t (by linarith)
  nlinarith [neg_abs_le B, neg_abs_le C, abs_nonneg B, abs_nonneg C]

/-! ## 2. The width of a second half-plane -/

namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l)
include H

/-- two half-planes that meet are equal -/
lemma half_eq {I J : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) {x : ℂ} (h1 : x ∈ l I '' S (h I / 2)) (h2 : ∃ x' ∈ l J '' S (h J / 2), γ x' = x) : I = J ∧ ∃ s : ℤ, ∀ x, ‖x‖ < 1 → γ x = tn (l I) (h I) s x := by
  obtain ⟨ζ, z1, rfl⟩ := h1
  obtain ⟨_, ⟨z, z2, rfl⟩, e⟩ := h2
  have zS := half_sub (H.hh I) z1
  have zS' := half_sub (H.hh J) z2
  have e1 : P I ζ = P J z := by rw [← (H.lf I).2 ζ zS, ← e, hγ.2 _ ((H.sb J).lt zS'), (H.lf J).2 z zS']
  obtain ⟨e2, n, hn⟩ := H.wd.bd.closed_embed hER (e := some I) (f := some J) z1.1 z1.2.le z2 e1
  obtain rfl := Option.some.inj e2
  refine ⟨rfl, -n, dc_eq H.U hγ (H.tdc I (-n)) ((H.sb I).lt zS') ?_⟩
  rw [e, tn_l (H.sb I) zS', hn]; congr 1; push_cast; ring

/-- **a half-plane does not meet its translate** by the turn of another strip -/
lemma half_tn {I J : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) (hd : ∀ x ∈ l I '' S (h I / 2), ¬∃ x' ∈ l J '' S (h J / 2), γ x' = x) {ζ : ℂ} (hζ : ζ ∈ S (h I)) (h1 : ∃ x' ∈ l J '' S (h J / 2), γ x' = l I ζ) :
    ¬∃ x' ∈ l J '' S (h J / 2), γ x' = l I (ζ + 1) := by
  rintro ⟨_, ⟨z', z2, rfl⟩, e'⟩
  obtain ⟨_, ⟨z, z1, rfl⟩, e⟩ := h1
  have hp := Real.pi_pos
  have hI := H.hh I
  have zS := half_sub (H.hh J) z1
  have zS' := half_sub (H.hh J) z2
  have hζ1 : ζ + 1 ∈ S (h I) := by simpa using add_int_S hζ 1
  have e1 : P J z = P J z' := by
    rw [← (H.lf J).2 z zS, ← (H.lf J).2 z' zS', ← hγ.2 _ ((H.sb J).lt zS), ← hγ.2 _ ((H.sb J).lt zS'), e, e', (H.lf I).2 _ hζ, (H.lf I).2 _ hζ1, H.per I ζ hζ]
  obtain ⟨-, n, hn⟩ := H.wd.bd.closed_embed hER (e := some J) (f := some J) z1.1 z1.2.le z2 e1
  -- the turns agree
  have t1 : ∀ x, ‖x‖ < 1 → tn (l I) (h I) 1 (γ x) = γ (tn (l J) (h J) n x) :=
    dc_eq H.U ((H.tdc I 1).comp hγ) (hγ.comp (H.tdc J n)) ((H.sb J).lt zS) (by simp only [e, tn_l (H.sb J) zS, tn_l (H.sb I) hζ, Int.cast_one]; rw [← e', hn])
  have t2 : ∀ m : ℕ, ∀ x, ‖x‖ < 1 → tn (l I) (h I) m (γ x) = γ (tn (l J) (h J) (n * m) x) := fun m => by
    induction m with
    | zero => intro x hx; simp only [Nat.cast_zero, mul_zero]; rw [tn_zero (H.sb I) (hγ.lt hx), tn_zero (H.sb J) hx]
    | succ m ih => intro x hx; push_cast; rw [add_comm (m : ℤ) 1, ← tn_add (H.sb I) _ _ (hγ.lt hx), ih x hx, t1 _ ((H.tdc J _).lt hx), tn_add (H.sb J) _ _ hx]; congr 2; ring
  have t3 : ∀ m : ℕ, ∀ x, ‖x‖ < 1 → tn (l I) (h I) (-m) (γ x) = γ (tn (l J) (h J) (-(n * m)) x) := fun m x hx => by
    have h3 := t2 m _ ((H.tdc J (-(n * m))).lt hx)
    rw [tn_add (H.sb J) _ _ hx, add_neg_cancel, tn_zero (H.sb J) hx] at h3
    rw [← h3, tn_add (H.sb I) _ _ (hγ.lt ((H.tdc J _).lt hx)), neg_add_cancel, tn_zero (H.sb I) (hγ.lt ((H.tdc J _).lt hx))]
  obtain ⟨A, B, C', hf⟩ := half_form hI (H.hh J) (H.sb I) (H.sb_dc hγ J)
  have im : ∀ x, x ∈ (fun z => γ (l J z)) '' S (h J / 2) ↔ ∃ x' ∈ l J '' S (h J / 2), γ x' = x := fun x => by
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, mem_image_of_mem _ hz, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  set r := Real.exp (π * ζ.re / h I) with hr
  have r0 : 0 < r := Real.exp_pos _
  set lam := Real.exp (π / h I) with hlam
  have L1 : 1 < lam := Real.one_lt_exp_iff.2 (by positivity)
  set c := Real.cos (π * ζ.im / h I) with hc
  have f1 : ∀ s : ℤ, (∃ x' ∈ l J '' S (h J / 2), γ x' = l I (ζ + s)) → 0 < A * (Real.exp (s * (π / h I)) * r) ^ 2 + B * (Real.exp (s * (π / h I)) * r * c) + C' := fun s hs => by
    have h3 := (hf _ (add_int_S hζ s)).1 ((im _).2 hs)
    rwa [show (ζ + s).re = ζ.re + s by simp, show (ζ + s).im = ζ.im by simp, show π * (ζ.re + s) / h I = s * (π / h I) + π * ζ.re / h I by ring, Real.exp_add] at h3
  have f2 : ∀ m : ℕ, 0 < A * (lam ^ m * r) ^ 2 + B * (lam ^ m * r * c) + C' := fun m => by
    have := f1 m ⟨_, tn_low (H.sb J) (n * m) (H.hh J) (mem_image_of_mem _ z1), by rw [← t2 m _ ((H.sb J).lt zS), e, tn_l (H.sb I) hζ]⟩
    rwa [Int.cast_natCast, Real.exp_nat_mul] at this
  have f3 : ∀ m : ℕ, 0 < A * ((lam ^ m)⁻¹ * r) ^ 2 + B * ((lam ^ m)⁻¹ * r * c) + C' := fun m => by
    have := f1 (-m) ⟨_, tn_low (H.sb J) (-(n * m)) (H.hh J) (mem_image_of_mem _ z1), by rw [← t3 m _ ((H.sb J).lt zS), e, tn_l (H.sb I) hζ]⟩
    rwa [show (((-(m : ℤ) : ℤ) : ℝ)) * (π / h I) = -(m * (π / h I)) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul] at this
  have A0 : 0 ≤ A := quad_nonneg (B := B * c) (C := C') fun T => by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T / r) L1
    exact ⟨lam ^ m * r, by rwa [gt_iff_lt, ← div_lt_iff₀ r0], by have := f2 m; linarith⟩
  have C0 : 0 ≤ C' := quad_nonneg (B := B * c) (C := A) fun T => by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (T * r) L1
    have l0 : 0 < lam ^ m := by positivity
    refine ⟨lam ^ m / r, by rwa [gt_iff_lt, lt_div_iff₀ r0], ?_⟩
    have h3 := mul_pos (f3 m) (show 0 < (lam ^ m / r) ^ 2 by positivity)
    have h4 : (A * ((lam ^ m)⁻¹ * r) ^ 2 + B * ((lam ^ m)⁻¹ * r * c) + C') * (lam ^ m / r) ^ 2 = C' * (lam ^ m / r) ^ 2 + B * c * (lam ^ m / r) + A := by field_simp; ring
    rwa [h4] at h3
  have lo : ∀ t > 0, A * t ^ 2 + B * (t * Real.cos (π / 4)) + C' ≤ 0 := fun t ht => by
    by_contra! h3
    set z₁ : ℂ := (h I / π * Real.log t : ℝ) + (h I / 4 : ℝ) * Complex.I with hz₁
    have y1 : z₁.re = h I / π * Real.log t := by simp [hz₁]
    have y2 : z₁.im = h I / 4 := by simp [hz₁]
    have yS : z₁ ∈ S (h I / 2) := ⟨by rw [y2]; linarith, by rw [y2]; linarith⟩
    refine hd _ (mem_image_of_mem _ yS) ((im _).1 ((hf z₁ (half_sub hI yS)).2 ?_))
    rwa [y1, y2, show π * (h I / π * Real.log t) / h I = Real.log t by field_simp, Real.exp_log ht, show π * (h I / 4) / h I = π / 4 by field_simp]
  have A1 : A ≤ 0 := quad_nonpos (B := B * Real.cos (π / 4)) (C := C') fun t ht => by linarith [lo t ht]
  have C1 : C' ≤ 0 := quad_nonpos (B := B * Real.cos (π / 4)) (C := A) fun t ht => by
    have h3 := mul_nonpos_of_nonpos_of_nonneg (lo t⁻¹ (by positivity)) (show 0 ≤ t ^ 2 by positivity)
    have h4 : (A * t⁻¹ ^ 2 + B * (t⁻¹ * Real.cos (π / 4)) + C') * t ^ 2 = C' * t ^ 2 + B * Real.cos (π / 4) * t + A := by field_simp; ring
    linarith
  obtain rfl : A = 0 := le_antisymm A1 A0
  obtain rfl : C' = 0 := le_antisymm C1 C0
  have B0 : B < 0 := by
    have h3 := lo 1 one_pos
    have h4 : 0 < Real.cos (π / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h5 := f2 0
    rcases lt_trichotomy B 0 with h6 | h6 | h6
    · exact h6
    · rw [h6] at h5; simp at h5
    · nlinarith [mul_pos h6 h4]
  -- the outer half-plane has no room
  have O := H.wd.bd.outer
  have F₀ := H.wd.bd.af_out hER
  obtain ⟨w1, -⟩ := low_mem (half_pos F₀.h_pos)
  set w₀ : ℂ := ((h₀ / 2 : ℝ) : ℂ) / 2 * Complex.I
  have wS := half_sub F₀.h_pos w1
  obtain ⟨u, u1, u2⟩ := H.U.surj (H.wd.bd.holes.isOpen) (H.wd.bd.holes.preconn hER) _ (F₀.maps wS)
  obtain ⟨c1, c2⟩ := co_mem (H.sb I) (mem_ball1.1 u1)
  set ω := co (l I) (h I) u
  rcases le_or_gt ω.im (h I / 2) with h3 | h3
  · have := (H.wd.bd.closed_embed hER (e := some I) (f := none) c1.1 h3 w1 (by change P I ω = P₀ w₀; rw [← (H.lf I).2 _ c1, c2, u2])).1
    exact Option.some_ne_none _ this
  · have h4 : Real.cos (π * ω.im / h I) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by rw [lt_div_iff₀ hI]; nlinarith) (by
      have : π * ω.im / h I < π := by rw [div_lt_iff₀ hI]; exact mul_lt_mul_of_pos_left c1.2 hp
      linarith)
    obtain ⟨x', ⟨z₂, z3, rfl⟩, e3⟩ := (im _).1 ((hf ω c1).2 (by
      have := Real.exp_pos (π * ω.re / h I); nlinarith [mul_pos_of_neg_of_neg B0 (mul_neg_of_pos_of_neg this h4)]))
    have z3S := half_sub (H.hh J) z3
    have := (H.wd.bd.closed_embed hER (e := some J) (f := none) z3.1 z3.2.le w1 (by change P J z₂ = P₀ w₀; rw [← (H.lf J).2 _ z3S, ← hγ.2 _ ((H.sb J).lt z3S), e3, c2, u2])).1
    exact Option.some_ne_none _ this

/-- **the width** of the closed half-plane -/
theorem width {I J : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) (hd : ∀ x ∈ l I '' S (h I / 2), ¬∃ x' ∈ l J '' S (h J / 2), γ x' = x) {x y : ℂ} (hx : x ∈ l J '' S (h J / 2) ∪ line (l J) (h J)) (hy : y ∈ l J '' S (h J / 2) ∪ line (l J) (h J)) :
    dd (ft (l I) (h I) (γ x)) (ft (l I) (h I) (γ y)) ≤ C := by
  have hJ := H.hh J
  have hI := H.hh I
  have hp := Real.pi_pos
  have im : ∀ x, x ∈ (fun z => γ (l J z)) '' S (h J / 2) ↔ ∃ x' ∈ l J '' S (h J / 2), γ x' = x := fun x => by
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, mem_image_of_mem _ hz, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
  have cc : ContinuousOn (co (l I) (h I)) (ball 0 1) := by have := (inv_holo (H.sb I).1 (H.sb I).2.1 (isOpen_S (h I))).continuousOn; rwa [(H.sb I).2.2] at this
  set f : ℂ → ℝ := fun z => (co (l I) (h I) (γ (l J z))).re with hf
  have fc : ContinuousOn f (S (h J)) := continuous_re.comp_continuousOn (cc.comp (H.sb_dc hγ J).1.continuousOn fun z hz => mem_ball1.2 ((H.sb_dc hγ J).lt hz))
  have opn : ∀ z ∈ S (h J / 2), ∀ w ∈ S (h J / 2), f z ≤ f w + 1 := fun z hz w hw => by
    obtain ⟨a1, a2⟩ := co_mem (H.sb I) ((H.sb_dc hγ J).lt (half_sub hJ hz))
    obtain ⟨b1, b2⟩ := co_mem (H.sb I) ((H.sb_dc hγ J).lt (half_sub hJ hw))
    exact (half_width hI hJ (H.sb I) (H.sb_dc hγ J) (fun ζ hζ h3 => hd _ (mem_image_of_mem _ hζ) ((im _).1 h3)) (fun ζ hζ h3 h4 => H.half_tn hγ hd hζ ((im _).1 h3) ((im _).1 h4)) b1 a1 (by rw [b2]; exact ⟨w, hw, rfl⟩) (by rw [a2]; exact ⟨z, hz, rfl⟩)).le
  -- the closure
  have cls : ∀ z : ℂ, 0 < z.im → z.im ≤ h J / 2 → z ∈ S (h J) ∧ (𝓝[S (h J / 2)] z).NeBot := fun z z1 z2 => by
    refine ⟨⟨z1, by linarith⟩, mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)⟩
    set t := min (ε / 2) (z.im / 2)
    have t0 : 0 < t := lt_min (by linarith) (by linarith)
    have t1 : t ≤ z.im / 2 := min_le_right _ _
    refine ⟨z - t * Complex.I, ⟨by simp; linarith, by simp; linarith⟩, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg t0.le]
    linarith [min_le_left (ε / 2) (z.im / 2)]
  have key : ∀ z w : ℂ, 0 < z.im → z.im ≤ h J / 2 → 0 < w.im → w.im ≤ h J / 2 → f z ≤ f w + 1 := fun z w z1 z2 w1 w2 => by
    obtain ⟨zS, zn⟩ := cls z z1 z2
    obtain ⟨wS, wn⟩ := cls w w1 w2
    have s1 : S (h J / 2) ⊆ S (h J) := S_mono (by linarith)
    have lz : Tendsto f (𝓝[S (h J / 2)] z) (𝓝 (f z)) := (fc z zS).mono_left (nhdsWithin_mono _ s1)
    have lw : Tendsto f (𝓝[S (h J / 2)] w) (𝓝 (f w)) := (fc w wS).mono_left (nhdsWithin_mono _ s1)
    refine le_of_tendsto lz (eventually_nhdsWithin_of_forall fun z' hz' => ?_)
    exact ge_of_tendsto (lw.add_const 1) (eventually_nhdsWithin_of_forall fun w' hw' => opn z' hz' w' hw')
  have cz : ∀ x ∈ l J '' S (h J / 2) ∪ line (l J) (h J), ∃ z : ℂ, 0 < z.im ∧ z.im ≤ h J / 2 ∧ l J z = x := by
    rintro x (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨z, hz.1, hz.2.le, rfl⟩
    · have hz : z.im = h J / 2 := hz
      exact ⟨z, by rw [hz]; linarith, hz.le, rfl⟩
  obtain ⟨z, z1, z2, rfl⟩ := cz x hx
  obtain ⟨w, w1, w2, rfl⟩ := cz y hy
  rw [ft_dd hI (H.sb I)]
  have h3 : |f z - f w| ≤ 1 := abs_le.2 ⟨by linarith [key w z w1 w2 z1 z2], by linarith [key z w z1 z2 w1 w2]⟩
  calc π / h I * |f z - f w| ≤ π / h I * 1 := by gcongr
    _ ≤ C := by rw [mul_one]; exact H.wide I

end Sy
end MLC.Mx

module

public import MLC.SmA

@[expose] public section

/-! # Conformality along the copies, II: two levels with one class

* `chart_idx`: the deep copies of the classes of `Idx` are in the coordinate disks, with one window;
* `Dat.At.ne`: the heights of different classes are different at every point of the slice;
* **`slice_var`: two levels in one slice with the same class `y`, at distance `≤ ε`. For two classes `w`, `v` near `y`, at positions of size `≤ ε²`, the ratios `(z_w - x) / (z_v - x)` at the two levels agree up to a factor `1 + O(ε)`. The constant depends on a bound for the ratio, not on the size of the positions.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ ρ : ℝ} {b N : ℕ} {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} {D : Dat} {ω : ℤ → (𝕋).P} {h₁ : Tan D.U}

/-- the letters below the level `n` -/
def tl (j : Tr b B δ θ) (n : ℕ) : ℕ → (𝕋).P := fun i => j.l (n + 1 + i)

/-- the class of the level has the letters below it -/
lemma tl_cls (j : Tr b B δ θ) (n k : ℕ) : j.d n ∈ (𝕋).copy ((𝕋).pre (tl j n) k) := by
  have := j.tw.lv.itin n k
  refine (iff_of_eq ?_).1 this
  congr 3; funext i; simp only [tl]; congr 1; omega

/-- **the classes in the deep copies have positions in the coordinates** -/
theorem chart_idx (H : D.At b B δ θ ρ s y ω h₁) {κ η : ℝ} (hη : 0 < η) (hηκ : η < κ) : ∃ m, ∀ (j : Tr b B δ θ) n, Win ω m j n → ∀ ψ, D.Crd κ ψ j n → (∀ t ∈ ball (0 : ℂ) κ, hR (lp j.l n) D.U (ψ t) ∈ closedBall h₁ (D.ρ₀ / 2)) ∧
    j.d n ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ ∧ ∀ w ∈ Idx, w ∈ (𝕋).copy ((𝕋).pre (tl j n) m) → w ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ ∧ ∃ t ∈ closedBall (0 : ℂ) η, D.Λ w (hR (lp j.l n) D.U (ψ t)) = 0 ∧ ψ t = ((𝕋).comp ((𝕋).pre j.l (n + 1)) w : M) := by
  refine win_ev fun u n h => ?_
  by_contra! hcon
  choose ψ h1 h2 using hcon
  have W := H.2.2 u n h
  obtain ⟨V, hV, h3⟩ := W.pts hη hηκ (ψ := ψ) (.of_forall h1)
  obtain ⟨η', hη', hVs⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := copy_small b (half_pos hη')
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := (h3.and ((W.hd.eventually (ball_mem_nhds _ (half_pos hη'))).and ((eventually_ge_atTop N).and (W.near.and W.gr_d)))).exists
  obtain ⟨w, w1, w2, w3⟩ := h2 k (fun t ht => k4 _ ((h1 k).2.2.1 ht)) k5
  have hwV : w ∈ V := hVs (by
    have h4 := hN _ (fun i hi => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi; exact (u k).tw.bd _) (by rw [TuningData.pre_length]; exact k3) _ w2 _ (tl_cls (u k) (n k) k)
    rw [mem_ball]
    linarith [dist_triangle w ((u k).d (n k)) (y ω 0), mem_ball.1 k2])
  obtain ⟨g1, t, t1, t2, t3⟩ := k1 w hwV w1
  exact w3 g1 t t1 t2 t3

/-- **the heights of different classes are different** -/
theorem Dat.At.ne (H : D.At b B δ θ ρ s y ω h₁) {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ} (hu : Cvg ω u n) {w v : M} (hw : w ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ) (hv : v ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ) (hne : w ≠ v) {h : Tan D.U} (hh : h ∈ ball h₁ D.ρ₀) :
    D.Λ w h ≠ D.Λ v h := fun he => by
  have W := H.2.2 u n hu
  have hl := (hw.2 h hh).1.le
  have c1 := ((hw.2 h hh).2 _ hl).2 rfl
  have c2 := ((hv.2 h hh).2 _ hl).2 he
  exact hne (Ly.cls_inj (W.gr.good h hh _ hl).ql c1 c2)

/-! ## The comparison -/

/-- positions and points: the point at the position `t` is `D₀ t` from the center, up to a small factor -/
lemma univ_one {κ C : ℝ} (hC : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 κ) → InjOn ψ (ball 0 κ) → ∀ t ∈ ball (0 : ℂ) (κ / 2), ‖ψ t - ψ 0 - deriv ψ 0 * t‖ ≤ C * ‖deriv ψ 0‖ * ‖t‖ ^ 2) (hκ : 0 < κ) {ψ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ψ (ball 0 κ)) (h2 : InjOn ψ (ball 0 κ))
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (κ / 2)) (h0 : t ≠ 0) : deriv ψ 0 ≠ 0 ∧ ‖(ψ t - ψ 0) / (deriv ψ 0 * t) - 1‖ ≤ C * ‖t‖ := by
  have hd : deriv ψ 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h1 h2 (mem_ball_self hκ)
  have hp : deriv ψ 0 * t ≠ 0 := mul_ne_zero hd h0
  refine ⟨hd, ?_⟩
  rw [div_sub_one hp, norm_div, div_le_iff₀ (norm_pos_iff.2 hp), norm_mul]
  refine (hC ψ h1 h2 t ht).trans (le_of_eq ?_)
  ring

/-- the logarithm against the square root -/
lemma log_sq {M t : ℝ} (hM : 0 < M) (ht : 0 < t) : Real.log (M / t) ≤ 1 + 2 * √(M / t) ∧ t * (1 + 2 * √(M / t)) = t + 2 * √M * √t := by
  have h0 : 0 < M / t := by positivity
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h0)
    rw [Real.log_sqrt h0.le] at h1; linarith
  · have h2 : t * √(M / t) = √M * √t := by
      rw [Real.sqrt_div hM.le, ← mul_div_assoc, div_eq_iff (Real.sqrt_pos.2 ht).ne', mul_assoc, Real.mul_self_sqrt ht.le, mul_comm]
    linear_combination 2 * h2

/-- one coordinate: what `slice_var` needs about the level `n` of `j` -/
structure Dat.Lc (D : Dat) (h₁ : Tan D.U) (κ : ℝ) (ψ : ℂ → ℂ) (j : Tr b B δ θ) (n : ℕ) : Prop where
  crd : D.Crd κ ψ j n
  mem : ∀ t ∈ ball (0 : ℂ) κ, hR (lp j.l n) D.U (ψ t) ∈ closedBall h₁ (D.ρ₀ / 2)
  dif : DifferentiableOn ℂ (fun t => hR (lp j.l n) D.U (ψ t)) (ball 0 κ)

lemma Dat.Crd.lc {κ : ℝ} {ψ : ℂ → ℂ} {j : Tr b B δ θ} {n : ℕ} (h : D.Crd κ ψ j n) (h' : ∀ t ∈ ball (0 : ℂ) κ, hR (lp j.l n) D.U (ψ t) ∈ closedBall h₁ (D.ρ₀ / 2)) : D.Lc h₁ κ ψ j n where
  crd := h
  mem := h'
  dif t ht := ((hR_diff _ D.U ((h.2.2.1 ht).2 _ le_rfl).1).comp_differentiableWithinAt t (h.1 t ht))

/-- the curve is Lipschitz near the center -/
lemma Dat.Lc.lip {κ : ℝ} {ψ : ℂ → ℂ} {j : Tr b B δ θ} {n : ℕ} (L : D.Lc h₁ κ ψ j n) {t t' : ℂ} (ht : ‖t‖ ≤ κ / 8) (ht' : ‖t'‖ ≤ κ / 8) (hκ : 0 < κ) : ‖hR (lp j.l n) D.U (ψ t) - hR (lp j.l n) D.U (ψ t')‖ ≤ 2 * D.ρ₀ / κ * ‖t - t'‖ := by
  have hs : ball t' (κ / 2) ⊆ ball 0 κ := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun t => hR (lp j.l n) D.U (ψ t)) (c := t') (z := t) (R₁ := κ / 2) (R₂ := D.ρ₀) (L.dif.mono hs) (fun z hz => by
    have h2 := mem_closedBall.1 (L.mem z (hs hz))
    have h3 := mem_closedBall.1 (L.mem t' (hs (mem_ball_self (by positivity))))
    rw [mem_closedBall]
    linarith [dist_triangle_right (hR (lp j.l n) D.U (ψ z)) (hR (lp j.l n) D.U (ψ t')) h₁]) (by
      rw [mem_ball, dist_eq_norm]; linarith [norm_sub_le t t'])
  rw [dist_eq_norm, dist_eq_norm] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

/-- **the comparison of the positions**; the second pair is ordered by size -/
theorem pos_var {κ : ℝ} (hκ : 0 < κ) (hρ : 0 < D.ρ₀) (hr : 0 < D.r₁) {K : ℝ} (hK : 1 ≤ K) : ∃ C ≥ 1, ∀ (h₁ : Tan D.U) (j j' : Tr b B δ θ) (n n' : ℕ) (ψ ψ' : ℂ → ℂ), D.Lc h₁ κ ψ j n → D.Lc h₁ κ ψ' j' n' → ∀ w v : M, j.d n = j'.d n' →
    j.d n ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ → w ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ → v ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ → (∀ h ∈ ball h₁ D.ρ₀, D.Λ w h ≠ D.Λ (j.d n) h ∧ D.Λ v h ≠ D.Λ (j.d n) h ∧ D.Λ w h ≠ D.Λ v h) →
    ∀ t u t' u' : ℂ, ‖t‖ ≤ κ / 8 → ‖u‖ ≤ κ / 8 → ‖t'‖ ≤ κ / 8 → ‖u'‖ ≤ κ / 8 → D.Λ w (hR (lp j.l n) D.U (ψ t)) = 0 → D.Λ v (hR (lp j.l n) D.U (ψ u)) = 0 → D.Λ w (hR (lp j'.l n') D.U (ψ' t')) = 0 → D.Λ v (hR (lp j'.l n') D.U (ψ' u')) = 0 →
    ∀ ε : ℝ, C * ε ≤ 1 → ‖hR (lp j'.l n') D.U (ψ' 0) - hR (lp j.l n) D.U (ψ 0)‖ ≤ ε → ‖t‖ ≤ ε ^ 2 → ‖u‖ ≤ ε ^ 2 → ‖t'‖ ≤ ε ^ 2 → ‖u'‖ ≤ ε ^ 2 → ‖t‖ ≤ K * ‖u‖ → ‖u‖ ≤ K * ‖t‖ → ‖t'‖ ≤ ‖u'‖ → ‖t' / u' / (t / u) - 1‖ ≤ C * ε := by
  obtain ⟨C₀, hC₀⟩ := omit_var (2 * K)
  have hC0 := hC₀.1
  set A := 2 * D.ρ₀ / κ with hA
  have hA0 : 0 < A := by positivity
  set M₁ := 2 * D.r₁ with hM₁
  have hM0 : 0 < M₁ := by positivity
  set c₁ := 16 * A * (K + 1) * (1 + 2 * √M₁) / D.ρ₀ with hc₁
  set c₂ := 8 * (2 * A + 1) / D.ρ₀ with hc₂
  have c10 : 0 ≤ c₁ := by positivity
  have c20 : 0 ≤ c₂ := by positivity
  have hc0 : 0 ≤ 16 * K * C₀ * (2 * A + 1) / D.ρ₀ := by positivity
  refine ⟨1 + 16 * K * C₀ * (2 * A + 1) / D.ρ₀ + 4 * c₁ + c₂, by linarith, fun h₁ j j' n n' ψ ψ' L L' w v hd hy hw hv hne t u t' u' b1 b2 b3 b4 z1 z2 z3 z4 ε hε hc e1 e2 e3 e4 k1 k2 k3 => ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hc
  have f0 : 0 ≤ 16 * K * C₀ * (2 * A + 1) / D.ρ₀ * ε := by positivity
  have f1 : 0 ≤ c₁ * ε := by positivity
  have f2 : 0 ≤ c₂ * ε := by positivity
  have hε' : ε + 16 * K * C₀ * (2 * A + 1) / D.ρ₀ * ε + 4 * (c₁ * ε) + c₂ * ε ≤ 1 := by linarith
  have hsub : closedBall h₁ (D.ρ₀ / 2) ⊆ ball h₁ D.ρ₀ := closedBall_subset_ball (by linarith)
  have hin : ∀ {t : ℂ}, ‖t‖ ≤ κ / 8 → t ∈ ball (0 : ℂ) κ := fun {t} h => by rw [mem_ball_zero_iff]; linarith
  have sq : ε ^ 2 ≤ ε := by nlinarith
  -- the values of the differences
  set P : Tan D.U → ℂ := fun h => D.Λ w h - D.Λ (j.d n) h with hP
  set R : Tan D.U → ℂ := fun h => D.Λ v h - D.Λ (j.d n) h with hR'
  have hy1 : ∀ {t}, ‖t‖ ≤ κ / 8 → D.Λ (j.d n) (hR (lp j.l n) D.U (ψ t)) = t := fun h => L.crd.2.2.2.2 _ (hin h)
  have hy2 : ∀ {t}, ‖t‖ ≤ κ / 8 → D.Λ (j.d n) (hR (lp j'.l n') D.U (ψ' t)) = t := fun h => by rw [hd]; exact L'.crd.2.2.2.2 _ (hin h)
  have v1 : P (hR (lp j.l n) D.U (ψ t)) = -t := by simp only [hP]; rw [z1, hy1 b1, zero_sub]
  have v2 : R (hR (lp j.l n) D.U (ψ u)) = -u := by simp only [hR']; rw [z2, hy1 b2, zero_sub]
  have v3 : P (hR (lp j'.l n') D.U (ψ' t')) = -t' := by simp only [hP]; rw [z3, hy2 b3, zero_sub]
  have v4 : R (hR (lp j'.l n') D.U (ψ' u')) = -u' := by simp only [hR']; rw [z4, hy2 b4, zero_sub]
  have hu : 0 < ‖u‖ := norm_pos_iff.2 fun h => sub_ne_zero.2 (hne _ (hsub (L.mem _ (hin b2)))).2.1 (by have := v2; simp only [hR'] at this; rw [this, h, neg_zero])
  have hu' : 0 < ‖u'‖ := norm_pos_iff.2 fun h => sub_ne_zero.2 (hne _ (hsub (L'.mem _ (hin b4)))).2.1 (by have := v4; simp only [hR'] at this; rw [this, h, neg_zero])
  have dΛ : ∀ {x : M}, x ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ → DifferentiableOn ℂ (D.Λ x) (ball h₁ D.ρ₀) := fun hx => hx.1.differentiableOn
  have lg : ∀ {q : ℂ}, 0 < ‖q‖ → ‖q‖ ≤ ε ^ 2 → 1 ≤ 1 + 2 * √(M₁ / ‖q‖) ∧ 16 * (1 + 2 * √(M₁ / ‖q‖)) * (A * (K + 1) * ‖q‖) ≤ c₁ * ε * D.ρ₀ := fun {q} h1 h2 => by
    have h3 := (log_sq hM0 h1).2
    have h4 : √‖q‖ ≤ ε := by rw [← Real.sqrt_sq hε0]; exact Real.sqrt_le_sqrt h2
    refine ⟨by have := Real.sqrt_nonneg (M₁ / ‖q‖); linarith, ?_⟩
    calc _ = 16 * A * (K + 1) * (‖q‖ * (1 + 2 * √(M₁ / ‖q‖))) := by ring
      _ ≤ 16 * A * (K + 1) * (ε + 2 * √M₁ * ε) := by rw [h3]; gcongr; exact h2.trans sq
      _ = _ := by rw [hc₁]; field_simp
  have key := pair_var (h₁ := h₁) (P := P) (R := R) (M := M₁) (m := 1 + 2 * √(M₁ / ‖u‖)) (m' := 1 + 2 * √(M₁ / ‖u'‖)) (e := (2 * A + 1) * ε) (e₁ := A * (K + 1) * ‖u‖) (e₁' := A * (K + 1) * ‖u'‖) (η := c₁ * ε)
    (a := hR (lp j.l n) D.U (ψ t)) (c := hR (lp j.l n) D.U (ψ u)) (a' := hR (lp j'.l n') D.U (ψ' t')) (c' := hR (lp j'.l n') D.U (ψ' u')) hK hC₀ hρ ((dΛ hw).sub (dΛ hy)) ((dΛ hv).sub (dΛ hy))
    (fun h hh => ⟨sub_ne_zero.2 (hne h hh).1, sub_ne_zero.2 (hne h hh).2.1, fun h1 => (hne h hh).2.2 (sub_left_injective h1)⟩)
    (fun h hh => by have h1 := (hv.2 h hh).1; have h2 := (hy.2 h hh).1; exact (norm_sub_le _ _).trans (by linarith)) (lg hu e2).1 (lg hu' e4).1 (L.mem _ (hin b1)) (L.mem _ (hin b2)) (L'.mem _ (hin b3)) (L'.mem _ (hin b4))
    (by rw [v2, norm_neg]; exact (log_sq hM0 hu).1) (by rw [v4, norm_neg]; exact (log_sq hM0 hu').1) (by rw [v1, v2, norm_neg, norm_neg]; exact k1) (by rw [v1, v2, norm_neg, norm_neg]; exact k2)
    ((L.lip b1 b2 hκ).trans (by rw [mul_assoc]; gcongr; linarith [norm_sub_le t u])) ((L'.lip b3 b4 hκ).trans (by
      rw [mul_assoc]; gcongr
      have : 0 ≤ (K - 1) * ‖u'‖ := mul_nonneg (by linarith) hu'.le
      linarith [norm_sub_le t' u']))
    (by
      have h0 : ‖(0 : ℂ)‖ ≤ κ / 8 := by rw [norm_zero]; positivity
      have h1 := L.lip h0 b1 hκ
      have h2 := L'.lip b3 h0 hκ
      rw [zero_sub, norm_neg] at h1
      rw [sub_zero] at h2
      have h3 : A * ‖t‖ ≤ A * ε := by gcongr; exact e1.trans sq
      have h4 : A * ‖t'‖ ≤ A * ε := by gcongr; exact e3.trans sq
      have h5 := norm_sub_le_norm_sub_add_norm_sub (hR (lp j'.l n') D.U (ψ' t')) (hR (lp j'.l n') D.U (ψ' 0)) (hR (lp j.l n) D.U (ψ t))
      have h6 := norm_sub_le_norm_sub_add_norm_sub (hR (lp j'.l n') D.U (ψ' 0)) (hR (lp j.l n) D.U (ψ 0)) (hR (lp j.l n) D.U (ψ t))
      linarith)
    (by
      have h1 : c₂ * ε ≤ 1 := by linarith
      rw [hc₂, div_mul_eq_mul_div, div_le_one hρ] at h1; linarith) (lg hu e2).2 (lg hu' e4).2 (by linarith)
  rw [v1, v2, v3, v4, neg_div_neg_eq, neg_div_neg_eq] at key
  refine key.trans ?_
  have h1 : 16 * K * C₀ * ((2 * A + 1) * ε) / D.ρ₀ = 16 * K * C₀ * (2 * A + 1) / D.ρ₀ * ε := by ring
  rw [h1]; linarith

/-- **the comparison of two levels with one class** -/
theorem slice_var {κ : ℝ} (hκ : 0 < κ) (hρ : 0 < D.ρ₀) (hr : 0 < D.r₁) {K : ℝ} (hK : 1 ≤ K) : ∃ C ≥ 1, ∀ (h₁ : Tan D.U) (j j' : Tr b B δ θ) (n n' : ℕ) (ψ ψ' : ℂ → ℂ), D.Lc h₁ κ ψ j n → D.Lc h₁ κ ψ' j' n' → ∀ w v : M, j.d n = j'.d n' →
    j.d n ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ → w ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ → v ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ → (∀ h ∈ ball h₁ D.ρ₀, D.Λ w h ≠ D.Λ (j.d n) h ∧ D.Λ v h ≠ D.Λ (j.d n) h ∧ D.Λ w h ≠ D.Λ v h) →
    ∀ t u t' u' : ℂ, ‖t‖ ≤ κ / 8 → ‖u‖ ≤ κ / 8 → ‖t'‖ ≤ κ / 8 → ‖u'‖ ≤ κ / 8 → D.Λ w (hR (lp j.l n) D.U (ψ t)) = 0 → D.Λ v (hR (lp j.l n) D.U (ψ u)) = 0 → D.Λ w (hR (lp j'.l n') D.U (ψ' t')) = 0 → D.Λ v (hR (lp j'.l n') D.U (ψ' u')) = 0 →
    ∀ ε : ℝ, C * ε ≤ 1 → ‖hR (lp j'.l n') D.U (ψ' 0) - hR (lp j.l n) D.U (ψ 0)‖ ≤ ε → ‖t‖ ≤ ε ^ 2 → ‖u‖ ≤ ε ^ 2 → ‖t'‖ ≤ ε ^ 2 → ‖u'‖ ≤ ε ^ 2 → ‖ψ t - j.x‖ ≤ K * ‖ψ u - j.x‖ → ‖ψ u - j.x‖ ≤ K * ‖ψ t - j.x‖ →
    ‖(ψ' t' - j'.x) / (ψ' u' - j'.x) / ((ψ t - j.x) / (ψ u - j.x)) - 1‖ ≤ C * ε := by
  obtain ⟨C₁, hC₁, H⟩ := pos_var (b := b) (B := B) (δ := δ) (θ := θ) hκ hρ hr (K := 3 * K) (by linarith)
  obtain ⟨C₂, hC₂, H₂⟩ := univ_two hκ
  refine ⟨32 * C₁ + 21 * C₂, by linarith, fun h₁ j j' n n' ψ ψ' L L' w v hd hy hw hv hne t u t' u' b1 b2 b3 b4 z1 z2 z3 z4 ε hε hc e1 e2 e3 e4 k1 k2 => ?_⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hc
  have f1 : ε ≤ C₁ * ε := le_mul_of_one_le_left hε0 hC₁
  have f2 : 0 ≤ C₂ * ε := by positivity
  have hε' : 32 * (C₁ * ε) + 21 * (C₂ * ε) ≤ 1 := by linarith
  have sq : ε ^ 2 ≤ ε := by nlinarith
  have hin : ∀ {t : ℂ}, ‖t‖ ≤ κ / 8 → t ∈ ball (0 : ℂ) κ := fun {t} h => by rw [mem_ball_zero_iff]; linarith
  have hin' : ∀ {t : ℂ}, ‖t‖ ≤ κ / 8 → t ∈ ball (0 : ℂ) (κ / 2) := fun {t} h => by rw [mem_ball_zero_iff]; linarith
  have hsub : closedBall h₁ (D.ρ₀ / 2) ⊆ ball h₁ D.ρ₀ := closedBall_subset_ball (by linarith)
  have hy1 : ∀ {t}, ‖t‖ ≤ κ / 8 → D.Λ (j.d n) (hR (lp j.l n) D.U (ψ t)) = t := fun h => L.crd.2.2.2.2 _ (hin h)
  have hy2 : ∀ {t}, ‖t‖ ≤ κ / 8 → D.Λ (j.d n) (hR (lp j'.l n') D.U (ψ' t)) = t := fun h => by rw [hd]; exact L'.crd.2.2.2.2 _ (hin h)
  have t0 : t ≠ 0 := fun h => (hne _ (hsub (L.mem _ (hin b1)))).1 (by rw [z1, hy1 b1, h])
  have u0 : u ≠ 0 := fun h => (hne _ (hsub (L.mem _ (hin b2)))).2.1 (by rw [z2, hy1 b2, h])
  have t0' : t' ≠ 0 := fun h => (hne _ (hsub (L'.mem _ (hin b3)))).1 (by rw [z3, hy2 b3, h])
  have u0' : u' ≠ 0 := fun h => (hne _ (hsub (L'.mem _ (hin b4)))).2.1 (by rw [z4, hy2 b4, h])
  -- the points in terms of the positions
  have lin : ∀ {φ : ℂ → ℂ} {i : Tr b B δ θ} {m : ℕ} {q : ℂ}, D.Lc h₁ κ φ i m → ‖q‖ ≤ κ / 8 → ‖q‖ ≤ ε ^ 2 → q ≠ 0 → deriv φ 0 ≠ 0 ∧ ‖(φ q - i.x) / (deriv φ 0 * q) - 1‖ ≤ C₂ * ε := fun {φ i m q} l h1 h2 h3 => by
    obtain ⟨h4, h5⟩ := univ_one H₂ hκ l.crd.1 l.crd.2.1 (hin' h1) h3
    have h6 : φ 0 = i.x := l.crd.2.2.2.1
    rw [h6] at h5
    exact ⟨h4, h5.trans (by gcongr; exact h2.trans sq)⟩
  obtain ⟨d1, l1⟩ := lin L b1 e1 t0
  obtain ⟨-, l2⟩ := lin L b2 e2 u0
  obtain ⟨d1', l3⟩ := lin L' b3 e3 t0'
  obtain ⟨-, l4⟩ := lin L' b4 e4 u0'
  have hd0 := norm_pos_iff.2 d1
  have lo : ∀ {q : ℂ}, q ≠ 0 → ‖(ψ q - j.x) / (deriv ψ 0 * q) - 1‖ ≤ C₂ * ε → ‖deriv ψ 0‖ * ‖q‖ ≤ 2 * ‖ψ q - j.x‖ ∧ 2 * ‖ψ q - j.x‖ ≤ 3 * (‖deriv ψ 0‖ * ‖q‖) := fun {q} h0 h1 => by
    have hp : 0 < ‖deriv ψ 0 * q‖ := norm_pos_iff.2 (mul_ne_zero d1 h0)
    have h2 := half_le h1 (by linarith)
    have h3 := norm_add_le ((ψ q - j.x) / (deriv ψ 0 * q) - 1) 1
    rw [sub_add_cancel, norm_one] at h3
    rw [norm_div, le_div_iff₀ hp] at h2
    have h4 : ‖ψ q - j.x‖ / ‖deriv ψ 0 * q‖ ≤ 3 / 2 := by rw [← norm_div]; linarith
    rw [div_le_iff₀ hp] at h4
    rw [← norm_mul]; constructor <;> linarith
  obtain ⟨p1, p2⟩ := lo t0 l1
  obtain ⟨p3, p4⟩ := lo u0 l2
  have m1 : ‖t‖ ≤ 3 * K * ‖u‖ := by
    refine le_of_mul_le_mul_left ?_ hd0
    nlinarith [mul_le_mul_of_nonneg_left p4 (by linarith : 0 ≤ K)]
  have m2 : ‖u‖ ≤ 3 * K * ‖t‖ := by
    refine le_of_mul_le_mul_left ?_ hd0
    nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ K)]
  -- the positions
  have main : ‖t' / u' / (t / u) - 1‖ ≤ 2 * (C₁ * ε) := by
    rcases le_total ‖t'‖ ‖u'‖ with h | h
    · refine (H h₁ j j' n n' ψ ψ' L L' w v hd hy hw hv hne t u t' u' b1 b2 b3 b4 z1 z2 z3 z4 ε (by linarith) hc e1 e2 e3 e4 m1 m2 h).trans (by linarith)
    · have h1 := H h₁ j j' n n' ψ ψ' L L' v w hd hy hv hw (fun h hh => ⟨(hne h hh).2.1, (hne h hh).1, (hne h hh).2.2.symm⟩) u t u' t' b2 b1 b4 b3 z2 z1 z4 z3 ε (by linarith) hc e2 e1 e4 e3 m2 m1 h
      have h2 := one_inv' h1 (by linarith)
      have h3 : (u' / t' / (u / t))⁻¹ = t' / u' / (t / u) := by field_simp
      rwa [h3] at h2
  have r1 := one_mul' main l3 (by linarith)
  have r2 := one_mul' r1 (one_inv' l4 (by linarith)) (by linarith)
  have r3 := one_mul' r2 (one_inv' l1 (by linarith)) (by linarith)
  have r4 := one_mul' r3 l2 (by linarith)
  have x1 : ψ t - j.x ≠ 0 := fun h => by have h1 := mul_pos hd0 (norm_pos_iff.2 t0); rw [h, norm_zero] at p1; linarith
  have x2 : ψ u - j.x ≠ 0 := fun h => by have h1 := mul_pos hd0 (norm_pos_iff.2 u0); rw [h, norm_zero] at p3; linarith
  have x4 : ψ' u' - j'.x ≠ 0 := fun h => by
    rw [h, zero_div, zero_sub, norm_neg, norm_one] at l4; linarith
  have er : t' / u' / (t / u) * ((ψ' t' - j'.x) / (deriv ψ' 0 * t')) * ((ψ' u' - j'.x) / (deriv ψ' 0 * u'))⁻¹ * ((ψ t - j.x) / (deriv ψ 0 * t))⁻¹ * ((ψ u - j.x) / (deriv ψ 0 * u)) = (ψ' t' - j'.x) / (ψ' u' - j'.x) / ((ψ t - j.x) / (ψ u - j.x)) := by
    field_simp
  rw [er] at r4
  refine r4.trans (le_of_eq ?_)
  ring

end MLC.Ar

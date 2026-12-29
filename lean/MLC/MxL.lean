module

public import MLC.MxK

@[expose] public section

/-! # The height of the image

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.2.

* `disk_in`: in the Riemann coordinate of the funnel, the part of height `h / 8` is in a disk of radius `< 1`;
* `Dl`, `exists_ne`, `exists_eq`: the disk around `Yt ι (Y j)` with what is needed of it, for `j ≠ k` and `j = k`. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ}
variable (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)

/-- the radius -/
def rd (K : ℝ) : ℝ := 1 / (1 + 1 / 2 * Real.exp (-(2 * π / (1 / (8 * K)))))

lemma rd_pos (K : ℝ) : 0 < rd K := by unfold rd; positivity
lemma rd_lt (K : ℝ) : rd K < 1 := by
  unfold rd; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (-(2 * π / (1 / (8 * K))))]

include H

/-- in the Riemann coordinate of the funnel, centered at a point of height `< h / 8`, the points of height `< h / 8` are not near the circle -/
lemma disk_in {j : ZMod q} {β χ : ℂ → ℂ} {t : ℂ} (b3 : DifferentiableOn ℂ χ (D (Y j) (P j) (3 * h j / 8))) (b4 : MapsTo χ (D (Y j) (P j) (3 * h j / 8)) (ball 0 1))
    (b5 : ∀ z ∈ ball (0 : ℂ) 1, χ (β z) = z) (b6 : ∀ x ∈ D (Y j) (P j) (3 * h j / 8), β (χ x) = x) (b7 : β 0 = t) (ht : t ∈ D (Y j) (P j) (h j / 8)) {y : ℂ} (hy : y ∈ D (Y j) (P j) (h j / 8)) :
    ‖χ y‖ ≤ rd K := by
  unfold rd
  have hK := H.Kpos
  have hh := (H.bd.inner j).pos
  have hhK := H.high j
  have e8 : 1 / (8 * K) = 1 / K / 8 := by field_simp
  have k0 : 0 < 1 / K := by positivity
  set V := D (Y j) (P j) (3 * h j / 8) with hV
  have C := collar_map (collar_mono (H.bd.inner j).collar (H' := 3 * h j / 8) (by linarith)) (W := V) (f := χ) (H.vd_disk j).1.1 subset_union_left (fun z hz => .inr (mem_image_of_mem _ hz)) b3
    (fun x hx y hy e => by rw [← b6 x hx, e, b6 y hy])
  have Cd : DifferentiableOn ℂ (fun z => χ (P j z)) (S (3 * h j / 8)) := b3.comp ((H.bd.inner j).holo.mono (S_mono (by linarith))) fun z hz => .inr (mem_image_of_mem _ hz)
  have hm := C.modGE Cd (a := h j / 8) (b := h j / 4) (by linarith) (by linarith) (L := D (χ '' Y j) (fun z => χ (P j z)) (h j / 8)) D_subset_Dc
  have hsD : D (Y j) (P j) (h j / 8) ⊆ V := D_mono (by linarith)
  have im : ∀ x ∈ D (Y j) (P j) (h j / 8), χ x ∈ D (χ '' Y j) (fun z => χ (P j z)) (h j / 8) := by
    rintro x (hx | ⟨z, hz, rfl⟩)
    · exact .inl (mem_image_of_mem _ hx)
    · exact .inr ⟨z, hz, rfl⟩
  have m0 : (0 : ℂ) ∈ D (χ '' Y j) (fun z => χ (P j z)) (h j / 8) := by
    have := im _ ht; rwa [← b7, b5 0 (mem_ball_self one_pos)] at this
  have m1 : χ y ∈ D (χ '' Y j) (fun z => χ (P j z)) (h j / 8) := im y hy
  have hsub : D (χ '' Y j) (fun z => χ (P j z)) (h j / 4) ⊆ ball 0 1 := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact b4 (.inl hx)
    · exact b4 (.inr ⟨z, S_mono (by linarith) hz, rfl⟩)
  set c := 1 / 2 * Real.exp (-(2 * π / (1 / (8 * K)))) with hc
  have c0 : 0 < c := by positivity
  rcases eq_or_ne (χ y) 0 with h0 | h0
  · rw [h0, norm_zero]; positivity
  have n0 := norm_pos_iff.2 h0
  have n1 := mem_ball1.1 (hsub (D_mono (by linarith) m1))
  have n0' : (‖χ y‖ : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have est := circle_estimate (isBounded_ball.subset hsub) (D_mono (by linarith)) (C.isConnected_D (by linarith) (by linarith)).isPreconnected (by linarith) hm (x := χ y) (y := χ y / ‖χ y‖) m1 (fun h1 => by
    have := mem_ball1.1 (hsub h1)
    rw [norm_div, Complex.norm_real, norm_norm, div_self n0.ne'] at this; exact lt_irrefl _ this)
  have e1 : ‖χ y / ‖χ y‖ - χ y‖ = 1 - ‖χ y‖ := by
    rw [show χ y / (‖χ y‖ : ℂ) - χ y = ((1 - ‖χ y‖ : ℝ) : ℂ) * (χ y / ‖χ y‖) by push_cast; field_simp, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self n0.ne', mul_one, Real.norm_of_nonneg (by linarith)]
  have e2 : ‖χ y‖ ≤ diam (D (χ '' Y j) (fun z => χ (P j z)) (h j / 8)) := by
    have := Metric.dist_le_diam_of_mem (isBounded_ball.subset ((D_mono (by linarith)).trans hsub)) m1 m0
    rwa [dist_zero_right] at this
  have e3 : c ≤ 1 / 2 * Real.exp (-(2 * π / (h j / 4 - h j / 8))) := by
    rw [hc]; gcongr; rw [e8]; linarith
  rw [e1] at est
  have e4 : c * ‖χ y‖ ≤ 1 - ‖χ y‖ := (mul_le_mul e3 e2 n0.le (by positivity)).trans est
  rw [le_div_iff₀ (by linarith)]; linarith

/-- the disk around `Yt ι (Y j)`, with the lift `pr l` of the ring -/
structure Dl {q : ℕ} (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (p : ℂ → ℂ) (v : ℂ) (k : ZMod q) (ι pr : ℂ → ℂ) (ρ : ℝ) (j : ZMod q) (s : ℂ → ℂ) (K₀ : Set ℂ) : Prop where
  dk : Dk Y h P v ι j s K₀
  rad : K₀ ⊆ closedBall 0 ρ
  conn : IsPreconnected {ξ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)}
  pet : ∀ ξ, ‖ξ‖ < 1 → gg v (s ξ) ∈ Y (j + 1) → ι (s ξ) ∈ Q j
  ring : ∀ l, CL Y Q h P p (j + 1) l → ∀ z ∈ S (h (j + 1) / 8), ∃ ξ, ‖ξ‖ ≤ √ρ ∧ s ξ = pr (l z)
  odd : j = k → ∀ x ∈ Yt ι (Y k), ∃ ξ, ‖ξ‖ ≤ √ρ ∧ s ξ = -x
  /-- a connected set over the funnel does not leave the disk -/
  stay : ∀ C, IsPreconnected C → (∀ x ∈ C, ‖x‖ < 1 ∧ gg v x ∈ D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8)) → (C ∩ s '' ball 0 1).Nonempty → C ⊆ s '' ball 0 1

/-- **the critical disk** -/
theorem exists_eq {pr : ℂ → ℂ} (h1 : Self pr) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) (T : Ptl X Y v k ι Q) : ∃ s K₀, Dl Y Q h P p v k ι pr (√(rd K)) k s K₀ := by
  have F := H.bd.af_in hER (k + 1)
  have hh := F.h_pos
  obtain ⟨hd, hF, hb⟩ := H.vd_disk (k + 1)
  set V := D (Y (k + 1)) (P (k + 1)) (3 * h (k + 1) / 8) with hV
  have YV : Y (k + 1) ⊆ V := subset_union_left
  have vV : v ∈ V := YV H.crit
  obtain ⟨β, χ, b1, b2, b3, b4, b5, b6, b7⟩ := riem_disk hd (Metric.isBounded_ball.subset hb) vV
  have βi : InjOn β (ball 0 1) := fun x hx y hy e => by rw [← b5 x hx, e, b5 y hy]
  have bl : ∀ {ξ : ℂ}, ξ ∈ ball (0 : ℂ) 1 → ξ ^ 2 ∈ ball (0 : ℂ) 1 := fun hξ => mem_ball1.2 (Pt.Wd.sq_lt (mem_ball1.1 hξ))
  have βl : ∀ ζ ∈ ball (0 : ℂ) 1, ‖β ζ‖ < 1 := fun ζ hζ => mem_ball1.1 (hb (b2 hζ))
  -- the odd root
  set f : ℂ → ℂ := fun ζ => mob (-v) (β ζ) with hf
  have f1 : DifferentiableOn ℂ f (ball 0 1) := (differentiableOn_mob (norm_neg_lt H.v_lt)).comp b1 (b2.mono_right hb)
  have f0 : f 0 = 0 := by simp only [hf, b7]; simp [mob]
  have fi : InjOn f (ball 0 1) := fun x hx y hy e => βi hx hy (by
    have := congrArg (mob v) e
    simp only [hf] at this
    rwa [mob_neg_mob H.v_lt (βl x hx), mob_neg_mob H.v_lt (βl y hy)] at this)
  have b00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨g, g1, g2⟩ := exists_root (f := dslope f 0) ((differentiableOn_dslope (isOpen_ball.mem_nhds b00)).2 f1) fun z hz h0 => by
    rcases eq_or_ne z 0 with rfl | hne
    · rw [dslope_same] at h0; exact Koebe.deriv_ne_zero_of_injOn isOpen_ball f1 fi b00 h0
    · rw [dslope_of_ne _ hne, slope_def_field, f0, sub_zero, sub_zero, div_eq_zero_iff] at h0
      exact hne (fi hz b00 ((h0.resolve_right hne).trans f0.symm))
  set s : ℂ → ℂ := fun ξ => ξ * g (ξ ^ 2) with hs
  have s2 : ∀ ξ ∈ ball (0 : ℂ) 1, s ξ ^ 2 = mob (-v) (β (ξ ^ 2)) := fun ξ hξ => by
    have k1 : ξ ^ 2 * dslope f 0 (ξ ^ 2) = f (ξ ^ 2) := by
      have := sub_smul_dslope f 0 (ξ ^ 2); rwa [f0, sub_zero, sub_zero, smul_eq_mul] at this
    simp only [hs]; rw [mul_pow, g2 _ (bl hξ), k1]
  have sl : ∀ ξ ∈ ball (0 : ℂ) 1, ‖s ξ‖ < 1 := fun ξ hξ => H.root_lt (βl _ (bl hξ)) (s2 ξ hξ)
  have s1 : Self s := ⟨differentiableOn_id.mul (g1.comp (by fun_prop) fun ξ hξ => bl hξ), fun ξ hξ => mem_ball1.2 (sl ξ hξ)⟩
  have s3 : ∀ ξ ∈ ball (0 : ℂ) 1, gg v (s ξ) = β (ξ ^ 2) := fun ξ hξ => (H.gg_root (sl ξ hξ) (βl _ (bl hξ))).2 (s2 ξ hξ)
  have sn : ∀ ξ, s (-ξ) = -s ξ := fun ξ => by simp only [hs, neg_sq]; ring
  have s0 : s 0 = 0 := by simp [hs]
  have sz : ∀ ξ ∈ ball (0 : ℂ) 1, s ξ = 0 → ξ = 0 := fun ξ hξ h0 => by
    have := s3 ξ hξ; rw [h0, Wd.gg_zero, ← b7] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (βi b00 (bl hξ) this).symm
  have si : InjOn s (ball 0 1) := fun x hx y hy e => by
    have k1 : x ^ 2 = y ^ 2 := βi (bl hx) (bl hy) (by rw [← s3 x hx, e, s3 y hy])
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 k1 with k2 | k2
    · exact k2
    · rw [k2, sn] at e
      have := sz y hy (neg_eq_self.1 e)
      rw [k2, this, neg_zero]
  -- its image
  have sv : ∀ x, ‖x‖ < 1 → gg v x ∈ V → x ∈ s '' ball 0 1 := fun x hx hxV => by
    obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ, ξ ^ 2 = χ (gg v x) := IsAlgClosed.exists_pow_nat_eq _ two_pos
    have hξb : ξ ∈ ball (0 : ℂ) 1 := mem_ball1.2 (by
      have := mem_ball1.1 (b4 hxV); rw [← hξ, norm_pow] at this
      by_contra! h1; linarith [one_le_pow₀ (n := 2) h1])
    rcases H.gg_eq hx (sl ξ hξb) (by rw [s3 ξ hξb, hξ, b6 _ hxV]) with k1 | k1
    · exact ⟨ξ, hξb, k1.symm⟩
    · exact ⟨-ξ, by rwa [mem_ball1, norm_neg, ← mem_ball1], by rw [sn, k1]⟩
  set σ := Function.invFunOn s (ball 0 1) with hσ
  have σ1 : ∀ ξ ∈ ball (0 : ℂ) 1, σ (s ξ) = ξ := fun ξ hξ => si.leftInvOn_invFunOn hξ
  have σ2 : ∀ x ∈ s '' ball 0 1, σ x ∈ ball (0 : ℂ) 1 ∧ s (σ x) = x := by rintro _ ⟨ξ, hξ, rfl⟩; rw [σ1 ξ hξ]; exact ⟨hξ, rfl⟩
  have σh := inv_holo s1.1 si isOpen_ball
  have σi : InjOn σ (s '' ball 0 1) := fun x hx y hy e => by rw [← (σ2 x hx).2, e, (σ2 y hy).2]
  have σV : σ '' (s '' ball 0 1) = ball 0 1 := Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (σ2 x hx).1) fun ξ hξ => ⟨s ξ, mem_image_of_mem _ hξ, σ1 ξ hξ⟩
  have Ys : Yt ι (Y k) ⊆ s '' ball 0 1 := fun x hx => sv x hx.1 (YV (H.gg_Yt hx))
  have r0 := rd_pos K
  have r1 := rd_lt K
  have q1 : √(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using r1
  have q2 : √(rd K) ≤ √√(rd K) := Real.le_sqrt_of_sq_le (by nlinarith [Real.sqrt_nonneg (rd K)])
  have rad : ∀ ξ ∈ ball (0 : ℂ) 1, gg v (s ξ) ∈ D (Y (k + 1)) (P (k + 1)) (h (k + 1) / 8) → ‖ξ‖ ≤ √(rd K) := fun ξ hξ h4 => by
    refine Real.le_sqrt_of_sq_le ?_
    have := disk_in H b3 b4 b5 b6 b7 (.inl H.crit) h4
    rwa [s3 ξ hξ, b5 _ (bl hξ), norm_pow] at this
  have K1 : ∀ ξ ∈ ball (0 : ℂ) 1, ξ ∈ σ '' Yt ι (Y k) ↔ s ξ ∈ Yt ι (Y k) := fun ξ hξ => by
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [(σ2 x (Ys hx)).2]
    · intro hx; exact ⟨_, hx, σ1 ξ hξ⟩
  have K2 : σ '' Yt ι (Y k) ⊆ ball 0 1 := by rintro _ ⟨x, hx, rfl⟩; exact (σ2 x (Ys hx)).1
  have K3 := cont_image (inj_open s1.1 si isOpen_ball) σh σi (H.pre_cont k) Ys σV
  refine ⟨s, σ '' Yt ι (Y k), ⟨s1, si, fun ξ hξ => by rw [s3 ξ hξ]; exact b2 (bl hξ), K3, K2, K1⟩, fun ξ hξ => ?_, ?_, fun ξ hξ h4 => ?_, fun l hl z hz => ?_, fun _ x hx => ?_, fun C _ hC _ x hx => sv x (hC x hx).1 (hC x hx).2⟩
  · exact mem_closedBall_zero_iff.2 (rad ξ (K2 hξ) (.inl (H.gg_Yt ((K1 ξ (K2 hξ)).1 hξ))))
  · -- the union of `K₀` and `- K₀`
    have e1 : {ξ : ℂ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (k + 1)} = σ '' Yt ι (Y k) ∪ (fun ξ => -ξ) '' (σ '' Yt ι (Y k)) := by
      ext ξ; constructor
      · rintro ⟨h4, h5⟩
        have hξ := mem_ball1.2 h4
        rw [← H.step k] at h5
        obtain ⟨x, hx, h6⟩ := h5
        rcases H.gg_eq hx.1 (sl ξ hξ) h6 with h7 | h7
        · exact .inl ((K1 ξ hξ).2 (h7 ▸ hx))
        · refine .inr ⟨-ξ, (K1 _ (by rwa [mem_ball1, norm_neg])).2 (by rw [sn, ← h7]; exact hx), neg_neg ξ⟩
      · rintro (h4 | ⟨ξ', h4, rfl⟩)
        · exact ⟨mem_ball1.1 (K2 h4), H.gg_Yt ((K1 ξ (K2 h4)).1 h4)⟩
        · refine ⟨by simpa using mem_ball1.1 (K2 h4), ?_⟩
          simp only [sn, Wd.gg_neg]; exact H.gg_Yt ((K1 ξ' (K2 h4)).1 h4)
    have h0 : (0 : ℂ) ∈ σ '' Yt ι (Y k) := (K1 0 b00).2 (by rw [s0]; exact ⟨by simp, H.ι_crit⟩)
    rw [e1]
    exact K3.conn.isPreconnected.union 0 h0 ⟨0, h0, neg_zero⟩ (K3.conn.isPreconnected.image _ continuous_neg.continuousOn)
  · exact T.crit _ (sl ξ (mem_ball1.2 hξ)) (T.hole _ h4)
  · have hz' : z ∈ S (h (k + 1)) := S_mono (by linarith) hz
    have h4 := hl.lf.1.lt hz'
    have h5 : gg v (pr (l z)) = P (k + 1) z := by rw [h3 _ h4, hl.lf.2 z hz']
    obtain ⟨ξ, x1, x2⟩ := sv _ (h1.lt h4) (by rw [h5]; exact .inr ⟨z, S_mono (by linarith) hz, rfl⟩)
    exact ⟨ξ, (rad ξ x1 (by rw [x2, h5]; exact .inr ⟨z, hz, rfl⟩)).trans q2, x2⟩
  · obtain ⟨ξ, x1, x2⟩ := Ys hx
    exact ⟨-ξ, by rw [norm_neg]; exact (rad ξ x1 (by rw [x2]; exact .inl (H.gg_Yt hx))).trans q2, by rw [sn, x2]⟩

/-- **the disk for `j ≠ k`** -/
theorem exists_ne {pr : ℂ → ℂ} (h1 : Self pr) (h2 : pr 0 = a) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) (T : Ptl X Y v k ι Q) {j : ZMod q} (hj : j ≠ k) : ∃ s K₀, Dl Y Q h P p v k ι pr (√(rd K)) j s K₀ := by
  have F := H.bd.af_in hER (j + 1)
  have hh := F.h_pos
  set V := D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8) with hV
  have YV : Y (j + 1) ⊆ V := subset_union_left
  obtain ⟨y, hy⟩ := (H.bd.holes.conn (j + 1)).nonempty
  obtain ⟨β, χ, s, b1, b2, b3, b4, b5, b6, b7, s1, s2, s3⟩ := H.sec hj (YV hy)
  have χi : InjOn χ V := fun x hx y hy e => by rw [← b6 x hx, e, b6 y hy]
  have βi : InjOn β (ball 0 1) := fun x hx y hy e => by rw [← b5 x hx, e, b5 y hy]
  have χV : χ '' V = ball 0 1 := Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact b4 hx) fun ξ hξ => ⟨β ξ, b2 hξ, b5 ξ hξ⟩
  have si : InjOn s (ball 0 1) := fun x hx y hy e => βi hx hy (by rw [← s2 x hx, e, s2 y hy])
  have r0 := rd_pos K
  have r1 := rd_lt K
  have q0 : rd K ≤ √(rd K) := Real.le_sqrt_of_sq_le (by nlinarith)
  have q1 : √(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using r1
  have q2 : √(rd K) ≤ √√(rd K) := Real.le_sqrt_of_sq_le (by nlinarith [Real.sqrt_nonneg (rd K)])
  have rad : ∀ x ∈ D (Y (j + 1)) (P (j + 1)) (h (j + 1) / 8), ‖χ x‖ ≤ rd K := fun x hx => disk_in H b3 b4 b5 b6 b7 (.inl hy) hx
  have K1 : ∀ ξ ∈ ball (0 : ℂ) 1, ξ ∈ χ '' Y (j + 1) ↔ s ξ ∈ Yt ι (Y j) := fun ξ hξ => by
    rw [s3]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, h1⟩; exact ⟨x, hx, si (b4 (YV hx)) hξ h1⟩
  have e1 : {ξ : ℂ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)} = χ '' Y (j + 1) := by
    ext ξ; constructor
    · rintro ⟨h4, h5⟩; rw [s2 ξ (mem_ball1.2 h4)] at h5; exact ⟨_, h5, b5 ξ (mem_ball1.2 h4)⟩
    · rintro ⟨x, hx, rfl⟩; have h4 := b4 (YV hx); exact ⟨mem_ball1.1 h4, by rw [s2 _ h4, b6 _ (YV hx)]; exact hx⟩
  have K3 := cont_image (H.vd_disk (j + 1)).1.1 b3 χi (H.bd.ycont (j + 1)) YV χV
  refine ⟨s, χ '' Y (j + 1), ⟨s1, si, fun ξ hξ => by rw [s2 ξ hξ]; exact b2 hξ, K3, by rintro _ ⟨x, hx, rfl⟩; exact b4 (YV hx), K1⟩, ?_, by rw [e1]; exact K3.conn.isPreconnected, fun ξ hξ h4 => ?_, fun l hl => ?_, fun h4 => absurd h4 hj, ?stay⟩
  case stay =>
    intro C hC hCV hne
    have o1 := inj_open s1.1 si isOpen_ball
    have o2 : IsOpen ((fun x : ℂ => -x) ⁻¹' (s '' ball 0 1)) := o1.preimage continuous_neg
    refine hC.subset_left_of_subset_union o1 o2 ?_ (fun x hx => ?_) hne
    · rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      have e3 : x = y := βi hx hy (by rw [← s2 x hx, ← s2 y hy, e, Wd.gg_neg])
      rw [← e3, eq_comm, neg_eq_self] at e
      have h4 := s2 x hx
      rw [e, Wd.gg_zero] at h4
      exact hj (add_right_cancel (Option.some.inj (H.bd.hole_fn hER H.crit ((H.vd_disk (j + 1)).2.1 (h4 ▸ b2 hx)))))
    · have h4 := b4 (hCV x hx).2
      rcases H.gg_eq (hCV x hx).1 (s1.lt (mem_ball1.1 h4)) (by rw [s2 _ h4, b6 _ (hCV x hx).2]) with e | e
      · exact .inl ⟨_, h4, e.symm⟩
      · exact .inr ⟨_, h4, (neg_eq_iff_eq_neg.2 e).symm⟩
  · rintro _ ⟨x, hx, rfl⟩; exact mem_closedBall_zero_iff.2 ((rad x (.inl hx)).trans q0)
  · have : ξ ∈ χ '' Y (j + 1) := e1 ▸ (⟨hξ, h4⟩ : ξ ∈ {ξ : ℂ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)})
    exact T.hole _ ((K1 ξ (mem_ball1.2 hξ)).1 this).2
  · -- the sign, at one low point
    have hs : S (h (j + 1) / 8) ⊆ S (h (j + 1)) := S_mono (by linarith)
    have zV : ∀ z ∈ S (h (j + 1) / 8), P (j + 1) z ∈ V := fun z hz => .inr ⟨z, S_mono (by linarith) hz, rfl⟩
    have lb : ∀ z ∈ S (h (j + 1) / 8), ‖l z‖ < 1 := fun z hz => hl.lf.1.lt (hs hz)
    have hv : ∀ z ∈ S (h (j + 1) / 8), pr (l z) ≠ 0 := fun z hz e => hj (by
      have h4 := h3 _ (lb z hz); rw [e, Wd.gg_zero, hl.lf.2 z (hs hz)] at h4
      exact add_right_cancel (Option.some.inj (H.bd.hole_fn hER (h4 ▸ H.crit) ((H.vd_disk (j + 1)).2.1 (zV z hz)))))
    have sP : ∀ z ∈ S (h (j + 1) / 8), gg v (s (χ (P (j + 1) z))) = gg v (pr (l z)) := fun z hz => by rw [s2 _ (b4 (zV z hz)), b6 _ (zV z hz), h3 _ (lb z hz), hl.lf.2 z (hs hz)]
    have sc : ContinuousOn (fun z => s (χ (P (j + 1) z))) (S (h (j + 1) / 8)) := s1.1.continuousOn.comp (b3.continuousOn.comp (F.diff.continuousOn.mono hs) zV) fun z hz => b4 (zV z hz)
    have pc : ContinuousOn (fun z => pr (l z)) (S (h (j + 1) / 8)) := h1.1.continuousOn.comp (hl.lf.1.1.continuousOn.mono hs) fun z hz => mem_ball1.2 (lb z hz)
    suffices h5 : ∃ z ∈ S (h (j + 1) / 8), pr (l z) = s (χ (P (j + 1) z)) by
      obtain ⟨z₀, z1, z2⟩ := h5
      have key := lift_eq (convex_S _).isPreconnected (q := fun x : ℂ => x ^ 2) pc sc (fun z hz => Bus.sq_near (hv z hz)) (fun z hz => by
        rcases H.gg_eq (s1.lt (mem_ball1.1 (b4 (zV z hz)))) (h1.lt (lb z hz)) (sP z hz) with e | e
        · simp only [e]
        · simp only [e, neg_sq]) z1 z2
      exact fun z hz => ⟨_, ((rad _ (.inr ⟨z, hz, rfl⟩)).trans q0).trans q2, (key z hz).symm⟩
    obtain ⟨σ, W₀, o1, o2, o3, σc, σ1, σ0, σ3⟩ := branch_ne H T hj
    -- near the hole, the branch `σ` is `s ∘ χ`
    obtain ⟨W₁, v1, v2, v3⟩ := exists_nd (H.bd.ycont (j + 1)) (o1.opn.inter (H.vd_disk (j + 1)).1.1) (subset_inter ((T.hole _).trans o2) YV)
    have eqW : ∀ y ∈ W₁, σ y = s (χ y) := by
      obtain ⟨y₀, hy₀⟩ := (H.bd.holes.conn (j + 1)).nonempty
      refine lift_eq v1.conn.isPreconnected (q := fun x : ℂ => x ^ 2) (σc.mono (v3.trans inter_subset_left)) (s1.1.continuousOn.comp (b3.continuousOn.mono (v3.trans inter_subset_right)) fun y hy => b4 (v3 hy).2) (fun y hy => Bus.sq_near (σ1 y (v3 hy).1).2.1) (fun y hy => ?_) (v2 hy₀) ?_
      · have h5 := σ1 y (v3 hy).1
        rcases H.gg_eq (s1.lt (mem_ball1.1 (b4 (v3 hy).2))) h5.1 (by rw [s2 _ (b4 (v3 hy).2), b6 _ (v3 hy).2, h5.2.2]) with e | e
        · simp only [e]
        · simp only [e, neg_sq]
      · have h5 : s (χ y₀) ∈ Yt ι (Y j) := by rw [s3]; exact ⟨y₀, hy₀, rfl⟩
        have h6 := σ3 _ (⟨h5.1, T.hole j h5.2⟩ : s (χ y₀) ∈ Yt ι (Q j))
        rwa [s2 _ (b4 (YV hy₀)), b6 _ (YV hy₀)] at h6
    obtain ⟨t, t0, ht⟩ := cp_low H T hl o1 o2 o3
    obtain ⟨t', t0', ht'⟩ := (acP H (j + 1)).low W₁ v1.opn v2
    have δ0 : 0 < min (min t t') (h (j + 1) / 8) := lt_min (lt_min t0 t0') (by linarith)
    obtain ⟨w1, -⟩ := low_mem δ0
    set z : ℂ := (min (min t t') (h (j + 1) / 8) : ℝ) / 2 * I
    have hz : z ∈ S (h (j + 1) / 8) := S_mono (min_le_right _ _) w1
    have i1 : z.im < t := w1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have i2 : z.im < t' := w1.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    refine ⟨z, hz, ?_⟩
    rw [pr_branch H T σc σ1 σ0 o1 o2 subset_rfl o3 h1 h2 h3 _ (ht z (hs hz) i1), hl.lf.2 z (hs hz)]
    exact eqW _ (ht' z (hs hz) i2)

theorem exists_dl {pr : ℂ → ℂ} (h1 : Self pr) (h2 : pr 0 = a) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) (T : Ptl X Y v k ι Q) (j : ZMod q) : ∃ s K₀, Dl Y Q h P p v k ι pr (√(rd K)) j s K₀ := by
  by_cases hj : j = k
  · subst hj; exact exists_eq H h1 h3 T
  · exact exists_ne H h1 h2 h3 T hj

/-- small neighborhoods of the hole part of the disk are mapped into neighborhoods of the petal -/
lemma dl_dom {pr s : ℂ → ℂ} {K₀ : Set ℂ} {ρ : ℝ} {j : ZMod q} (D : Dl Y Q h P p v k ι pr ρ j s K₀) {W : Set ℂ} (hW : Nd W) (w1 : Q j ⊆ W) :
    ∃ N, IsOpen N ∧ IsConnected N ∧ N ⊆ ball 0 1 ∧ {ξ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)} ⊆ N ∧ ∀ ξ ∈ N, ι (s ξ) ∈ W := by
  have fc : ContinuousOn (fun ξ => ι (s ξ)) (ball 0 1) := H.ι_holo.continuousOn.comp D.dk.self.1.continuousOn D.dk.self.2
  set E₀ : Set ℂ := {ξ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)}
  have KE : K₀ ⊆ E₀ := fun ξ hξ => ⟨mem_ball1.1 (D.dk.sub hξ), H.gg_Yt ((D.dk.mem ξ (D.dk.sub hξ)).1 hξ)⟩
  obtain ⟨x₀, xK⟩ := D.dk.cont.conn.nonempty
  have hO := fc.isOpen_inter_preimage isOpen_ball hW.opn
  have hs : E₀ ⊆ ball 0 1 ∩ (fun ξ => ι (s ξ)) ⁻¹' W := fun ξ hξ => ⟨mem_ball1.2 hξ.1, w1 (D.pet ξ hξ.1 hξ.2)⟩
  exact ⟨connectedComponentIn _ x₀, hO.connectedComponentIn, isConnected_connectedComponentIn_iff.2 (hs (KE xK)), (connectedComponentIn_subset _ _).trans inter_subset_left, D.conn.subset_connectedComponentIn (KE xK) hs, fun ξ hξ => (connectedComponentIn_subset _ _ hξ).2⟩

variable (T : Ptl X Y v k ι Q)
include T
/-- **the lift `G ∘ l₁` of the low ring lies in the ring around the disk** -/
theorem fil_ring {pr G : ℂ → ℂ} (h1 : Self pr) (h2 : pr 0 = a) (g1 : Self G) (g0 : G 0 = 0) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) {j : ZMod q} {l₁ l₂ : ℂ → ℂ} (hl₁ : CL Y Q h P p (j + 1) l₁) (hl₂ : CL Y Q h P p j l₂)
    {s : ℂ → ℂ} {K₀ : Set ℂ} (D : Dl Y Q h P p v k ι pr (√(rd K)) j s K₀) {c r m : ℝ} {B Ψ : ℂ → ℂ} (F : Fil p ι s l₂ (h j) (Y j) K₀ c r m B Ψ) :
    ∀ z ∈ S (h (j + 1) / 8), ∃ ω ∈ S m, s (B ω) = pr (l₁ z) ∧ Ψ ω = G (l₁ z) := by
  intro z hz8
  have r1 : √(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using rd_lt K
  have rr : √√(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using r1
  have h3' : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u := fun u hu => (h3 u hu).1
  have hh₁ := (H.bd.af_in hER (j + 1)).h_pos
  have lb : ∀ z ∈ S (h (j + 1)), ‖l₁ z‖ < 1 := fun z hz => hl₁.lf.1.lt hz
  have KE : K₀ ⊆ {ξ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)} := fun ξ hξ => ⟨mem_ball1.1 (D.dk.sub hξ), H.gg_Yt ((D.dk.mem ξ (D.dk.sub hξ)).1 hξ)⟩
  have dom := fun W hW w1 => dl_dom H D (W := W) hW w1
  obtain ⟨W, hW, w1, w2, -⟩ := id hl₂
  have hs : S (h (j + 1) / 8) ⊆ S (h (j + 1)) := S_mono (by linarith)
  have rg := D.ring l₁ hl₁
  set τ := Function.invFunOn s (ball 0 1) with hτ
  have τ1 : ∀ z ∈ S (h (j + 1) / 8), ‖τ (pr (l₁ z))‖ ≤ √√(rd K) ∧ s (τ (pr (l₁ z))) = pr (l₁ z) := fun z hz => by
    obtain ⟨ξ, x1, x2⟩ := rg z hz
    rw [← x2, hτ, D.dk.inj.leftInvOn_invFunOn (mem_ball1.2 (x1.trans_lt rr))]; exact ⟨x1, rfl⟩
  have τb : ∀ z ∈ S (h (j + 1) / 8), τ (pr (l₁ z)) ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball1.2 ((τ1 z hz).1.trans_lt rr)
  have τK : MapsTo (fun z => τ (pr (l₁ z))) (S (h (j + 1) / 8)) (ball 0 1 \ K₀) := fun z hz => ⟨τb z hz, fun h5 => by
    have h6 := H.gg_Yt ((D.dk.mem _ (τb z hz)).1 h5)
    rw [(τ1 z hz).2, h3' _ (lb z (hs hz))] at h6
    exact H.p_ne (lb z (hs hz)) (j + 1) h6⟩
  have τc : ContinuousOn (fun z => τ (pr (l₁ z))) (S (h (j + 1) / 8)) := by
    have h5 := (inv_holo D.dk.self.1 D.dk.inj isOpen_ball).continuousOn
    exact h5.comp (h1.1.continuousOn.comp (hl₁.lf.1.1.continuousOn.mono hs) fun z hz => mem_ball1.2 (lb z (hs hz))) fun z hz => ⟨_, τb z hz, (τ1 z hz).2⟩
  -- one low point
  obtain ⟨W₁, v1, v2, v3, v4⟩ := cp_map H T g1 g0 h1 h2 h3 j hW w1
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := dom W hW w1
  have cg : ContinuousOn (fun ξ => gg v (s ξ)) (ball 0 1) := H.gg_holo.continuousOn.comp D.dk.self.1.continuousOn D.dk.self.2
  have hKc : IsCompact (closedBall (0 : ℂ) √√(rd K) \ N) := (isCompact_closedBall _ _).diff n1
  have hKs : closedBall (0 : ℂ) √√(rd K) \ N ⊆ ball 0 1 := fun x hx => mem_ball1.2 ((mem_closedBall_zero_iff.1 hx.1).trans_lt rr)
  have hO := (hKc.image_of_continuousOn (cg.mono hKs)).isClosed.isOpen_compl
  obtain ⟨t, t0, ht⟩ := (acP H (j + 1)).low _ hO (by
    rintro y hy ⟨ξ, hξ, rfl⟩; exact hξ.2 (n4 ⟨mem_ball1.1 (hKs hξ), hy⟩))
  obtain ⟨t', t0', ht'⟩ := cp_low H T hl₁ v1 v2 v3
  have δ0 : 0 < min (min t t') (h (j + 1) / 8) := lt_min (lt_min t0 t0') (by linarith)
  obtain ⟨u1, -⟩ := low_mem δ0
  set z₀ : ℂ := (min (min t t') (h (j + 1) / 8) : ℝ) / 2 * I
  have hz₀ : z₀ ∈ S (h (j + 1) / 8) := S_mono (min_le_right _ _) u1
  have i1 : z₀.im < t := u1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have i2 : z₀.im < t' := u1.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h5 : τ (pr (l₁ z₀)) ∈ N := by
    by_contra h6
    refine ht z₀ (hs hz₀) i1 ⟨_, ⟨mem_closedBall_zero_iff.2 (τ1 z₀ hz₀).1, h6⟩, ?_⟩
    simp only [(τ1 z₀ hz₀).2, h3' _ (lb _ (hs hz₀)), hl₁.lf.2 z₀ (hs hz₀)]
  obtain ⟨w₀, w3, w4⟩ := F.ac.surj _ (τK hz₀)
  have h6 := fil_cp H T hl₂ D.dk.cont F hW w1 w2 n1 n2 n3 (KE.trans n4) n5 w₀ w3 (by rw [w4]; exact h5)
  have h7 := v4 (ht' z₀ (hs hz₀) i2)
  obtain ⟨ζ, z1, z2, -, z3⟩ := F.turn w₀ w3
  have gb := g1.lt (lb z₀ (hs hz₀))
  obtain ⟨ζ', y1, y2⟩ : G (l₁ z₀) ∈ l₂ '' S (h j) := by rw [hl₂.lf.1.2.2]; exact mem_ball1.2 gb
  obtain ⟨n, hn⟩ := cp_uniq H T hl₂ hW w1 w2 z1 y1 (z2 ▸ h6) (y2 ▸ h7) (by rw [z2, F.eq w₀ w3, w4, (τ1 z₀ hz₀).2, y2, (h3 _ (lb _ (hs hz₀))).2])
  -- the lift from there
  have pw : B (w₀ + n) = τ (pr (l₁ z₀)) := by rw [show τ (pr (l₁ z₀)) = B w₀ from w4.symm]; simpa using shift_int (L := B) (c := 0) (fun z hz => by rw [F.ac.period z hz, add_zero]) n w₀ w3
  obtain ⟨ω, o1, o2, o3, o4⟩ := F.ac.lift _ (convex_S _) _ τc τK z₀ hz₀ (w₀ + n) (add_int_S w3 n) pw
  have key := lift_eq (convex_S (h (j + 1) / 8)).isPreconnected (q := p) (f := fun z => Ψ (ω z)) (g := fun z => G (l₁ z)) (F.cont.comp o1 o2) (g1.1.continuousOn.comp (hl₁.lf.1.1.continuousOn.mono hs) fun z hz => mem_ball1.2 (lb z (hs hz)))
    (fun z hz => H.bd.univ.inj_near (F.lt _ (o2 hz))) (fun z hz => by rw [F.eq _ (o2 hz), o3 z hz, (τ1 z hz).2, (h3 _ (lb z (hs hz))).2]) hz₀ (by simp only [o4]; rw [← z3 n, ← hn, y2]) z hz8
  exact ⟨ω z, o2 hz8, by rw [o3 z hz8]; exact (τ1 z hz8).2, key⟩

end

/-! ## The bound -/

/-- **[DL-ql-short, 3.2]** `G` maps the low half of the strip `j + 1` into a definite part of the strip `j`; and the points of the lifted critical petal over `-Yt ι (Y k)` are in this part. -/
theorem low_im (K C : ℝ) : ∃ c < 1, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    Wd K X Y h P h₀ P₀ p hX R v a k ι e → Ptl X Y v k ι Q → (∀ j, h j ≤ C) → ∀ pr G : ℂ → ℂ, Self pr → pr 0 = a → Self G → G 0 = 0 → (∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) → ∀ (j : ZMod q) (l₁ l₂ : ℂ → ℂ),
      CL Y Q h P p (j + 1) l₁ → CL Y Q h P p j l₂ → (∀ z ∈ S (h (j + 1)), z.im ≤ h (j + 1) / 2 → ∃ ζ ∈ S (h j), l₂ ζ = G (l₁ z) ∧ ζ.im ≤ c * h j) ∧
        (j = k → ∀ u ∈ Lp Y Q p j, (∃ x ∈ Yt ι (Y k), p u = ι (-x)) → ∃ ζ ∈ S (h j), l₂ ζ = u ∧ ζ.im ≤ c * h j) := by
  have hp := Real.pi_pos
  have r1 : √(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using rd_lt K
  obtain ⟨c, c1, c0, hF⟩ := exists_fil K C (√(rd K)) (Real.sqrt_pos.2 (rd_pos K)) r1
  set s₀ := Real.sin (π / 8) with hs₀
  have s0 : 0 < s₀ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  obtain ⟨κ, k0, hκ⟩ := mid_sin (2 * Real.log (4 / s₀) + π * K * 2) C
  refine ⟨max c (1 - κ / π), max_lt c1 (by linarith [div_pos k0 hp]), lt_max_of_lt_left c0, fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e H T hC pr G h1 h2 g1 g0 h3 j l₁ l₂ hl₁ hl₂ => ?_⟩
  have h3' : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u := fun u hu => (h3 u hu).1
  have hh₁ := (H.bd.af_in hER (j + 1)).h_pos
  have hh := (H.bd.af_in hER j).h_pos
  obtain ⟨s, K₀, D⟩ := exists_dl H h1 h2 h3' T j
  obtain ⟨m, B, Ψ, F⟩ := hF q X Y h P h₀ P₀ p hX R v a k ι e H hC j s K₀ D.dk D.rad l₂ hl₂.lf
  have rr : √√(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using r1
  have fc : ContinuousOn (fun ξ => ι (s ξ)) (ball 0 1) := H.ι_holo.continuousOn.comp D.dk.self.1.continuousOn D.dk.self.2
  have cle : ∀ {ζ : ℂ}, ζ.im ≤ c * h j → ζ.im ≤ max c (1 - κ / π) * h j := fun hz => hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)
  have KE : K₀ ⊆ {ξ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)} := fun ξ hξ => ⟨mem_ball1.1 (D.dk.sub hξ), H.gg_Yt ((D.dk.mem ξ (D.dk.sub hξ)).1 hξ)⟩
  have dom := fun W hW w1 => dl_dom H D (W := W) hW w1
  obtain ⟨W, hW, w1, w2, -⟩ := id hl₂
  constructor
  swap
  · -- the points over `-Yt`
    rintro hj u hu ⟨x, hx, hux⟩
    obtain ⟨ξ, x1, x2⟩ := D.odd hj x hx
    have x3 : ξ ∈ ball (0 : ℂ) 1 := mem_ball1.2 (x1.trans_lt rr)
    have x4 : ξ ∉ K₀ := fun h4 => by
      have h5 := ((D.dk.mem ξ x3).1 h4).2
      rw [x2, ← hux] at h5; exact H.p_ne hu.1 j h5
    have x5 : ξ ∈ {ξ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)} := ⟨mem_ball1.1 x3, by rw [x2, Wd.gg_neg, hj]; exact H.gg_Yt hx⟩
    obtain ⟨w, w3, w4⟩ := F.ac.surj ξ ⟨x3, x4⟩
    obtain ⟨ζ, z1, z2, z3, -⟩ := F.turn w w3
    obtain ⟨N, n1, n2, n3, n4, n5⟩ := dom W hW w1
    have h6 := fil_cp H T hl₂ D.dk.cont F hW w1 w2 n1 n2 n3 (KE.trans n4) n5 w w3 (by rw [w4]; exact n4 x5)
    obtain ⟨ζ', y1, y2⟩ : u ∈ l₂ '' S (h j) := by rw [hl₂.lf.1.2.2]; exact mem_ball1.2 hu.1
    obtain ⟨n, hn⟩ := cp_uniq H T hl₂ hW w1 w2 z1 y1 (z2 ▸ h6) (y2 ▸ hu.2.2 W hW w1 w2) (by rw [z2, F.eq w w3, w4, x2, y2, hux])
    refine ⟨ζ', y1, y2, cle ?_⟩
    rw [hn]; simpa using z3 (by rw [w4]; exact x1)
  intro z hz hzh
  have lb : ∀ z ∈ S (h (j + 1)), ‖l₁ z‖ < 1 := fun z hz => hl₁.lf.1.lt hz
  rcases lt_or_ge z.im (h (j + 1) / 8) with h4 | h4
  · -- low points
    obtain ⟨ω, o1, o2, o3⟩ := fil_ring H T h1 h2 g1 g0 h3 hl₁ hl₂ D F z ⟨hz.1, h4⟩
    obtain ⟨ζ₁, e1, e2, e3, -⟩ := F.turn ω o1
    have rx : ‖B ω‖ ≤ √√(rd K) := by
      obtain ⟨ξ, x1, x2⟩ := D.ring l₁ hl₁ z ⟨hz.1, h4⟩
      rwa [D.dk.inj (F.ac.maps o1).1 (mem_ball1.2 (x1.trans_lt rr)) (o2.trans x2.symm)]
    exact ⟨ζ₁, e1, e2.trans o3, cle (e3 rx)⟩
  · -- points near the middle line
    obtain ⟨ζ, z1, z2, z3⟩ := cyc_foll H T g1 g0 h1 h2 h3 j hl₁ hl₂ z hz
    refine ⟨ζ, z1, z2, (sin_le_im hh z1.2 (hκ (h j) hh (hC j) l₂ hl₂.lf.1 ζ z1 ?_)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)⟩
    set d : ℕ := if j = k then 2 else 1 with hd
    have d2 : (d : ℝ) ≤ 2 := by rw [hd]; split_ifs <;> norm_num
    have hzd : z + d ∈ S (h (j + 1)) := by simpa using add_int_S hz (d : ℤ)
    rw [z2, z3]
    refine (g1.dd (lb z hz) (lb _ hzd)).trans ?_
    have a1 : π / 8 ≤ π * z.im / h (j + 1) := by rw [le_div_iff₀ hh₁]; nlinarith
    have a2 : π * z.im / h (j + 1) ≤ π / 2 := by rw [div_le_iff₀ hh₁]; nlinarith
    have hsin : s₀ ≤ Real.sin (π * z.im / h (j + 1)) := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) a2 a1
    have mz : (z.re + h (j + 1) / 2 * I : ℂ) ∈ S (h (j + 1)) := by constructor <;> simp <;> linarith
    have mz' : ((z.re + d : ℝ) + h (j + 1) / 2 * I : ℂ) ∈ S (h (j + 1)) := by constructor <;> simp <;> linarith
    have n1 := near_mid hh₁ hz s0 hsin
    have n2 := near_mid hh₁ hzd s0 (by simpa using hsin)
    rw [show (z + d).re = z.re + d by simp] at n2
    rw [← dd_sb hh₁ hl₁.lf.1 hz mz] at n1
    rw [← dd_sb hh₁ hl₁.lf.1 hzd mz'] at n2
    have n3 := Pt.step hh₁ hl₁.lf.1 z.re (z.re + d)
    have n4 : π / h (j + 1) * |z.re - (z.re + d)| ≤ π * K * 2 := by
      rw [show z.re - (z.re + d) = -(d : ℝ) by ring, abs_neg, abs_of_nonneg (by positivity)]
      have h5 : π / h (j + 1) ≤ π * K := by
        rw [div_le_iff₀ hh₁, mul_assoc]; have := H.high (j + 1); rw [div_le_iff₀ H.Kpos] at this; nlinarith
      exact mul_le_mul h5 d2 (by positivity) (by have := H.Kpos; positivity)
    have t1 := dd_tri (lb z hz) (lb _ mz) (lb _ hzd)
    have t2 := dd_tri (lb _ mz) (lb _ mz') (lb _ hzd)
    rw [dd_comm] at n2
    linarith

end MLC.Mx

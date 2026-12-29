module

public import MLC.MxR

@[expose] public section

/-! # Every bush gives a system

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.2: the structure `Sy` holds for every bush, with constants from `b` and `K`.

* `two`: a self-map that contracts at one point contracts two points, by an explicit factor;
* `gain_of`, `strict_of`, `sep_of`, `out_of`, `opp_of`: the fields of `Sy` that need an argument;
* `exists_sy`: **the system**. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-! ## 1. Two points -/

/-- the Euclidean radius of a hyperbolic ball -/
def rr (M : ℝ) : ℝ := (Real.exp M - 1) / (Real.exp M + 1)

lemma rr_lt (M : ℝ) : rr M < 1 := by have := Real.exp_pos M; rw [rr, div_lt_one (by linarith)]; linarith

lemma rr_mono {M M' : ℝ} (h : M ≤ M') : rr M ≤ rr M' := by
  have h1 := Real.exp_pos M
  have h2 := Real.exp_le_exp.2 h
  rw [rr, rr, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma le_rr {x : ℂ} (hx : ‖x‖ < 1) {M : ℝ} : dd 0 x ≤ M ↔ ‖x‖ ≤ rr M := by
  have h1 := exp_dd (a := 0) (by simp) hx
  have h2 := Real.exp_pos M
  rw [pd_zero] at h1
  rw [← Real.exp_le_exp, h1, rr, div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- the maximum principle, with a constant -/
lemma max_bd {g : ℂ → ℂ} (h1 : DifferentiableOn ℂ g (ball 0 1)) (h2 : ∀ z, ‖z‖ < 1 → ‖g z‖ ≤ 1) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) {m : ℝ} (hm : ‖g x‖ ≤ rr m) : ‖g y‖ ≤ rr (m + dd x y) := by
  by_contra! h
  have g0 : 0 < ‖g y‖ := by
    refine (norm_nonneg _).lt_of_ne fun e => ?_
    have h4 : rr 0 ≤ rr (m + dd x y) := by
      refine rr_mono ?_
      have h5 : 0 ≤ m := by
        by_contra! h6
        have h7 := (norm_nonneg _).trans hm
        rw [rr, le_div_iff₀ (by have := Real.exp_pos m; linarith)] at h7
        have := Real.exp_lt_one_iff.2 h6; linarith
      linarith [dd_nonneg hx hy]
    rw [rr, Real.exp_zero, sub_self, zero_div] at h4; linarith
  obtain ⟨t, t1, t2⟩ := exists_between (show max 0 (rr (m + dd x y) / ‖g y‖) < 1 from max_lt one_pos (by rwa [div_lt_one g0]))
  have t0 : 0 < t := (le_max_left _ _).trans_lt t1
  have t3 := (le_max_right _ _).trans_lt t1
  rw [div_lt_iff₀ g0] at t3
  have nt : ∀ z, ‖(t : ℂ) * g z‖ = t * ‖g z‖ := fun z => by rw [norm_mul, norm_real, Real.norm_of_nonneg t0.le]
  have hs : Self fun z => (t : ℂ) * g z := ⟨h1.const_mul _, fun z hz => mem_ball1.2 (by rw [nt]; nlinarith [h2 z (mem_ball1.1 hz), norm_nonneg (g z)])⟩
  have a1 : dd 0 ((t : ℂ) * g x) ≤ m := (le_rr (hs.lt hx)).2 (by rw [nt]; nlinarith [norm_nonneg (g x)])
  have a2 := dd_tri (show ‖(0 : ℂ)‖ < 1 by simp) (hs.lt hx) (hs.lt hy)
  have a3 := (le_rr (hs.lt hy)).1 (a2.trans (add_le_add a1 (hs.dd hx hy)))
  rw [nt] at a3; linarith

/-- the difference quotient at a point -/
lemma quot {G : ℂ → ℂ} (hG : Self G) {x : ℂ} (hx : ‖x‖ < 1) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ (∀ z, ‖z‖ < 1 → ‖g z‖ ≤ 1) ∧ (∀ y, ‖y‖ < 1 → pd (G x) (G y) = pd x y * ‖g (mob (-x) y)‖) ∧ ∀ θ, 0 ≤ θ → Ctr G θ x → ‖g 0‖ ≤ θ := by
  have hGx := norm_neg_lt (hG.lt hx)
  have hF : Self fun z => mob (-(G x)) (G (mob x z)) := (self_mob hGx).comp (hG.comp (self_mob hx))
  set F : ℂ → ℂ := fun z => mob (-(G x)) (G (mob x z)) with hFd
  have F0 : F 0 = 0 := by simp only [hFd, mob_zero]; simp [mob]
  refine ⟨dslope F 0, (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hF.1, fun z hz => ?_, fun y hy => ?_, fun θ t0 hc => ?_⟩
  · have := norm_dslope_le_div_of_mapsTo_ball (R₂ := 1) hF.1 (by rw [F0]; exact hF.2.mono_right ball_subset_closedBall) (mem_ball1.2 hz)
    simpa using this
  · have e1 : F (mob (-x) y) = mob (-(G x)) (G y) := by simp only [hFd]; rw [mob_neg_mob hx hy]
    have e2 : F (mob (-x) y) = mob (-x) y * dslope F 0 (mob (-x) y) := by
      have := sub_smul_dslope F 0 (mob (-x) y)
      rw [F0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
    rw [pd_eq, pd_eq, ← e1, e2, norm_mul]
  · have h0 : ‖(0 : ℂ)‖ < 1 := by simp
    have h1 : Ctr (fun z => G (mob x z)) θ 0 := Ctr.pre hG (self_mob hx) h0 (by rwa [mob_zero])
    have h2 : Ctr F θ 0 := Ctr.post t0 (hG.comp (self_mob hx)) (self_mob hGx) h0 h1
    rw [Ctr, F0] at h2
    rw [dslope_same]; simpa using h2

/-- **contraction of two points** -/
theorem two {G : ℂ → ℂ} (hG : Self G) {θ m : ℝ} (t0 : 0 ≤ θ) (hm : θ ≤ rr m) {o x y : ℂ} (ho : ‖o‖ < 1) (hc : Ctr G θ o) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : pd (G x) (G y) ≤ pd x y * rr (m + dd o x + dd o y) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨g, a1, a2, a3, a4⟩ := quot hG ho
  obtain ⟨g', b1, b2, b3, -⟩ := quot hG hx
  have k1 : ∀ z, ‖z‖ < 1 → ‖g (mob (-o) z)‖ ≤ rr (m + dd o z) := fun z hz => by
    have := max_bd a1 a2 h0 (norm_mob_lt (norm_neg_lt ho) hz) ((a4 θ t0 hc).trans hm)
    rwa [← dd_mob] at this
  by_cases hxo : x = o
  · subst hxo
    rw [a3 y hy, dd_self, add_zero]; exact mul_le_mul_of_nonneg_left (k1 y hy) (pd_nonneg _ _)
  · have p0 : 0 < pd o x := (pd_nonneg _ _).lt_of_ne fun e => hxo (by
      refine (dd_eq_zero ho hx ?_).symm
      rw [dd, ← e]; simp)
    have c1 := a3 x hx
    have c2 := b3 o ho
    have hs : ∀ a b, pd a b = pd b a := fun a b => by rw [pd_eq, pd_eq, ← pd_eq, ← pd_eq]; exact pd_comm a b
    rw [hs (G x), hs x, c1] at c2
    have c3 : ‖g' (mob (-x) o)‖ ≤ rr (m + dd o x) := by rw [← mul_left_cancel₀ p0.ne' c2]; exact k1 x hx
    have c4 := max_bd b1 b2 (norm_mob_lt (norm_neg_lt hx) ho) (norm_mob_lt (norm_neg_lt hx) hy) c3
    rw [dd_mob_mob (norm_neg_lt hx) ho hy] at c4
    rw [b3 y hy]; exact mul_le_mul_of_nonneg_left c4 (pd_nonneg _ _)

lemma exists_rr {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) : ∃ m, 0 ≤ m ∧ θ ≤ rr m := by
  have h1 : 0 < 1 - θ := by linarith
  refine ⟨Real.log ((1 + θ) / (1 - θ)), Real.log_nonneg (by rw [le_div_iff₀ h1]; linarith), ?_⟩
  rw [rr, Real.exp_log (by positivity), le_div_iff₀ (by positivity)]; field_simp; nlinarith

theorem strict_of {G : ℂ → ℂ} (hG : Self G) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) {o : ℂ} (ho : ‖o‖ < 1) (hc : Ctr G θ o) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) : dd (G x) (G y) < dd x y := by
  obtain ⟨m, -, hm⟩ := exists_rr t0 t1
  by_contra! h
  have h1 := pd_le_of_dd hx hy (hG.lt hx) (hG.lt hy) h
  have h2 := two hG t0 hm ho hc hx hy
  have h3 : pd x y ≤ 0 := by nlinarith [rr_lt (m + dd o x + dd o y), pd_nonneg x y]
  have h4 : pd x y = 0 := le_antisymm h3 (pd_nonneg _ _)
  exact hxy (dd_eq_zero hx hy (by rw [dd, h4]; simp))

theorem gain_of {θ C : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) : ∃ κ > 0, ∀ (G : ℂ → ℂ) (o : ℂ), Self G → G 0 = 0 → ‖o‖ < 1 → dd 0 o ≤ C → Ctr G θ o → ∀ x, ‖x‖ < 1 → 1 ≤ dd 0 x → dd 0 (G x) ≤ dd 0 x - κ := by
  obtain ⟨m, m0, hm⟩ := exists_rr t0 t1
  set A := Real.exp (m + 2 * C) with hA
  have A0 : 0 < A := Real.exp_pos _
  set s := Real.exp (-2) with hs
  have s0 : 0 < s := Real.exp_pos _
  have s1 : s < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  refine ⟨Real.log ((A + 1) / (A + s)), Real.log_pos (by rw [one_lt_div (by positivity)]; linarith), fun G o hG g0 ho hoC hc x hx h1 => ?_⟩
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have k1 := two hG t0 hm ho hc h0 hx
  rw [g0, pd_zero, pd_zero] at k1
  have k2 := dd_tri ho h0 hx
  rw [dd_comm o 0] at k1 k2
  have k3 : ‖G x‖ ≤ ‖x‖ * rr (m + 2 * C + dd 0 x) := k1.trans (mul_le_mul_of_nonneg_left (rr_mono (by linarith)) (norm_nonneg x))
  set E := Real.exp (dd 0 x) with hE
  have E1 : 1 ≤ s * E ^ 2 := by
    rw [hs, hE, ← Real.exp_nat_mul, ← Real.exp_add]; exact Real.one_le_exp (by push_cast; linarith)
  have E0 : 0 < E := Real.exp_pos _
  have e1 : ‖x‖ = (E - 1) / (E + 1) := by
    have := exp_dd h0 hx
    rw [pd_zero, ← hE, eq_div_iff (by linarith)] at this
    rw [eq_div_iff (by positivity)]; linarith
  have e2 : rr (m + 2 * C + dd 0 x) = (A * E - 1) / (A * E + 1) := by rw [rr, Real.exp_add]
  rw [le_sub_iff_add_le, ← Real.exp_le_exp, Real.exp_add, Real.exp_log (by positivity), exp_dd h0 (hG.lt hx), pd_zero, ← hE]
  have hg := hG.lt hx
  have k4 : (1 + ‖G x‖) * (E * (A + 1)) ≤ (E ^ 2 * A + 1) * (1 - ‖G x‖) := by
    rw [e1, e2, div_mul_div_comm, le_div_iff₀ (by positivity)] at k3
    nlinarith
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith) (by positivity))]
  have k5 : E ^ 2 * A + 1 ≤ E ^ 2 * (A + s) := by nlinarith
  have k6 : (1 + ‖G x‖) * (E * (A + 1)) ≤ E ^ 2 * (A + s) * (1 - ‖G x‖) := k4.trans (mul_le_mul_of_nonneg_right k5 (by linarith))
  have k7 : E * ((1 + ‖G x‖) * (A + 1)) ≤ E * (E * ((1 - ‖G x‖) * (A + s))) := by nlinarith
  exact le_of_mul_le_mul_left k7 E0

/-! ## 2. Lifts of `0` -/

theorem sep_of {Ω : Set ℂ} {p : ℂ → ℂ} (hp : Univ Ω p) (hΩ : Ω ⊆ ball 0 1) {r : ℝ} (r0 : 0 < r) (hr : ball 0 r ⊆ Ω) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (px : p x = 0) (py : p y = 0) (hd : dd x y < Real.log (1 + r)) : x = y := by
  have ps : Self p := ⟨hp.diff, fun u hu => hΩ (hp.maps hu)⟩
  have L0 : 0 < Real.log (1 + r) := Real.log_pos (by linarith)
  obtain ⟨φ, f1, f2, f3, f4⟩ := hp.lift (fun w => (r : ℂ) * w) (differentiableOn_id.const_mul _) (fun w hw => hr (by
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg r0.le]; nlinarith [mem_ball1.1 hw])) 0 (mem_ball_self one_pos) x (mem_ball1.2 hx) (by simp only [mul_zero, px])
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have hb : ∀ b, ‖b‖ < 1 → dd x b < Real.log (1 + r) → p b / r ∈ ball (0 : ℂ) 1 := fun b hb h1 => by
    have h2 := (ps.dd hx hb).trans_lt h1
    rw [px, ← Real.exp_lt_exp, Real.exp_log (by linarith), exp_dd (by simp) (ps.lt hb), pd_zero, div_lt_iff₀ (by linarith [ps.lt hb])] at h2
    rw [mem_ball1, norm_div, norm_real, Real.norm_of_nonneg r0.le, div_lt_one r0]
    nlinarith [norm_nonneg (p b), ps.lt hb]
  have hsub : {b : ℂ | ‖b‖ < 1 ∧ dd x b < Real.log (1 + r)} ⊆ ball 0 1 := fun b h1 => mem_ball1.2 h1.1
  have key := lift_eq (S := {b : ℂ | ‖b‖ < 1 ∧ dd x b < Real.log (1 + r)}) (dd_ball hx L0).isPreconnected (q := p) (f := fun b => b) (g := fun b => φ (p b / r)) continuousOn_id
    (f1.continuousOn.comp ((ps.1.continuousOn.mono hsub).div_const _) fun b h1 => hb b h1.1 h1.2) (fun b hb => hp.inj_near hb.1)
    (fun b h1 => by rw [f3 _ (hb b h1.1 h1.2)]; field_simp) (t₀ := x) ⟨hx, by rwa [dd_self]⟩ (by rw [px, zero_div, f4]) y ⟨hy, hd⟩
  simp only [py, zero_div, f4] at key
  exact key.symm

/-! ## 3. Near the line -/

/-- a point of a strip, not near its boundary, is near the line -/
lemma near_sb {h k : ℝ} (hh : 0 < h) {l : ℂ → ℂ} (hl : Sb h l) {z : ℂ} (hz : z ∈ S h) (hk0 : 0 < k) (hk : k ≤ Real.sin (π * z.im / h)) : dd (l z) (l (z.re + h / 2 * I)) ≤ Real.log (4 / k) := by
  rw [dd_sb hh hl hz (by constructor <;> simp <;> linarith)]; exact near_mid hh hz hk0 hk

/-- a point between the line and the level `c` -/
lemma near_c {c h : ℝ} (hh : 0 < h) (c0 : 0 < c) (c1 : c < 1) {l : ℂ → ℂ} (hl : Sb h l) {z : ℂ} (hz : z ∈ S h) (hc : z.im ≤ c * h) : l z ∈ l '' S (h / 2) ∨ ∃ y ∈ line l h, dd (l z) y ≤ Real.log (4 / Real.sin (π * c)) := by
  have hp := Real.pi_pos
  rcases lt_or_ge z.im (h / 2) with h1 | h1
  · exact .inl (mem_image_of_mem _ ⟨hz.1, h1⟩)
  · refine .inr ⟨_, ⟨z.re + h / 2 * I, by simp, rfl⟩, near_sb hh hl hz (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)) ?_⟩
    have a1 : π * z.im / h ≤ π * c := by rw [div_le_iff₀ hh]; nlinarith
    have a2 : π / 2 ≤ π * z.im / h := by rw [le_div_iff₀ hh]; nlinarith
    rw [← Real.sin_pi_sub (π * c), ← Real.sin_pi_sub (π * z.im / h)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by linarith) (by linarith)

/-- a point under the line is near a low point -/
lemma near_low {h : ℝ} (hh : 0 < h) {l : ℂ → ℂ} (hl : Sb h l) {z : ℂ} (hz : z ∈ S h) (hc : z.im ≤ h / 2) : ∃ w ∈ S (h / 8), dd (l z) (l w) ≤ 2 * Real.log (4 / Real.sin (π / 16)) := by
  have hp := Real.pi_pos
  have s0 : 0 < Real.sin (π / 16) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have L0 : 0 ≤ Real.log (4 / Real.sin (π / 16)) := Real.log_nonneg (by rw [le_div_iff₀ s0]; linarith [Real.sin_le_one (π / 16)])
  rcases lt_or_ge z.im (h / 8) with h1 | h1
  · exact ⟨z, ⟨hz.1, h1⟩, by rw [dd_self]; linarith⟩
  · have wi : ((z.re : ℂ) + (h / 16 : ℝ) * I).im = h / 16 := by simp
    have wr : ((z.re : ℂ) + (h / 16 : ℝ) * I).re = z.re := by simp
    set w : ℂ := (z.re : ℂ) + (h / 16 : ℝ) * I
    have wS : w ∈ S h := ⟨by rw [wi]; linarith, by rw [wi]; linarith⟩
    refine ⟨w, ⟨by rw [wi]; linarith, by rw [wi]; linarith⟩, ?_⟩
    have mono : ∀ t : ℝ, h / 16 ≤ t → t ≤ h / 2 → Real.sin (π / 16) ≤ Real.sin (π * t / h) := fun t t1 t2 =>
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by rw [div_le_iff₀ hh]; nlinarith) (by rw [le_div_iff₀ hh]; nlinarith)
    have a1 := near_sb hh hl hz s0 (mono z.im (by linarith) hc)
    have a2 := near_sb hh hl wS s0 (by rw [wi]; exact mono _ le_rfl (by linarith))
    rw [wr] at a2
    have a3 := dd_tri (hl.lt hz) (hl.lt (show (z.re + h / 2 * I : ℂ) ∈ S h by constructor <;> simp <;> linarith)) (hl.lt wS)
    rw [dd_comm (l (z.re + h / 2 * I)) (l w)] at a3; linarith

/-! ## 4. The outer strip and the other side -/

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ}
variable (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

/-- **the bush is not low in the outer strip** -/
theorem out_of {κ C : ℝ} (κ0 : 0 < κ) (hκ : ∀ h, 0 < h → h ≤ C → ∀ q, Sb h q → ∀ z ∈ S h, dd (q z) (q (z + 1)) ≤ π * K → κ ≤ Real.sin (π * z.im / h)) (hC : h₀ ≤ C) {l₀ : ℂ → ℂ} (hl : l₀ ∈ Lfs p P₀ h₀) {u : ℂ} (hu : u ∈ l₀ '' S (h₀ / 2)) (hX' : p u ∈ X) :
    ∃ y ∈ Hull h P h₀ P₀ p, dd u y ≤ Real.log (4 / κ) := by
  have hK := H.Kpos
  have hh : 0 < h₀ := H.bd.outer.pos
  have hp := Real.pi_pos
  obtain ⟨ζ, hζ, rfl⟩ := hu
  have hζS := half_sub hh hζ
  rw [hl.2 ζ hζS] at hX'
  obtain ⟨Λ, a1, a2, -, a4, a5⟩ := H.out_lift hζ.1
  obtain ⟨z, z1, z2, z3⟩ := a5 ζ hζS le_rfl hX'
  have hm := H.ring.pos
  have k1 := equi_move hm a1 a2 a4 (sb_cs hh) z2 1
  simp only [Int.cast_one, abs_one, mul_one] at k1
  have k2 : π / hX ≤ π * K := by
    have := H.ringh
    rw [div_le_iff₀ hK] at this
    rw [div_le_iff₀ hm]; nlinarith
  have k3 : κ ≤ Real.sin (π * ζ.im / h₀) := by
    refine (hκ _ hh hC _ (sb_cs hh) _ (a2 z1) (k1.trans k2)).trans (Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_)
    · have : 0 ≤ π * (Λ z).im / h₀ := div_nonneg (mul_nonneg hp.le (a2 z1).1.le) hh.le
      linarith
    · rw [div_le_iff₀ hh]; nlinarith [hζ.2]
    · gcongr
  exact ⟨_, H.bd.line_hull hER (e := none) hl ⟨ζ.re + h₀ / 2 * I, by simp [allh], rfl⟩, near_sb hh hl.1 hζS κ0 k3⟩

/-- **the other side**: the image of the low half under a deck map that changes the sign is bounded -/
theorem opp_of (T : Ptl X Y v k ι Q) {pr G : ℂ → ℂ} (h1 : Self pr) (h2 : pr 0 = a) (g1 : Self G) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) {j : ZMod q} (hj : j ≠ k) {l : ℂ → ℂ} (hl : CL Y Q h P p (j + 1) l)
    {γ : ℂ → ℂ} (hγ : Dc p γ) (hs : ∀ u, ‖u‖ < 1 → pr (γ u) = -pr u) {M : ℝ} (hM : ∀ x : ℂ, ‖x‖ ≤ √√(rd K) → dd 0 x ≤ M) {z w : ℂ} (hz : z ∈ S (h (j + 1))) (hz' : z.im ≤ h (j + 1) / 2) (hw : w ∈ S (h (j + 1))) (hw' : w.im ≤ h (j + 1) / 2) :
    dd (G (γ (l z))) (G (γ (l w))) ≤ 2 * M + 4 * Real.log (4 / Real.sin (π / 16)) := by
  have hh := (H.bd.af_in hER (j + 1)).h_pos
  have r1 : √√(rd K) < 1 := by rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos]; simpa using rd_lt K
  obtain ⟨s, K₀, L⟩ := exists_dl H h1 h2 (fun u hu => (h3 u hu).1) T j
  have ss := L.dk.self
  -- the other side does not meet the holes
  have om : ∀ ξ ∈ ball (0 : ℂ) 1, ι (-s ξ) ∈ ball (0 : ℂ) 1 \ ⋃ j, Y j := fun ξ hξ => by
    have n1 := ss.lt (mem_ball1.1 hξ)
    refine ⟨H.ι_maps (mem_ball1.2 (norm_neg_lt n1)), fun h4 => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h4
    have h5 : -s ξ ∈ Yt ι (Y i) := ⟨norm_neg_lt n1, hi⟩
    have h6 := H.gg_Yt h5
    rw [Wd.gg_neg] at h6
    have h7 := (H.vd_disk (j + 1)).2.1 (L.dk.val ξ hξ)
    obtain rfl : j = i := add_right_cancel (Option.some.inj (H.bd.hole_fn hER h6 h7))
    have h8 := L.pet ξ (mem_ball1.1 hξ) h6
    obtain ⟨σ, W₀, -, -, -, -, -, -, σ3⟩ := branch_ne H T hj
    have e1 := σ3 _ (⟨n1, h8⟩ : s ξ ∈ Yt ι (Q j))
    have e2 := σ3 _ (⟨h5.1, T.hole j h5.2⟩ : -s ξ ∈ Yt ι (Q j))
    rw [Wd.gg_neg, e1] at e2
    have e3 : s ξ = 0 := self_eq_neg.1 e2
    rw [e3, Wd.gg_zero] at h6
    exact hj (add_right_cancel (Option.some.inj (H.bd.hole_fn hER (e := some (k + 1)) h6 (.inl H.crit)))).symm
  have h8 : S (h (j + 1) / 8) ⊆ S (h (j + 1)) := S_mono (by linarith)
  have lb : ∀ z ∈ S (h (j + 1) / 8), ‖l z‖ < 1 := fun z hz => hl.lf.1.lt (h8 hz)
  set ξ : ℂ → ℂ := fun z => Function.invFunOn s (ball 0 1) (pr (l z)) with hξ
  have ξ1 : ∀ z ∈ S (h (j + 1) / 8), ‖ξ z‖ ≤ √√(rd K) ∧ s (ξ z) = pr (l z) := fun z hz => by
    obtain ⟨x, x1, x2⟩ := L.ring l hl z hz
    have x3 : x ∈ ball (0 : ℂ) 1 := mem_ball1.2 (x1.trans_lt r1)
    have : ξ z = x := by simp only [hξ, ← x2]; exact L.dk.inj.leftInvOn_invFunOn x3
    rw [this]; exact ⟨x1, x2⟩
  have ξm : ∀ z ∈ S (h (j + 1) / 8), ξ z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball1.2 ((ξ1 z hz).1.trans_lt r1)
  have ξc : ContinuousOn ξ (S (h (j + 1) / 8)) := by
    refine (inv_holo ss.1 L.dk.inj isOpen_ball).continuousOn.comp (h1.1.continuousOn.comp (hl.lf.1.1.continuousOn.mono h8) fun z hz => mem_ball1.2 (lb z hz)) fun z hz => ?_
    exact ⟨ξ z, ξm z hz, (ξ1 z hz).2⟩
  obtain ⟨z₀, hz₀⟩ : (S (h (j + 1) / 8)).Nonempty := ⟨_, (low_mem (show 0 < h (j + 1) / 8 by linarith)).1⟩
  have Gγ : ∀ z ∈ S (h (j + 1) / 8), p (G (γ (l z))) = ι (-s (ξ z)) := fun z hz => by rw [(h3 _ (hγ.lt (lb z hz))).2, hs _ (lb z hz), (ξ1 z hz).2]
  obtain ⟨F, f1, f2, f3, f4⟩ := H.bd.univ.lift (fun x => ι (-s x)) (H.ι_holo.comp ss.1.neg fun x hx => mem_ball1.2 (norm_neg_lt (ss.lt (mem_ball1.1 hx)))) om (ξ z₀) (ξm z₀ hz₀) (G (γ (l z₀))) (mem_ball1.2 (g1.lt (hγ.lt (lb z₀ hz₀)))) (Gγ z₀ hz₀)
  have key := lift_eq (convex_S _).isPreconnected (q := p) (f := fun z => G (γ (l z))) (g := fun z => F (ξ z))
    (g1.1.continuousOn.comp (hγ.1.1.continuousOn.comp (hl.lf.1.1.continuousOn.mono h8) fun z hz => mem_ball1.2 (lb z hz)) fun z hz => mem_ball1.2 (hγ.lt (lb z hz)))
    (f1.continuousOn.comp ξc ξm) (fun z hz => H.bd.univ.inj_near (g1.lt (hγ.lt (lb z hz)))) (fun z hz => by rw [Gγ z hz, f3 _ (ξm z hz)]) hz₀ f4.symm
  have low : ∀ z ∈ S (h (j + 1) / 8), ∀ w ∈ S (h (j + 1) / 8), dd (G (γ (l z))) (G (γ (l w))) ≤ 2 * M := fun z hz w hw => by
    rw [show G (γ (l z)) = F (ξ z) from key z hz, show G (γ (l w)) = F (ξ w) from key w hw]
    have b1 := mem_ball1.1 (ξm z hz)
    have b2 := mem_ball1.1 (ξm w hw)
    have b3 := dd_tri b1 (show ‖(0 : ℂ)‖ < 1 by simp) b2
    rw [dd_comm (ξ z) 0] at b3
    linarith [(show Self F from ⟨f1, f2⟩).dd b1 b2, hM _ (ξ1 z hz).1, hM _ (ξ1 w hw).1]
  have GG : Self fun u => G (γ u) := g1.comp hγ.1
  obtain ⟨z', c1, c2⟩ := near_low hh hl.lf.1 hz hz'
  obtain ⟨w', d1, d2⟩ := near_low hh hl.lf.1 hw hw'
  have m1 := GG.dd (hl.lf.1.lt hz) (lb z' c1)
  have m2 := GG.dd (hl.lf.1.lt hw) (lb w' d1)
  have m3 := low z' c1 w' d1
  have m4 := dd_tri (GG.lt (hl.lf.1.lt hz)) (GG.lt (lb z' c1)) (GG.lt (hl.lf.1.lt hw))
  have m5 := dd_tri (GG.lt (lb z' c1)) (GG.lt (lb w' d1)) (GG.lt (hl.lf.1.lt hw))
  rw [dd_comm (G (γ (l w'))) (G (γ (l w)))] at m5
  linarith

end

/-! ## 5. The system -/

/-- **Every bush gives a system**, with constants from `b` and `K`. -/
theorem exists_sy (b : ℕ) (K : ℝ) (hK : 0 < K) : ∃ C θ κ δ : ℝ, 1 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < κ ∧ 0 < δ ∧ ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → Ptl X Y v k ι Q → ∃ pr G l, Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l := by
  obtain ⟨C₀, θ, C00, t0, t1, hC⟩ := oneBush b K hK
  obtain ⟨C₁, hC₁⟩ := lines_near b K hK
  obtain ⟨B, hB⟩ := mid (2 * (π * K)) C₀
  obtain ⟨c, c1, c0, hc⟩ := low_im K C₀
  obtain ⟨τ, τ0, hτ⟩ := mid_sin (π * K) C₀
  obtain ⟨κ, κ0, hκ⟩ := gain_of (C := C₀) t0 t1
  have r1 : √√(rd K) < 1 := by rw [Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos]; simpa using rd_lt K
  obtain ⟨M, -, hM⟩ := exists_rr (Real.sqrt_nonneg (√(rd K))) r1
  set S₁ := Real.log (4 / Real.sin (π * c))
  set S₂ := Real.log (4 / τ)
  set S₃ := 2 * M + 4 * Real.log (4 / Real.sin (π / 16))
  obtain ⟨C, m0, m1, m2, m3, m4, m5, m6, m7, m8⟩ : ∃ C : ℝ, 1 ≤ C ∧ (b : ℝ) ≤ C ∧ π * K ≤ C ∧ C₀ ≤ C ∧ C₁ ≤ C ∧ B ≤ C ∧ S₁ ≤ C ∧ S₂ ≤ C ∧ S₃ ≤ C := by
    refine ⟨1 + |(b : ℝ)| + |π * K| + |C₀| + |C₁| + |B| + |S₁| + |S₂| + |S₃|, ?_⟩
    have := abs_nonneg (b : ℝ); have := abs_nonneg (π * K); have := abs_nonneg C₀; have := abs_nonneg C₁; have := abs_nonneg B; have := abs_nonneg S₁; have := abs_nonneg S₂; have := abs_nonneg S₃
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith [le_abs_self (b : ℝ)]
    · linarith [le_abs_self (π * K)]
    · linarith [le_abs_self C₀]
    · linarith [le_abs_self C₁]
    · linarith [le_abs_self B]
    · linarith [le_abs_self S₁]
    · linarith [le_abs_self S₂]
    · linarith [le_abs_self S₃]
  have δ0 : 0 < Real.log (1 + 1 / C₀) := by
    have : 0 < 1 / C₀ := by positivity
    exact Real.log_pos (by linarith)
  refine ⟨C, θ, κ, Real.log (1 + 1 / C₀), m0, t0, t1, κ0, δ0, fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq H T => ?_⟩
  obtain ⟨n1, n2, ⟨o, ho, hoC⟩, n3, G, pr, g1, g0, p1, p0, gp, gc, -⟩ := hC q X Y h P h₀ P₀ p hX R v a k ι e hq H
  choose l hl using fun j => exists_cl H T j
  have hh : ∀ j, 0 < h j := fun j => (H.bd.inner j).pos
  have pK : 0 < π * K := by positivity
  have wide : ∀ j, π / h j ≤ π * K := fun j => by
    have := H.high j
    rw [div_le_iff₀ hK] at this
    rw [div_le_iff₀ (hh j)]; nlinarith [Real.pi_pos]
  have lw := hc q X Y Q h P h₀ P₀ p hX R v a k ι e H T (fun j => (n1 j).2) pr G p1 p0 g1 g0 gp
  refine ⟨pr, G, l, ⟨H, T, hl, g1, g0, p1, p0, gp, m0, le_trans (by exact_mod_cast hq) m1, fun j => (wide j).trans m2, t0, t1, κ0, δ0, gc, fun j => ?_, fun j e he => ?_, fun j u hu => ?_, fun u hu hx => ?_, fun l₀ hl₀ u hu hX' => ?_, fun j hj γ hγ hs x hx y hy => ?_, fun x hx h1 => ?_, fun x y hx hy hxy => ?_, fun x y hx hy px py hd => ?_⟩⟩
  · obtain ⟨e, e1, e2⟩ := hC₁ q X Y Q h P h₀ P₀ p hX R v a k ι e hq H T j (l j) (hl j)
    exact ⟨e, e1, e2.trans m4⟩
  · have h5 := cyc_foll H T g1 g0 p1 p0 gp j (hl _) (hl _)
    obtain ⟨e', e1, e2⟩ := foll_near (C := 2 * (π * K)) g1 (hh (j + 1)) (hl _).lf.1 h5 (by
      have k2 : (((if j = k then 2 else 1 : ℕ)) : ℝ) ≤ 2 := by split_ifs <;> norm_num
      calc _ ≤ π * K * 2 := mul_le_mul (wide _) k2 (Nat.cast_nonneg _) pK.le
        _ = _ := by ring) (fun z hz hd => hB _ (hh j) (n1 j).2 _ (hl j).lf.1 z hz hd) e he
    exact ⟨e', e1, e2.trans m5⟩
  · obtain ⟨z, hz, rfl⟩ := hu
    obtain ⟨ζ, z1, z2, z3⟩ := (lw j (l (j + 1)) (l j) (hl _) (hl _)).1 z (half_sub (hh _) hz) hz.2.le
    rw [← z2]
    exact (near_c (hh j) c0 c1 (hl j).lf.1 z1 z3).imp_right fun ⟨y, y1, y2⟩ => ⟨y, y1, y2.trans m6⟩
  · obtain ⟨ζ, z1, z2, z3⟩ := (lw k (l (k + 1)) (l k) (hl _) (hl _)).2 rfl u hu hx
    rw [← z2]
    exact (near_c (hh k) c0 c1 (hl k).lf.1 z1 z3).imp_right fun ⟨y, y1, y2⟩ => ⟨y, y1, y2.trans m6⟩
  · obtain ⟨y, y1, y2⟩ := out_of H τ0 hτ n2 hl₀ hu hX'
    exact ⟨y, y1, y2.trans m7⟩
  · obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := hy
    have hw : w.im = h (j + 1) / 2 := hw
    exact (opp_of H T p1 p0 g1 gp hj (hl _) hγ hs (fun x hx => (le_rr (hx.trans_lt r1)).2 (hx.trans hM)) (half_sub (hh _) hz) hz.2.le (mid_mem' (hh _) hw) hw.le).trans m8
  · exact hκ G o g1 g0 ho.1 hoC (gc o ho) x hx h1
  · exact strict_of g1 t0 t1 ho.1 (gc o ho) hx hy hxy
  · exact sep_of H.bd.univ sdiff_subset (by positivity) n3 hx hy px py hd

/-- **Uniform bound for bushes** -/
theorem top_of (b : ℕ) (K : ℝ) (hK : 0 < K) : ∃ D : ℝ, ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → Ptl X Y v k ι Q → ∃ l : ZMod q → ℂ → ℂ, (∀ j, CL Y Q h P p j (l j)) ∧ Sy.Top Y Q h p l D := by
  obtain ⟨C, θ, κ, δ, c1, t0, t1, k0, d0, hS⟩ := exists_sy b K hK
  obtain ⟨D, hD⟩ := bound C θ κ δ c1 t0 t1 k0 d0
  refine ⟨D, fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq H T => ?_⟩
  obtain ⟨pr, G, l, hs⟩ := hS q X Y Q h P h₀ P₀ p hX R v a k ι e hq H T
  exact ⟨l, hs.cl, hD hs⟩

end MLC.Mx

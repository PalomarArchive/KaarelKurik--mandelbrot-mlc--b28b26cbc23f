module

public import MLC.MxX
public import MLC.FlH

@[expose] public section

/-! # A definite height at every petal

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.5 (b), assembly.

* `Sy.exists_pet`, `Pet.exists_rg`: the filled disk at a hole, with the lifted petal and the ring around it;
* `petal_height`: **the annular cover at a petal, in the disk without the petal and the other holes, has a height `≥ s(b, K)`**. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-! ## 1. Levels -/

/-- a point near the middle line has a height `≤ α h`, `α < 1` -/
lemma lvl (M C : ℝ) : ∃ α, 1 / 2 ≤ α ∧ α < 1 ∧ ∀ {h : ℝ} {l : ℂ → ℂ}, 0 < h → h ≤ C → π / h ≤ C → Sb h l → (∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → dd (tn l h 1 x) (tn l h 1 y) = dd x y) → ∀ ζ ∈ S h, ∀ e ∈ line l h, dd (l ζ) e ≤ M → ζ.im ≤ α * h := by
  obtain ⟨κ, k0, hκ⟩ := mid_of M C
  have hp := Real.pi_pos
  refine ⟨max (1 / 2) (1 - κ / π), le_max_left _ _, max_lt (by norm_num) (by linarith [div_pos k0 hp]), fun {h l} hh hC hw hl hi ζ hζ e he hd => ?_⟩
  exact (sin_le_im hh hζ.2 (hκ hh hC hw hl hi ζ hζ e he hd)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)

/-- the sine between two levels above `α h` -/
lemma sin_btw {α α₂ : ℝ} (h0 : 1 / 2 ≤ α) (h1 : α < 1) (h2 : (1 + α) / 2 ≤ α₂) (h3 : α₂ < 1) : ∃ ν > 0, ∀ h > 0, ∀ y, (1 + α) / 2 * h ≤ y → y ≤ α₂ * h → ν ≤ Real.sin (π * (y - α * h) / (h - α * h)) := by
  have hp := Real.pi_pos
  have a0 : 0 < 1 - α := by linarith
  set β := (α₂ - α) / (1 - α) with hβ
  have b0 : 1 / 2 ≤ β := by rw [hβ, le_div_iff₀ a0]; linarith
  have b1 : β < 1 := by rw [hβ, div_lt_one a0]; linarith
  refine ⟨Real.sin (π * β), Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith), fun h hh y y1 y2 => ?_⟩
  have d0 : 0 < h - α * h := by nlinarith
  have c1 : 1 / 2 ≤ (y - α * h) / (h - α * h) := by rw [le_div_iff₀ d0]; linarith
  have c2 : (y - α * h) / (h - α * h) ≤ β := by
    rw [hβ, div_le_div_iff₀ d0 a0]
    have : (α₂ - α) * (h - α * h) - (y - α * h) * (1 - α) = (α₂ * h - y) * (1 - α) := by ring
    linarith [mul_nonneg (sub_nonneg.2 y2) a0.le]
  rw [mul_div_assoc, ← Real.sin_pi_sub (π * β), ← Real.sin_pi_sub (π * _)]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)

/-! ## 2. The filled disk -/

namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l)
include H

lemma iso (j : ZMod q) : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → dd (tn (l j) (h j) 1 x) (tn (l j) (h j) 1 y) = dd x y := fun _ _ hx hy => dc_dd H.U (H.tdc j 1) hx hy

/-- the filled disk at a hole, with the lifted petal -/
theorem exists_pet (j : ZMod q) {c : ℝ} (c0 : 0 < c) (ch : c < h j) (hc : ∀ ζ ∈ S (h j), l j ζ ∈ Lp Y Q p j → ζ.im ≤ c) :
    ∃ D K' φ E, Pet (ball 0 1) (⋃ i, Y i) (Y j) (h j) (P j) D K' φ E (Q j) {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j} c := by
  have hY := H.wd.bd.holes
  have cY := H.wd.bd.ycont j
  have e1 : (⋃ i, Y i) \ Y j = ⋃ i ∈ {i | i ≠ j}, Y i := by
    ext x; simp only [Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨⟨i, hi⟩, h1⟩ => ⟨i, fun h2 => h1 (h2 ▸ hi), hi⟩, fun ⟨i, h1, hi⟩ => ⟨⟨i, hi⟩, disjoint_left.1 (hY.disj i j h1) hi⟩⟩
  obtain ⟨D, K', φ, E, F⟩ := Fl.fillExists (ball 0 1) (⋃ i, Y i) (Y j) (h j) (P j) isOpen_ball (isConnected_ball one_pos) isBounded_ball (isCompact_iUnion hY.compact) (iUnion_subset hY.sub) (subset_iUnion Y j)
    cY.cpt cY.conn cY.full cY.ntr (by rw [e1]; exact (Set.toFinite _).isClosed_biUnion fun i _ => (hY.compact i).isClosed) (H.wd.bd.inner j) (acP H.wd j)
  have hl := H.sb j
  refine ⟨D, K', φ, E, F, fun O hO hOc x hx hb => Fl.unif_hull F.disk hOc hO hb (mem_connectedComponentIn hx), H.pt.cont j, H.pt.hole j, (H.pt.sub j).trans H.wd.sub, isBounded_ball, c0, ch,
    fun ζ hζ => ⟨hζ.1, hc ζ hζ.1 hζ.2, by rw [← (H.lf j).2 ζ hζ.1]; exact hζ.2.2.1⟩, fun ζ hζ h1 => ⟨hζ, ?_⟩, fun ζ hζ n => ⟨add_int_S hζ.1 n, lp_turn H.wd H.pt (H.cl j) hζ.1 hζ.2 n⟩,
    fun ζ hζ ζ' hζ' he => lp_uniq H.wd H.pt (H.cl j) hζ.1 hζ'.1 hζ.2 hζ'.2 (by rw [(H.lf j).2 ζ hζ.1, (H.lf j).2 ζ' hζ'.1, he]), fun x hx h1 => ?_⟩
  · refine lp_closed H.wd H.pt ?_ (hl.lt hζ)
    have hcont : ContinuousAt (l j) ζ := hl.1.continuousOn.continuousAt ((isOpen_S _).mem_nhds hζ)
    exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) (hcont.continuousWithinAt.mem_closure_image h1)
  · obtain ⟨u, u1, u2⟩ := lp_surj H.wd H.pt hx h1
    obtain ⟨c1, c2⟩ := co_mem hl u1.1
    exact ⟨_, ⟨c1, by rw [c2]; exact u1⟩, by rw [← (H.lf j).2 _ c1, c2, u2]⟩

end Sy

/-- the ring around the lifted petal -/
theorem exists_rg {q : ℕ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {p : ℂ → ℂ} {l : ZMod q → ℂ → ℂ} {j : ZMod q} {D K' : Set ℂ} {φ E : ℂ → ℂ} {c : ℝ}
    (T : Pet (ball 0 1) (⋃ i, Y i) (Y j) (h j) (P j) D K' φ E (Q j) {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j} c) (hf : Pet.Free (P j) (h j) K' E (Q j) {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j} c) :
    ∃ m B, Rg Y Q h P p l j D K' φ E c m B := by
  have cQ := T.cont hf
  obtain ⟨m, B, -, A⟩ := Pw.exists_annular_family T.F.d_open T.F.d_conn T.F.bdd (ι := Unit) (K := fun _ => Pet.Qt K' E {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j}) (fun _ => cQ.cpt) (fun _ => cQ.conn) (fun _ => cQ.full) (fun _ => cQ.ntr)
    (fun i i' h => absurd (Subsingleton.elim i i') h) (fun _ => T.sub_D) ()
  rw [iUnion_const] at A
  exact ⟨m, B, T, A, Fl.ann T.F.d_open T.F.d_conn T.F.bdd T.hull T.sub_D cQ.cpt cQ.conn cQ.full cQ.ntr A⟩

/-! ## 3. The theorem -/

/-- **a definite height at every petal** -/
theorem petal_height (b : ℕ) (K : ℝ) (hK : 0 < K) : ∃ s > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → Ptl X Y v k ι Q → ∀ (j : ZMod q) (PH : ℂ → ℂ) (g : ℝ), AC (Q j) (ball 0 1 \ (Q j ∪ ⋃ i ∈ {i | i ≠ j}, Y i)) PH g → s ≤ g := by
  have hp := Real.pi_pos
  obtain ⟨C, θ, κ, δ, C', D₀, ε, D0, e0, hS⟩ := gap_sy b K hK
  set C₂ := max C C' with hC₂
  -- the levels
  obtain ⟨α, a0, a1, hα⟩ := lvl D₀ C₂
  have a3 : (1 + α) / 2 < 1 := by linarith
  set M₁ := max (Real.log (4 / Real.sin (π * ((1 + α) / 2)))) 0 with hM₁
  obtain ⟨α', -, a1', hα'⟩ := lvl (M₁ + 1) C₂
  set α₂ := max ((1 + α) / 2) α' with hα₂
  obtain ⟨ν, n0, hν⟩ := sin_btw a0 a1 (le_max_left _ α') (max_lt a3 a1')
  obtain ⟨t, t0, ht⟩ := depth D₀ C₂
  set r := min (1 / 2) (ε / 4) with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 / 2 := min_le_left _ _
  have r2 : 4 * r ≤ ε := by linarith [min_le_right (1 / 2) (ε / 4)]
  set M₂ := max M₁ (Real.log (4 / (2 * t / C₂))) with hM₂
  obtain ⟨N, hN⟩ := climb (2 * C + M₂) (r / 2) (half_pos r0)
  have lo0 : 0 < (1 - α) / K := div_pos (by linarith) hK
  obtain ⟨s, s0, hs⟩ := turn_low (2 * Real.log (4 / ν) + π / ((1 - α) / K) + 4 * N) C₂ ((1 - α) / K) lo0
  refine ⟨min s ((1 - α) / K), lt_min s0 lo0, fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq H₀ hP j PH g AH => ?_⟩
  obtain ⟨pr, G, l, H, T, hC, hg⟩ := hS q X Y Q h P h₀ P₀ p hX R v a k ι e hq H₀ hP
  have hh := H.hh j
  have hl := H.sb j
  have h1 : h j ≤ C₂ := (hC j).trans (le_max_right _ _)
  have h2 : π / h j ≤ C₂ := (H.wide j).trans (le_max_left _ _)
  have C0 : 0 < C₂ := hh.trans_le h1
  have hG : Gap Y Q p j ε := fun x hx y hy => hg j x hx y hy.1 hy.2.1 hy.2.2
  -- the height of the lifted petal
  have k1 : ∀ ζ ∈ S (h j), l j ζ ∈ Lp Y Q p j → ζ.im ≤ α * h j := fun ζ hζ h3 => by
    by_cases h4 : l j ζ ∈ l j '' S (h j / 2)
    · obtain ⟨z, hz, e⟩ := h4
      rw [← hl.2.1 (half_sub hh hz) hζ e]; nlinarith [hz.2]
    · exact hα hh h1 h2 hl (H.iso j) ζ hζ _ (ft_line hh _) (T j _ h3 h4)
  -- the points under the level are near the line
  have k2 : ∀ y ∈ Oth Y Q p j, (co (l j) (h j) y).im ≤ (1 + α) / 2 * h j → ∃ z ∈ line (l j) (h j), dd y z ≤ M₂ := fun y hy hc => by
    obtain ⟨c1, c2⟩ := co_mem hl hy.1
    rcases near_c hh (by linarith) a3 hl c1 hc with h3 | ⟨z, z1, z2⟩
    · obtain ⟨z, hz, e⟩ := h3
      have h4 := hl.2.1 (half_sub hh hz) c1 e
      rw [← h4] at c1 c2
      have h5 : t ≤ z.im := by
        by_contra! h5
        refine hy.2.2 (c2 ▸ H.low_lp (t := t) (fun i ζ hζ e' he' hd => ?_) T hz h5 (by rw [← (H.lf j).2 z c1, c2]; exact hy.2.1))
        exact ht (H.hh i) ((hC i).trans (le_max_right _ _)) ((H.wide i).trans (le_max_left _ _)) (H.sb i) (H.iso i) ζ hζ e' he' hd
      refine ⟨_, ⟨z.re + h j / 2 * Complex.I, (foot_mem hh _).1, rfl⟩, ?_⟩
      rw [← c2]
      refine (near_sb hh hl c1 (k := 2 * t / C₂) (by positivity) ?_).trans (le_max_right _ _)
      have h6 : π * z.im / h j ≤ π / 2 := by rw [div_le_iff₀ hh]; nlinarith [hz.2]
      refine le_trans ?_ (Real.mul_le_sin (div_nonneg (mul_nonneg hp.le hz.1.le) hh.le) h6)
      rw [show 2 / π * (π * z.im / h j) = 2 * z.im / h j by field_simp]
      exact div_le_div₀ (by linarith [hz.1]) (by linarith) hh h1
    · rw [c2] at z2; exact ⟨z, z1, z2.trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have k3 : ∀ y ∈ Oth Y Q p j, (co (l j) (h j) y).im ≤ (1 + α) / 2 * h j → ∃ s : ℤ, dd 0 (tn (l j) (h j) s y) ≤ 2 * C + M₂ := fun y hy hc => by
    obtain ⟨z, z1, z2⟩ := k2 y hy hc
    obtain ⟨z', z3, z4⟩ := H.near j
    obtain ⟨s, hs⟩ := H.line_tn z1 z3
    have b1 := (H.tdc j s).lt hy.1
    have b2 := (H.tdc j s).lt (H.lnlt z1)
    have t1 := dd_tri (show ‖(0 : ℂ)‖ < 1 by simp) (H.lnlt z3) b1
    have t2 := dd_tri (H.lnlt z3) b2 b1
    rw [dd_comm z' (tn _ _ _ z), dc_dd H.U (H.tdc j s) (H.lnlt z1) hy.1, dd_comm z y] at t2
    exact ⟨s, by linarith⟩
  -- a step does not go high
  have k4 : ∀ y ∈ Oth Y Q p j, (co (l j) (h j) y).im ≤ (1 + α) / 2 * h j → ∀ y', ‖y'‖ < 1 → ∀ t : ℤ, dd (tn (l j) (h j) t y) y' < r / 2 → (co (l j) (h j) y').im ≤ α₂ * h j := fun y hy hc y' hy' m hm => by
    obtain ⟨c1, c2⟩ := co_mem hl hy.1
    obtain ⟨c1', c2'⟩ := co_mem hl hy'
    have b1 := (H.tdc j m).lt hy.1
    have key : ∀ z ∈ line (l j) (h j), dd y' z ≤ M₁ + 1 → (co (l j) (h j) y').im ≤ α₂ * h j := fun z hz hd =>
      (hα' hh h1 h2 hl (H.iso j) _ c1' z hz (by rw [c2']; exact hd)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)
    rcases near_c hh (by linarith) a3 hl c1 hc with h3 | ⟨z, z1, z2⟩
    · rw [c2] at h3
      by_cases h4 : y' ∈ l j '' S (h j / 2)
      · obtain ⟨z, hz, rfl⟩ := h4
        rw [co_l hl (half_sub hh hz)]
        nlinarith [hz.2, le_max_left ((1 + α) / 2) α']
      · obtain ⟨z, z1, z2⟩ := cross hh hl hy' h4 (tn_low hl m hh h3)
        have := dd_nonneg (H.lnlt z1) b1
        rw [dd_comm y' (tn _ _ _ _)] at z2
        exact key z z1 (by linarith [le_max_right (Real.log (4 / Real.sin (π * ((1 + α) / 2)))) 0])
    · rw [c2] at z2
      have z3 := tn_line hl m hh z1
      have t1 := dd_tri hy' b1 (H.lnlt z3)
      rw [dc_dd H.U (H.tdc j m) hy.1 (H.lnlt z1), dd_comm y' (tn _ _ _ y)] at t1
      exact key _ z3 (by linarith [le_max_left (Real.log (4 / Real.sin (π * ((1 + α) / 2)))) 0])
  -- the ring
  have c0 : 0 < α * h j := mul_pos (by linarith) hh
  have ch : α * h j < h j := by nlinarith
  have hcl := hN H hG (by linarith) k3
  obtain ⟨D, K', φ, E, F⟩ := H.exists_pet j c0 ch k1
  have c01 : α * h j < (1 + α) / 2 * h j := mul_lt_mul_of_pos_right (by linarith) hh
  obtain ⟨m, B, A⟩ := exists_rg F (H.free F hG r0 r1 r2 c01.le fun y hy => by obtain ⟨n, -, f, hf⟩ := hcl y hy; exact ⟨n, f, hf⟩)
  have hm := A.ac.h_pos
  have d0 : 0 < h j - α * h j := by linarith
  have d1 : (1 - α) / K ≤ h j - α * h j := by
    have := mul_le_mul_of_nonneg_left (H.wd.high j) (show 0 ≤ 1 - α by linarith)
    calc (1 - α) / K = (1 - α) * (1 / K) := by ring
      _ ≤ (1 - α) * h j := this
      _ = _ := by ring
  obtain ⟨Φ, Λ, n, hn, ⟨f1, f2, -, f4⟩, g1, g2, -, g4⟩ := A.maps
  have m1 := equi_le' d0 hm g1 g2 hn g4
  have m2 := equi_le' hm hh f1 f2 hn f4
  have hi := A.high H hG r0 r1 r2 c01 (mul_le_mul_of_nonneg_right (le_max_left _ α') hh.le) n0 (hν _ hh) hcl k4 (s := s) fun w hw h3 =>
    hs m (d1.trans m1) (m2.trans h1) w hw (h3.trans (by linarith [div_le_div_of_nonneg_left hp.le lo0 d1]))
  exact (min_le_min_left s (d1.trans m1)).trans (A.height s0 hi AH)

end MLC.Mx

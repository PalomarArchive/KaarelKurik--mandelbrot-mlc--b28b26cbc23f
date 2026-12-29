module

public import MLC.MxS

@[expose] public section

/-! # No narrow gaps: the dynamical part

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.5 (a).

Two lifts of one petal are not near each other. A pair of near points `x ∈ Lp j`, `y ∈ γ (Lp j)` is pulled back many times; this needs one step with a bounded factor, `Lft`, which is a HYPOTHESIS here. The deck maps `γ n` of the pairs repeat (`cells`), and then `Sy.core` gives a contradiction.

* `Lft`: one step back;
* `Sy.hgt`: the points of such a pair are near the line;
* `Sy.back`: the chain of deck maps;
* `gap`: **two lifts of one petal have a distance `≥ ε`**, if `Lft` holds. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-- **one step back**: near points over one petal, in two lifts of it, come from near points of the next level -/
def Lft {q : ℕ} (Y Q : ZMod q → Set ℂ) (p G : ℂ → ℂ) (r L : ℝ) : Prop :=
  ∀ j, ∀ x ∈ Lp Y Q p j, ∀ y, ‖y‖ < 1 → p y ∈ Q j → y ∉ Lp Y Q p j → dd x y ≤ r →
    ∃ x₁ ∈ Lp Y Q p (j + 1), ∃ y₁, ‖y₁‖ < 1 ∧ p y₁ ∈ Q (j + 1) ∧ G x₁ = x ∧ G y₁ = y ∧ dd x₁ y₁ ≤ L * dd x y

/-- the chain of deck maps over near pairs -/
structure Prs {q : ℕ} (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (p G : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) (i : ZMod q) (N : ℕ) (γ : ℕ → ℂ → ℂ) : Prop where
  dc : ∀ n ≤ N, Dc p (γ n)
  pair : ∀ n ≤ N, ∃ x ∈ Lp Y Q p (i + n), ∃ w ∈ Lp Y Q p (i + n), γ n w ∉ Lp Y Q p (i + n) ∧ dd x (γ n w) ≤ 1
  rel : ∀ n < N, ∃ s : ℤ, ∀ x, ‖x‖ < 1 → G (γ (n + 1) (tn (l (i + n + 1)) (h (i + n + 1)) s x)) = γ n (G x)

namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l)
include H

/-- a deck map that is a turn keeps the lifted petal -/
lemma turn_mem {j : ZMod q} {γ : ℂ → ℂ} {w : ℂ} (hw : w ∈ Lp Y Q p j) (hn : γ w ∉ Lp Y Q p j) (s : ℤ) : ¬∀ x, ‖x‖ < 1 → γ x = tn (l j) (h j) s x := fun h1 =>
  hn (by rw [h1 w hw.1]; exact H.lp_tn s hw)

/-- a deck map that takes one point of the lifted petal into it is a turn -/
lemma turn_of {j : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) {w : ℂ} (hw : w ∈ Lp Y Q p j) (hn : γ w ∈ Lp Y Q p j) : ∃ s : ℤ, ∀ x, ‖x‖ < 1 → γ x = tn (l j) (h j) s x := by
  obtain ⟨s, hs⟩ := H.lp_tn_uniq hw hn (by rw [hγ.2 w hw.1])
  exact ⟨s, dc_eq H.U hγ (H.tdc j s) hw.1 hs⟩

variable {D : ℝ}

/-- the first point of a near pair is near the line -/
lemma hgt₁ (T : Top Y Q h p l D) (D0 : 0 ≤ D) {j : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) {x w : ℂ} (hx : x ∈ Lp Y Q p j) (hw : w ∈ Lp Y Q p j) (hn : γ w ∉ Lp Y Q p j) (hd : dd x (γ w) ≤ 1) : dd x (ft (l j) (h j) x) ≤ D + 1 := by
  have yl := hγ.lt hw.1
  by_cases h1 : x ∈ l j '' S (h j / 2)
  swap; · linarith [T j x hx h1]
  by_cases h2 : γ w ∈ l j '' S (h j / 2)
  · have h3 : w ∉ l j '' S (h j / 2) := fun h3 => by
      obtain ⟨-, s, hs⟩ := H.half_eq hγ h2 ⟨w, h3, rfl⟩
      exact H.turn_mem hw hn s hs
    have hf := ft_line (l := l j) (H.hh j) w
    have h4 := T j w hw h3
    rw [← dc_dd H.U hγ hw.1 (H.ftlt j w)] at h4
    obtain ⟨e', e1, e2⟩ := cross (H.hh j) (H.sb j) (hγ.lt (H.ftlt j w)) (H.hull_nl dc_id j (H.hull_line hγ hf)) h2
    have h5 := ft_le (H.hh j) (H.sb j) hx.1 e1
    have h6 := dd_tri hx.1 yl (H.lnlt e1)
    have h7 := dd_nonneg (hγ.lt (H.ftlt j w)) (H.lnlt e1)
    rw [dd_comm (γ w) e'] at h6
    rw [dd_comm (γ (ft (l j) (h j) w)) (γ w)] at e2
    linarith
  · obtain ⟨e', e1, e2⟩ := cross (H.hh j) (H.sb j) yl h2 h1
    have h5 := ft_le (H.hh j) (H.sb j) hx.1 e1
    have h7 := dd_nonneg yl (H.lnlt e1)
    rw [dd_comm (γ w) x, dd_comm e' x] at e2
    linarith

/-- **the points of a near pair are near the line** -/
lemma hgt (T : Top Y Q h p l D) (D0 : 0 ≤ D) {j : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) {x w : ℂ} (hx : x ∈ Lp Y Q p j) (hw : w ∈ Lp Y Q p j) (hn : γ w ∉ Lp Y Q p j) (hd : dd x (γ w) ≤ 1) :
    dd x (ft (l j) (h j) x) ≤ D + 1 ∧ dd w (ft (l j) (h j) w) ≤ D + 1 := by
  refine ⟨H.hgt₁ T D0 hγ hx hw hn hd, ?_⟩
  obtain ⟨γ', g1, g2, g3⟩ := dc_inv H.U hγ
  refine H.hgt₁ T D0 g1 hw hx (fun h1 => ?_) ?_
  · obtain ⟨s, hs⟩ := H.turn_of hγ h1 (by rw [g3 x hx.1]; exact hx)
    exact H.turn_mem hw hn s hs
  · rw [← dc_dd H.U hγ hw.1 (g1.lt hx.1), g3 x hx.1, dd_comm]; exact hd

/-- the deck map of the next level -/
lemma nxt {j : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) {w y₁ : ℂ} (hw : w ∈ Lp Y Q p j) (hn : γ w ∉ Lp Y Q p j) (hy : ‖y₁‖ < 1) (hyQ : p y₁ ∈ Q (j + 1)) (he : G y₁ = γ w) :
    ∃ γ₁, Dc p γ₁ ∧ (∃ w₁ ∈ Lp Y Q p (j + 1), γ₁ w₁ = y₁) ∧ y₁ ∉ Lp Y Q p (j + 1) ∧ ∃ s : ℤ, ∀ x, ‖x‖ < 1 → G (γ₁ (tn (l (j + 1)) (h (j + 1)) s x)) = γ (G x) := by
  obtain ⟨w', a1, a2⟩ := lp_surj H.wd H.pt hyQ (H.wd.p_ne hy (j + 1))
  obtain ⟨γ', b1, b2⟩ := dc_ex H.U a1.1 hy a2.symm
  -- the sign
  obtain ⟨γ₁, c1, w₁, c2, c3, c4⟩ : ∃ γ₁, Dc p γ₁ ∧ ∃ w₁ ∈ Lp Y Q p (j + 1), γ₁ w₁ = y₁ ∧ ∀ u, ‖u‖ < 1 → pr (γ₁ u) = pr u := by
    rcases H.sgn b1 with hs | hs
    · exact ⟨γ', b1, w', a1, b2, hs⟩
    · by_cases hj : j = k
      · subst hj
        refine ⟨_, b1.comp (H.tdc (j + 1) (-1)), _, H.lp_tn 1 a1, ?_, fun u hu => ?_⟩
        · rw [tn_add (H.sb _) _ _ a1.1, neg_add_cancel, tn_zero (H.sb _) a1.1, b2]
        · have hu' := (H.tdc (j + 1) (-1)).lt hu
          have h1 := H.pr_tn_k hu'
          rw [tn_add (H.sb _) _ _ hu, add_neg_cancel, tn_zero (H.sb _) hu] at h1
          rw [hs _ hu', h1]
      · exfalso
        obtain ⟨s, W₀, o1, o2, o3, sc, s1, s0, s3⟩ := branch_ne H.wd H.pt hj
        have h1 := lp_pr H.wd H.pt H.p1 H.p0 H.eq' j a1
        have h2 : -pr w' ∈ Yt ι (Q j) := ⟨by rw [norm_neg]; exact h1.1, by
          rw [← hs w' a1.1, b2, ← (H.eq _ hy).2, he, hγ.2 w hw.1]; exact hw.2.1⟩
        have e1 := s3 _ h2
        rw [Wd.gg_neg, s3 _ h1] at e1
        exact H.pr_ne a1.1 (self_eq_neg.1 e1)
  obtain ⟨γ'', d1, d2⟩ := H.push c1 c4
  have g1 := lp_map H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq j c2
  have e1 : γ'' (G w₁) = γ w := by rw [← d2 _ c2.1, c3, he]
  obtain ⟨t, ht⟩ := H.lp_tn_uniq g1 hw (by rw [← d1.2 _ g1.1, e1, hγ.2 w hw.1])
  have e2 := dc_eq H.U d1 (hγ.comp (H.tdc j t)) g1.1 (by rw [e1, ← ht])
  refine ⟨γ₁, c1, ⟨w₁, c2, c3⟩, fun h1 => hn (he ▸ lp_map H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq j h1), dg j k * -t, fun x hx => ?_⟩
  have hx' := (H.tdc (j + 1) (dg j k * -t)).lt hx
  rw [d2 _ hx', H.tn_G j (-t) hx, e2 _ ((H.tdc j _).lt (H.g1.lt hx)), tn_add (H.sb j) _ _ ((H.g1.lt hx)), add_neg_cancel, tn_zero (H.sb j) (H.g1.lt hx)]

/-- **the chain of deck maps** -/
theorem back {r L : ℝ} (hL : 1 ≤ L) (F : Lft Y Q p G r L) (hr : r ≤ 1) : ∀ (N : ℕ) (i : ZMod q) (γ₀ : ℂ → ℂ) (x w : ℂ), Dc p γ₀ → x ∈ Lp Y Q p i → w ∈ Lp Y Q p i → γ₀ w ∉ Lp Y Q p i → L ^ N * dd x (γ₀ w) ≤ r →
    ∃ γ : ℕ → ℂ → ℂ, γ 0 = γ₀ ∧ Prs Y Q h p G l i N γ := fun N => by
  have L0 : 0 < L := by linarith
  induction N with
  | zero =>
    intro i γ₀ x w hγ hx hw hn hd
    rw [pow_zero, one_mul] at hd
    refine ⟨fun _ => γ₀, rfl, fun _ _ => hγ, fun n hn' => ?_, fun n hn' => absurd hn' (Nat.not_lt_zero _)⟩
    obtain rfl := Nat.le_zero.1 hn'
    rw [Nat.cast_zero, add_zero]; exact ⟨x, hx, w, hw, hn, hd.trans hr⟩
  | succ N ih =>
    intro i γ₀ x w hγ hx hw hn hd
    have d0 := dd_nonneg hx.1 (hγ.lt hw.1)
    have hd1 : dd x (γ₀ w) ≤ r := le_trans (le_mul_of_one_le_left d0 (one_le_pow₀ hL)) hd
    obtain ⟨x₁, a1, y₁, a2, a3, a4, a5, a6⟩ := F i x hx _ (hγ.lt hw.1) (by rw [hγ.2 w hw.1]; exact hw.2.1) hn hd1
    obtain ⟨γ₁, b1, ⟨w₁, b2, b3⟩, b4, s, b5⟩ := H.nxt hγ hw hn a2 a3 a5
    obtain ⟨γ, c1, c2⟩ := ih (i + 1) γ₁ x₁ w₁ b1 a1 b2 (by rwa [b3]) (by
      rw [b3]
      calc L ^ N * dd x₁ y₁ ≤ L ^ N * (L * dd x (γ₀ w)) := by gcongr
        _ = L ^ (N + 1) * dd x (γ₀ w) := by ring
        _ ≤ r := hd)
    have ei : ∀ n : ℕ, i + ((n + 1 : ℕ) : ZMod q) = i + 1 + n := fun n => by push_cast; ring
    refine ⟨fun n => Nat.casesOn n γ₀ γ, rfl, fun n hn' => ?_, fun n hn' => ?_, fun n hn' => ?_⟩
    · cases n with
      | zero => exact hγ
      | succ n => exact c2.dc n (by omega)
    · cases n with
      | zero => rw [Nat.cast_zero, add_zero]; exact ⟨x, hx, w, hw, hn, hd1.trans hr⟩
      | succ n => rw [ei]; exact c2.pair n (by omega)
    · cases n with
      | zero => rw [Nat.cast_zero, add_zero]; exact ⟨s, by simp only [c1]; exact b5⟩
      | succ n => rw [ei]; exact c2.rel n (by omega)

end Sy

/-- **No narrow gaps**: two lifts of one petal have a distance `≥ ε`, which depends on the constants only. HYPOTHESIS: `Lft`. -/
theorem gap (C D δ r L : ℝ) (D0 : 0 ≤ D) (hδ : 0 < δ) (r0 : 0 < r) (hL : 1 ≤ L) : ∃ ε > 0, ∀ {θ κ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ},
    Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l → Sy.Top Y Q h p l D → Lft Y Q p G r L → ∀ j, ∀ x ∈ Lp Y Q p j, ∀ y, ‖y‖ < 1 → p y ∈ Q j → y ∉ Lp Y Q p j → ε < dd x y := by
  obtain ⟨M, hM⟩ := cells (4 * C + (2 * D + 3)) δ hδ
  set N := M * ⌈C⌉₊ with hN
  have L0 : 0 < L := by linarith
  refine ⟨min r 1 / L ^ N, by positivity, fun {θ κ K q _ X Y Q h P h₀ P₀ p hX R v a k ι e pr G l} H T F j x hx y hy hyQ hyn => ?_⟩
  by_contra! hd
  obtain ⟨w, w1, w2⟩ := lp_surj H.wd H.pt hyQ (H.wd.p_ne hy j)
  obtain ⟨γ₀, b1, rfl⟩ := dc_ex H.U w1.1 hy w2.symm
  have F' : Lft Y Q p G (min r 1) L := fun j x hx y h1 h2 h3 h4 => F j x hx y h1 h2 h3 (h4.trans (min_le_left _ _))
  obtain ⟨γ, -, V⟩ := H.back hL F' (min_le_right _ _) N j γ₀ x w b1 hx w1 hyn (by rw [le_div_iff₀ (by positivity)] at hd; linarith)
  have hq : q ≤ ⌈C⌉₊ := by exact_mod_cast H.qC.trans (Nat.le_ceil C)
  have hMq : 0 + M * q ≤ N := by rw [zero_add]; exact Nat.mul_le_mul_left M hq
  have tw : ∀ n, n ≤ N → ∃ s t : ℤ, dd 0 (tn (l (j + n)) (h (j + n)) s (γ n (tn (l (j + n)) (h (j + n)) t 0))) ≤ 4 * C + (2 * D + 3) := fun n hn => by
    obtain ⟨x, x1, w, w1, w2, w3⟩ := V.pair n hn
    have dc := V.dc n hn
    obtain ⟨e1, e2⟩ := H.hgt T D0 dc x1 w1 w2 w3
    have f1 := ft_line (l := l (j + n)) (H.hh (j + n)) x
    have f2 := ft_line (l := l (j + n)) (H.hh (j + n)) w
    refine H.turn0 dc f1 f2 ?_
    have t1 := dd_tri (H.lnlt f1) x1.1 (dc.lt (H.lnlt f2))
    have t2 := dd_tri x1.1 (dc.lt w1.1) (dc.lt (H.lnlt f2))
    rw [dc_dd H.U dc w1.1 (H.lnlt f2)] at t2
    rw [dd_comm _ x] at t1
    linarith
  choose! s t hst using tw
  obtain ⟨n, n', n1, n2, n3, n4, n5⟩ := hM q (fun n => tn (l (j + n)) (h (j + n)) (s n) (γ n (tn (l (j + n)) (h (j + n)) (t n) 0))) 0 fun n n1 n2 =>
    ⟨(H.tdc _ _).lt ((V.dc n (by omega)).lt ((H.tdc _ _).lt (by simp))), hst n (by omega)⟩
  rw [← n4] at n5
  obtain ⟨x', x1, w', w1, w2, -⟩ := V.pair n (by omega)
  have nt := H.turn_mem w1 w2
  refine (H.core T n2 n4 (fun m h1 h2 => V.dc m (by omega)) (fun m h1 h2 => V.rel m (by omega)) (fun z z1 z2 => ?_) (fun _ => nt) n5).1 rfl
  obtain ⟨-, s, hs⟩ := H.half_eq (V.dc n (by omega)) z1 z2
  exact nt s hs

end MLC.Mx

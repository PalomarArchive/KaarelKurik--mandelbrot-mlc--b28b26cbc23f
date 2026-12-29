module

public import MLC.MxQ

@[expose] public section

/-! # The uniform bound: the end

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.4.

* `Sy.prop`: the trivial class goes down the orbit;
* `Sy.lower`, `Sy.upper`: the two bounds for the distance from `0`;
* `bound`: **the height is uniformly bounded**. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx
namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l)
include H

/-- turns that `G` sees keep the sign -/
lemma pr_dg (j : ZMod q) (s : ℤ) : ∀ u, ‖u‖ < 1 → pr (tn (l (j + 1)) (h (j + 1)) (dg j k * s) u) = pr u :=
  H.sgn_of (H.tdc _ _) (H.tdc j s) fun _ hu => H.tn_G j s hu

/-- a turn that keeps the sign is seen by `G` -/
lemma dg_of {j : ZMod q} {s : ℤ} (hs : ∀ u, ‖u‖ < 1 → pr (tn (l (j + 1)) (h (j + 1)) s u) = pr u) : ∃ s', s = dg j k * s' := by
  by_cases hj : j = k
  · subst hj
    have hd : dg j j = 2 := ite_eq_left rfl
    rcases Int.even_or_odd' s with ⟨m, hm | hm⟩
    · exact ⟨m, by rw [hd, hm]⟩
    · exfalso
      have h0 : ‖(0 : ℂ)‖ < 1 := by simp
      have h1 := hs 0 h0
      rw [hm, ← tn_add (H.sb _) _ _ h0, ← hd, H.pr_dg j m _ ((H.tdc _ 1).lt h0), H.pr_tn_k h0] at h1
      exact H.pr_ne h0 (neg_eq_self.1 h1)
  · exact ⟨s, by rw [dg, ite_eq_right hj, one_mul]⟩

variable {D : ℝ} {N : ℕ} {i : ZMod q} {u : ℕ → ℂ} {J₀ : ZMod q} {γ : ℕ → ℂ → ℂ}

/-- **the trivial class goes down** -/
theorem prop (V : Chn h p G l N u J₀ γ) {n : ℕ} (hn : 1 ≤ n) (hN : n < N) (hne : i ≠ J₀) {s r : ℤ}
    (hs : ∀ x, ‖x‖ < 1 → γ (n + 1) (tn (l (J₀ + n + 1)) (h (J₀ + n + 1)) r x) = tn (l (i + n + 1)) (h (i + n + 1)) s x) :
    ∃ s' r' : ℤ, s = dg (i + (n : ZMod q)) k * s' ∧ ∀ x, ‖x‖ < 1 → γ n (tn (l (J₀ + n)) (h (J₀ + n)) r' x) = tn (l (i + n)) (h (i + n)) s' x := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨s₀, h1⟩ := V.rel n hn hN
  have c0 := (V.cl n hn hN.le).1
  set I := i + (n : ZMod q)
  set J := J₀ + (n : ZMod q)
  have hIJ : I ≠ J := fun e => hne (add_right_cancel e)
  set t := s₀ - r with ht
  have h2 : ∀ x, ‖x‖ < 1 → G (tn (l (I + 1)) (h (I + 1)) s (tn (l (J + 1)) (h (J + 1)) t x)) = γ n (G x) := fun x hx => by
    rw [← hs _ ((H.tdc _ t).lt hx), tn_add (H.sb _) _ _ hx, ← h1 x hx]; congr 4; rw [ht]; ring
  have h3 := H.sgn_of ((H.tdc (I + 1) s).comp (H.tdc (J + 1) t)) c0 h2
  have back : ∀ x, ‖x‖ < 1 → tn (l (J + 1)) (h (J + 1)) t (tn (l (J + 1)) (h (J + 1)) (-t) x) = x := fun x hx => by
    rw [tn_add (H.sb _) _ _ hx, add_neg_cancel, tn_zero (H.sb _) hx]
  obtain ⟨⟨s', e1⟩, t', e2⟩ : (∃ s', s = dg I k * s') ∧ ∃ t', t = dg J k * t' := by
    by_cases hI : I = k
    · have hJ : J ≠ k := fun e => hIJ (hI.trans e.symm)
      have e2 : t = dg J k * t := by rw [dg, ite_eq_right hJ, one_mul]
      refine ⟨H.dg_of fun x hx => ?_, t, e2⟩
      have hx' := (H.tdc (J + 1) (-t)).lt hx
      have h4 := h3 _ hx'
      have h5 := H.pr_dg J t _ hx'
      rw [← e2] at h5
      rw [back x hx] at h4 h5
      rw [h4, ← h5]
    · have e1 : s = dg I k * s := by rw [dg, ite_eq_right hI, one_mul]
      refine ⟨⟨s, e1⟩, H.dg_of fun x hx => ?_⟩
      have h5 := H.pr_dg I s _ ((H.tdc (J + 1) t).lt hx)
      rw [← e1] at h5
      rw [← h5]; exact h3 x hx
  have h6 : ∀ x, ‖x‖ < 1 → γ n x = tn (l I) (h I) s' (tn (l J) (h J) t' x) := by
    refine dc_eq H.U c0 ((H.tdc I s').comp (H.tdc J t')) (H.g1.lt h0) ?_
    rw [← h2 0 h0, e1, H.tn_G I s' ((H.tdc _ t).lt h0), e2, H.tn_G J t' h0]
  refine ⟨s', -t', e1, fun x hx => ?_⟩
  rw [h6 _ ((H.tdc J _).lt hx), tn_add (H.sb J) _ _ hx, add_neg_cancel, tn_zero (H.sb J) hx]

/-- a point of the orbit, turned, is far from `0` -/
lemma lower (U : Orb Y Q h p G l C D N i u) {n : ℕ} (hn : n ≤ N) (s : ℤ) : D - 1 - C * n - C ≤ dd 0 (tn (l (i + n)) (h (i + n)) s (u n)) := by
  have hu := (U.mem n hn).1
  have hv := (H.tdc (i + n) s).lt hu
  obtain ⟨e₀, e1, e2⟩ := H.near (i + n)
  have h1 := U.high n hn
  rw [← H.dst_tn _ s hu] at h1
  have h2 := ft_le (H.hh _) (H.sb _) hv e1
  have h3 := dd_tri hv (show ‖(0 : ℂ)‖ < 1 by simp) (H.lnlt e1)
  rw [dd_comm _ 0] at h3
  linarith

/-- a point of the orbit in a half-plane of trivial class, turned, is not far from `0` -/
lemma upper (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) (V : Chn h p G l N u J₀ γ) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) (hne : i ≠ J₀) {s r : ℤ}
    (hs : ∀ x, ‖x‖ < 1 → γ n (tn (l (J₀ + n)) (h (J₀ + n)) r x) = tn (l (i + n)) (h (i + n)) s x) : dd 0 (tn (l (i + n)) (h (i + n)) (-s) (u n)) ≤ D + 4 * C := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have mu := U.mem n hN
  have nu := U.nl n hN
  obtain ⟨-, x', x1, x2⟩ := V.cl n hn hN
  set I := i + (n : ZMod q)
  set J := J₀ + (n : ZMod q)
  have hIJ : I ≠ J := fun e => hne (add_right_cancel e)
  have hx := H.lwlt x1
  set w := tn (l I) (h I) (-s) (u n) with hw
  have w1 : w = tn (l J) (h J) (-r) x' := by
    have h1 := hs _ ((H.tdc J (-r)).lt hx)
    rw [tn_add (H.sb J) _ _ hx, add_neg_cancel, tn_zero (H.sb J) hx, x2] at h1
    rw [hw, h1, tn_add (H.sb I) _ _ ((H.tdc J _).lt hx), neg_add_cancel, tn_zero (H.sb I) ((H.tdc J _).lt hx)]
  have w2 : w ∈ l J '' S (h J / 2) := by rw [w1]; exact tn_low (H.sb J) (-r) (H.hh J) x1
  have w3 : w ∉ l I '' S (h I / 2) := fun h1 => nu (H.tn_low' I (-s) mu.1 h1)
  have w4 := T I w (H.lp_tn _ mu) w3
  obtain ⟨eI, a1, a2⟩ := H.near I
  obtain ⟨eJ, b1, b2⟩ := H.near J
  have key := H.width (I := I) (J := J) (γ := fun x => x) dc_id (fun x hx h1 => hIJ (H.half_eq dc_id hx h1).1) (.inr b1) (.inl w2)
  have hw1 := H.lwlt w2
  have hJ := H.lnlt b1
  have t1 := ft_le (H.hh I) (H.sb I) hJ a1
  have t2 := dd_tri hJ h0 (H.lnlt a1)
  rw [dd_comm eJ 0] at t2
  have t3 := dd_tri h0 hJ hw1
  have t4 := dd_tri hJ (H.ftlt I eJ) hw1
  have t5 := dd_tri (H.ftlt I eJ) (H.ftlt I w) hw1
  rw [dd_comm (ft (l I) (h I) w) w] at t5
  linarith

/-- **the end**: the trivial class cannot occur high up -/
theorem fin (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) (V : Chn h p G l N u J₀ γ) (hD : 2 + C * (N + 1) ≤ D) {n₀ : ℕ} (hn : 1 ≤ n₀) (hN : n₀ ≤ N) (hne : i ≠ J₀)
    (hs : ∃ s r : ℤ, ∀ x, ‖x‖ < 1 → γ n₀ (tn (l (J₀ + n₀)) (h (J₀ + n₀)) r x) = tn (l (i + n₀)) (h (i + n₀)) s x) : κ * (n₀ - 1) ≤ 6 * C + 1 := by
  have C1 := H.C1
  have key : ∀ m n : ℕ, 1 ≤ n → n + m = n₀ → ∃ s r : ℤ, (∀ x, ‖x‖ < 1 → γ n (tn (l (J₀ + n)) (h (J₀ + n)) r x) = tn (l (i + n)) (h (i + n)) s x) ∧ dd 0 (tn (l (i + n)) (h (i + n)) (-s) (u n)) ≤ D + 4 * C - κ * m := fun m => by
    induction m with
    | zero =>
      rintro n h1 rfl
      obtain ⟨s, r, h2⟩ := hs
      exact ⟨s, r, h2, by simpa using H.upper T U V h1 hN hne h2⟩
    | succ m ih =>
      rintro n h1 h2
      obtain ⟨s, r, h3, h4⟩ := ih (n + 1) (by omega) (by omega)
      have hu := (U.mem (n + 1) (by omega)).1
      have l1 := H.lower U (n := n + 1) (by omega) (-s)
      have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : n + 1 ≤ N)
      rw [show J₀ + ((n + 1 : ℕ) : ZMod q) = J₀ + n + 1 by push_cast; ring] at h3
      rw [show i + ((n + 1 : ℕ) : ZMod q) = i + n + 1 by push_cast; ring] at h3 h4 l1
      obtain ⟨s', r', e1, h5⟩ := H.prop V h1 (by omega) hne h3
      refine ⟨s', r', h5, ?_⟩
      have h6 : G (tn (l (i + n + 1)) (h (i + n + 1)) (-s) (u (n + 1))) = tn (l (i + n)) (h (i + n)) (-s') (u n) := by
        rw [e1, show -(dg (i + (n : ZMod q)) k * s') = dg (i + (n : ZMod q)) k * -s' by ring, H.tn_G _ _ hu, U.step n (by omega)]
      have h7 := H.gain _ ((H.tdc _ (-s)).lt hu) (by push_cast at l1; nlinarith)
      rw [h6] at h7
      push_cast; linarith
  obtain ⟨m, hm⟩ : ∃ m, 1 + m = n₀ := ⟨n₀ - 1, by omega⟩
  obtain ⟨s, r, -, h1⟩ := key m 1 le_rfl hm
  have h2 := H.lower U (n := 1) (by omega) (-s)
  have h3 : (n₀ : ℝ) - 1 = m := by rw [← hm]; push_cast; ring
  rw [h3]; push_cast at h2 h1; linarith

/-- a deck map that takes a line near a line, turned, takes `0` near `0` -/
lemma turn0 {I J : ZMod q} {γ : ℂ → ℂ} (c0 : Dc p γ) {w y : ℂ} (w1 : w ∈ line (l I) (h I)) (y1 : y ∈ line (l J) (h J)) {B : ℝ} (R1 : dd w (γ y) ≤ B) :
    ∃ s r : ℤ, dd 0 (tn (l I) (h I) s (γ (tn (l J) (h J) r 0))) ≤ 4 * C + B := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨eI, a1, a2⟩ := H.near I
  obtain ⟨eJ, b1, b2⟩ := H.near J
  obtain ⟨s, hs⟩ := H.line_tn w1 a1
  obtain ⟨r, hr⟩ := H.line_tn b1 y1
  refine ⟨s, r, ?_⟩
  have wl := H.lnlt w1
  have yl := H.lnlt y1
  have el := H.lnlt b1
  have dI := H.tdc I s
  have dJ := H.tdc J r
  set z := γ (tn (l J) (h J) r 0)
  have zl : ‖z‖ < 1 := c0.lt (dJ.lt h0)
  have t1 := dd_tri h0 (H.lnlt a1) (dI.lt zl)
  have t2 := dd_tri (H.lnlt a1) (dI.lt wl) (dI.lt zl)
  rw [dd_comm eI (tn (l I) (h I) s w), dc_dd H.U dI wl zl] at t2
  have t3 := dd_tri wl (c0.lt yl) zl
  have t4 : dd (γ y) z = dd y (tn (l J) (h J) r 0) := dc_dd H.U c0 yl (dJ.lt h0)
  have t5 := dd_tri yl (dJ.lt el) (dJ.lt h0)
  rw [dd_comm y (tn (l J) (h J) r eJ), dc_dd H.U dJ el h0, dd_comm eJ 0] at t5
  linarith

/-- the half-planes, turned, are near `0` -/
lemma turned (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) (V : Chn h p G l N u J₀ γ) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) (hθ : θ ^ (N - n) * (1 + C * N) ≤ 1) :
    ∃ s r : ℤ, dd 0 (tn (l (i + n)) (h (i + n)) s (γ n (tn (l (J₀ + n)) (h (J₀ + n)) r 0))) ≤ 4 * C + (1 + 2 * C) / (1 - θ) := by
  have s1 : 0 < 1 - θ := by linarith [H.t1]
  obtain ⟨w, w1, y, y1, h1⟩ := H.short T U V (N - n) n hn (by omega)
  refine H.turn0 (V.cl n hn hN).1 w1 y1 (h1.trans ?_)
  rw [← mul_div_assoc, ← add_div]; gcongr

end Sy

/-- **Uniform bound**: the lifted petals are not high in the strips, with a constant that depends only on the constants of the system. -/
theorem bound (C θ κ δ : ℝ) (hC : 1 ≤ C) (t0 : 0 ≤ θ) (t1 : θ < 1) (hκ : 0 < κ) (hδ : 0 < δ) : ∃ D₁, ∀ {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ},
    Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l → Sy.Top Y Q h p l D₁ := by
  have s1 : 0 < 1 - θ := by linarith
  obtain ⟨M, hM⟩ := cells (4 * C + (1 + 2 * C) / (1 - θ)) δ hδ
  obtain ⟨A', hA'⟩ := exists_nat_gt ((6 * C + 1) / κ)
  rw [div_lt_iff₀ hκ] at hA'
  set A := A' + 1 with hA
  set B := A + M * ⌈C⌉₊ with hB
  obtain ⟨m, hm⟩ : ∃ m : ℕ, θ ^ m * (1 + C * ((B + m : ℕ) : ℝ)) ≤ 1 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one t0 t1).mul_const (1 + C * B)
    have h2 := (tendsto_self_mul_const_pow_of_lt_one t0 t1).const_mul C
    have h3 := h1.add h2
    rw [zero_mul, mul_zero, add_zero] at h3
    obtain ⟨m, hm⟩ := (h3.eventually (gt_mem_nhds one_pos)).exists
    refine ⟨m, le_of_eq_of_le ?_ hm.le⟩
    push_cast; ring
  set N := B + m with hN
  refine ⟨6 * C * (N + 2) / (1 - θ) ^ 2, fun {K q _ X Y Q h P h₀ P₀ p hX R v a k ι e pr G l} H j u₀ hu₀ hl₀ => ?_⟩
  by_contra! hgt
  set D₁ := 6 * C * (N + 2) / (1 - θ) ^ 2 with hD₁
  -- the supremum of the heights
  set E : Set ℝ := {d | ∃ j, ∃ u ∈ Lp Y Q p j, u ∉ l j '' S (h j / 2) ∧ dd u (ft (l j) (h j) u) = d} with hE
  obtain ⟨D₀, hD₀⟩ := H.exists_top
  have Eb : BddAbove E := ⟨D₀, by rintro _ ⟨j, u, h1, h2, rfl⟩; exact hD₀ j u h1 h2⟩
  have En : E.Nonempty := ⟨_, j, u₀, hu₀, hl₀, rfl⟩
  set D := sSup E with hDd
  have T : Sy.Top Y Q h p l D := fun j u h1 h2 => le_csSup Eb ⟨j, u, h1, h2, rfl⟩
  have hD1 : D₁ < D := hgt.trans_le (T j u₀ hu₀ hl₀)
  obtain ⟨_, ⟨i, u₁, h1, h2, rfl⟩, h3⟩ := exists_lt_of_lt_csSup En (show D - 1 < sSup E by linarith)
  have hD : 6 * C * (N + 2) ≤ (1 - θ) ^ 2 * D := by
    rw [hD₁, div_lt_iff₀ (by positivity)] at hD1; linarith
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have D0 : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : (0 : ℝ) < 6 * C * (N + 2)) hD) (by positivity)
  have hD2 : 6 * C * (N + 2) ≤ D := hD.trans (mul_le_of_le_one_left D0.le (by nlinarith))
  have hCN : 0 ≤ C * N := by positivity
  have A1 : 1 ≤ A := by omega
  have AB : A ≤ B := Nat.le_add_right _ _
  have BN : B ≤ N := Nat.le_add_right _ _
  obtain ⟨u, U⟩ := H.exists_orb h1 h2 h3.le N (by nlinarith)
  obtain ⟨J₀, γ, V⟩ := H.chain T U hD (by omega)
  have hq : q ≤ ⌈C⌉₊ := by exact_mod_cast H.qC.trans (Nat.le_ceil C)
  have hMq : A + M * q ≤ B := Nat.add_le_add_left (Nat.mul_le_mul_left M hq) A
  have tw : ∀ n, 1 ≤ n → n ≤ B → ∃ s r : ℤ, dd 0 (tn (l (i + n)) (h (i + n)) s (γ n (tn (l (J₀ + n)) (h (J₀ + n)) r 0))) ≤ 4 * C + (1 + 2 * C) / (1 - θ) := fun n n1 n2 => by
    refine H.turned T U V n1 (n2.trans BN) (le_trans ?_ hm)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1.le (by omega)) (by positivity)
  choose! s r hsr using tw
  obtain ⟨n, n', n1, n2, n3, n4, n5⟩ := hM q (fun n => tn (l (i + n)) (h (i + n)) (s n) (γ n (tn (l (J₀ + n)) (h (J₀ + n)) (r n) 0))) A fun n n1 n2 =>
    ⟨(H.tdc _ _).lt ((V.cl n (by omega) (by omega)).1.lt ((H.tdc _ _).lt (by simp))), hsr n (by omega) (by omega)⟩
  rw [← n4] at n5
  obtain ⟨hne, htr⟩ := H.triv T U V (by omega) n2 (by omega) n4 n5
  have := H.fin T U V (by nlinarith) (n₀ := n) (by omega) (by omega) (fun e => hne (by rw [e])) htr
  have hnA : (A' : ℝ) ≤ n - 1 := by
    have : ((A' + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast n1
    push_cast at this; linarith
  nlinarith

end MLC.Mx

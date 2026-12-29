module

public import MLC.MxP

@[expose] public section

/-! # The uniform bound

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.3 and 3.4.

* `Sy.exists_top`: the height is bounded on the lifted petals (not uniformly);
* `Sy.chain`, `Sy.short`: the half-planes along a backward orbit, and their distance from the lines through `0`;
* `Sy.triv`: if two of them agree up to turns, they are the half-planes through `0`, up to turns;
* `Sy.bound`: **the height is uniformly bounded**. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx
namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l)
include H

lemma dst_tn (j : ZMod q) (s : ℤ) {u : ℂ} (hu : ‖u‖ < 1) : dd (tn (l j) (h j) s u) (ft (l j) (h j) (tn (l j) (h j) s u)) = dd u (ft (l j) (h j) u) := by
  rw [tn_ft (H.sb j) s hu, dc_dd H.U (H.tdc j s) hu (H.ftlt j u)]

lemma tn_low' (j : ZMod q) (s : ℤ) {u : ℂ} (hu : ‖u‖ < 1) (h1 : tn (l j) (h j) s u ∈ l j '' S (h j / 2)) : u ∈ l j '' S (h j / 2) := by
  have := tn_low (H.sb j) (-s) (H.hh j) h1
  rwa [tn_add (H.sb j) _ _ hu, neg_add_cancel, tn_zero (H.sb j) hu] at this

/-- the height is bounded on every lifted petal -/
theorem exists_top : ∃ D, Top Y Q h p l D := by
  have one : ∀ j, ∃ B, ∀ u ∈ Lp Y Q p j, u ∉ l j '' S (h j / 2) → dd u (ft (l j) (h j) u) ≤ B := fun j => by
    obtain ⟨W, hW, w1, w2, -⟩ := id (H.cl j)
    have hW' := wy_open H.wd (j := j) hW
    -- points over one point
    have same : ∀ u ∈ Lp Y Q p j, ∀ ζ ∈ S (h j), l j ζ ∈ Cp p (Y j) W 0 → p u = p (l j ζ) → ∃ n : ℤ, u = tn (l j) (h j) n (l j ζ) := fun u hu ζ hζ h1 h2 => by
      obtain ⟨c1, c2⟩ := co_mem (H.sb j) hu.1
      obtain ⟨n, hn⟩ := cp_uniq H.wd H.pt (H.cl j) hW w1 w2 hζ c1 h1 (c2.symm ▸ hu.2.2 W hW w1 w2) (by rw [c2, h2])
      exact ⟨n, by rw [tn_l (H.sb j) hζ, ← hn, c2]⟩
    have key : ∃ B, ∀ u ∈ Lp Y Q p j, p u ∈ Q j → u ∉ l j '' S (h j / 2) → dd u (ft (l j) (h j) u) ≤ B := by
      refine (H.pt.cont j).cpt.induction_on (p := fun s => ∃ B, ∀ u ∈ Lp Y Q p j, p u ∈ s → u ∉ l j '' S (h j / 2) → dd u (ft (l j) (h j) u) ≤ B) ⟨0, fun u _ h1 => absurd h1 (notMem_empty _)⟩ ?_ ?_ fun x hx => ?_
      · rintro s t hst ⟨B, hB⟩; exact ⟨B, fun u hu h1 => hB u hu (hst h1)⟩
      · rintro s t ⟨B, hB⟩ ⟨B', hB'⟩
        exact ⟨max B B', fun u hu h1 h2 => h1.elim (fun h3 => (hB u hu h3 h2).trans (le_max_left _ _)) fun h3 => (hB' u hu h3 h2).trans (le_max_right _ _)⟩
      by_cases hY : x ∈ Y j
      · obtain ⟨t, t0, ht⟩ := cp_low H.wd H.pt (H.cl j) hW w1 w2
        obtain ⟨O, o1, o2, o3⟩ := (acP H.wd j).onto (min t (h j / 2)) (lt_min t0 (half_pos (H.hh j)))
        refine ⟨O, mem_nhdsWithin_of_mem_nhds (o1.mem_nhds (o2 hY)), 0, fun u hu h1 h2 => absurd ?_ h2⟩
        obtain ⟨z, z1, z2, z3⟩ := o3 _ h1 (H.wd.p_ne hu.1 j)
        obtain ⟨n, rfl⟩ := same u hu z z1 (ht z z1 (z2.trans_le (min_le_left _ _))) (by rw [(H.lf j).2 z z1, z3])
        exact tn_low (H.sb j) n (H.hh j) (mem_image_of_mem _ ⟨z1.1, z2.trans_le (min_le_right _ _)⟩)
      · obtain ⟨m, M, Λ, z₀, Cv'⟩ := exists_cv' H.wd H.pt hW w1 w2
        obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hW' x ⟨w1 hx, hY⟩
        obtain ⟨w, y1, y2⟩ := Cv'.ac.surj x ⟨w1 hx, hY⟩
        obtain ⟨g, g1, g2, g3, g4⟩ := Cv'.ac.lift _ (convex_ball x r) id continuousOn_id hr x (mem_ball_self r0) w y1 y2
        have hc : ContinuousAt (fun y => Λ (g y)) x := (Cv'.cont.comp g1 g2).continuousAt (ball_mem_nhds x r0)
        have hw := Cv'.lt w y1
        have hn := hc.eventually (by simp only [g4]; exact dd_nhds hw one_pos)
        refine ⟨_, mem_nhdsWithin_of_mem_nhds (Filter.inter_mem (ball_mem_nhds x r0) hn), 1 + dd (Λ w) (ft (l j) (h j) (Λ w)), ?_⟩
        rintro u hu ⟨h1, h2, h3⟩ -
        have h4 := g2 h1
        have h5 : Λ (g (p u)) ∈ Cp p (Y j) W 0 := by rw [← cv_cp Cv' H.U hW']; exact mem_image_of_mem _ h4
        obtain ⟨c1, c2⟩ := co_mem (H.sb j) h2
        obtain ⟨n, hn'⟩ := same u hu _ c1 (by rw [c2]; exact h5) (by rw [c2, Cv'.eq _ h4, g3 _ h1]; rfl)
        rw [c2] at hn'
        rw [hn', H.dst_tn j n h2]
        have h6 := ft_lip (H.hh j) (H.sb j) h2 hw
        rw [dd_comm (Λ w)] at h3; linarith
    obtain ⟨B, hB⟩ := key
    exact ⟨B, fun u hu => hB u hu hu.2.1⟩
  choose B hB using one
  obtain ⟨D, hD⟩ := Finite.bddAbove_range B
  exact ⟨D, fun j u hu h1 => (hB j u hu h1).trans (hD ⟨j, rfl⟩)⟩

/-- two points of a line, up to turns -/
lemma line_tn {j : ZMod q} {x y : ℂ} (hx : x ∈ line (l j) (h j)) (hy : y ∈ line (l j) (h j)) : ∃ s : ℤ, dd (tn (l j) (h j) s x) y ≤ C := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  have hz : z.im = h j / 2 := hz
  have hw : w.im = h j / 2 := hw
  refine ⟨round (w.re - z.re), ?_⟩
  set s := round (w.re - z.re)
  have hzs : (z + s).im = h j / 2 := by simp [hz]
  rw [tn_l (H.sb j) (mid_mem' (H.hh j) hz), eq_mid hzs, eq_mid hw, Pt.step (H.hh j) (H.sb j)]
  have h1 := abs_sub_round (w.re - z.re)
  have h2 : |(z + s).re - w.re| ≤ 1 := by
    rw [abs_sub_comm, show w.re - (z + s).re = w.re - z.re - s by simp; ring]; linarith
  have := H.hh j
  calc π / h j * |(z + s).re - w.re| ≤ π / h j * 1 := by gcongr
    _ ≤ C := by rw [mul_one]; exact H.wide j

variable {D : ℝ} {N : ℕ} {i : ZMod q} {u : ℕ → ℂ}

/-- the half-planes along the orbit -/
structure Chn (h : ZMod q → ℝ) (p G : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) (N : ℕ) (u : ℕ → ℂ) (J₀ : ZMod q) (γ : ℕ → ℂ → ℂ) : Prop where
  cl : ∀ n, 1 ≤ n → n ≤ N → Cl h p l (u n) (J₀ + n) (γ n)
  rel : ∀ n, 1 ≤ n → n < N → ∃ s : ℤ, ∀ x, ‖x‖ < 1 → G (γ (n + 1) (tn (l (J₀ + n + 1)) (h (J₀ + n + 1)) s x)) = γ n (G x)

theorem chain (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) (hD : 6 * C * (N + 2) ≤ (1 - θ) ^ 2 * D) (hN : 1 ≤ N) : ∃ J₀ γ, Chn h p G l N u J₀ γ := by
  have C1 := H.C1
  have t0 := H.t0; have t1 := H.t1
  have s1 : 0 < 1 - θ := by linarith
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have D0 : 0 < D := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : (0 : ℝ) < 6 * C * (N + 2)) hD) (by positivity)
  have hD1 : 6 * C * (N + 2) ≤ (1 - θ) * D := hD.trans (by nlinarith [mul_nonneg t0 (mul_pos s1 D0).le])
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨J, γ₀, c0⟩ := H.exists_cl' (U.mem (N' + 1) le_rfl).1 (H.pt.sub _ (U.mem (N' + 1) le_rfl).2.1) fun y hy => by
    have := H.deep T U (n := N') (by omega) hy; push_cast at hD1; nlinarith
  refine ⟨J - ((N' + 1 : ℕ) : ZMod q), ?_⟩
  set J₀ := J - ((N' + 1 : ℕ) : ZMod q) with hJ₀
  have key : ∀ r ≤ N', ∃ γ : ℕ → ℂ → ℂ, (∀ n, N' + 1 - r ≤ n → n ≤ N' + 1 → Cl h p l (u n) (J₀ + n) (γ n)) ∧ ∀ n, N' + 1 - r ≤ n → n < N' + 1 → ∃ s : ℤ, ∀ x, ‖x‖ < 1 → G (γ (n + 1) (tn (l (J₀ + n + 1)) (h (J₀ + n + 1)) s x)) = γ n (G x) := fun r => by
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ => γ₀, fun n h1 h2 => ?_, fun n h1 h2 => by omega⟩
      obtain rfl : n = N' + 1 := by omega
      rw [hJ₀, sub_add_cancel]; exact c0
    | succ r ih =>
      intro hr
      obtain ⟨γ, a1, a2⟩ := ih (by omega)
      obtain ⟨m, hm⟩ : ∃ m, N' = r + 1 + m := ⟨N' - (r + 1), by omega⟩
      have c1 := a1 (m + 2) (by omega) (by omega)
      rw [show J₀ + ((m + 2 : ℕ) : ZMod q) = J₀ + ((m + 1 : ℕ) : ZMod q) + 1 by push_cast; ring] at c1
      obtain ⟨γ', s, b1, b2⟩ := H.step T U hD (n := m) (by omega) c1
      refine ⟨fun n => if n ≤ m + 1 then γ' else γ n, fun n h1 h2 => ?_, fun n h1 h2 => ?_⟩
      · beta_reduce
        split_ifs with h3
        · obtain rfl : n = m + 1 := by omega
          exact b1
        · exact a1 n (by omega) h2
      · beta_reduce
        rw [ite_eq_right (show ¬n + 1 ≤ m + 1 by omega)]
        split_ifs with h3
        · obtain rfl : n = m + 1 := by omega
          exact ⟨s, b2⟩
        · exact a2 n (by omega) h2
  obtain ⟨γ, a1, a2⟩ := key N' le_rfl
  exact ⟨γ, fun n h1 h2 => a1 n (by omega) h2, fun n h1 h2 => a2 n (by omega) h2⟩

variable {J₀ : ZMod q} {γ : ℕ → ℂ → ℂ}

/-- **the half-planes stay near the lines through `0`** -/
theorem short (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) (V : Chn h p G l N u J₀ γ) : ∀ r n, 1 ≤ n → n + r = N →
    ∃ w ∈ line (l (i + n)) (h (i + n)), ∃ y ∈ line (l (J₀ + n)) (h (J₀ + n)), dd w (γ n y) ≤ θ ^ r * ((1 + C * N) / (1 - θ)) + 2 * C / (1 - θ) := fun r => by
  have C1 := H.C1
  have s1 : 0 < 1 - θ := by linarith [H.t1]
  induction r with
  | zero =>
    rintro n hn rfl
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨w, w1, y, y1, y2⟩ := H.way T U (n := m) (by omega) (V.cl _ hn (by omega))
    refine ⟨w, by push_cast; rw [← add_assoc]; exact w1, y, y1, ?_⟩
    have h1 : dd w (γ (m + 1) y) ≤ (1 + C * (m + 1)) / (1 - θ) := by rw [le_div_iff₀ s1]; linarith
    have h2 : 0 ≤ 2 * C / (1 - θ) := by positivity
    simp only [pow_zero, one_mul, add_zero]; push_cast; linarith
  | succ r ih =>
    rintro n hn hr
    obtain ⟨w, w1, y, y1, y2⟩ := ih (n + 1) (by omega) (by omega)
    rw [show i + ((n + 1 : ℕ) : ZMod q) = i + n + 1 by push_cast; ring] at w1
    rw [show J₀ + ((n + 1 : ℕ) : ZMod q) = J₀ + n + 1 by push_cast; ring] at y1
    obtain ⟨s, hs⟩ := V.rel n hn (by omega)
    have c1 := (V.cl (n + 1) (by omega) (by omega)).1
    have c0 := (V.cl n hn (by omega)).1
    obtain ⟨w', v1, v2⟩ := H.foll _ w w1
    have y3 := tn_line (H.sb _) (-s) (H.hh _) y1
    obtain ⟨y', z1, z2⟩ := H.foll _ _ y3
    have e1 := hs _ (H.lnlt y3)
    rw [tn_add (H.sb _) _ _ (H.lnlt y1), add_neg_cancel, tn_zero (H.sb _) (H.lnlt y1)] at e1
    refine ⟨w', v1, y', z1, ?_⟩
    have b1 := H.ctr_dd (H.hull_line' w1) (H.hull_line c1 y1)
    have gb := H.g1.lt (H.lnlt y3)
    have b2 := dc_dd H.U c0 gb (H.lnlt z1)
    rw [← e1] at b2
    have gw := H.g1.lt (H.lnlt w1)
    have gy := H.g1.lt (c1.lt (H.lnlt y1))
    have b3 := dd_tri (H.lnlt v1) gw (c0.lt (H.lnlt z1))
    have b4 := dd_tri gw gy (c0.lt (H.lnlt z1))
    rw [dd_comm w' (G w)] at b3
    have b5 := mul_le_mul_of_nonneg_left y2 H.t0
    have b6 : θ * (θ ^ r * ((1 + C * N) / (1 - θ)) + 2 * C / (1 - θ)) + 2 * C = θ ^ (r + 1) * ((1 + C * N) / (1 - θ)) + 2 * C / (1 - θ) := by field_simp; ring
    linarith

/-- the half-plane of the orbit is not that of its own petal -/
lemma Orb_ne (U : Orb Y Q h p G l C D N i u) {n : ℕ} (hn : n ≤ N) {J : ZMod q} {γ : ℂ → ℂ} (hc : Cl h p l (u n) J γ) :
    (∀ x ∈ l (i + n) '' S (h (i + n) / 2), ¬∃ x' ∈ l J '' S (h J / 2), γ x' = x) ∧ (i + n = J → ∀ s : ℤ, ¬∀ x, ‖x‖ < 1 → γ x = tn (l (i + n)) (h (i + n)) s x) := by
  have key : i + n = J → ∀ s : ℤ, ¬∀ x, ‖x‖ < 1 → γ x = tn (l (i + n)) (h (i + n)) s x := by
    rintro rfl s hs
    obtain ⟨-, x', x1, x2⟩ := hc
    exact U.nl n hn (by rw [← x2, hs x' (H.lwlt x1)]; exact tn_low (H.sb _) s (H.hh _) x1)
  refine ⟨fun x hx h1 => ?_, key⟩
  obtain ⟨e1, s, hs⟩ := H.half_eq hc.1 hx h1
  exact key e1 s hs

/-- **the class is trivial**, if it occurs twice: the general form, for a chain of deck maps -/
theorem core (T : Top Y Q h p l D) {n n' : ℕ} (hnn : n < n') (hc : (n : ZMod q) = n') (dc : ∀ m, n ≤ m → m ≤ n' → Dc p (γ m))
    (rel : ∀ m, n ≤ m → m < n' → ∃ s : ℤ, ∀ x, ‖x‖ < 1 → G (γ (m + 1) (tn (l (J₀ + m + 1)) (h (J₀ + m + 1)) s x)) = γ m (G x))
    (n1 : ∀ x ∈ l (i + n) '' S (h (i + n) / 2), ¬∃ x' ∈ l (J₀ + n) '' S (h (J₀ + n) / 2), γ n x' = x) (n2 : i + n = J₀ + n → ∀ s : ℤ, ¬∀ x, ‖x‖ < 1 → γ n x = tn (l (i + n)) (h (i + n)) s x) {a₁ b₁ a₂ b₂ : ℤ}
    (hd : dd (tn (l (i + n)) (h (i + n)) a₁ (γ n (tn (l (J₀ + n)) (h (J₀ + n)) b₁ 0))) (tn (l (i + n)) (h (i + n)) a₂ (γ n' (tn (l (J₀ + n)) (h (J₀ + n)) b₂ 0))) < δ) :
    i + n ≠ J₀ + n ∧ ∃ s r : ℤ, ∀ x, ‖x‖ < 1 → γ n (tn (l (J₀ + n)) (h (J₀ + n)) r x) = tn (l (i + n)) (h (i + n)) s x := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have c1 := dc n le_rfl hnn.le
  have c2 := dc n' hnn.le le_rfl
  set I := i + (n : ZMod q) with hI
  set J := J₀ + (n : ZMod q) with hJ
  have d1 : Dc p fun x => tn (l I) (h I) a₁ (γ n (tn (l J) (h J) b₁ x)) := (H.tdc I a₁).comp (c1.comp (H.tdc J b₁))
  have d2 : Dc p fun x => tn (l I) (h I) a₂ (γ n' (tn (l J) (h J) b₂ x)) := (H.tdc I a₂).comp (c2.comp (H.tdc J b₂))
  have E := dc_eq H.U d1 d2 h0 (H.sep _ _ (d1.lt h0) (d2.lt h0) (by rw [d1.2 0 h0, H.wd.base]) (by rw [d2.2 0 h0, H.wd.base]) hd)
  -- the petals
  set Ga : ℕ → Set ℂ := fun m => {x | ∃ x' ∈ Lp Y Q p (J₀ + m), γ m x' = x} with hGa
  have g1 : ∀ m, n ≤ m → m < n' → MapsTo G (Ga (m + 1)) (Ga m) := by
    rintro m m1 m2 _ ⟨x', x1, rfl⟩
    rw [show J₀ + ((m + 1 : ℕ) : ZMod q) = J₀ + m + 1 by push_cast; ring] at x1
    obtain ⟨s, hs⟩ := rel m m1 m2
    have x2 := H.lp_tn (-s) x1
    refine ⟨_, lp_map H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq _ x2, ?_⟩
    rw [← hs _ x2.1, tn_add (H.sb _) _ _ x1.1, add_neg_cancel, tn_zero (H.sb _) x1.1]
  have g2 : ∀ r, n + r ≤ n' → MapsTo G^[r] (Ga (n + r)) (Ga n) := fun r => by
    induction r with
    | zero => intro _ x hx; exact hx
    | succ r ih => intro hr x hx; rw [Function.iterate_succ_apply]; exact ih (by omega) (g1 (n + r) (by omega) (by omega) hx)
  have g3 : ∀ r : ℕ, ∀ j : ZMod q, MapsTo G^[r] (Lp Y Q p (j + r)) (Lp Y Q p j) := fun r => by
    induction r with
    | zero => intro j x hx; simpa using hx
    | succ r ih =>
      intro j x hx; rw [Function.iterate_succ_apply]
      refine ih j (lp_map H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq _ ?_)
      rwa [show j + (r : ZMod q) + 1 = j + ((r + 1 : ℕ) : ZMod q) by push_cast; ring]
  -- the return map
  obtain ⟨r, hr⟩ : ∃ r, n' = n + (r + 1) := ⟨n' - n - 1, by omega⟩
  have hr0 : ((r + 1 : ℕ) : ZMod q) = 0 := by rw [hr] at hc; push_cast at hc ⊢; linear_combination -hc
  have itS : ∀ r : ℕ, Self G^[r] := fun r => by
    induction r with
    | zero => exact ⟨differentiableOn_id, fun x hx => hx⟩
    | succ r ih => rw [Function.iterate_succ]; exact ih.comp H.g1
  set Φ : ℂ → ℂ := fun x => G^[r + 1] (tn (l I) (h I) (a₁ - a₂) x) with hΦ
  have Φ1 : Self Φ := (itS (r + 1)).comp (H.tdc I _).1
  have Φ2 : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y → dd (Φ x) (Φ y) < dd x y := fun x y hx hy hxy => by
    have ht := H.tdc I (a₁ - a₂)
    simp only [hΦ, Function.iterate_succ_apply]
    refine ((itS r).dd (H.g1.lt (ht.lt hx)) (H.g1.lt (ht.lt hy))).trans_lt ((H.strict _ _ (ht.lt hx) (ht.lt hy) fun e => hxy ?_).trans_eq (dc_dd H.U ht hx hy))
    exact dd_eq_zero hx hy (by rw [← dc_dd H.U ht hx hy, e, dd_self])
  have ΦI : MapsTo Φ (Lp Y Q p I) (Lp Y Q p I) := fun x hx => g3 (r + 1) I (by rw [hr0, add_zero]; exact H.lp_tn _ hx)
  have ΦJ : MapsTo Φ (Ga n) (Ga n) := by
    rintro _ ⟨x', x1, rfl⟩
    refine g2 (r + 1) (by omega) ?_
    rw [← hr]
    refine ⟨tn (l J) (h J) (b₂ - b₁) x', by rw [← hc]; exact H.lp_tn _ x1, ?_⟩
    have k1 := E _ ((H.tdc J (-b₁)).lt x1.1)
    rw [tn_add (H.sb J) _ _ x1.1, add_neg_cancel, tn_zero (H.sb J) x1.1, tn_add (H.sb J) _ _ x1.1, ← sub_eq_add_neg] at k1
    have k2 := congrArg (tn (l I) (h I) (-a₂)) k1
    rw [tn_add (H.sb I) _ _ (c1.lt x1.1), tn_add (H.sb I) _ _ (c2.lt ((H.tdc J _).lt x1.1)), neg_add_cancel, tn_zero (H.sb I) (c2.lt ((H.tdc J _).lt x1.1)), neg_add_eq_sub] at k2
    exact k2.symm
  -- the orbits are bounded
  obtain ⟨e₀, e1, -⟩ := H.near J
  have w0 : γ n 0 ∈ Ga n := ⟨0, lp_zero H.wd H.pt _, rfl⟩
  have w1 := c1.lt h0
  have bd : ∀ x ∈ Lp Y Q p I, ∀ y ∈ Ga n, dd x y ≤ dd 0 (γ n 0) → dd 0 x ≤ dd 0 (ft (l I) (h I) (γ n e₀)) + C + (2 * dd 0 (γ n 0) + 3 * max D 0) := by
    rintro x hx _ ⟨y', y1, rfl⟩ hxy
    set D' := max D 0
    obtain ⟨z, z1, z2⟩ : ∃ z ∈ l J '' S (h J / 2) ∪ line (l J) (h J), dd y' z ≤ D' := by
      by_cases h3 : y' ∈ l J '' S (h J / 2)
      · exact ⟨y', .inl h3, by rw [dd_self]; exact le_max_right _ _⟩
      · exact ⟨_, .inr (ft_line (H.hh J) y'), (T J y' y1 h3).trans (le_max_left _ _)⟩
    have zl : ‖z‖ < 1 := z1.elim H.lwlt H.lnlt
    have y2 := c1.lt y1.1
    have z3 := c1.lt zl
    have q1 : dd x (γ n z) ≤ dd 0 (γ n 0) + D' := (dd_tri hx.1 y2 z3).trans (add_le_add hxy (by rwa [dc_dd H.U c1 y1.1 zl]))
    have q2 : dd (γ n z) (ft (l I) (h I) (γ n z)) ≤ dd 0 (γ n 0) + 2 * D' := by
      by_cases h3 : x ∈ l I '' S (h I / 2)
      · have h4 : γ n z ∉ l I '' S (h I / 2) := by
          rcases z1 with z1 | z1
          · exact fun h5 => n1 _ h5 ⟨z, z1, rfl⟩
          · exact H.hull_nl dc_id I (H.hull_line c1 z1)
        obtain ⟨e', f1, f2⟩ := cross (H.hh I) (H.sb I) z3 h4 h3
        have f3 := ft_le (H.hh I) (H.sb I) z3 f1
        have f4 := dd_nonneg (H.lnlt f1) hx.1
        rw [dd_comm (γ n z) x] at f2
        have : 0 ≤ D' := le_max_right _ _
        linarith
      · have f1 := ft_lip (H.hh I) (H.sb I) z3 hx.1
        have f2 := (T I x hx h3).trans (le_max_left D 0)
        rw [dd_comm (γ n z) x] at f1; linarith
    have q3 := H.width c1 n1 (.inr e1) z1
    have t1 := dd_tri h0 (H.ftlt I (γ n e₀)) hx.1
    have t2 := dd_tri (H.ftlt I (γ n e₀)) (H.ftlt I (γ n z)) hx.1
    have t3 := dd_tri (H.ftlt I (γ n z)) z3 hx.1
    rw [dd_comm (ft (l I) (h I) (γ n z)) (γ n z), dd_comm (γ n z) x] at t3
    linarith
  have it : ∀ m : ℕ, Φ^[m] 0 ∈ Lp Y Q p I ∧ Φ^[m] (γ n 0) ∈ Ga n ∧ dd (Φ^[m] 0) (Φ^[m] (γ n 0)) ≤ dd 0 (γ n 0) := fun m => by
    refine ⟨ΦI.iterate m (lp_zero H.wd H.pt _), ΦJ.iterate m w0, ?_⟩
    have : Self Φ^[m] := by
      induction m with
      | zero => exact ⟨differentiableOn_id, fun x hx => hx⟩
      | succ m ih => rw [Function.iterate_succ]; exact ih.comp Φ1
    exact this.dd h0 w1
  have Gb : ∀ x ∈ Ga n, ‖x‖ < 1 := by rintro _ ⟨x', x1, rfl⟩; exact c1.lt x1.1
  obtain ⟨x, x1, x2, x3⟩ := fixp Φ1 Φ2 (fun x hx h1 => lp_closed H.wd H.pt hx h1) ΦI (lp_zero H.wd H.pt I) h0 fun m => bd _ (it m).1 _ (it m).2.1 (it m).2.2
  obtain ⟨y, y1, y2, y3⟩ := fixp Φ1 Φ2 (E := Ga n) (fun x hx h1 => by
      obtain ⟨γ', f1, f2, f3⟩ := dc_inv H.U c1
      have hc : ContinuousAt γ' x := f1.1.1.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball1.2 h1))
      refine ⟨γ' x, lp_closed H.wd H.pt (closure_mono ?_ (hc.continuousWithinAt.mem_closure_image hx)) (f1.lt h1), f3 x h1⟩
      rintro _ ⟨_, ⟨x', x1, rfl⟩, rfl⟩
      rw [f2 x' x1.1]; exact x1) ΦJ w0 w1 (R := dd 0 (ft (l I) (h I) (γ n e₀)) + C + (2 * dd 0 (γ n 0) + 3 * max D 0) + dd 0 (γ n 0)) fun m => by
    obtain ⟨i1, i2, i3⟩ := it m
    exact (dd_tri h0 i1.1 (Gb _ i2)).trans (add_le_add (bd _ i1 _ i2 i3) i3)
  obtain rfl : x = y := by
    by_contra hne; have := Φ2 x y x2 y2 hne; rw [x3, y3] at this; exact lt_irrefl _ this
  -- the fixed point is a lift of `0`
  obtain ⟨x', z1, z2⟩ := y1
  have z3 : p x = p x' := by rw [← z2, c1.2 x' z1.1]
  have hIJ : I ≠ J := fun e1 => by
    obtain ⟨s, hs⟩ := H.lp_tn_uniq (j := I) (u := x') (w := x) (by rw [e1]; exact z1) x1 z3.symm
    exact n2 e1 s (dc_eq H.U c1 (H.tdc I s) z1.1 (by rw [z2, hs]))
  have z4 : p x = 0 := H.pt.meet I J hIJ ⟨x1.2.1, z3 ▸ z1.2.1⟩
  obtain ⟨s, hs⟩ := H.lp_tn_uniq (lp_zero H.wd H.pt I) x1 (by rw [H.wd.base, z4])
  obtain ⟨t, ht⟩ := H.lp_tn_uniq (lp_zero H.wd H.pt J) z1 (by rw [H.wd.base, ← z3, z4])
  exact ⟨hIJ, s, t, dc_eq H.U (c1.comp (H.tdc J t)) (H.tdc I s) h0 (by simp only [← ht, z2, hs])⟩

/-- **the class is trivial**, if it occurs twice -/
theorem triv (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) (V : Chn h p G l N u J₀ γ) {n n' : ℕ} (hn : 1 ≤ n) (hnn : n < n') (hn' : n' ≤ N) (hc : (n : ZMod q) = n') {a₁ b₁ a₂ b₂ : ℤ}
    (hd : dd (tn (l (i + n)) (h (i + n)) a₁ (γ n (tn (l (J₀ + n)) (h (J₀ + n)) b₁ 0))) (tn (l (i + n)) (h (i + n)) a₂ (γ n' (tn (l (J₀ + n)) (h (J₀ + n)) b₂ 0))) < δ) :
    i + n ≠ J₀ + n ∧ ∃ s r : ℤ, ∀ x, ‖x‖ < 1 → γ n (tn (l (J₀ + n)) (h (J₀ + n)) r x) = tn (l (i + n)) (h (i + n)) s x := by
  obtain ⟨n1, n2⟩ := H.Orb_ne U (by omega) (V.cl n hn (by omega))
  exact H.core T hnn hc (fun m h1 h2 => (V.cl m (by omega) (by omega)).1) (fun m h1 h2 => V.rel m (by omega) (by omega)) n1 n2 hd

end Sy
end MLC.Mx

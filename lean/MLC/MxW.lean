module

public import MLC.MxV

@[expose] public section

/-! # The other lifts of a petal reach the outside

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.5 (b), second part.

`Oth`: the points over a petal which are not in the lifted petal. By the gap, small steps do not leave `Oth`.

* `Sy.climb`: **from each point of `Oth` a bounded number of small steps leads to a high point**; the petal is connected, and `Oth` has no low points;
* `Sy.disc`: around a point of `Oth` there is a disk without points of the lifted petal. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-- the points over the petal which are not in the lifted petal -/
def Oth {q : ℕ} (Y Q : ZMod q → Set ℂ) (p : ℂ → ℂ) (j : ZMod q) : Set ℂ := {y | ‖y‖ < 1 ∧ p y ∈ Q j ∧ y ∉ Lp Y Q p j}

/-- the lifted petal has a gap `ε` around it -/
def Gap {q : ℕ} (Y Q : ZMod q → Set ℂ) (p : ℂ → ℂ) (j : ZMod q) (ε : ℝ) : Prop := ∀ x ∈ Lp Y Q p j, ∀ y ∈ Oth Y Q p j, ε < dd x y

/-- a path of `n` steps in `Oth`, below the height `c` before the end -/
structure Pth {q : ℕ} (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (p : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) (j : ZMod q) (c η : ℝ) (n : ℕ) (f : ℕ → ℂ) : Prop where
  mem : ∀ i ≤ n, f i ∈ Oth Y Q p j
  low : ∀ i < n, (co (l j) (h j) (f i)).im ≤ c
  step : ∀ i < n, ∃ s : ℤ, dd (tn (l j) (h j) s (f i)) (f (i + 1)) < η

namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l) {j : ZMod q}
include H

lemma oth_tn {y : ℂ} (hy : y ∈ Oth Y Q p j) (s : ℤ) : tn (l j) (h j) s y ∈ Oth Y Q p j := by
  have hs := H.tdc j s
  refine ⟨hs.lt hy.1, by rw [hs.2 y hy.1]; exact hy.2.1, fun h1 => hy.2.2 ?_⟩
  have h2 := H.lp_tn (-s) h1
  rwa [tn_add (H.sb j) _ _ hy.1, neg_add_cancel, tn_zero (H.sb j) hy.1] at h2

variable {ε : ℝ} (hg : Gap Y Q p j ε)
include hg

omit [NeZero q] H in
/-- small steps over the petal do not leave `Oth` -/
lemma oth_near {y y' : ℂ} (hy : y ∈ Oth Y Q p j) (h1 : ‖y'‖ < 1) (h2 : p y' ∈ Q j) (h3 : dd y y' ≤ ε) : y' ∈ Oth Y Q p j :=
  ⟨h1, h2, fun h4 => absurd (hg y' h4 y hy) (by rw [dd_comm]; exact not_lt.2 h3)⟩

omit [NeZero q] H in
/-- a disk without points of the lifted petal -/
lemma disc {y u : ℂ} (hy : y ∈ Oth Y Q p j) {r : ℝ} (r1 : r ≤ 1 / 2) (r2 : 4 * r ≤ ε) (hu : ‖u‖ < r) : ‖mob y u‖ < 1 ∧ mob y u ∉ Lp Y Q p j := by
  have u1 : ‖u‖ < 1 := by linarith
  refine ⟨norm_mob_lt hy.1 u1, fun h1 => ?_⟩
  have h2 := hg _ h1 y hy
  have h3 := mob_neg_mob (norm_neg_lt hy.1) u1
  rw [neg_neg] at h3
  rw [dd_comm, dd_mob, h3] at h2
  linarith [dd_half (z := u) (by linarith)]

/-- the values of `p` at the points which are reached form a closed and open part of the petal: so a high point is reached -/
lemma exists_path {c η ρ : ℝ} (η0 : 0 < η) (hη : η ≤ ε) (hb : ∀ y ∈ Oth Y Q p j, (co (l j) (h j) y).im ≤ c → ∃ s : ℤ, dd 0 (tn (l j) (h j) s y) ≤ ρ) {y : ℂ} (hy : y ∈ Oth Y Q p j) :
    ∃ n f, f 0 = y ∧ Pth Y Q h p l j c η n f ∧ c < (co (l j) (h j) (f n)).im := by
  by_contra! hno
  set A : Set ℂ := {b | ∃ n f, f 0 = y ∧ Pth Y Q h p l j c η n f ∧ f n = b} with hA
  have Ao : ∀ b ∈ A, b ∈ Oth Y Q p j := by rintro _ ⟨n, f, -, f2, rfl⟩; exact f2.mem n le_rfl
  have Ab : ∀ b ∈ A, (co (l j) (h j) b).im ≤ c := by rintro _ ⟨n, f, f1, f2, rfl⟩; exact hno n f f1 f2
  have As : ∀ b ∈ A, ∀ b' ∈ Oth Y Q p j, (∃ s : ℤ, dd (tn (l j) (h j) s b) b' < η) → b' ∈ A := by
    rintro b hb b' hb' hs
    have hbc := Ab b hb
    obtain ⟨n, f, f1, f2, rfl⟩ := hb
    have u1 : ∀ i ≤ n, Function.update f (n + 1) b' i = f i := fun i hi => Function.update_of_ne (by omega) _ _
    have u2 : Function.update f (n + 1) b' (n + 1) = b' := Function.update_self _ _ _
    refine ⟨n + 1, Function.update f (n + 1) b', by rw [u1 0 (by omega), f1], ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, u2⟩
    · rcases Nat.lt_or_ge n i with h1 | h1
      · rw [show i = n + 1 by omega, u2]; exact hb'
      · rw [u1 i h1]; exact f2.mem i h1
    · rw [u1 i (by omega)]
      rcases Nat.lt_or_ge i n with h1 | h1
      · exact f2.low i h1
      · rw [show i = n by omega]; exact hbc
    · rw [u1 i (by omega)]
      rcases Nat.lt_or_ge i n with h1 | h1
      · rw [u1 (i + 1) (by omega)]; exact f2.step i h1
      · rw [show i = n by omega, u2]; exact hs
  have yA : y ∈ A := ⟨0, fun _ => y, rfl, ⟨fun _ _ => hy, fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩, rfl⟩
  -- open
  have op : ∀ b ∈ A, ∃ O, IsOpen O ∧ p b ∈ O ∧ O ∩ Q j ⊆ p '' A := fun b hb => by
    have hbo := Ao b hb
    obtain ⟨N, n1, n2, n3⟩ := _root_.mem_nhds_iff.1 (dd_nhds hbo.1 η0)
    refine ⟨p '' N, Wd.open_img isOpen_ball H.U.diff H.U.deriv_ne n2 fun x hx => mem_ball1.2 (n1 hx).1, mem_image_of_mem _ n3, ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hxQ⟩
    obtain ⟨x1, x2⟩ := n1 hx
    exact mem_image_of_mem _ (As b hb x (oth_near hg hbo x1 hxQ (x2.le.trans hη)) ⟨0, by rwa [tn_zero (H.sb j) hbo.1]⟩)
  -- closed
  have cl : IsClosed (p '' A) := by
    obtain ⟨r, r1, hr⟩ := dd_cpt ρ
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨x', x1, x2⟩ := mem_closure_iff_seq_limit.1 hx
    choose b b1 b2 using x1
    choose s hs using fun n => hb (b n) (Ao _ (b1 n)) (Ab _ (b1 n))
    set b' := fun n => tn (l j) (h j) (s n) (b n) with hb'
    have b3 : ∀ n, b' n ∈ Oth Y Q p j := fun n => H.oth_tn (Ao _ (b1 n)) (s n)
    have b4 : ∀ n, b' n ∈ A := fun n => As (b n) (b1 n) _ (b3 n) ⟨s n, by rw [dd_self]; exact η0⟩
    have b5 : ∀ n, p (b' n) = x' n := fun n => by rw [← b2 n]; exact (H.tdc j (s n)).2 _ (Ao _ (b1 n)).1
    obtain ⟨z, z1, φ, f1, f2⟩ := (isCompact_closedBall (0 : ℂ) r).tendsto_subseq fun n => mem_closedBall_zero_iff.2 (hr _ (b3 n).1 (hs n))
    have z2 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 z1).trans_lt r1
    have pz : p z = x := by
      have h1 := ((H.U.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball1.2 z2))).tendsto.comp f2)
      refine tendsto_nhds_unique h1 ?_
      have h2 := x2.comp f1.tendsto_atTop
      refine h2.congr fun n => (b5 (φ n)).symm
    have pQ : p z ∈ Q j := by
      rw [pz]
      exact (H.pt.cont j).cpt.isClosed.mem_of_tendsto x2 (Eventually.of_forall fun n => by rw [← b5 n]; exact (b3 n).2.1)
    obtain ⟨n, hn⟩ := (f2.eventually (dd_nhds z2 η0)).exists
    have hn' : dd (b' (φ n)) z < η := by rw [dd_comm]; exact hn.2
    have zO := oth_near hg (b3 (φ n)) z2 pQ (hn'.le.trans hη)
    exact ⟨z, As _ (b4 (φ n)) z zO ⟨0, by rwa [tn_zero (H.sb j) (b3 (φ n)).1]⟩, pz⟩
  -- the petal is connected
  choose! O o1 o2 o3 using op
  obtain ⟨w, w1⟩ := (H.wd.bd.holes.conn j).nonempty
  obtain ⟨x, x1, x2, x3⟩ := (H.pt.cont j).conn.isPreconnected (⋃ b ∈ A, O b) (p '' A)ᶜ (isOpen_biUnion o1) cl.isOpen_compl (fun x hx => by
      by_cases h1 : x ∈ p '' A
      · obtain ⟨b, b1, rfl⟩ := h1; exact .inl (mem_biUnion b1 (o2 b b1))
      · exact .inr h1) ⟨p y, hy.2.1, mem_biUnion yA (o2 y yA)⟩ ⟨w, H.pt.hole j w1, by rintro ⟨b, b1, b2⟩; exact H.wd.p_ne (Ao b b1).1 j (b2 ▸ w1)⟩
  obtain ⟨b, b1, b2⟩ := mem_iUnion₂.1 x2
  exact x3 (o3 b b1 ⟨b2, x1⟩)

end Sy

/-- **a bounded number of small steps leads to a high point** -/
theorem climb (ρ η : ℝ) (η0 : 0 < η) : ∃ N : ℕ, ∀ {C θ κ δ K ε c : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ} {j : ZMod q},
    Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l → Gap Y Q p j ε → η ≤ ε → (∀ y ∈ Oth Y Q p j, (co (l j) (h j) y).im ≤ c → ∃ s : ℤ, dd 0 (tn (l j) (h j) s y) ≤ ρ) → ∀ y ∈ Oth Y Q p j,
      ∃ n ≤ N, ∃ f, f 0 = y ∧ Pth Y Q h p l j c η n f ∧ c < (co (l j) (h j) (f n)).im := by
  classical
  obtain ⟨M, hM⟩ := cells ρ η η0
  refine ⟨M * 2, fun {C θ κ δ K ε c q _ X Y Q h P h₀ P₀ p hX R v a k ι e pr G l j} H hg hη hb y hy => ?_⟩
  have hex := H.exists_path hg η0 hη hb hy
  obtain ⟨f, f1, f2, f3⟩ := Nat.find_spec hex
  set n := Nat.find hex with hn
  refine ⟨n, ?_, f, f1, f2, f3⟩
  by_contra! hlt
  choose! s hs using hb
  obtain ⟨i, i', -, i1, i2, i3, i4⟩ := hM 2 (fun i => tn (l j) (h j) (s (f i)) (f i)) 0 fun i _ hi => ⟨(H.tdc j _).lt (f2.mem i (by omega)).1, hs _ (f2.mem i (by omega)) (f2.low i (by omega))⟩
  have i5 : i + 2 ≤ i' := by
    have := (ZMod.natCast_eq_natCast_iff' i i' 2).1 i3
    omega
  -- the step from `f i` to `f i'`
  have hstep : ∃ t : ℤ, dd (tn (l j) (h j) t (f i)) (f i') < η := by
    have o1 := (f2.mem i (by omega)).1
    have o2 := (f2.mem i' (by omega)).1
    refine ⟨-s (f i') + s (f i), ?_⟩
    have e1 := dc_dd H.U (H.tdc j (-s (f i'))) ((H.tdc j (s (f i))).lt o1) ((H.tdc j (s (f i'))).lt o2)
    rw [tn_add (H.sb j) _ _ o1, tn_add (H.sb j) _ _ o2, neg_add_cancel, tn_zero (H.sb j) o2] at e1
    rw [e1]; exact i4
  set d := i' - i - 1 with hd
  set g : ℕ → ℂ := fun m => if m ≤ i then f m else f (m + d) with hgd
  have g1 : ∀ m ≤ i, g m = f m := fun m hm => ite_eq_left hm
  have g2 : ∀ m, i < m → g m = f (m + d) := fun m hm => ite_eq_right (not_le.2 hm)
  refine Nat.find_min hex (m := n - d) (by omega) ⟨g, by rw [g1 0 (by omega), f1], ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge i m with h1 | h1
    · rw [g2 m h1]; exact f2.mem _ (by omega)
    · rw [g1 m h1]; exact f2.mem _ (by omega)
  · rcases Nat.lt_or_ge i m with h1 | h1
    · rw [g2 m h1]; exact f2.low _ (by omega)
    · rw [g1 m h1]; exact f2.low _ (by omega)
  · rcases Nat.lt_trichotomy m i with h1 | h1 | h1
    · rw [g1 m h1.le, g1 (m + 1) h1]; exact f2.step m (by omega)
    · rw [h1, g1 i le_rfl, g2 (i + 1) (by omega), show i + 1 + d = i' by omega]; exact hstep
    · rw [g2 m h1, g2 (m + 1) (by omega), show m + 1 + d = m + d + 1 by omega]; exact f2.step _ (by omega)
  · rw [g2 (n - d) (by omega), Nat.sub_add_cancel (by omega)]; exact f3

end MLC.Mx

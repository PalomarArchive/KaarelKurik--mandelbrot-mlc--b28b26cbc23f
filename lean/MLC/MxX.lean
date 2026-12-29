module

public import MLC.MxW

@[expose] public section

/-! # The height of the annular cover at a petal

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.5 (b), third part.

`B : S m → D ∖ Qt` is the ring around the lifted petal in the filled disk. The other lifts of the petal have a height `≥ s` in it (`Rg.high`), so the lower part `S s` of the ring is mapped into the complement of the petal and the other holes.

* `push`: transport of a ring by a map which is one-to-one near the hole;
* `Rg.high`: **the other lifts are high in the ring**;
* `Rg.height`: **the annular cover at the petal has a height `≥ s`**. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-! ## 1. Strips -/

/-- the turn of a point of the strip -/
def trn (m : ℝ) (w : ℂ) : ℝ := dd (cs m w) (cs m (w + 1))

lemma cs_tr {m : ℝ} (hm : 0 < m) {z w : ℂ} (hz : z ∈ S m) (hw : w ∈ S m) (n : ℤ) : dd (cs m (z + n)) (cs m (w + n)) = dd (cs m z) (cs m w) := by
  have h1 : ∀ n : ℤ, ∀ z ∈ S m, ∀ w ∈ S m, dd (cs m (z + n)) (cs m (w + n)) ≤ dd (cs m z) (cs m w) := fun n z hz w hw =>
    strip_dd hm hm (Λ := fun z => z + n) (by fun_prop) (fun z hz => add_int_S hz n) hz hw
  refine le_antisymm (h1 n z hz w hw) ?_
  have := h1 (-n) _ (add_int_S hz n) _ (add_int_S hw n)
  simpa using this

lemma trn_int {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : w ∈ S m) (n : ℤ) : trn m (w + n) = trn m w := by
  have := cs_tr hm hw (by simpa using add_int_S hw 1) n
  rw [trn, trn, ← this, add_right_comm]

/-- an equivariant map does not increase the turn, for both directions -/
lemma trn_le {m h : ℝ} (hm : 0 < m) (hh : 0 < h) {Λ : ℂ → ℂ} (h1 : DifferentiableOn ℂ Λ (S m)) (h2 : MapsTo Λ (S m) (S h)) {n : ℤ} (hn : n = 1 ∨ n = -1) (h3 : ∀ z ∈ S m, Λ (z + 1) = Λ z + n) {z : ℂ} (hz : z ∈ S m) : trn h (Λ z) ≤ trn m z := by
  have hz1 : z + 1 ∈ S m := by simpa using add_int_S hz 1
  have h4 := strip_dd hm hh h1 h2 hz hz1
  rw [h3 z hz] at h4
  rcases hn with rfl | rfl
  · rw [Int.cast_one] at h4; exact h4
  · have h5 := cs_tr hh (h2 hz) (add_int_S (h2 hz) (-1)) 1
    simp only [Int.cast_neg, Int.cast_one, neg_add_cancel_right] at h4 h5
    rw [trn, dd_comm, h5]; exact h4

lemma equi_le' {m h : ℝ} (hm : 0 < m) (hh : 0 < h) {Λ : ℂ → ℂ} (h1 : DifferentiableOn ℂ Λ (S m)) (h2 : MapsTo Λ (S m) (S h)) {n : ℤ} (hn : n = 1 ∨ n = -1) (h3 : ∀ z ∈ S m, Λ (z + 1) = Λ z + n) : m ≤ h := by
  rcases hn with rfl | rfl
  · exact Pt.equi_le hm hh h1 h2 fun z hz => by simpa using h3 z hz
  · refine Pt.equi_le hm hh (Λ := fun z => h * Complex.I - Λ z) ((differentiableOn_const _).sub h1) (fun z hz => ?_) fun z hz => ?_
    · have := h2 hz; constructor <;> simp <;> linarith [this.1, this.2]
    · simp only [h3 z hz]; push_cast; ring

/-- a point with a bounded turn is not low -/
lemma turn_low (M C lo : ℝ) (hlo : 0 < lo) : ∃ s > 0, ∀ m, lo ≤ m → m ≤ C → ∀ w ∈ S m, trn m w ≤ M → s ≤ w.im := by
  obtain ⟨κ, k0, hκ⟩ := mid_sin M C
  have hp := Real.pi_pos
  refine ⟨κ * lo / π, by positivity, fun m h1 h2 w hw h3 => ?_⟩
  have hm : 0 < m := hlo.trans_le h1
  have h4 := (hκ m hm h2 _ (sb_cs hm) w hw h3).trans (Real.sin_le (div_nonneg (mul_nonneg hp.le hw.1.le) hm.le))
  rw [le_div_iff₀ hm] at h4
  rw [div_le_iff₀ hp]
  nlinarith

/-- the turn of a point which is not near the boundary -/
lemma turn_le {m κ : ℝ} (hm : 0 < m) {z : ℂ} (hz : z ∈ S m) (k0 : 0 < κ) (hk : κ ≤ Real.sin (π * z.im / m)) : trn m z ≤ 2 * Real.log (4 / κ) + π / m := by
  have hz1 : z + 1 ∈ S m := by simpa using add_int_S hz 1
  have a1 := near_mid hm hz k0 hk
  have a2 := near_mid hm hz1 k0 (by simpa using hk)
  have a3 := Pt.step hm (sb_cs hm) z.re (z + 1).re
  have e1 : |z.re - (z + 1).re| = 1 := by simp
  rw [e1, mul_one] at a3
  have hl := sb_cs hm
  have f1 := hl.lt (foot_mem hm z.re).2
  have f2 := hl.lt (foot_mem hm (z + 1).re).2
  have t1 := dd_tri (hl.lt hz) f1 (hl.lt hz1)
  have t2 := dd_tri f1 f2 (hl.lt hz1)
  rw [dd_comm (cs m (z + 1))] at a2
  rw [trn]; linarith

/-- **transport of a ring**: a holomorphic map without critical points, one-to-one near the hole, which takes the lower part `S s` of the ring at `K` into `Y'`, does not take it to a ring of a smaller height -/
theorem push {K Y K' Y' D : Set ℂ} {P P' φ : ℂ → ℂ} {h h' s : ℝ} (A : AC K Y P h) (A' : AC K' Y' P' h') (hD : IsOpen D) (hY : Y ⊆ D) (φd : DifferentiableOn ℂ φ D) (φi : ∀ z ∈ D, deriv φ z ≠ 0)
    (near : ∃ O, IsOpen O ∧ K ⊆ O ∧ O ⊆ D ∧ InjOn φ O) (img : φ '' K = K') (s0 : 0 < s) (hs : s ≤ h) (hm : MapsTo (fun z => φ (P z)) (S s) Y') (dis : Disjoint K' Y') : s ≤ h' := by
  have sm : S s ⊆ S h := S_mono hs
  have fd : DifferentiableOn ℂ (fun w => φ (P w)) (S h) := φd.comp A.diff fun w hw => hY (A.maps hw)
  obtain ⟨O, o1, o2, o3, o4⟩ := near
  obtain ⟨η, e0, he⟩ := A.low O o1 o2
  obtain ⟨η₁, e1, hi⟩ := A.inj
  obtain ⟨J, J1, J2⟩ := A'.lift_LM dis s0 (E := fun w => φ (P w)) (fd.continuousOn.mono sm) hm (fun w hw => by simp only [A.period w (sm hw)])
    (fun W hW hQW => by
      obtain ⟨η', e0', he'⟩ := A.low _ (φd.continuousOn.isOpen_inter_preimage hD hW) fun x hx => ⟨o3 (o2 hx), hQW (img ▸ mem_image_of_mem φ hx)⟩
      exact ⟨η', e0', fun z hz h1 => (he' z (sm hz) h1).2⟩)
    ⟨min η η₁, lt_min e0 e1, fun z hz w hw h1 h2 e => hi z (sm hz) w (sm hw) (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _))
      (o4 (he z (sm hz) (h1.trans_le (min_le_left _ _))) (he w (sm hw) (h2.trans_le (min_le_left _ _))) e)⟩
    (fun t ht => by
      obtain ⟨W, w1, w2, w3⟩ := A.onto (min t s) (lt_min ht s0)
      refine ⟨φ '' (W ∩ O), Wd.open_img hD φd φi (w1.inter o1) (inter_subset_right.trans o3), fun x hx => ?_, ?_⟩
      · rw [← img] at hx; exact image_mono (subset_inter w2 o2) hx
      · rintro _ ⟨x, hx, rfl⟩ hxQ
        obtain ⟨z, z1, z2, z3⟩ := w3 x hx.1 fun h1 => hxQ (img ▸ mem_image_of_mem φ h1)
        exact ⟨z, ⟨z1.1, z2.trans_le (min_le_right _ _)⟩, z2.trans_le (min_le_left _ _), by rw [z3]⟩)
    ⟨1, one_pos, (fd.mono sm).mono inter_subset_left⟩
  exact Pt.equi_le s0 A'.h_pos (holo_lift A' (fd.mono sm) J1.cont J1.maps J2) J1.maps J1.period

/-! ## 2. The ring -/

/-- the ring `B` around the lifted petal -/
structure Rg {q : ℕ} (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (p : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) (j : ZMod q) (D K' : Set ℂ) (φ E : ℂ → ℂ) (c m : ℝ) (B : ℂ → ℂ) : Prop where
  T : Pet (ball 0 1) (⋃ i, Y i) (Y j) (h j) (P j) D K' φ E (Q j) {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j} c
  ac : AC (Pet.Qt K' E {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j}) (D \ Pet.Qt K' E {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j}) B m
  inj : ∀ z ∈ S m, ∀ w ∈ S m, B z = B w → ∃ n : ℤ, w = z + n

namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l) {j : ZMod q} {D K' : Set ℂ} {φ E : ℂ → ℂ} {c m : ℝ}
variable (T : Pet (ball 0 1) (⋃ i, Y i) (Y j) (h j) (P j) D K' φ E (Q j) {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j} c)
include H T

/-- the point of the filled disk under a point of the disk -/
lemma kp_tn {y : ℂ} (hy : ‖y‖ < 1) (s : ℤ) : E (co (l j) (h j) (tn (l j) (h j) s y)) = E (co (l j) (h j) y) := by
  have h1 := (co_mem (H.sb j) hy).1
  rw [tn, co_l (H.sb j) (add_int_S h1 s), T.F.e_int h1]

lemma kp_out {y : ℂ} (hy : ‖y‖ < 1) (h1 : y ∉ Lp Y Q p j) : E (co (l j) (h j) y) ∈ D \ Pet.Qt K' E {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j} := by
  have h2 := co_mem (H.sb j) hy
  exact ⟨(T.F.e_maps h2.1).1, fun h3 => h1 (by have := ((T.mem_iff h2.1).1 h3).2; rwa [h2.2] at this)⟩

variable {ε r : ℝ} (hg : Gap Y Q p j ε) (r0 : 0 < r) (r1 : r ≤ 1 / 2) (r2 : 4 * r ≤ ε)
include hg r0 r1 r2

/-- the disk around a point of `Oth`, in the filled disk -/
lemma dsk {y : ℂ} (hy : y ∈ Oth Y Q p j) : DifferentiableOn ℂ (fun u : ℂ => E (co (l j) (h j) (mob y (r * u)))) (ball 0 1) ∧
    MapsTo (fun u : ℂ => E (co (l j) (h j) (mob y (r * u)))) (ball 0 1) (D \ Pet.Qt K' E {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j}) := by
  have hu : ∀ u ∈ ball (0 : ℂ) 1, ‖(r : ℂ) * u‖ < r := fun u hu => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]; nlinarith [mem_ball1.1 hu]
  have hl := H.sb j
  have hc : DifferentiableOn ℂ (co (l j) (h j)) (ball 0 1) := by
    have := inv_holo hl.1 hl.2.1 (isOpen_S (h j)); rwa [hl.2.2] at this
  refine ⟨T.F.e_holo.comp (hc.comp ((differentiableOn_mob hy.1).comp (f := fun u : ℂ => (r : ℂ) * u) (by fun_prop) fun u h1 => mem_ball1.2 ((hu u h1).trans_le (by linarith))) fun u h1 => mem_ball1.2 (disc hg hy r1 r2 (hu u h1)).1) fun u h1 => (co_mem hl (disc hg hy r1 r2 (hu u h1)).1).1, fun u h1 => ?_⟩
  obtain ⟨a1, a2⟩ := disc hg hy r1 r2 (hu u h1)
  exact H.kp_out T a1 a2

omit H T hg r0 r1 r2 [NeZero q] in
/-- the coordinate of a near point in the disk -/
lemma crd {y y' : ℂ} (r0 : 0 < r) (hy : ‖y‖ < 1) (hy' : ‖y'‖ < 1) (hd : dd y y' < r / 2) : ∃ u : ℂ, ‖u‖ ≤ 1 / 2 ∧ mob y (r * u) = y' := by
  have h1 : ‖mob (-y) y'‖ ≤ dd y y' := by rw [dd_mob]; exact le_dd (norm_mob_lt (norm_neg_lt hy) hy')
  have r0' : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  refine ⟨mob (-y) y' / r, ?_, by rw [mul_div_cancel₀ _ r0']; exact mob_neg_mob hy hy'⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r0.le, div_le_iff₀ r0]; linarith

/-- no other lift is enclosed -/
theorem free {c₁ : ℝ} (hc : c ≤ c₁) (hcl : ∀ y ∈ Oth Y Q p j, ∃ n f, f 0 = y ∧ Pth Y Q h p l j c₁ (r / 2) n f ∧ c₁ < (co (l j) (h j) (f n)).im) :
    Pet.Free (P j) (h j) K' E (Q j) {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j} c := by
  intro ζ hζ hA hQ
  have hl := H.sb j
  have yl := hl.lt hζ
  have yO : l j ζ ∈ Oth Y Q p j := ⟨yl, by rw [(H.lf j).2 ζ hζ]; exact hQ, fun h1 => hA ⟨hζ, h1⟩⟩
  obtain ⟨n, f, f1, f2, f3⟩ := hcl _ yO
  set Z := (Pet.Qt K' E {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j})ᶜ with hZ
  have key : ∀ i ≤ n, E (co (l j) (h j) (f i)) ∈ connectedComponentIn Z (E ζ) := fun i => by
    induction i with
    | zero => intro _; rw [f1, co_l hl hζ]; exact mem_connectedComponentIn (H.kp_out T yl yO.2.2 |> fun h => by rw [co_l hl hζ] at h; exact h.2)
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨s, hs⟩ := f2.step i (by omega)
      have o1 := H.oth_tn (f2.mem i (by omega)) s
      obtain ⟨u, u1, u2⟩ := crd r0 o1.1 (f2.mem (i + 1) hi).1 hs
      obtain ⟨d1, d2⟩ := H.dsk T hg r0 r1 r2 o1
      have h2 := ((convex_ball (0 : ℂ) 1).isPreconnected.image _ d1.continuousOn).subset_connectedComponentIn (F := Z) (x := E (co (l j) (h j) (f i)))
        ⟨0, mem_ball_self one_pos, by simp only [mul_zero, mob_zero]; exact H.kp_tn T (f2.mem i (by omega)).1 s⟩ (by rintro _ ⟨x, hx, rfl⟩; exact (d2 hx).2)
      rw [← connectedComponentIn_eq h1] at h2
      have h3 := h2 (mem_image_of_mem _ (mem_ball1.2 (u1.trans_lt (by norm_num))))
      simp only [u2] at h3; exact h3
  refine ⟨_, key n le_rfl, ?_⟩
  have h2 := (co_mem hl (f2.mem n le_rfl).1).1
  rintro (h4 | ⟨z, hz, e⟩)
  · exact (T.F.e_maps h2).2 h4
  · obtain ⟨n', hn'⟩ := T.F.e_inj z ⟨hz.1, hz.2.trans_lt T.ch⟩ _ h2 e
    rw [hn'] at f3; simp at f3; linarith [hz.2]

end Sy

namespace Rg
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable {j : ZMod q} {D K' : Set ℂ} {φ E B : ℂ → ℂ} {c m : ℝ} (A : Rg Y Q h P p l j D K' φ E c m B)
include A

omit [NeZero q] in
/-- the two equivariant maps between the strips -/
lemma maps : ∃ (Φ Λ : ℂ → ℂ) (n : ℤ), (n = 1 ∨ n = -1) ∧ (DifferentiableOn ℂ Φ (S m) ∧ MapsTo Φ (S m) (S (h j)) ∧ (∀ w ∈ S m, E (Φ w) = B w) ∧ ∀ w ∈ S m, Φ (w + 1) = Φ w + n) ∧
    DifferentiableOn ℂ Λ (S (h j - c)) ∧ MapsTo Λ (S (h j - c)) (S m) ∧ (∀ z ∈ S (h j - c), B (Λ z) = E (z + c * Complex.I)) ∧ ∀ z ∈ S (h j - c), Λ (z + 1) = Λ z + n := by
  have T := A.T
  have EA := fl_ac T.F
  have hm := A.ac.h_pos
  have h' : 0 < h j - c := by linarith [T.ch]
  have a1 : ∀ {h : ℝ} {z : ℂ}, z ∈ S h → z + 1 ∈ S h := fun hz => by simpa using add_int_S hz 1
  -- up
  obtain ⟨w₀, w1⟩ : (S m).Nonempty := ⟨_, Funnel.mid_mem hm⟩
  have Bm : MapsTo B (S m) (D \ K') := fun w hw => ⟨(A.ac.maps hw).1, fun h1 => (A.ac.maps hw).2 (.inl h1)⟩
  obtain ⟨ζ₀, z1, z2⟩ := EA.surj _ (Bm w1)
  obtain ⟨Φ, f1, f2, f3, -⟩ := EA.lift _ (convex_S m) B A.ac.diff.continuousOn Bm w₀ w1 ζ₀ z1 z2
  obtain ⟨n, hn⟩ := T.F.e_inj (Φ w₀) (f2 w1) (Φ (w₀ + 1)) (f2 (a1 w1)) (by rw [f3 _ w1, f3 _ (a1 w1), A.ac.period _ w1])
  have f4 : ∀ w ∈ S m, Φ (w + 1) = Φ w + n := EA.uniq (convex_S m).isPreconnected (f := fun w => Φ (w + 1)) (g := fun w => Φ w + n) (f1.comp (by fun_prop) fun w hw => a1 hw) (f1.add continuousOn_const) (fun w hw => f2 (a1 hw))
    (fun w hw => by rw [f3 _ (a1 hw), A.ac.period _ hw, T.F.e_int (f2 hw), f3 _ hw]) w1 hn
  -- down
  have up : ∀ z ∈ S (h j - c), z + c * Complex.I ∈ S (h j) ∧ c < (z + c * Complex.I).im := fun z hz => by
    have e : (z + c * Complex.I).im = z.im + c := by simp
    exact ⟨⟨by rw [e]; linarith [hz.1, T.c0], by rw [e]; linarith [hz.2]⟩, by rw [e]; linarith [hz.1]⟩
  have gm : MapsTo (fun z => E (z + c * Complex.I)) (S (h j - c)) (D \ Pet.Qt K' E {ζ | ζ ∈ S (h j) ∧ l j ζ ∈ Lp Y Q p j}) := fun z hz => by
    obtain ⟨u1, u2⟩ := up z hz
    exact ⟨(T.F.e_maps u1).1, fun h1 => absurd (T.sub _ ((T.mem_iff u1).1 h1)).2.1 (not_le.2 u2)⟩
  have gd : DifferentiableOn ℂ (fun z => E (z + c * Complex.I)) (S (h j - c)) := T.F.e_holo.comp (by fun_prop) fun z hz => (up z hz).1
  obtain ⟨z₀, x1⟩ : (S (h j - c)).Nonempty := ⟨_, Funnel.mid_mem h'⟩
  obtain ⟨v₀, v1, v2⟩ := A.ac.surj _ (gm x1)
  obtain ⟨Λ, g1, g2, g3, -⟩ := A.ac.lift _ (convex_S _) _ gd.continuousOn gm z₀ x1 v₀ v1 v2
  obtain ⟨n', hn'⟩ := A.inj (Λ z₀) (g2 x1) (Λ (z₀ + 1)) (g2 (a1 x1)) (by rw [g3 _ x1, g3 _ (a1 x1), add_right_comm, T.F.e_per _ (up _ x1).1])
  have Bint : ∀ w ∈ S m, ∀ n : ℤ, B (w + n) = B w := fun w hw n => by simpa using shift_int (L := B) (c := 0) (fun z hz => by rw [A.ac.period z hz, add_zero]) n w hw
  have g4 : ∀ z ∈ S (h j - c), Λ (z + 1) = Λ z + n' := A.ac.uniq (convex_S _).isPreconnected (f := fun z => Λ (z + 1)) (g := fun z => Λ z + n') (g1.comp (by fun_prop) fun w hw => a1 hw) (g1.add continuousOn_const) (fun w hw => g2 (a1 hw))
    (fun z hz => by rw [g3 _ (a1 hz), Bint _ (g2 hz), g3 _ hz, add_right_comm, T.F.e_per _ (up _ hz).1]) x1 hn'
  -- the composition
  obtain ⟨d, hd⟩ := T.F.e_inj _ (up z₀ x1).1 (Φ (Λ z₀)) (f2 (g2 x1)) (by rw [f3 _ (g2 x1), g3 _ x1])
  have c1 : ∀ z ∈ S (h j - c), Φ (Λ z) = z + c * Complex.I + d := EA.uniq (convex_S _).isPreconnected (f := fun z => Φ (Λ z)) (g := fun z => z + c * Complex.I + d) (f1.comp g1 g2) (by fun_prop) (fun z hz => f2 (g2 hz))
    (fun z hz => by rw [f3 _ (g2 hz), g3 _ hz, T.F.e_int (up z hz).1]) x1 hd
  have c2 := c1 _ (a1 x1)
  rw [g4 _ x1, shift_int f4 n' _ (g2 x1), c1 _ x1] at c2
  have c3 : (n' * n : ℤ) = 1 := by
    have : (n' : ℂ) * n = 1 := by linear_combination c2
    exact_mod_cast this
  have c4 : n = 1 ∨ n = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right _ c3)
  have c5 : n' = n := by rcases c4 with rfl | rfl <;> omega
  exact ⟨Φ, Λ, n, c4, ⟨holo_lift EA A.ac.diff f1 f2 f3, f2, f3, f4⟩, holo_lift A.ac gd g1 g2 g3, g2, g3, c5 ▸ g4⟩

omit [NeZero q] in
/-- the turn at the points above the lifted petal is bounded -/
lemma turn_high {Φ Λ : ℂ → ℂ} {n : ℤ} (hn : n = 1 ∨ n = -1) (f2 : MapsTo Φ (S m) (S (h j))) (f3 : ∀ w ∈ S m, E (Φ w) = B w) (g1 : DifferentiableOn ℂ Λ (S (h j - c))) (g2 : MapsTo Λ (S (h j - c)) (S m))
    (g3 : ∀ z ∈ S (h j - c), B (Λ z) = E (z + c * Complex.I)) (g4 : ∀ z ∈ S (h j - c), Λ (z + 1) = Λ z + n) {w : ℂ} (hw : w ∈ S m) (h1 : c < (Φ w).im) {ν : ℝ} (n0 : 0 < ν) (hν : ν ≤ Real.sin (π * ((Φ w).im - c) / (h j - c))) :
    trn m w ≤ 2 * Real.log (4 / ν) + π / (h j - c) := by
  have h' : 0 < h j - c := by linarith [A.T.ch]
  have hz : Φ w - c * Complex.I ∈ S (h j - c) := by constructor <;> simp <;> linarith [(f2 hw).2]
  obtain ⟨d, hd⟩ := A.inj _ (g2 hz) w hw (by rw [g3 _ hz, sub_add_cancel, f3 w hw])
  rw [hd, trn_int A.ac.h_pos (g2 hz)]
  exact (trn_le h' A.ac.h_pos g1 g2 hn g4 hz).trans (turn_le h' hz n0 (by simpa using hν))

/-- **the other lifts of the petal are high in the ring** -/
theorem high (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l) {ε r c₁ c₂ ν s : ℝ} {N : ℕ} (hg : Gap Y Q p j ε) (r0 : 0 < r) (r1 : r ≤ 1 / 2) (r2 : 4 * r ≤ ε) (c01 : c < c₁) (c12 : c₁ ≤ c₂) (n0 : 0 < ν)
    (hν : ∀ y, c₁ ≤ y → y ≤ c₂ → ν ≤ Real.sin (π * (y - c) / (h j - c))) (hcl : ∀ y ∈ Oth Y Q p j, ∃ n ≤ N, ∃ f, f 0 = y ∧ Pth Y Q h p l j c₁ (r / 2) n f ∧ c₁ < (co (l j) (h j) (f n)).im)
    (hup : ∀ y ∈ Oth Y Q p j, (co (l j) (h j) y).im ≤ c₁ → ∀ y', ‖y'‖ < 1 → ∀ t : ℤ, dd (tn (l j) (h j) t y) y' < r / 2 → (co (l j) (h j) y').im ≤ c₂)
    (hs : ∀ w ∈ S m, trn m w ≤ 2 * Real.log (4 / ν) + π / (h j - c) + 4 * N → s ≤ w.im) : ∀ w ∈ S m, φ (B w) ∈ Q j → s ≤ w.im := by
  have T := A.T
  have hm := A.ac.h_pos
  have hl := H.sb j
  obtain ⟨Φ, Λ, n₁, hn₁, ⟨f1, f2, f3, f4⟩, g1, g2, g3, g4⟩ := A.maps
  have hc : ∀ {z : ℂ}, z ∈ S m → ‖cs m z‖ < 1 := fun hz => cs_lt hm hz
  have mid : ∀ w ∈ S m, c₁ ≤ (Φ w).im → (Φ w).im ≤ c₂ → trn m w ≤ 2 * Real.log (4 / ν) + π / (h j - c) := fun w hw h1 h2 =>
    A.turn_high hn₁ f2 f3 g1 g2 g3 g4 hw (c01.trans_le h1) n0 (hν _ h1 h2)
  intro w hw hQ
  rcases le_or_gt (Φ w).im c₁ with h1 | h1
  · -- the path
    have zS := f2 hw
    have yl := hl.lt zS
    have pz : p (l j (Φ w)) = φ (B w) := by rw [(H.lf j).2 _ zS, ← f3 w hw, T.F.e_lift _ zS]
    have yO : l j (Φ w) ∈ Oth Y Q p j := ⟨yl, by rw [pz]; exact hQ, fun h2 => (A.ac.maps hw).2 (by rw [← f3 w hw]; exact (T.mem_iff zS).2 ⟨zS, h2⟩)⟩
    obtain ⟨n, nN, f, k1, k2, k3⟩ := hcl _ yO
    have key : ∀ i ≤ n, ∃ w' ∈ S m, B w' = E (co (l j) (h j) (f i)) ∧ dd (cs m w) (cs m w') ≤ 2 * i := fun i => by
      induction i with
      | zero => intro _; exact ⟨w, hw, by rw [k1, co_l hl zS, f3 w hw], by rw [dd_self]; simp⟩
      | succ i ih =>
        intro hi
        obtain ⟨w', a1, a2, a3⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := k2.step i (by omega)
        have o1 := H.oth_tn (k2.mem i (by omega)) t
        obtain ⟨u, u1, u2⟩ := Sy.crd r0 o1.1 (k2.mem (i + 1) hi).1 ht
        obtain ⟨d1, d2⟩ := H.dsk T hg r0 r1 r2 o1
        have b0 := mem_ball_self (x := (0 : ℂ)) one_pos
        obtain ⟨W, x1, x2, x3, x4⟩ := A.ac.lift _ (convex_ball (0 : ℂ) 1) _ d1.continuousOn d2 0 b0 w' a1 (by simp only [mul_zero, mob_zero]; rw [a2, H.kp_tn T (k2.mem i (by omega)).1 t])
        have x5 := holo_lift A.ac d1 x1 x2 x3 isOpen_ball
        have ub : u ∈ ball (0 : ℂ) 1 := mem_ball1.2 (u1.trans_lt (by norm_num))
        have hS : Self fun u => cs m (W u) := ⟨(sb_cs hm).1.comp x5 x2, fun u hu => cs_mem hm (x2 hu)⟩
        have x6 := hS.dd (mem_ball1.1 b0) (mem_ball1.1 ub)
        rw [x4] at x6
        refine ⟨W u, x2 ub, by rw [x3 u ub, u2], ?_⟩
        have x7 := dd_tri (hc hw) (hc a1) (hc (x2 ub))
        have x8 := dd_half u1
        push_cast; linarith
    obtain ⟨w', a1, a2, a3⟩ := key n le_rfl
    have o2 := (co_mem hl (k2.mem n le_rfl).1).1
    obtain ⟨d, hd⟩ := T.F.e_inj _ o2 (Φ w') (f2 a1) (by rw [f3 w' a1, a2])
    have im1 : (Φ w').im = (co (l j) (h j) (f n)).im := by rw [hd]; simp
    have im2 : (co (l j) (h j) (f n)).im ≤ c₂ := by
      rcases Nat.eq_zero_or_pos n with h2 | h2
      · rw [h2, k1, co_l hl zS] at k3; exact absurd k3 (not_lt.2 h1)
      · obtain ⟨t, ht⟩ := k2.step (n - 1) (by omega)
        rw [Nat.sub_add_cancel h2] at ht
        exact hup _ (k2.mem (n - 1) (by omega)) (k2.low (n - 1) (by omega)) _ (k2.mem n le_rfl).1 t ht
    have t1 := mid w' a1 (by rw [im1]; exact k3.le) (by rw [im1]; exact im2)
    refine hs w hw ?_
    have a1' : w + 1 ∈ S m := by simpa using add_int_S hw 1
    have a2' : w' + 1 ∈ S m := by simpa using add_int_S a1 1
    have t2 := dd_tri (hc hw) (hc a1) (hc a1')
    have t3 := dd_tri (hc a1) (hc a2') (hc a1')
    have t4 := cs_tr hm a1 hw 1
    rw [Int.cast_one, dd_comm (cs m w')] at t4
    have hN : (n : ℝ) ≤ N := by exact_mod_cast nN
    rw [trn] at t1 ⊢
    linarith
  · -- a high point: the vertical line meets the level `c₁`
    have hO := Wd.dn_open T.F (T.c0.trans c01) (show c₁ ≤ h j by linarith [(f2 hw).2])
    obtain ⟨η, e0, he⟩ := A.ac.low _ hO (T.sub_low.trans (union_subset_union_right _ (image_mono fun z hz => ⟨hz.1, hz.2.trans_lt c01⟩)))
    set t₀ := min (η / 2) (w.im / 2) with ht₀
    have w0 := hw.1
    have t0 : 0 < t₀ := by positivity
    have t0w : t₀ ≤ w.im := (min_le_right _ _).trans (by linarith)
    have im0 : ∀ t : ℝ, ((w.re : ℂ) + t * Complex.I).im = t := fun t => by simp
    have vS : ∀ t ∈ Icc t₀ w.im, (w.re : ℂ) + t * Complex.I ∈ S m := fun t ht => ⟨by rw [im0]; linarith [ht.1], by rw [im0]; exact ht.2.trans_lt hw.2⟩
    have hcont : ContinuousOn (fun t : ℝ => (Φ (w.re + t * Complex.I)).im) (Icc t₀ w.im) := continuous_im.comp_continuousOn (f1.continuousOn.comp (by fun_prop) vS)
    have l1 : t₀ ∈ Icc t₀ w.im := ⟨le_rfl, t0w⟩
    have e1 : (Φ (w.re + t₀ * Complex.I)).im < c₁ := by
      have h2 := he _ (vS _ l1) (by rw [im0]; exact (min_le_left _ _).trans_lt (by linarith))
      rw [← f3 _ (vS _ l1)] at h2
      exact (Wd.e_height T.F (f2 (vS _ l1)) (by linarith [(f2 hw).2]) h2).2
    have e2 : (Φ (w.re + w.im * Complex.I)).im = (Φ w).im := by rw [re_add_im]
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc t0w hcont ⟨e1.le, by simp only [e2]; exact h1.le⟩
    simp only at ht'
    have h3 := mid _ (vS t ht) ht'.ge (by rw [ht']; exact c12)
    have h4 := hs _ (vS t ht) (by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
    rw [im0] at h4
    exact h4.trans ht.2

omit [NeZero q] in
/-- **the height of the annular cover at the petal** -/
theorem height {s : ℝ} (s0 : 0 < s) (hs : ∀ w ∈ S m, φ (B w) ∈ Q j → s ≤ w.im) {PH : ℂ → ℂ} {g : ℝ} (AH : AC (Q j) (ball 0 1 \ (Q j ∪ ⋃ i ∈ {i | i ≠ j}, Y i)) PH g) : min s m ≤ g := by
  have T := A.T
  have hm := A.ac.h_pos
  set s₁ := min s m with hs₁
  have s1 : 0 < s₁ := lt_min s0 hm
  have sm : S s₁ ⊆ S m := S_mono (min_le_right _ _)
  have BD : MapsTo B (S m) D := fun w hw => (A.ac.maps hw).1
  have fm : MapsTo (fun w => φ (B w)) (S s₁) (ball 0 1 \ (Q j ∪ ⋃ i ∈ {i | i ≠ j}, Y i)) := fun w hw => by
    refine ⟨T.F.maps (BD (sm hw)), ?_⟩
    rintro (h1 | h1)
    · exact absurd (hs w (sm hw) h1) (not_le.2 (hw.2.trans_le (min_le_left _ _)))
    · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h1
      have h2 : B w ∈ D ∩ φ ⁻¹' ⋃ i, Y i := ⟨BD (sm hw), mem_iUnion.2 ⟨i, hi⟩⟩
      rw [T.F.pre] at h2
      exact (A.ac.maps (sm hw)).2 (.inl h2)
  exact push A.ac AH T.F.d_open sdiff_subset T.F.holo T.F.imm T.nearQ T.imgQ s1 (min_le_right _ _) fm (disjoint_sdiff_right.mono_left subset_union_left)

end Rg
end MLC.Mx

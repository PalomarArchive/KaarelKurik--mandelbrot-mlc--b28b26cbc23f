module

public import MLC.BuC

@[expose] public section

/-! # Lifted petals

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.1. Data: `Wd`, `Ptl`. `Q j` is a petal, `Y j ⊆ Q j` the bush in it, `p` the universal covering of the disk without the holes, `p 0 = 0`.

* `Lp Y Q p j`: **the lift of the petal** `Q j ∖ Y j` through `0`: the points over `Q j` that can be reached from `0` in `p⁻¹(W ∖ Y j)`, for every simply connected `W ⊇ Q j` that meets no other hole;
* `lp_closed`: it is closed in the disk; `lp_turn`: invariant under the turn of the strip `l` of `CL j`; `lp_uniq`: its points over one point are one orbit of the turn; `lp_surj`: it is onto `Q j ∖ Y j`. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-- the component of `p⁻¹(W ∖ Y)` around `u` -/
def Cp (p : ℂ → ℂ) (Y W : Set ℂ) (u : ℂ) : Set ℂ := connectedComponentIn (ball 0 1 ∩ p ⁻¹' (W \ Y)) u

section
variable {Y W Ω : Set ℂ} {p M Λ : ℂ → ℂ} {m : ℝ} {u₀ z₀ : ℂ}

/-- it is the image of the lifted strip -/
lemma cv_cp (C : Cv p Y W u₀ m M Λ z₀) (hp : Univ Ω p) (hW : IsOpen (W \ Y)) : Λ '' S m = Cp p Y W u₀ := by
  have hu : u₀ ∈ ball (0 : ℂ) 1 ∩ p ⁻¹' (W \ Y) := by
    rw [← C.base]; exact ⟨mem_ball1.2 (C.lt _ C.mem), by rw [mem_preimage, C.eq _ C.mem]; exact C.ac.maps C.mem⟩
  refine Subset.antisymm ?_ ?_
  · refine ((convex_S m).isPreconnected.image Λ C.cont).subset_connectedComponentIn ⟨z₀, C.mem, C.base⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_ball1.2 (C.lt z hz), by rw [mem_preimage, C.eq z hz]; exact C.ac.maps hz⟩
  · exact C.sub hp hW isPreconnected_connectedComponentIn (fun x hx => mem_ball1.1 (connectedComponentIn_subset _ _ hx).1) (fun x hx => (connectedComponentIn_subset _ _ hx).2)
      ⟨u₀, mem_connectedComponentIn hu, z₀, C.mem, C.base⟩

lemma cp_open (hp : Univ Ω p) (hW : IsOpen (W \ Y)) : IsOpen (Cp p Y W u₀) :=
  (hp.diff.continuousOn.isOpen_inter_preimage isOpen_ball hW).connectedComponentIn

end

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ}

/-- **the lifted petal through `0`** -/
def Lp (Y Q : ZMod q → Set ℂ) (p : ℂ → ℂ) (j : ZMod q) : Set ℂ := {x | ‖x‖ < 1 ∧ p x ∈ Q j ∧ ∀ W, Nd W → Q j ⊆ W → W ⊆ Uo Y j → x ∈ Cp p (Y j) W 0}

variable (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e) (T : Ptl X Y v k ι Q)
include H

lemma wy_open {j : ZMod q} {W : Set ℂ} (hW : Nd W) : IsOpen (W \ Y j) := hW.opn.sdiff (H.bd.ycont j).cpt.isClosed

include T

/-- a strip of `CL j` is reached in every neighbourhood -/
lemma cl_can {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j) : Can p (P j) (h j) (Y j) W 0 l := by
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  obtain ⟨l', hl'⟩ := exists_can H.bd.univ hW (H.bd.ycont j) ((T.hole j).trans h1) (acP H j) (dis j) C (H.bd.af_in hER j)
  obtain ⟨n, hn⟩ := cl_shift H T hl ⟨W, hW, h1, h2, hl'⟩
  obtain ⟨-, A, a1, a2, a3, a4, a5⟩ := hl'
  refine ⟨hl.lf, A, a1, a2, a3, a4, fun ε hε => ?_⟩
  obtain ⟨z, z1, z2, z3⟩ := a5 ε hε
  exact ⟨z + n, add_int_S z1 n, by simpa using z2, by rwa [← hn z z1]⟩

lemma lp_zero (j : ZMod q) : (0 : ℂ) ∈ Lp Y Q p j := by
  refine ⟨by simp, by rw [H.base]; exact T.zero j, fun W hW h1 h2 => mem_connectedComponentIn ⟨by simp, ?_⟩⟩
  rw [mem_preimage, H.base]; exact ⟨h1 (T.zero j), zero_mem H j⟩

/-- **closed in the disk** -/
lemma lp_closed {j : ZMod q} {x : ℂ} (hx : x ∈ closure (Lp Y Q p j)) (h1 : ‖x‖ < 1) : x ∈ Lp Y Q p j := by
  have hc : ContinuousAt p x := H.bd.univ.diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball1.2 h1))
  have hQ : p x ∈ Q j := (T.cont j).cpt.isClosed.closure_subset_iff.2 (by rintro _ ⟨y, hy, rfl⟩; exact hy.2.1) (hc.continuousWithinAt.mem_closure_image hx)
  refine ⟨h1, hQ, fun W hW h2 h3 => ?_⟩
  have hO := H.bd.univ.diff.continuousOn.isOpen_inter_preimage isOpen_ball (wy_open H (j := j) hW)
  have hxO : x ∈ ball (0 : ℂ) 1 ∩ p ⁻¹' (W \ Y j) := ⟨mem_ball1.2 h1, h2 hQ, H.p_ne h1 j⟩
  obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hx _ (hO.connectedComponentIn (x := x)) (mem_connectedComponentIn hxO)
  have y3 := y2.2.2 W hW h2 h3
  have e1 := connectedComponentIn_eq y1
  have e2 := connectedComponentIn_eq y3
  change x ∈ connectedComponentIn _ 0
  rw [e2, ← e1]; exact mem_connectedComponentIn hxO

/-- the turns of the strip `l` and of the covering of `W ∖ Y j` agree -/
lemma cv_turn {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j) {m : ℝ} {M Λ : ℂ → ℂ} {z₀ : ℂ} (C : Cv p (Y j) W 0 m M Λ z₀) {ζ w : ℂ} (hζ : ζ ∈ S (h j)) (hw : w ∈ S m)
    (e : l ζ = Λ w) (n : ℤ) : l (ζ + n) = Λ (w + n) := by
  have hc := cl_can H T hl hW h1 h2
  have fwd : ∀ n : ℕ, ∀ {ζ w : ℂ}, ζ ∈ S (h j) → w ∈ S m → l ζ = Λ w → l (ζ + n) = Λ (w + n) := fun n => by
    induction n with
    | zero => intro ζ w _ _ h5; simpa using h5
    | succ n ih =>
      intro ζ w h3 h4 h5
      have := can_next H.bd.univ hW (H.bd.ycont j) ((T.hole j).trans h1) (acP H j) (dis j) (H.bd.hole_nhd hER j) C hc (by simpa using add_int_S h3 (n : ℤ)) (by simpa using add_int_S h4 (n : ℤ)) (ih h3 h4 h5)
      push_cast; rw [← add_assoc, ← add_assoc, this]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using fwd n hζ hw e
  · have hw' := add_int_S hw (-(n : ℤ))
    obtain ⟨ζ', z1, z2⟩ : Λ (w + (-(n : ℤ) : ℤ)) ∈ l '' S (h j) := by rw [hl.lf.1.2.2]; exact mem_ball1.2 (C.lt _ hw')
    have h3 := fwd n z1 hw' z2
    have e1 : w + ((-(n : ℤ) : ℤ) : ℂ) + (n : ℂ) = w := by push_cast; ring
    rw [e1, ← e] at h3
    have h4 := hl.lf.1.2.1 (by simpa using add_int_S z1 (n : ℤ)) hζ h3
    rw [← z2, ← h4]; congr 1; push_cast; ring

/-- **the lifted petal is invariant under the turn** -/
lemma lp_turn {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {ζ : ℂ} (hζ : ζ ∈ S (h j)) (hx : l ζ ∈ Lp Y Q p j) (n : ℤ) : l (ζ + n) ∈ Lp Y Q p j := by
  have hS := add_int_S hζ n
  have hper : P j (ζ + n) = P j ζ := (H.bd.af_in hER j).per hζ n
  refine ⟨hl.lf.1.lt hS, by rw [hl.lf.2 _ hS, hper, ← hl.lf.2 _ hζ]; exact hx.2.1, fun W hW h1 h2 => ?_⟩
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  have hx' := hx.2.2 W hW h1 h2
  rw [← cv_cp C H.bd.univ (wy_open H hW)] at hx' ⊢
  obtain ⟨w, w1, w2⟩ := hx'
  exact ⟨w + n, add_int_S w1 n, (cv_turn H T hl hW h1 h2 C hζ w1 w2.symm n).symm⟩

/-- **two points of the lifted petal over one point differ by a turn** -/
lemma lp_uniq {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {ζ ζ' : ℂ} (hζ : ζ ∈ S (h j)) (hζ' : ζ' ∈ S (h j)) (hx : l ζ ∈ Lp Y Q p j) (hx' : l ζ' ∈ Lp Y Q p j) (he : p (l ζ) = p (l ζ')) : ∃ n : ℤ, ζ' = ζ + n := by
  obtain ⟨W, hW, h1, h2, -⟩ := id hl
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  have k1 := hx.2.2 W hW h1 h2
  have k2 := hx'.2.2 W hW h1 h2
  rw [← cv_cp C H.bd.univ (wy_open H hW)] at k1 k2
  obtain ⟨w, w1, w2⟩ := k1
  obtain ⟨w', w1', w2'⟩ := k2
  obtain ⟨n, hn⟩ := C.inj w w1 w' w1' (by rw [← C.eq w w1, ← C.eq w' w1', w2, w2', he])
  refine ⟨n, hl.lf.1.2.1 hζ' (add_int_S hζ n) ?_⟩
  rw [cv_turn H T hl hW h1 h2 C hζ w1 w2.symm n, ← hn, w2']

/-- **every point of `Q j ∖ Y j` has a lift in it** -/
lemma lp_surj {j : ZMod q} {x : ℂ} (hx : x ∈ Q j) (hY : x ∉ Y j) : ∃ u ∈ Lp Y Q p j, p u = x := by
  obtain ⟨l, hl⟩ := exists_cl H T j
  obtain ⟨W, hW, h1, h2, -⟩ := id hl
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  obtain ⟨w, w1, w2⟩ := C.ac.surj x ⟨h1 hx, hY⟩
  refine ⟨Λ w, ⟨C.lt w w1, by rw [C.eq w w1, w2]; exact hx, fun W' hW' h1' h2' => ?_⟩, by rw [C.eq w w1, w2]⟩
  -- a smaller neighbourhood, in both
  obtain ⟨V, v1, v2, v3⟩ := exists_nd (T.cont j) (hW.opn.inter hW'.opn) (subset_inter h1 h1')
  have v4 : V ⊆ Uo Y j := (v3.trans inter_subset_left).trans h2
  obtain ⟨m', M', Λ', z₀', C'⟩ := exists_cv' H T v1 v2 v4
  obtain ⟨w', w1', w2'⟩ := C'.ac.surj x ⟨v2 hx, hY⟩
  have mono : ∀ {W₁ : Set ℂ}, V ⊆ W₁ → Cp p (Y j) V 0 ⊆ Cp p (Y j) W₁ 0 := fun h3 => connectedComponentIn_mono _ (inter_subset_inter_right _ (preimage_mono (sdiff_subset_sdiff_left h3)))
  have k1 : Λ' w' ∈ Cp p (Y j) V 0 := by rw [← cv_cp C' H.bd.univ (wy_open H v1)]; exact mem_image_of_mem _ w1'
  have k2 := mono (v3.trans inter_subset_left) k1
  rw [← cv_cp C H.bd.univ (wy_open H hW)] at k2
  obtain ⟨w₂, a1, a2⟩ := k2
  obtain ⟨n, hn⟩ := C.inj w₂ a1 w w1 (by rw [← C.eq _ a1, a2, C'.eq _ w1', w2', w2])
  obtain ⟨ζ, z1, z2⟩ : Λ' w' ∈ l '' S (h j) := by rw [hl.lf.1.2.2]; exact mem_ball1.2 (C'.lt _ w1')
  have e1 := cv_turn H T hl hW h1 h2 C z1 a1 (z2.trans a2.symm) n
  have e2 := cv_turn H T hl v1 v2 v4 C' z1 w1' z2 n
  refine mono (v3.trans inter_subset_right) ?_
  rw [hn, ← e1, e2, ← cv_cp C' H.bd.univ (wy_open H v1)]
  exact mem_image_of_mem _ (add_int_S w1' n)

/-- the lift of `G` maps the components to each other -/
lemma cp_step {j : ZMod q} {G : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) {W W₁ : Set ℂ} (w1 : Nd W₁) (w2 : Q (j + 1) ⊆ W₁) (w3 : W₁ ⊆ Uo Y (j + 1)) (w4 : MapsTo G (Cp p (Y (j + 1)) W₁ 0) (p ⁻¹' W)) :
    MapsTo G (Cp p (Y (j + 1)) W₁ 0) (Cp p (Y j) W 0) := by
  have hs : Cp p (Y (j + 1)) W₁ 0 ⊆ ball 0 1 := fun y hy => (connectedComponentIn_subset _ _ hy).1
  have h0 := (lp_zero H T (j + 1)).2.2 W₁ w1 w2 w3
  refine mapsTo_iff_image_subset.2 ((isPreconnected_connectedComponentIn.image G (g1.1.continuousOn.mono hs)).subset_connectedComponentIn (F := ball 0 1 ∩ p ⁻¹' (W \ Y j)) ⟨0, h0, g0⟩ ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨g1.2 (hs hy), w4 hy, H.p_ne (g1.lt (mem_ball1.1 (hs hy))) j⟩

/-! ## The step -/

/-- a neighbourhood of `Q (k + 1)` all of whose preimages go to `W₂` -/
lemma nbhd_k {W₂ : Set ℂ} (w1 : Nd W₂) (w2 : Q k ⊆ W₂) : ∃ W₁, Nd W₁ ∧ Q (k + 1) ⊆ W₁ ∧ W₁ ⊆ Uo Y (k + 1) ∧ ∀ w ∈ W₁, ∀ x, ‖x‖ < 1 → gg v x = w → ι x ∈ W₂ := by
  have hv := H.v_lt
  have hv' : ‖-v‖ < 1 := by rwa [norm_neg]
  -- the points all of whose preimages go to `W₂`
  set Z : Set ℂ := {x | ‖x‖ < 1 ∧ ι x ∉ W₂}
  have hO : IsOpen (Uo Y (k + 1) ∩ {w | ∀ x, ‖x‖ < 1 → gg v x = w → ι x ∈ W₂}) := by
    refine Metric.isOpen_iff.2 fun w hw => ?_
    by_contra! hno
    have hw1 := mem_ball1.1 hw.1.1
    choose u u1 u2 using fun n : ℕ => not_subset.1 (hno (1 / (n + 1)) (by positivity))
    have ut : Tendsto u atTop (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (u1 n)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    have ev : ∀ᶠ n in atTop, ∃ x, ‖x‖ < 1 ∧ gg v x = u n ∧ ι x ∉ W₂ := by
      filter_upwards [ut.eventually ((uo_open H (k + 1)).mem_nhds hw.1)] with n hn
      by_contra! h; exact u2 n ⟨hn, fun x hx e => h x hx e⟩
    have sq : ∀ {x w : ℂ}, ‖x‖ < 1 → gg v x = w → x ^ 2 = mob (-v) w := fun hx e => by rw [← e, gg, mob_mob_neg hv (Wd.sq_lt hx)]
    have mc : Tendsto (fun n => mob (-v) (u n)) atTop (𝓝 (mob (-v) w)) := ((differentiableOn_mob hv').continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball1.2 hw1))).tendsto.comp ut
    choose! x x1 x2 x3 using fun n (h : ∃ x, ‖x‖ < 1 ∧ gg v x = u n ∧ ι x ∉ W₂) => h
    obtain ⟨y, -, φ, φ1, φ2⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq' (x := x) (ev.mono fun n hn => by simpa using (x1 n hn).le).frequently
    have evφ := φ1.tendsto_atTop.eventually ev
    have y2 : y ^ 2 = mob (-v) w := tendsto_nhds_unique (φ2.pow 2) ((mc.comp φ1.tendsto_atTop).congr' (evφ.mono fun n hn => (sq (x1 _ hn) (x2 _ hn)).symm))
    have y1 : ‖y‖ < 1 := by
      have := norm_mob_lt hv' hw1; rw [← y2, norm_pow] at this
      by_contra! h; exact absurd this (not_lt.2 (one_le_pow₀ h))
    have y3 : gg v y = w := by rw [gg, y2]; exact mob_neg_mob hv hw1
    have := φ2.eventually ((H.ι_holo.continuousOn.isOpen_inter_preimage isOpen_ball w1.opn).mem_nhds ⟨mem_ball1.2 y1, hw.2 y y1 y3⟩)
    obtain ⟨n, n1, n2⟩ := (this.and evφ).exists
    exact x3 _ n2 n1.2
  obtain ⟨W₁, v1, v2, v3⟩ := exists_nd (T.cont (k + 1)) hO fun w hw => ⟨q_uo H T _ hw, fun x hx e => w2 (T.crit x hx (e ▸ hw))⟩
  exact ⟨W₁, v1, v2, v3.trans inter_subset_left, fun w hw => (v3 hw).2⟩

/-- **the branch of the root** near a petal that does not contain the critical value -/
lemma branch_ne {j : ZMod q} (hj : j ≠ k) : ∃ (s : ℂ → ℂ) (W₀ : Set ℂ), Nd W₀ ∧ Q (j + 1) ⊆ W₀ ∧ W₀ ⊆ Uo Y (j + 1) ∧ ContinuousOn s W₀ ∧ (∀ w ∈ W₀, ‖s w‖ < 1 ∧ s w ≠ 0 ∧ gg v (s w) = w) ∧ s 0 = a ∧ ∀ x ∈ Yt ι (Q j), s (gg v x) = x := by
  have hv := H.v_lt
  have hv' : ‖-v‖ < 1 := by rwa [norm_neg]
  have hv0 : v ≠ 0 := fun h0 => zero_mem H (k + 1) (h0 ▸ H.crit)
  have hvQ : v ∉ Q (j + 1) := fun h => hv0 (T.meet (k + 1) (j + 1) (fun e => hj (add_right_cancel e).symm) ⟨T.hole _ H.crit, h⟩)
  -- the branch `s` of the square root
  obtain ⟨W₀, o1, o2, o3⟩ := exists_nd (T.cont (j + 1)) ((uo_open H (j + 1)).sdiff (isClosed_singleton (x := v))) fun w hw => ⟨q_uo H T _ hw, fun h => hvQ (h ▸ hw)⟩
  have b0 : ∀ w ∈ W₀, ‖w‖ < 1 := fun w hw => mem_ball1.1 (o3 hw).1.1
  obtain ⟨J, j1, j2⟩ := o1.exists_log (g := mob (-v)) ((differentiableOn_mob hv').continuousOn.mono fun w hw => mem_ball1.2 (b0 w hw)) fun w hw h0 => (o3 hw).2 (by
    have := congrArg (mob v) h0; rw [mob_neg_mob hv (b0 w hw), mob_zero] at this; exact this)
  obtain ⟨σ, hσ, s0⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ σ * exp (J 0 / 2) = a := by
    have h4 : (exp (J 0 / 2)) ^ 2 = a ^ 2 := by rw [exp_half, H.a_sq, j2 0 (o2 (T.zero _))]; simp [mob]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h | h
    · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [h]; ring⟩
  set s : ℂ → ℂ := fun w => σ * exp (J w / 2) with hs
  have sc : ContinuousOn s W₀ := continuousOn_const.mul (continuous_exp.comp_continuousOn (j1.div_const 2))
  have sq : ∀ w ∈ W₀, s w ^ 2 = mob (-v) w := fun w hw => by simp only [hs, mul_pow, hσ, one_mul, exp_half, j2 w hw]
  have sn : ∀ w ∈ W₀, s w ≠ 0 := fun w hw h0 => by have := sq w hw; rw [h0, ← j2 w hw] at this; exact exp_ne_zero _ (by rw [← this]; norm_num)
  have sl : ∀ w ∈ W₀, ‖s w‖ < 1 := fun w hw => by
    have := norm_mob_lt hv' (b0 w hw); rw [← sq w hw, norm_pow] at this
    by_contra! h; exact absurd this (not_lt.2 (one_le_pow₀ h))
  have sg : ∀ w ∈ W₀, gg v (s w) = w := fun w hw => by rw [gg, sq w hw]; exact mob_neg_mob hv (b0 w hw)
  -- on the petal it is the inverse of `gg v`
  have ιN := H.ι_holo.mono H.N_sub
  have hψ := inv_holo ιN H.ι_inj H.N_open
  have hT : IsPreconnected (Yt ι (Q j)) := by
    have hQN : Q j ⊆ ι '' (Xt v X ∪ e '' S (1 / K)) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := H.ι_img (T.sub j hy); exact ⟨x, .inl (H.pre_sub (mem_ball1.1 hx) (T.sub j hy)), rfl⟩
    have e1 : Function.invFunOn ι (Xt v X ∪ e '' S (1 / K)) '' Q j = Yt ι (Q j) := by
      refine Subset.antisymm ?_ fun x hx => ⟨ι x, hx.2, H.inv_eq (.inl (H.pre_sub hx.1 (T.sub j hx.2)))⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := H.ι_img (T.sub j hy)
      rw [H.inv_eq (.inl (H.pre_sub (mem_ball1.1 hx) (T.sub j hy)))]
      exact ⟨mem_ball1.1 hx, hy⟩
    rw [← e1]
    exact (T.cont j).conn.isPreconnected.image _ (hψ.continuousOn.mono hQN)
  have ssg : ∀ x ∈ Yt ι (Q j), s (gg v x) = x := by
    have gm : ∀ x ∈ Yt ι (Q j), gg v x ∈ W₀ := fun x hx => o2 (T.step j ▸ mem_image_of_mem _ hx)
    have haT : a ∈ Yt ι (Q j) := ⟨H.a_lt, by rw [H.a_zero]; exact T.zero j⟩
    exact lift_eq hT (q := fun x : ℂ => x ^ 2) (f := fun x => s (gg v x)) (g := id) (sc.comp (H.gg_holo.continuousOn.mono fun x hx => mem_ball1.2 hx.1) gm) continuousOn_id (fun x hx => Bus.sq_near (sn _ (gm x hx)))
      (fun x hx => by change s (gg v x) ^ 2 = x ^ 2; rw [sq _ (gm x hx), gg, mob_mob_neg hv (Wd.sq_lt hx.1)]) haT (by simp only [H.gg_a, id]; exact s0)
  exact ⟨s, W₀, o1, o2, o3.trans sdiff_subset, sc, fun w hw => ⟨sl w hw, sn w hw, sg w hw⟩, s0, ssg⟩

lemma nbhd_ne {j : ZMod q} {s : ℂ → ℂ} {W₀ : Set ℂ} (o1 : Nd W₀) (o2 : Q (j + 1) ⊆ W₀) (sc : ContinuousOn s W₀) (s1 : ∀ w ∈ W₀, ‖s w‖ < 1 ∧ s w ≠ 0 ∧ gg v (s w) = w) (s3 : ∀ x ∈ Yt ι (Q j), s (gg v x) = x)
    {W₂ : Set ℂ} (w1 : Nd W₂) (w2 : Q j ⊆ W₂) : ∃ W₁, Nd W₁ ∧ Q (j + 1) ⊆ W₁ ∧ W₁ ⊆ W₀ ∧ ∀ w ∈ W₁, ι (s w) ∈ W₂ := by
  have W1o : IsOpen (W₀ ∩ (fun w => ι (s w)) ⁻¹' W₂) := (H.ι_holo.continuousOn.comp sc fun w hw => mem_ball1.2 (s1 w hw).1).isOpen_inter_preimage o1.opn w1.opn
  obtain ⟨W₁, v1, v2, v3⟩ := exists_nd (T.cont (j + 1)) W1o fun w hw => ⟨o2 hw, by
    rw [← T.step j] at hw; obtain ⟨x, hx, rfl⟩ := hw
    show ι (s (gg v x)) ∈ W₂
    rw [s3 x hx]; exact w2 hx.2⟩
  exact ⟨W₁, v1, v2, v3.trans inter_subset_left, fun w hw => (v3 hw).2⟩

/-- over a neighbourhood of the petal, `pr` is the branch `s` -/
lemma pr_branch {j : ZMod q} {s : ℂ → ℂ} {W₀ W₁ : Set ℂ} (sc : ContinuousOn s W₀) (s1 : ∀ w ∈ W₀, ‖s w‖ < 1 ∧ s w ≠ 0 ∧ gg v (s w) = w) (s0 : s 0 = a) (v1 : Nd W₁) (v2 : Q (j + 1) ⊆ W₁) (v3 : W₁ ⊆ W₀) (v4 : W₁ ⊆ Uo Y (j + 1))
    {pr : ℂ → ℂ} (h1 : Self pr) (h2 : pr 0 = a) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) : ∀ x ∈ Cp p (Y (j + 1)) W₁ 0, pr x = s (p x) := by
  have hs : ∀ y ∈ Cp p (Y (j + 1)) W₁ 0, y ∈ ball (0 : ℂ) 1 ∧ p y ∈ W₀ := fun y hy => ⟨(connectedComponentIn_subset _ _ hy).1, v3 (connectedComponentIn_subset _ _ hy).2.1⟩
  have h0 := (lp_zero H T (j + 1)).2.2 W₁ v1 v2 v4
  refine lift_eq isPreconnected_connectedComponentIn (q := fun x : ℂ => x ^ 2) (h1.1.continuousOn.mono fun y hy => (hs y hy).1) (sc.comp (H.bd.univ.diff.continuousOn.mono fun y hy => (hs y hy).1) fun y hy => (hs y hy).2) (fun y hy => ?_) (fun y hy => ?_) h0 (by rw [h2, H.base, s0])
  · exact Bus.sq_near fun e => (s1 _ (hs y hy).2).2.1 (by
      have h4 := h3 y (mem_ball1.1 (hs y hy).1)
      have h5 := (s1 _ (hs y hy).2).2.2
      rw [← h5] at h4
      rcases Wd.gg_eq H (h1.lt (mem_ball1.1 (hs y hy).1)) (s1 _ (hs y hy).2).1 (h4.trans (by rw [h5])) with e1 | e1
      · rw [← e1, e]
      · rw [e] at e1; exact neg_eq_zero.1 e1.symm)
  · have h5 := s1 _ (hs y hy).2
    show pr y ^ 2 = s (p y) ^ 2
    rcases Wd.gg_eq H (h1.lt (mem_ball1.1 (hs y hy).1)) h5.1 ((h3 y (mem_ball1.1 (hs y hy).1)).trans h5.2.2.symm) with e1 | e1
    · rw [e1]
    · rw [e1, neg_sq]

/-- **`G` maps small components for `j + 1` into the component for `j`** -/
theorem cp_map {G pr : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) (h1 : Self pr) (h2 : pr 0 = a) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) (j : ZMod q) {W : Set ℂ} (hW : Nd W) (w2 : Q j ⊆ W) :
    ∃ W₁, Nd W₁ ∧ Q (j + 1) ⊆ W₁ ∧ W₁ ⊆ Uo Y (j + 1) ∧ MapsTo G (Cp p (Y (j + 1)) W₁ 0) (Cp p (Y j) W 0) := by
  have hc : ∀ {W : Set ℂ} {y : ℂ}, y ∈ Cp p (Y (j + 1)) W 0 → ‖y‖ < 1 ∧ p y ∈ W := fun hy => ⟨mem_ball1.1 (connectedComponentIn_subset _ _ hy).1, (connectedComponentIn_subset _ _ hy).2.1⟩
  by_cases hj : j = k
  · subst hj
    obtain ⟨W₁, v1, v2, v3, v4⟩ := nbhd_k H T hW w2
    refine ⟨W₁, v1, v2, v3, cp_step H T g1 g0 v1 v2 v3 fun y hy => ?_⟩
    obtain ⟨y1, y2⟩ := hc hy
    rw [mem_preimage, (h3 y y1).2]; exact v4 _ y2 _ (h1.lt y1) (h3 y y1).1
  · obtain ⟨s, W₀, o1, o2, o3, sc, s1, s0, s3⟩ := branch_ne H T hj
    obtain ⟨W₁, v1, v2, v3, v4⟩ := nbhd_ne H T o1 o2 sc s1 s3 hW w2
    refine ⟨W₁, v1, v2, v3.trans o3, cp_step H T g1 g0 v1 v2 (v3.trans o3) fun y hy => ?_⟩
    obtain ⟨y1, y2⟩ := hc hy
    rw [mem_preimage, (h3 y y1).2, pr_branch H T sc s1 s0 v1 v2 v3 (v3.trans o3) h1 h2 (fun u hu => (h3 u hu).1) y hy]; exact v4 _ y2

/-- `pr` maps the lifted petal `j + 1`, `j ≠ k`, into the preimage of the petal `j` -/
theorem lp_pr {pr : ℂ → ℂ} (h1 : Self pr) (h2 : pr 0 = a) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u) (j : ZMod q) {x : ℂ} (hx : x ∈ Lp Y Q p (j + 1)) : pr x ∈ Yt ι (Q j) := by
  by_cases hj : j = k
  · subst hj
    exact ⟨h1.lt hx.1, T.crit _ (h1.lt hx.1) (by rw [h3 x hx.1]; exact hx.2.1)⟩
  · obtain ⟨s, W₀, o1, o2, o3, sc, s1, s0, s3⟩ := branch_ne H T hj
    rw [pr_branch H T sc s1 s0 o1 o2 subset_rfl o3 h1 h2 h3 x (hx.2.2 W₀ o1 o2 o3)]
    have := hx.2.1
    rw [← T.step j] at this
    obtain ⟨ξ, x1, x2⟩ := this
    rwa [← x2, s3 ξ x1]

/-- **`G` maps the lifted petal `j + 1` into the lifted petal `j`** -/
theorem lp_map {G pr : ℂ → ℂ} (g1 : Self G) (g0 : G 0 = 0) (h1 : Self pr) (h2 : pr 0 = a) (h3 : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)) (j : ZMod q) {x : ℂ} (hx : x ∈ Lp Y Q p (j + 1)) : G x ∈ Lp Y Q p j := by
  refine ⟨g1.lt hx.1, by rw [(h3 x hx.1).2]; exact (lp_pr H T h1 h2 (fun u hu => (h3 u hu).1) j hx).2, fun W hW w1 _ => ?_⟩
  obtain ⟨W₁, v1, v2, v3, v4⟩ := cp_map H T g1 g0 h1 h2 h3 j hW w1
  exact v4 (hx.2.2 W₁ v1 v2 v3)

end
end MLC.Mx

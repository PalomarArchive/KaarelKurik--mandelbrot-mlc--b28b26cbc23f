module

public import MLC.MxN

@[expose] public section

/-! # The recursion

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.2.

* `Sy C θ κ δ …`: a bush in petals with the strips `l j` through `0`, the lift `G` of the inverse branch, and all the uniform estimates;
* `Sy.up`: a point of a lifted petal that is not near the line is the image of a point of the next one;
* `Sy.step`: the half-planes that contain the points of a backward orbit are mapped to each other, by deck maps that commute with `G`. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-- the data, with uniform estimates -/
structure Sy (C θ κ δ : ℝ) {q : ℕ} [NeZero q] (K : ℝ) (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ)
    (pr G : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) : Prop where
  wd : Wd K X Y h P h₀ P₀ p hX R v a k ι e
  pt : Ptl X Y v k ι Q
  cl : ∀ j, CL Y Q h P p j (l j)
  g1 : Self G
  g0 : G 0 = 0
  p1 : Self pr
  p0 : pr 0 = a
  eq : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u ∧ p (G u) = ι (pr u)
  C1 : 1 ≤ C
  qC : (q : ℝ) ≤ C
  wide : ∀ j, π / h j ≤ C
  t0 : 0 ≤ θ
  t1 : θ < 1
  k0 : 0 < κ
  d0 : 0 < δ
  ctr : ∀ u ∈ Hull h P h₀ P₀ p, Ctr G θ u
  near : ∀ j, ∃ e ∈ line (l j) (h j), dd 0 e ≤ C
  foll : ∀ j, ∀ e ∈ line (l (j + 1)) (h (j + 1)), ∃ e' ∈ line (l j) (h j), dd (G e) e' ≤ C
  low : ∀ j, ∀ u ∈ l (j + 1) '' S (h (j + 1) / 2), G u ∈ l j '' S (h j / 2) ∨ ∃ y ∈ line (l j) (h j), dd (G u) y ≤ C
  bad : ∀ u ∈ Lp Y Q p k, (∃ x ∈ Yt ι (Y k), p u = ι (-x)) → u ∈ l k '' S (h k / 2) ∨ ∃ y ∈ line (l k) (h k), dd u y ≤ C
  out : ∀ l₀ ∈ Lfs p P₀ h₀, ∀ u ∈ l₀ '' S (h₀ / 2), p u ∈ X → ∃ y ∈ Hull h P h₀ P₀ p, dd u y ≤ C
  opp : ∀ j, j ≠ k → ∀ γ, Dc p γ → (∀ u, ‖u‖ < 1 → pr (γ u) = -pr u) → ∀ x ∈ l (j + 1) '' S (h (j + 1) / 2), ∀ y ∈ line (l (j + 1)) (h (j + 1)), dd (G (γ x)) (G (γ y)) ≤ C
  gain : ∀ x, ‖x‖ < 1 → 1 ≤ dd 0 x → dd 0 (G x) ≤ dd 0 x - κ
  strict : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → x ≠ y → dd (G x) (G y) < dd x y
  sep : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → p x = 0 → p y = 0 → dd x y < δ → x = y

namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l)
include H

lemma U : Univ (ball 0 1 \ ⋃ j, Y j) p := H.wd.bd.univ
lemma hh (j : ZMod q) : 0 < h j := (H.wd.bd.af_in hER j).h_pos
lemma lf (j : ZMod q) : l j ∈ Lfs p (P j) (h j) := (H.cl j).lf
lemma sb (j : ZMod q) : Sb (h j) (l j) := (H.lf j).1
lemma per (j : ZMod q) : ∀ z ∈ S (h j), P j (z + 1) = P j z := (H.wd.bd.af_in hER j).period
lemma tdc (j : ZMod q) (s : ℤ) : Dc p (tn (l j) (h j) s) := tn_dc (H.per j) (H.lf j) s
lemma eq' : ∀ u, ‖u‖ < 1 → gg v (pr u) = p u := fun u hu => (H.eq u hu).1
lemma lnlt {j : ZMod q} {u : ℂ} (hu : u ∈ line (l j) (h j)) : ‖u‖ < 1 := line_lt (H.hh j) (H.sb j) hu
lemma lwlt {j : ZMod q} {u : ℂ} (hu : u ∈ l j '' S (h j / 2)) : ‖u‖ < 1 := by obtain ⟨z, hz, rfl⟩ := hu; exact (H.sb j).lt (half_sub (H.hh j) hz)
lemma ftlt (j : ZMod q) (u : ℂ) : ‖ft (l j) (h j) u‖ < 1 := H.lnlt (ft_line (H.hh j) u)

/-- the lines are in the hull, also after deck maps -/
lemma hull_line {γ : ℂ → ℂ} (hγ : Dc p γ) {j : ZMod q} {y : ℂ} (hy : y ∈ line (l j) (h j)) : γ y ∈ Hull h P h₀ P₀ p := by
  have h1 : (fun z => γ (l j z)) ∈ Lfs p (allP P P₀ (some j)) (allh h h₀ (some j)) := by
    have hs := H.sb j
    have hm : MapsTo (l j) (S (h j)) (ball 0 1) := fun z hz => mem_ball1.2 (hs.lt hz)
    obtain ⟨γ', g1, g2, g3⟩ := dc_inv H.U hγ
    refine ⟨⟨hγ.1.1.comp hs.1 hm, fun z hz w hw e => hs.2.1 hz hw (by have := congrArg γ' e; simpa only [g2 _ (hs.lt hz), g2 _ (hs.lt hw)] using this), Subset.antisymm ?_ fun u hu => ?_⟩, fun z hz => by
      change p (γ (l j z)) = P j z; rw [hγ.2 _ (hs.lt hz), (H.lf j).2 z hz]⟩
    · rintro _ ⟨z, hz, rfl⟩; exact hγ.1.2 (hm hz)
    · have h2 := g1.1.2 hu; rw [← hs.2.2] at h2
      obtain ⟨z, hz, e⟩ := h2
      exact ⟨z, hz, by simp only [e]; exact g3 u (mem_ball1.1 hu)⟩
  refine H.wd.bd.line_hull hER h1 ?_
  obtain ⟨z, hz, rfl⟩ := hy
  exact ⟨z, hz, rfl⟩

lemma hull_line' {j : ZMod q} {y : ℂ} (hy : y ∈ line (l j) (h j)) : y ∈ Hull h P h₀ P₀ p := H.hull_line dc_id hy

/-- the contraction on the hull -/
lemma ctr_dd {x y : ℂ} (hx : x ∈ Hull h P h₀ P₀ p) (hy : y ∈ Hull h P h₀ P₀ p) : dd (G x) (G y) ≤ θ * dd x y :=
  lipConv H.g1 (hullConv H.hh (H.wd.bd.hpos none)) H.t0 H.ctr hx hy

lemma a_ne : a ≠ 0 := fun h0 => by
  have h1 := H.wd.a_zero; rw [h0] at h1
  exact H.wd.zero_Y (mem_iUnion.2 ⟨k, h1 ▸ H.wd.ι_crit⟩)

lemma pr_ne {u : ℂ} (hu : ‖u‖ < 1) : pr u ≠ 0 := fun h0 => by
  have h1 := H.eq' u hu; rw [h0, Wd.gg_zero] at h1
  exact H.wd.p_ne hu (k + 1) (h1 ▸ H.wd.crit)

/-- a deck map keeps or changes the sign of `pr` -/
lemma sgn {γ : ℂ → ℂ} (hγ : Dc p γ) : (∀ u, ‖u‖ < 1 → pr (γ u) = pr u) ∨ ∀ u, ‖u‖ < 1 → pr (γ u) = -pr u := by
  have h1 := root_eq (convex_ball (0 : ℂ) 1).isPreconnected (f := fun u => pr (γ u)) (g := pr) (H.p1.comp hγ.1).1.continuousOn H.p1.1.continuousOn (fun u hu => H.pr_ne (hγ.lt (mem_ball1.1 hu))) fun u hu => by
    have hu := mem_ball1.1 hu
    rcases H.wd.gg_eq (H.p1.lt (hγ.lt hu)) (H.p1.lt hu) (by rw [H.eq' _ (hγ.lt hu), H.eq' u hu, hγ.2 u hu]) with e | e
    · rw [e]
    · rw [e, neg_sq]
  rcases h1 with h1 | h1
  · exact .inl fun u hu => h1 u (mem_ball1.2 hu)
  · exact .inr fun u hu => h1 u (mem_ball1.2 hu)

/-- a deck map that keeps the sign has an image under `G` -/
lemma push {γ : ℂ → ℂ} (hγ : Dc p γ) (hs : ∀ u, ‖u‖ < 1 → pr (γ u) = pr u) : ∃ γ', Dc p γ' ∧ ∀ u, ‖u‖ < 1 → G (γ u) = γ' (G u) := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have k1 : ∀ u, ‖u‖ < 1 → p (G (γ u)) = p (G u) := fun u hu => by rw [(H.eq _ (hγ.lt hu)).2, hs u hu, (H.eq u hu).2]
  obtain ⟨γ', g1, g2⟩ := dc_ex H.U (H.g1.lt h0) (H.g1.lt (hγ.lt h0)) (k1 0 h0)
  exact ⟨γ', g1, lft_eq H.U (H.g1.comp hγ.1) (g1.1.comp H.g1) (fun u hu => by rw [k1 u hu, g1.2 _ (H.g1.lt hu)]) h0 g2.symm⟩

/-- the image determines the deck map -/
lemma push_uniq {γ γ' γ'' : ℂ → ℂ} (h1 : Dc p γ') (h2 : Dc p γ'') (k1 : ∀ u, ‖u‖ < 1 → G (γ u) = γ' (G u)) (k2 : ∀ u, ‖u‖ < 1 → G (γ u) = γ'' (G u)) : ∀ u, ‖u‖ < 1 → γ' u = γ'' u := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  exact dc_eq H.U h1 h2 (H.g1.lt h0) (by rw [← k1 0 h0, ← k2 0 h0])

/-- the sign is kept, if `G` commutes -/
lemma sgn_of {γ γ' : ℂ → ℂ} (h1 : Dc p γ) (h2 : Dc p γ') (k1 : ∀ u, ‖u‖ < 1 → G (γ u) = γ' (G u)) : ∀ u, ‖u‖ < 1 → pr (γ u) = pr u := by
  refine (H.sgn h1).resolve_right fun h3 => ?_
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h4 : ι (-a) = ι a := by
    rw [← H.p0, ← h3 0 h0, ← (H.eq _ (h1.lt h0)).2, ← (H.eq _ h0).2, k1 0 h0, h2.2 _ (H.g1.lt h0)]
  have h5 := H.wd.inj_X (x := a) (y := -a) H.wd.a_lt (by rw [norm_neg]; exact H.wd.a_lt) (by rw [H.wd.a_zero]; exact H.wd.zero) h4.symm
  exact H.a_ne (self_eq_neg.1 h5)

/-- the degree of `G` on the strip `j + 1` -/
def dg (j k : ZMod q) : ℤ := if j = k then 2 else 1

/-- `G` commutes with the turns -/
lemma tn_G (j : ZMod q) (s : ℤ) {u : ℂ} (hu : ‖u‖ < 1) : G (tn (l (j + 1)) (h (j + 1)) (dg j k * s) u) = tn (l j) (h j) s (G u) := by
  have hf := cyc_foll H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq j (H.cl (j + 1)) (H.cl j)
  have one : ∀ u, ‖u‖ < 1 → G (tn (l (j + 1)) (h (j + 1)) (dg j k) u) = tn (l j) (h j) 1 (G u) := fun u hu => by
    obtain ⟨c1, c2⟩ := co_mem (H.sb (j + 1)) hu
    obtain ⟨ζ, z1, z2, z3⟩ := hf _ c1
    rw [c2] at z2
    rw [← z2, tn_l (H.sb j) z1, Int.cast_one, z3, tn]; congr 3; unfold dg; split_ifs <;> simp
  induction s using Int.induction_on generalizing u with
  | zero => rw [mul_zero, tn_zero (H.sb _) hu, tn_zero (H.sb _) (H.g1.lt hu)]
  | succ n ih =>
    rw [mul_add, mul_one, ← tn_add (H.sb _) _ _ hu, ih ((H.tdc _ _).lt hu), one u hu, tn_add (H.sb _) _ _ (H.g1.lt hu)]
  | pred n ih =>
    have h1 := one (tn (l (j + 1)) (h (j + 1)) (dg j k * (-n - 1)) u) ((H.tdc _ _).lt hu)
    rw [tn_add (H.sb _) _ _ hu, show dg j k + dg j k * (-(n : ℤ) - 1) = dg j k * -(n : ℤ) by ring, ih hu] at h1
    have h2 := congrArg (tn (l j) (h j) (-1)) h1
    rw [tn_add (H.sb _) _ _ (H.g1.lt hu), tn_add (H.sb _) _ _ (H.g1.lt ((H.tdc _ _).lt hu)), show (-1 + 1 : ℤ) = 0 by norm_num, tn_zero (H.sb _) (H.g1.lt ((H.tdc _ _).lt hu))] at h2
    rw [← h2]; congr 1; ring

/-- the lifted petal is invariant under the turn -/
lemma lp_tn {j : ZMod q} (s : ℤ) {u : ℂ} (hu : u ∈ Lp Y Q p j) : tn (l j) (h j) s u ∈ Lp Y Q p j := by
  obtain ⟨c1, c2⟩ := co_mem (H.sb j) hu.1
  exact lp_turn H.wd H.pt (H.cl j) c1 (c2.symm ▸ hu) s

/-- points of the lifted petal over one point -/
lemma lp_tn_uniq {j : ZMod q} {u w : ℂ} (hu : u ∈ Lp Y Q p j) (hw : w ∈ Lp Y Q p j) (he : p u = p w) : ∃ s : ℤ, w = tn (l j) (h j) s u := by
  obtain ⟨c1, c2⟩ := co_mem (H.sb j) hu.1
  obtain ⟨c1', c2'⟩ := co_mem (H.sb j) hw.1
  obtain ⟨n, hn⟩ := lp_uniq H.wd H.pt (H.cl j) c1 c1' (c2.symm ▸ hu) (c2'.symm ▸ hw) (by rw [c2, c2', he])
  exact ⟨n, by rw [tn, ← hn, c2']⟩

/-- the sign of the turn -/
lemma pr_tn_k {u : ℂ} (hu : ‖u‖ < 1) : pr (tn (l (k + 1)) (h (k + 1)) 1 u) = -pr u := by
  obtain ⟨c1, c2⟩ := co_mem (H.sb (k + 1)) hu
  rw [tn, Int.cast_one, H.wd.pr_turn H.p1 H.eq' (H.lf (k + 1)) _ c1, c2]

/-- **the lift**: a point of the lifted petal that is not near the line has a preimage in the next one -/
theorem up {j : ZMod q} {x : ℂ} (hx : x ∈ Lp Y Q p j) (h1 : x ∉ l j '' S (h j / 2)) (h2 : ∀ y ∈ line (l j) (h j), C < dd x y) : ∃ y ∈ Lp Y Q p (j + 1), G y = x := by
  have hb : ∀ x' ∈ Yt ι (Y j), p x ≠ ι (-x') := fun x' hx' he => by
    by_cases hj : j = k
    · subst hj
      rcases H.bad x hx ⟨x', hx', he⟩ with h3 | ⟨y, y1, y2⟩
      · exact h1 h3
      · exact (h2 y y1).not_ge y2
    · obtain ⟨s, W₀, o1, o2, o3, sc, s1, s0, s3⟩ := branch_ne H.wd H.pt hj
      have hxQ : x' ∈ Yt ι (Q j) := ⟨hx'.1, H.pt.hole j hx'.2⟩
      have hxQ' : -x' ∈ Yt ι (Q j) := ⟨by rw [norm_neg]; exact hx'.1, he ▸ hx.2.1⟩
      have e1 := s3 _ hxQ'
      rw [Wd.gg_neg, s3 _ hxQ] at e1
      have e2 := (s1 _ (o2 (H.pt.step j ▸ mem_image_of_mem _ hxQ))).2.1
      rw [s3 _ hxQ] at e2
      exact e2 (self_eq_neg.1 e1)
  obtain ⟨ξ, x1, x2⟩ := H.wd.ι_img (H.pt.sub j hx.2.1)
  have x1 := mem_ball1.1 x1
  have hξ : ξ ∈ Yt ι (Q j) := ⟨x1, by rw [x2]; exact hx.2.1⟩
  have hy : gg v ξ ∈ Q (j + 1) := H.pt.step j ▸ mem_image_of_mem _ hξ
  have hyY : gg v ξ ∉ Y (j + 1) := fun h3 => by
    rw [← H.wd.step j] at h3
    obtain ⟨x', a1, a2⟩ := h3
    rcases H.wd.gg_eq a1.1 x1 a2 with e | e
    · exact H.wd.p_ne hx.1 j (by rw [← x2, ← e]; exact a1.2)
    · exact hb x' a1 (by rw [← x2, e, neg_neg])
  obtain ⟨u, u1, u2⟩ := lp_surj H.wd H.pt hy hyY
  -- the sign
  obtain ⟨w, w1, w2⟩ : ∃ w ∈ Lp Y Q p (j + 1), pr w = ξ := by
    rcases H.wd.gg_eq (H.p1.lt u1.1) x1 (by rw [H.eq' _ u1.1, u2]) with e | e
    · exact ⟨u, u1, e⟩
    · by_cases hj : j = k
      · subst hj; exact ⟨_, H.lp_tn 1 u1, by rw [H.pr_tn_k u1.1, e, neg_neg]⟩
      · obtain ⟨s, W₀, o1, o2, o3, sc, s1, s0, s3⟩ := branch_ne H.wd H.pt hj
        have e1 := s3 _ hξ
        rw [← u2, ← H.eq' _ u1.1, s3 _ (lp_pr H.wd H.pt H.p1 H.p0 H.eq' j u1)] at e1
        exact ⟨u, u1, e1⟩
  have w3 := lp_map H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq j w1
  obtain ⟨s, hs⟩ := H.lp_tn_uniq w3 hx (by rw [(H.eq _ w1.1).2, w2, x2])
  exact ⟨_, H.lp_tn (dg j k * s) w1, by rw [H.tn_G j s w1.1, hs]⟩

/-- the height grows at most by `C` -/
lemma dst_G {j : ZMod q} {u : ℂ} (hu : ‖u‖ < 1) : dd (G u) (ft (l j) (h j) (G u)) ≤ dd u (ft (l (j + 1)) (h (j + 1)) u) + C := by
  have hf := ft_line (l := l (j + 1)) (H.hh (j + 1)) u
  obtain ⟨e', e1, e2⟩ := H.foll j _ hf
  have h1 := ft_le (H.hh j) (H.sb j) (H.g1.lt hu) e1
  have h2 := dd_tri (H.g1.lt hu) (H.g1.lt (H.lnlt hf)) (H.lnlt e1)
  have h3 := H.g1.dd hu (H.lnlt hf)
  linarith

/-- the same in the hull -/
lemma dst_hull {j : ZMod q} {y : ℂ} (hy : y ∈ Hull h P h₀ P₀ p) : dd (G y) (ft (l j) (h j) (G y)) ≤ θ * dd y (ft (l (j + 1)) (h (j + 1)) y) + C := by
  have hf := ft_line (l := l (j + 1)) (H.hh (j + 1)) y
  obtain ⟨e', e1, e2⟩ := H.foll j _ hf
  have h1 := ft_le (H.hh j) (H.sb j) (H.g1.lt hy.1) e1
  have h2 := dd_tri (H.g1.lt hy.1) (H.g1.lt (H.lnlt hf)) (H.lnlt e1)
  have h3 := H.ctr_dd hy (H.hull_line' hf)
  linarith

/-- the height is bounded by `D` on the lifted petals -/
def Top (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (p : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) (D : ℝ) : Prop :=
  ∀ j, ∀ u ∈ Lp Y Q p j, u ∉ l j '' S (h j / 2) → dd u (ft (l j) (h j) u) ≤ D

/-- a backward orbit from an almost highest point -/
structure Orb (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (p G : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) (C D : ℝ) (N : ℕ) (i : ZMod q) (u : ℕ → ℂ) : Prop where
  mem : ∀ n ≤ N, u n ∈ Lp Y Q p (i + n)
  nl : ∀ n ≤ N, u n ∉ l (i + n) '' S (h (i + n) / 2)
  high : ∀ n ≤ N, D - 1 - C * n ≤ dd (u n) (ft (l (i + n)) (h (i + n)) (u n))
  step : ∀ n < N, G (u (n + 1)) = u n

theorem exists_orb {D : ℝ} {i : ZMod q} {u₀ : ℂ} (h1 : u₀ ∈ Lp Y Q p i) (h2 : u₀ ∉ l i '' S (h i / 2)) (h3 : D - 1 ≤ dd u₀ (ft (l i) (h i) u₀)) (N : ℕ) (hD : C * (N + 1) + 1 < D) : ∃ u, Orb Y Q h p G l C D N i u := by
  have C0 : 0 < C := by linarith [H.C1]
  induction N with
  | zero =>
    exact ⟨fun _ => u₀, fun n hn => by obtain rfl := Nat.le_zero.1 hn; simpa using h1, fun n hn => by obtain rfl := Nat.le_zero.1 hn; simpa using h2, fun n hn => by obtain rfl := Nat.le_zero.1 hn; simpa using h3, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | succ N ih =>
    push_cast at hD
    obtain ⟨u, U⟩ := ih (by nlinarith)
    have m1 := U.mem N le_rfl
    have hi := U.high N le_rfl
    obtain ⟨y, y1, y2⟩ := H.up m1 (U.nl N le_rfl) fun y hy => by have := ft_le (H.hh _) (H.sb _) m1.1 hy; nlinarith
    have ei : i + ((N + 1 : ℕ) : ZMod q) = i + N + 1 := by push_cast; ring
    have k1 : dd (u N) (ft (l (i + N)) (h (i + N)) (u N)) ≤ dd y (ft (l (i + N + 1)) (h (i + N + 1)) y) + C := by have := H.dst_G (j := i + N) y1.1; rwa [y2] at this
    have k2 : y ∉ l (i + N + 1) '' S (h (i + N + 1) / 2) := fun h4 => by
      rcases H.low _ y h4 with h5 | ⟨w, w1, w2⟩
      · exact U.nl N le_rfl (y2 ▸ h5)
      · rw [y2] at w2
        have := ft_le (H.hh _) (H.sb _) m1.1 w1; nlinarith
    refine ⟨fun n => if n ≤ N then u n else y, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
    · split_ifs with h4
      · exact U.mem n h4
      · obtain rfl : n = N + 1 := by omega
        rw [ei]; exact y1
    · split_ifs with h4
      · exact U.nl n h4
      · obtain rfl : n = N + 1 := by omega
        rw [ei]; exact k2
    · split_ifs with h4
      · exact U.high n h4
      · obtain rfl : n = N + 1 := by omega
        rw [ei]; push_cast; linarith
    · rcases Nat.lt_or_ge n N with h4 | h4
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact U.step n h4
      · obtain rfl : n = N := by omega
        rw [ite_eq_right (by omega), ite_eq_left le_rfl]; exact y2

variable {D : ℝ} {N : ℕ} {i : ZMod q} {u : ℕ → ℂ}

/-- **the points of the orbit are far from the hull** -/
theorem deep (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) {n : ℕ} (hn : n < N) {y : ℂ} (hy : y ∈ Hull h P h₀ P₀ p) : (1 - θ) * D - 1 - C * (n + 1) ≤ 2 * dd (u (n + 1)) y := by
  have m1 := U.mem (n + 1) hn
  have ei : i + ((n + 1 : ℕ) : ZMod q) = i + n + 1 := by push_cast; ring
  have t1 := T _ _ m1 (U.nl (n + 1) hn)
  rw [ei] at t1
  have a1 := H.dst_hull (j := i + n) hy
  have a2 := ft_lip (H.hh (i + n + 1)) (H.sb _) hy.1 m1.1
  have a3 := ft_lip (H.hh (i + n)) (H.sb _) (H.g1.lt m1.1) (H.g1.lt hy.1)
  have a4 := H.g1.dd m1.1 hy.1
  have a5 := U.high n hn.le
  rw [← U.step n hn] at a5
  rw [dd_comm y (u (n + 1))] at a2
  have b0 := dd_nonneg m1.1 hy.1
  have t0 := H.t0; have t1' := H.t1
  have a6 : θ * dd y (ft (l (i + n + 1)) (h (i + n + 1)) y) ≤ θ * (dd (u (n + 1)) y + D) := mul_le_mul_of_nonneg_left (by linarith) t0
  nlinarith

/-- the half-plane of type `J` with the deck map `γ` contains the point -/
def Cl (h : ZMod q → ℝ) (p : ℂ → ℂ) (l : ZMod q → ℂ → ℂ) (x : ℂ) (J : ZMod q) (γ : ℂ → ℂ) : Prop := Dc p γ ∧ ∃ x' ∈ l J '' S (h J / 2), γ x' = x

/-- **a point far from the hull is in a half-plane** -/
theorem exists_cl' {x : ℂ} (hx : ‖x‖ < 1) (hX' : p x ∈ X) (hd : ∀ y ∈ Hull h P h₀ P₀ p, C < dd x y) : ∃ J γ, Cl h p l x J γ := by
  have C0 : 0 < C := by linarith [H.C1]
  have h1 : x ∉ Hull h P h₀ P₀ p := fun h2 => by have := hd x h2; rw [dd_self] at this; linarith
  have h3 : ∃ J, ∃ m ∈ Lfs p (P J) (h J), x ∈ m '' S (h J / 2) := by
    by_contra! h4
    refine h1 ⟨hx, h4, fun l₀ hl₀ h5 => ?_⟩
    obtain ⟨y, y1, y2⟩ := H.out l₀ hl₀ x h5 hX'
    exact (hd y y1).not_ge y2
  obtain ⟨J, m, l1, z, hz, rfl⟩ := h3
  have hzS := half_sub (H.hh J) hz
  have hs := (H.sb J).lt hzS
  obtain ⟨γ, g1, g2⟩ := dc_ex H.U hs (l1.1.lt hzS) (by rw [l1.2 z hzS, (H.lf J).2 z hzS])
  exact ⟨J, γ, g1, _, mem_image_of_mem _ hz, g2⟩

/-- the strip of a deck map -/
lemma sb_dc {γ : ℂ → ℂ} (hγ : Dc p γ) (J : ZMod q) : Sb (h J) fun z => γ (l J z) := by
  have hs := H.sb J
  have hm : MapsTo (l J) (S (h J)) (ball 0 1) := fun z hz => mem_ball1.2 (hs.lt hz)
  obtain ⟨γ', g1, g2, g3⟩ := dc_inv H.U hγ
  refine ⟨hγ.1.1.comp hs.1 hm, fun z hz w hw e => hs.2.1 hz hw (by have := congrArg γ' e; simpa only [g2 _ (hs.lt hz), g2 _ (hs.lt hw)] using this), Subset.antisymm ?_ fun u hu => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hγ.1.2 (hm hz)
  · have h2 := g1.1.2 hu; rw [← hs.2.2] at h2
    obtain ⟨z, hz, e⟩ := h2
    exact ⟨z, hz, by simp only [e]; exact g3 u (mem_ball1.1 hu)⟩

/-- a point of the hull is in no half-plane -/
lemma hull_nl {γ : ℂ → ℂ} (hγ : Dc p γ) (J : ZMod q) {y : ℂ} (hy : y ∈ Hull h P h₀ P₀ p) : y ∉ (fun z => γ (l J z)) '' S (h J / 2) :=
  hy.2.1 J _ ⟨H.sb_dc hγ J, fun z hz => by rw [hγ.2 _ ((H.sb J).lt hz), (H.lf J).2 z hz]⟩

/-- **the way to the half-plane is short** -/
theorem way (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) {n : ℕ} (hn : n < N) {J : ZMod q} {γ : ℂ → ℂ} (hc : Cl h p l (u (n + 1)) J γ) :
    ∃ w ∈ line (l (i + n + 1)) (h (i + n + 1)), ∃ y ∈ line (l J) (h J), (1 - θ) * dd w (γ y) ≤ 1 + C * (n + 1) := by
  have m1 := U.mem (n + 1) hn
  have ei : i + ((n + 1 : ℕ) : ZMod q) = i + n + 1 := by push_cast; ring
  have t1 := T _ _ m1 (U.nl (n + 1) hn)
  rw [ei] at t1
  obtain ⟨hγ, x', ⟨z, hz, rfl⟩, e⟩ := hc
  have hw := ft_line (l := l (i + n + 1)) (H.hh (i + n + 1)) (u (n + 1))
  set w := ft (l (i + n + 1)) (h (i + n + 1)) (u (n + 1)) with hw'
  obtain ⟨_, ⟨z', z1, rfl⟩, e2⟩ := cross (H.hh J) (H.sb_dc hγ J) (H.lnlt hw) (H.hull_nl hγ J (H.hull_line' hw)) ⟨z, hz, e⟩
  refine ⟨w, hw, l J z', ⟨z', z1, rfl⟩, ?_⟩
  have hy : γ (l J z') ∈ Hull h P h₀ P₀ p := H.hull_line hγ ⟨z', z1, rfl⟩
  obtain ⟨w', w1, w2⟩ := H.foll _ w hw
  have a1 := H.ctr_dd (H.hull_line' hw) hy
  have a2 := H.g1.dd hy.1 m1.1
  have a3 := ft_le (H.hh (i + n)) (H.sb _) (H.g1.lt m1.1) w1
  have a4 := dd_tri (H.g1.lt m1.1) (H.g1.lt hy.1) (H.lnlt w1)
  have a5 := dd_tri (H.g1.lt hy.1) (H.g1.lt (H.lnlt hw)) (H.lnlt w1)
  have a6 := U.high n hn.le
  rw [← U.step n hn] at a6
  rw [dd_comm (G (γ (l J z'))) (G w)] at a5
  rw [dd_comm (G (γ (l J z'))) (G (u (n + 1)))] at a2
  rw [dd_comm (u (n + 1)) w] at t1
  simp only at e2
  linarith

/-- **`G` maps the half-planes to each other**, and commutes with the deck maps -/
theorem step (T : Top Y Q h p l D) (U : Orb Y Q h p G l C D N i u) (hD : 6 * C * (N + 2) ≤ (1 - θ) ^ 2 * D) {n : ℕ} (hn : n + 1 < N) {J : ZMod q} {γ : ℂ → ℂ} (hc : Cl h p l (u (n + 2)) (J + 1) γ) :
    ∃ γ' s, Cl h p l (u (n + 1)) J γ' ∧ ∀ x, ‖x‖ < 1 → G (γ (tn (l (J + 1)) (h (J + 1)) s x)) = γ' (G x) := by
  have C1 := H.C1
  have t0 := H.t0; have t1 := H.t1
  have hnN : (n : ℝ) + 2 ≤ N := by exact_mod_cast hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have s1 : 0 < 1 - θ := by linarith
  have hD1 : 6 * C * (N + 2) ≤ (1 - θ) * D := by nlinarith [mul_nonneg t0 (show 0 ≤ (1 - θ) * D by nlinarith [sq_nonneg (1 - θ), mul_pos (show (0 : ℝ) < C by linarith) (show (0 : ℝ) < N + 2 by linarith), pow_pos s1 2, (pos_of_mul_pos_right (lt_of_lt_of_le (by positivity : (0 : ℝ) < 6 * C * (N + 2)) hD) (by positivity)).le])]
  have far : ∀ y ∈ Hull h P h₀ P₀ p, C < dd (u (n + 1)) y := fun y hy => by have := H.deep T U (n := n) (by omega) hy; nlinarith
  -- the good sign
  have good : ∀ γ : ℂ → ℂ, Cl h p l (u (n + 2)) (J + 1) γ → (∀ x, ‖x‖ < 1 → pr (γ x) = pr x) → ∃ γ', Cl h p l (u (n + 1)) J γ' ∧ ∀ x, ‖x‖ < 1 → G (γ x) = γ' (G x) := by
    rintro γ ⟨hγ, x', hx', e⟩ hs
    obtain ⟨γ', g1, g2⟩ := H.push hγ hs
    have e1 : u (n + 1) = γ' (G x') := by rw [← U.step (n + 1) hn, ← e, g2 x' (H.lwlt hx')]
    refine ⟨γ', ⟨g1, ?_⟩, g2⟩
    rcases H.low J x' hx' with h1 | ⟨y, y1, y2⟩
    · exact ⟨_, h1, e1.symm⟩
    · refine absurd ?_ (far _ (H.hull_line g1 y1)).not_ge
      rw [e1, dc_dd H.U g1 (H.g1.lt (H.lwlt hx')) (H.lnlt y1)]; exact y2
  rcases H.sgn hc.1 with hs | hs
  · obtain ⟨γ', g1, g2⟩ := good γ hc hs
    exact ⟨γ', 0, g1, fun x hx => by rw [tn_zero (H.sb _) hx]; exact g2 x hx⟩
  by_cases hj : J = k
  · subst hj
    obtain ⟨hγ, x', hx', e⟩ := hc
    have ht := H.tdc (J + 1) 1
    obtain ⟨γ', g1, g2⟩ := good (fun x => γ (tn (l (J + 1)) (h (J + 1)) 1 x)) ⟨hγ.comp ht, _, tn_low (H.sb _) (-1) (H.hh _) hx', by
      change γ (tn (l (J + 1)) (h (J + 1)) 1 (tn (l (J + 1)) (h (J + 1)) (-1) x')) = _
      rw [tn_add (H.sb _) _ _ (H.lwlt hx'), show (1 + -1 : ℤ) = 0 by norm_num, tn_zero (H.sb _) (H.lwlt hx'), e]⟩ fun x hx => by
        rw [hs _ (ht.lt hx), H.pr_tn_k hx, neg_neg]
    exact ⟨γ', 1, g1, g2⟩
  -- the other branch: the image is small
  exfalso
  have hc' := hc
  obtain ⟨hγ, x', hx', e⟩ := hc
  obtain ⟨w, w1, y, y1, y2⟩ := H.way T U (n := n + 1) hn hc'
  push_cast at y2 w1
  have a1 := H.opp J hj γ hγ hs x' hx' y y1
  rw [e, U.step (n + 1) hn] at a1
  have hy := H.hull_line hγ y1
  have w1' : w ∈ line (l (i + (n + 1 : ℕ) + 1)) (h (i + (n + 1 : ℕ) + 1)) := by push_cast; exact w1
  obtain ⟨w', v1, v2⟩ := H.foll _ w w1'
  have b1 := H.g1.dd (H.lnlt w1) hy.1
  have m1 := U.mem (n + 1) hn.le
  have b2 := ft_le (H.hh _) (H.sb _) m1.1 v1
  have b3 := dd_tri m1.1 (H.g1.lt hy.1) (H.lnlt v1)
  have b4 := dd_tri (H.g1.lt hy.1) (H.g1.lt (H.lnlt w1)) (H.lnlt v1)
  rw [dd_comm (G (γ y)) (G w)] at b4
  have b5 := U.high (n + 1) hn.le
  push_cast at b5 b2
  have b6 : D ≤ dd w (γ y) + (3 * C + C * (n + 1)) := by linarith
  have b7 : (1 - θ) * D ≤ 1 + C * (n + 1 + 1) + (1 - θ) * (3 * C + C * (n + 1)) := by nlinarith
  have b8 : (1 - θ) * (3 * C + C * (n + 1)) ≤ 3 * C + C * (n + 1) := by nlinarith [mul_nonneg t0 (show 0 ≤ 3 * C + C * (n + 1) by nlinarith)]
  nlinarith

end Sy
end MLC.Mx

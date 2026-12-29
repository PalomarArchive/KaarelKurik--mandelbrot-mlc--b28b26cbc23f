module

public import MLC.MxT
public import MLC.BuT

@[expose] public section

/-! # No narrow gaps: the step back

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.5 (a). This file proves the hypothesis `Lft` of `MLC/MxT.lean`.

* `Sy.other`, `Sy.low_lp`: a point over a petal which is deep in the cusp of `l j` is in the lifted petal;
* `chart`: the inverse branch of `ι` on a ball of definite size;
* `Sy.in_disk`, `Sy.low_pts`: the points near the hole, by the critical disk;
* `lft_of`: **one step back**;
* `gap_of`: **no narrow gaps**, constants from `b`, `K` only. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-! ## 1. Euclidean estimates -/

/-- distance between two levels of a collar -/
lemma coll_far {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (A : Height.AnnularCover U 𝒦 K h P) {s t : ℝ} (s0 : 0 < s) (st : s < t) (ht : t < h / 2) {x y : ℂ} (hx : x ∈ D K P s) (hy : y ∉ D K P t) :
    1 / 2 * Real.exp (-(2 * π / (t - s))) * diam K ≤ ‖y - x‖ := by
  have hd : DifferentiableOn ℂ P (S (h / 2)) := A.holo.mono (S_mono (by linarith [A.pos]))
  have hb := (A.collar.isCompact_Dc (s0.trans st) ht).isBounded.subset D_subset_Dc
  have h1 := A.collar.modGE hd s0.le ht.le (L := D K P s) D_subset_Dc
  have h2 := circle_estimate hb (D_mono st.le) (A.collar.isConnected_D s0 (by linarith)).isPreconnected (by linarith) h1 hx hy
  have h3 : diam K ≤ diam (D K P s) := diam_mono subset_union_left (hb.subset (D_mono st.le))
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans h2

lemma dd_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : dd 0 z ≤ 4 * ‖z‖ := by
  have h1 : ‖z‖ < 1 := by linarith
  have h0 := norm_nonneg z
  rw [← Real.log_exp (dd 0 z), exp_dd_zero h1, Pick.E]
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ}
variable (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e)
include H

/-- a ball of definite size on which `ι` has an inverse branch -/
lemma inv_ball {y : ℂ} (hy : ‖y‖ < 1) (hyX : ι y ∈ X) : ball (ι y) (1 / 2 * Real.exp (-(2 * π / (1 / (2 * K)))) * (1 / K)) ⊆ ι '' (Xt v X ∪ e '' S (1 / K)) := by
  have hK := H.Kpos
  have h3 : 1 / (2 * K) = 1 / K / 2 := by field_simp
  have h4 : 0 < 1 / K := by positivity
  have ιN := H.ι_holo.mono H.N_sub
  have C := collar_map H.collar H.N_open subset_union_left (fun z hz => .inr (mem_image_of_mem _ hz)) ιN H.ι_inj
  have hdX : 1 / K ≤ diam (ι '' Xt v X) := H.big.trans (Metric.diam_mono (fun w hw => by
    obtain ⟨u, hu, rfl⟩ := H.ι_img hw; exact mem_image_of_mem _ (H.pre_sub (mem_ball1.1 hu) hw)) C.compact.isBounded)
  intro w hw
  by_contra hno
  have h5 := collar_dist C (ιN.comp H.e_holo fun z hz => .inr (mem_image_of_mem _ hz)) (t := 1 / (2 * K)) (by positivity) (by linarith) (x := ι y) (y := w) (mem_image_of_mem _ (H.pre_sub hy hyX)) (by
    rintro (h | ⟨z, hz, h⟩)
    · exact hno (image_mono subset_union_left h)
    · exact hno ⟨_, .inr (mem_image_of_mem _ (S_mono (by linarith) hz)), h⟩)
  rw [mem_ball, dist_eq_norm] at hw
  exact absurd (hw.trans_le ((mul_le_mul_of_nonneg_left hdX (by positivity)).trans h5)) (lt_irrefl _)

/-- `gg v` is Lipschitz -/
lemma gg_lip {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖gg v x - gg v y‖ ≤ 1 / (1 - 1 / (1 + Real.exp (-(2 * π / (1 / (4 * K)))))) ^ 2 * 2 * ‖x - y‖ := by
  have e0 := Real.exp_pos (-(2 * π / (1 / (4 * K))))
  have h1 := mob_lip (H.X_far hER (H.holes _ H.crit)) (by rw [div_lt_one (by linarith)]; linarith) (Wd.sq_lt hx) (Wd.sq_lt hy)
  refine h1.trans ?_
  rw [mul_assoc]
  gcongr
  rw [show x ^ 2 - y ^ 2 = (x + y) * (x - y) by ring, norm_mul]
  gcongr
  exact (norm_add_le _ _).trans (by linarith)

end

/-- **the inverse branch** of `ι` near a point of `X`, seen in the disk -/
theorem chart (K c : ℝ) (hK : 0 < K) (c0 : 0 < c) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    Wd K X Y h P h₀ P₀ p hX R v a k ι e → ∀ x x', ‖x‖ < 1 → ‖x'‖ < 1 → ι x' = p x → p x ∈ X →
      ∃ f : ℂ → ℂ, Self f ∧ f 0 = x' ∧ ∀ z, ‖z‖ < 1 → ι (f z) = p (mob x (r * z)) ∧ ‖gg v (f z) - gg v x'‖ < c := by
  set ρ := 1 / 2 * Real.exp (-(2 * π / (1 / (2 * K)))) * (1 / K) with hρ
  have ρ0 : 0 < ρ := by positivity
  have e0 := Real.exp_pos (-(2 * π / (1 / (4 * K))))
  have e1 : 1 / (1 + Real.exp (-(2 * π / (1 / (4 * K))))) < 1 := by rw [div_lt_one (by linarith)]; linarith
  set L := 1 / (1 - 1 / (1 + Real.exp (-(2 * π / (1 / (4 * K)))))) ^ 2 * 2 with hL
  have L0 : 0 < L := by have : 0 < 1 - 1 / (1 + Real.exp (-(2 * π / (1 / (4 * K))))) := by linarith
                        positivity
  refine ⟨min (1 / 2) (min (ρ / 4) (c * ρ / (8 * L))), by positivity, min_le_left _ _, fun q _ X Y h P h₀ P₀ p hX R v a k ι e H x x' hx hx' he hpX => ?_⟩
  set r := min (1 / 2) (min (ρ / 4) (c * ρ / (8 * L))) with hr
  have r0 : 0 < r := by positivity
  have r1 : r ≤ 1 / 2 := min_le_left _ _
  have r2 : r ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have r3 : r * (8 * L) ≤ c * ρ := by rw [← le_div_iff₀ (by positivity)]; exact (min_le_right _ _).trans (min_le_right _ _)
  set N := Xt v X ∪ e '' S (1 / K) with hN
  have hb := inv_ball H hx' (he ▸ hpX)
  rw [← hρ, ← hN, he] at hb
  have hψ := inv_holo (H.ι_holo.mono H.N_sub) H.ι_inj H.N_open
  set ψ := Function.invFunOn ι N with hψd
  have xN : x' ∈ N := .inl (H.pre_sub hx' (he ▸ hpX))
  have iq : ∀ w ∈ ball (p x) ρ, ψ w ∈ N ∧ ι (ψ w) = w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := hb hw; rw [show ψ (ι u) = u from H.inv_eq hu]; exact ⟨hu, rfl⟩
  have ψ0 : ψ (p x) = x' := by rw [← he]; exact H.inv_eq xN
  have mx : Self (mob x) := ⟨differentiableOn_mob hx, mapsTo_mob hx⟩
  have ps : Self p := ⟨H.bd.univ.diff, fun z hz => (H.bd.univ.maps hz).1⟩
  have hF := ps.comp mx
  have rz : ∀ z : ℂ, ‖z‖ < 1 → ‖(r : ℂ) * z‖ < r := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]; nlinarith
  have rb : ∀ z : ℂ, ‖z‖ < 1 → ‖(r : ℂ) * z‖ < 1 := fun z hz => (rz z hz).trans (by linarith)
  have F0 : p (mob x 0) = p x := by rw [mob_zero]
  have d1 : ∀ z : ℂ, ‖z‖ < 1 → ‖p (mob x (r * z)) - p x‖ < 2 * r := fun z hz => by
    have h5 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun u => p (mob x u)) (c := 0) (R₁ := 1) (R₂ := 2) (z := r * z) hF.1 (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by have := hF.lt (mem_ball1.1 hw); have := hF.lt (u := 0) (by simp); linarith)) (mem_ball1.2 (rb z hz))
    simp only [F0] at h5
    rw [dist_eq_norm, dist_zero_right] at h5
    have := rz z hz
    linarith
  have m1 : ∀ z : ℂ, ‖z‖ < 1 → p (mob x (r * z)) ∈ ball (p x) ρ := fun z hz => by
    rw [mem_ball, dist_eq_norm]; linarith [d1 z hz]
  have flt : ∀ z : ℂ, ‖z‖ < 1 → ‖ψ (p (mob x (r * z)))‖ < 1 := fun z hz => mem_ball1.1 (H.N_sub (iq _ (m1 z hz)).1)
  refine ⟨fun z => ψ (p (mob x (r * z))), ⟨?_, fun z hz => mem_ball1.2 (flt z (mem_ball1.1 hz))⟩, by simp only [mul_zero, F0, ψ0], fun z hz => ⟨(iq _ (m1 z hz)).2, ?_⟩⟩
  · refine (hψ.mono hb).comp (hF.1.comp (f := fun z : ℂ => (r : ℂ) * z) (by fun_prop) fun z hz => mem_ball1.2 (rb z (mem_ball1.1 hz))) fun z hz => m1 z (mem_ball1.1 hz)
  · have h6 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := ψ) (c := p x) (R₁ := ρ) (R₂ := 2) (z := p (mob x (r * z))) (hψ.mono hb) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm, ψ0]
      exact (norm_sub_le _ _).trans (by have := mem_ball1.1 (H.N_sub (iq w hw).1); linarith)) (m1 z hz)
    rw [ψ0, dist_eq_norm, dist_eq_norm] at h6
    refine (gg_lip H (flt z hz) hx').trans_lt ?_
    rw [← hL]
    calc L * ‖ψ (p (mob x (r * z))) - x'‖ ≤ L * (2 / ρ * ‖p (mob x (r * z)) - p x‖) := by gcongr
      _ < L * (2 / ρ * (2 * r)) := by have := d1 z hz; gcongr
      _ = r * (8 * L) / (2 * ρ) := by field_simp; ring
      _ ≤ c * ρ / (2 * ρ) := by gcongr
      _ = c / 2 := by field_simp
      _ < c := by linarith

/-! ## 2. Deep points -/

/-- a point near the middle line is not near the boundary of the strip -/
lemma mid_of (M C : ℝ) : ∃ κ > 0, ∀ {h : ℝ} {l : ℂ → ℂ}, 0 < h → h ≤ C → π / h ≤ C → Sb h l → (∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → dd (tn l h 1 x) (tn l h 1 y) = dd x y) → ∀ ζ ∈ S h, ∀ e ∈ line l h, dd (l ζ) e ≤ M → κ ≤ Real.sin (π * ζ.im / h) := by
  obtain ⟨κ, k0, hκ⟩ := mid_sin (2 * M + C) C
  refine ⟨κ, k0, fun {h l} hh hC hw hl hi ζ hζ e he hd => ?_⟩
  obtain ⟨z, hz, rfl⟩ := he
  have hzS : z ∈ S h := mid_mem' hh hz
  have h1S : ∀ {z}, z ∈ S h → z + 1 ∈ S h := fun hz => by simpa using add_int_S hz 1
  have ez : z = z.re + h / 2 * I := by apply Complex.ext <;> simp; exact hz
  have d1 : dd (l z) (l (z + 1)) ≤ C := by
    have h2 := Pt.step hh hl z.re (z.re + 1)
    rw [← ez, show ((z.re + 1 : ℝ) : ℂ) + h / 2 * I = z + 1 by rw [ofReal_add, ofReal_one, add_right_comm, ← ez]] at h2
    rw [h2, show z.re - (z.re + 1) = -1 by ring, abs_neg, abs_one, mul_one]; exact hw
  have d2 : dd (l (z + 1)) (l (ζ + 1)) = dd (l z) (l ζ) := by
    have h3 := hi _ _ (hl.lt hzS) (hl.lt hζ)
    rwa [tn_l hl hzS, tn_l hl hζ, Int.cast_one] at h3
  have t1 := dd_tri (hl.lt hζ) (hl.lt hzS) (hl.lt (h1S hζ))
  have t2 := dd_tri (hl.lt hzS) (hl.lt (h1S hzS)) (hl.lt (h1S hζ))
  rw [d2, dd_comm (l z) (l ζ)] at t2
  exact hκ h hh hC l hl ζ hζ (by linarith)

/-- a point at a bounded distance from the line is not low -/
lemma depth (M C : ℝ) : ∃ t > 0, ∀ {h : ℝ} {l : ℂ → ℂ}, 0 < h → h ≤ C → π / h ≤ C → Sb h l → (∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → dd (tn l h 1 x) (tn l h 1 y) = dd x y) → ∀ ζ ∈ S h, ∀ e ∈ line l h, dd (l ζ) e ≤ M → t ≤ ζ.im := by
  obtain ⟨κ, k0, hκ⟩ := mid_of M C
  by_cases C0 : 0 < C
  swap; · exact ⟨1, one_pos, fun hh hC => absurd (hh.trans_le hC) C0⟩
  refine ⟨κ / C, by positivity, fun {h l} hh hC hw hl hi ζ hζ e he hd => ?_⟩
  have hp := Real.pi_pos
  have h7 := hκ hh hC hw hl hi ζ hζ e he hd
  have h8 := h7.trans (Real.sin_le (div_nonneg (mul_nonneg hp.le hζ.1.le) hh.le))
  rw [div_le_iff₀ C0]
  calc κ ≤ π * ζ.im / h := h8
    _ = ζ.im * (π / h) := by ring
    _ ≤ ζ.im * C := by have := hζ.1.le; gcongr

namespace Sy
variable {C θ κ δ K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ}
variable (H : Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l) {D₀ : ℝ}
include H

/-- a point of the lifted petal is not deep in another cusp -/
lemma other (T : Top Y Q h p l D₀) {i j : ZMod q} {γ : ℂ → ℂ} (hγ : Dc p γ) {ζ : ℂ} (hζ : ζ ∈ S (h i / 2)) (hx : γ (l i ζ) ∈ Lp Y Q p j) (hn : i = j → ∀ s : ℤ, ¬∀ x, ‖x‖ < 1 → γ x = tn (l j) (h j) s x) :
    ∃ e' ∈ line (l i) (h i), dd (l i ζ) e' ≤ D₀ := by
  have lx := (H.sb i).lt (half_sub (H.hh i) hζ)
  have h1 : γ (l i ζ) ∉ l j '' S (h j / 2) := fun h1 => by
    obtain ⟨e1, s, hs⟩ := H.half_eq hγ h1 ⟨_, mem_image_of_mem _ hζ, rfl⟩
    exact hn e1.symm s hs
  have h2 := T j _ hx h1
  have hf := ft_line (l := l j) (H.hh j) (γ (l i ζ))
  obtain ⟨e', ⟨z, hz, rfl⟩, e2⟩ := cross (H.hh i) (H.sb_dc hγ i) (H.ftlt j _) (H.hull_nl hγ i (H.hull_line' hf)) (mem_image_of_mem _ hζ)
  have hz' := H.lnlt (mem_image_of_mem (l i) hz)
  refine ⟨l i z, mem_image_of_mem _ hz, ?_⟩
  have h3 := dd_nonneg (H.ftlt j (γ (l i ζ))) (hγ.lt hz')
  rw [← dc_dd H.U hγ lx hz', dd_comm]
  rw [dd_comm (ft (l j) (h j) (γ (l i ζ))) (γ (l i ζ))] at e2
  simp only at e2
  linarith

variable {t : ℝ} (ht : ∀ j, ∀ ζ ∈ S (h j), ∀ e' ∈ line (l j) (h j), dd (l j ζ) e' ≤ D₀ → t ≤ ζ.im)
include ht

/-- **a deep point over the petal is in the lifted petal** -/
lemma low_lp (T : Top Y Q h p l D₀) {j : ZMod q} {ζ : ℂ} (hζ : ζ ∈ S (h j / 2)) (h1 : ζ.im < t) (h2 : P j ζ ∈ Q j) : l j ζ ∈ Lp Y Q p j := by
  have zS := half_sub (H.hh j) hζ
  have lx := (H.sb j).lt zS
  have e1 := (H.lf j).2 ζ zS
  obtain ⟨w, w1, w2⟩ := lp_surj H.wd H.pt h2 (e1 ▸ H.wd.p_ne lx j)
  obtain ⟨γ, g1, rfl⟩ := dc_ex H.U lx w1.1 (w2.trans e1.symm)
  by_cases h3 : ∃ s : ℤ, ∀ x, ‖x‖ < 1 → γ x = tn (l j) (h j) s x
  · obtain ⟨s, hs⟩ := h3
    have h4 := H.lp_tn (-s) w1
    rwa [hs _ lx, tn_add (H.sb j) _ _ lx, neg_add_cancel, tn_zero (H.sb j) lx] at h4
  · push Not at h3
    obtain ⟨e', e2, e3⟩ := H.other T g1 hζ w1 fun _ s hs => by obtain ⟨x, x1, x2⟩ := h3 s; exact x2 (hs x x1)
    exact absurd (ht j ζ zS e' e2 e3) (not_le.2 h1)

omit ht in
/-- the point over `gg v x'`, with the right sign -/
lemma ovr {j : ZMod q} {u x' : ℂ} (hu : u ∈ Lp Y Q p (j + 1)) (hx : x' ∈ Yt ι (Q j)) (he : p u = gg v x') : ∃ n : ℤ, pr (tn (l (j + 1)) (h (j + 1)) n u) = x' := by
  have h1 : gg v (pr u) = gg v x' := by rw [H.eq' u hu.1, he]
  rcases H.wd.gg_eq (H.p1.lt hu.1) hx.1 h1 with h2 | h2
  · exact ⟨0, by rw [tn_zero (H.sb _) hu.1, h2]⟩
  by_cases hj : j = k
  · subst hj; exact ⟨1, by rw [H.pr_tn_k hu.1, h2, neg_neg]⟩
  · obtain ⟨s, W₀, -, -, -, -, -, -, s3⟩ := branch_ne H.wd H.pt hj
    have h3 := lp_pr H.wd H.pt H.p1 H.p0 H.eq' j hu
    have h4 : pr u = x' := by rw [← s3 _ h3, h1, s3 _ hx]
    exact ⟨0, by rw [tn_zero (H.sb _) hu.1, h4]⟩

/-! ## 3. Points near the hole -/

variable (T : Top Y Q h p l D₀) (t8 : ∀ j, t ≤ h j / 8)
include T t8

/-- a low point of the ring over the petal -/
lemma low_over {j : ZMod q} {x' ζ : ℂ} (hx : x' ∈ Yt ι (Q j)) (hζ : ζ ∈ S t) (he : P (j + 1) ζ = gg v x') : ∃ ζ' ∈ S (h (j + 1) / 8), l (j + 1) ζ' ∈ Lp Y Q p (j + 1) ∧ pr (l (j + 1) ζ') = x' := by
  have hh := H.hh (j + 1)
  have h8 := t8 (j + 1)
  have z8 : ζ ∈ S (h (j + 1) / 8) := S_mono h8 hζ
  have zS : ζ ∈ S (h (j + 1)) := S_mono (by linarith) z8
  have h1 := H.low_lp ht T (j := j + 1) (S_mono (by linarith) z8) hζ.2 (by rw [he, ← H.pt.step j]; exact mem_image_of_mem _ hx)
  obtain ⟨n, hn⟩ := H.ovr h1 hx (by rw [(H.lf _).2 ζ zS, he])
  have h2 := H.lp_tn n h1
  rw [tn_l (H.sb _) zS] at hn h2
  exact ⟨ζ + n, add_int_S z8 n, h2, hn⟩

/-- such a point is in the disk -/
lemma in_disk {j : ZMod q} {s : ℂ → ℂ} {K₀ : Set ℂ} (Δ : Dl Y Q h P p v k ι pr (√(rd K)) j s K₀) {x' : ℂ} (hx : x' ∈ Yt ι (Q j)) (hY : ι x' ∉ Y j) (hd : gg v x' ∈ D (Y (j + 1)) (P (j + 1)) t) : x' ∈ s '' ball 0 1 := by
  have r1 : √(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using rd_lt K
  have rr : √√(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using r1
  rcases hd with hd | ⟨ζ, z1, z2⟩
  · rw [← H.wd.step j] at hd
    obtain ⟨x, x1, x2⟩ := hd
    rcases H.wd.gg_eq x1.1 hx.1 x2 with e1 | e1
    · exact absurd (e1 ▸ x1.2) hY
    by_cases hj : j = k
    · subst hj
      obtain ⟨ξ, y1, y2⟩ := Δ.odd rfl x x1
      exact ⟨ξ, mem_ball1.2 (y1.trans_lt rr), by rw [y2, e1, neg_neg]⟩
    · exfalso
      obtain ⟨s', W₀, -, -, -, -, -, -, s3⟩ := branch_ne H.wd H.pt hj
      have x3 : x ∈ Yt ι (Q j) := ⟨x1.1, H.pt.hole j x1.2⟩
      have e2 : x = x' := by rw [← s3 _ x3, x2, s3 _ hx]
      exact hY (e2 ▸ x1.2)
  · obtain ⟨ζ', y1, -, y3⟩ := H.low_over ht T t8 hx z1 z2
    obtain ⟨ξ, x1, x2⟩ := Δ.ring _ (H.cl (j + 1)) ζ' y1
    exact ⟨ξ, mem_ball1.2 (x1.trans_lt rr), x2.trans y3⟩

/-- **the points of the ring near the hole, over the petal, are in the lifted petal** -/
theorem low_pts {j : ZMod q} {s : ℂ → ℂ} {K₀ : Set ℂ} (Δ : Dl Y Q h P p v k ι pr (√(rd K)) j s K₀) {c r m : ℝ} {B Ψ : ℂ → ℂ} (F : Fil p ι s (l j) (h j) (Y j) K₀ c r m B Ψ) {w : ℂ} (hw : w ∈ S m) (hQ : p (Ψ w) ∈ Q j)
    (hd : gg v (s (B w)) ∈ D (Y (j + 1)) (P (j + 1)) t) : Ψ w ∈ Lp Y Q p j := by
  have Bb := (F.ac.maps hw).1
  have sQ : s (B w) ∈ Yt ι (Q j) := ⟨Δ.dk.self.lt (mem_ball1.1 Bb), by rw [← F.eq w hw]; exact hQ⟩
  have KE : K₀ ⊆ {ξ | ‖ξ‖ < 1 ∧ gg v (s ξ) ∈ Y (j + 1)} := fun ξ hξ => ⟨mem_ball1.1 (Δ.dk.sub hξ), H.wd.gg_Yt ((Δ.dk.mem ξ (Δ.dk.sub hξ)).1 hξ)⟩
  rcases hd with hd | ⟨ζ, z1, z2⟩
  · refine ⟨F.lt w hw, hQ, fun W hW w1 w2 => ?_⟩
    obtain ⟨N, n1, n2, n3, n4, n5⟩ := dl_dom H.wd Δ hW w1
    exact fil_cp H.wd H.pt (H.cl j) Δ.dk.cont F hW w1 w2 n1 n2 n3 (KE.trans n4) n5 w hw (n4 ⟨mem_ball1.1 Bb, hd⟩)
  · obtain ⟨ζ', y1, y2, y3⟩ := H.low_over ht T t8 sQ z1 z2
    obtain ⟨ω, o1, o2, o3⟩ := fil_ring H.wd H.pt H.p1 H.p0 H.g1 H.g0 H.eq (H.cl (j + 1)) (H.cl j) Δ F ζ' y1
    have e1 : B ω = B w := Δ.dk.inj (F.ac.maps o1).1 Bb (o2.trans y3)
    obtain ⟨n, rfl⟩ := F.inj ω o1 w hw e1
    obtain ⟨z, a1, a2, -, a3⟩ := F.turn ω o1
    have h1 := lp_map H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq j y2
    rw [← o3, ← a2] at h1
    rw [← a3 n]; exact lp_turn H.wd H.pt (H.cl j) a1 h1 n

end Sy

/-! ## 4. One step back -/

/-- **one step back**: the hypothesis `Lft` -/
theorem lft_of (K C C' D₀ d : ℝ) (hK : 0 < K) (d0 : 0 < d) : ∃ r > 0, ∃ L ≥ 1, ∀ {θ κ δ : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ} {pr G : ℂ → ℂ} {l : ZMod q → ℂ → ℂ},
    Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l → Sy.Top Y Q h p l D₀ → (∀ j, h j ≤ C') → (∀ j, d ≤ diam (Y j)) → Lft Y Q p G r L := by
  obtain ⟨t', t0', hdep⟩ := depth D₀ (max C C')
  set t := min t' (1 / (8 * K)) with htd
  have t0 : 0 < t := by positivity
  set c := 1 / 2 * Real.exp (-(2 * π / (t / 2))) * d with hc
  have c0 : 0 < c := by positivity
  obtain ⟨r, r0, r1, hch⟩ := chart K c hK c0
  refine ⟨r / 2, by positivity, 4 / r, by rw [ge_iff_le, le_div_iff₀ r0]; linarith, fun {θ κ δ q _ X Y Q h P h₀ P₀ p hX R v a k ι e pr G l} H T hC hd j x hx y hy hyQ hyn hxy => ?_⟩
  have h00 : ‖(0 : ℂ)‖ < 1 := by simp
  have t8 : ∀ j, t ≤ h j / 8 := fun j => by
    have h1 := H.wd.high j
    have h2 : t ≤ 1 / (8 * K) := min_le_right _ _
    have h3 : 1 / (8 * K) = 1 / K / 8 := by field_simp
    linarith
  have ht : ∀ j, ∀ ζ ∈ S (h j), ∀ e' ∈ line (l j) (h j), dd (l j ζ) e' ≤ D₀ → t ≤ ζ.im := fun j ζ hζ e' he' h1 =>
    (min_le_left _ _).trans (hdep (H.hh j) ((hC j).trans (le_max_right _ _)) ((H.wide j).trans (le_max_left _ _)) (H.sb j) (fun x y hx hy => dc_dd H.U (H.tdc j 1) hx hy) ζ hζ e' he' h1)
  have far : ∀ i, ∀ x ∈ D (Y i) (P i) (t / 2), ∀ y, ‖y - x‖ < c → y ∈ D (Y i) (P i) t := fun i x hx y hxy => by
    by_contra h1
    have h2 := coll_far (H.wd.bd.inner i) (by positivity) (by linarith) (by linarith [t8 i, H.hh i]) hx h1
    rw [show t - t / 2 = t / 2 by ring] at h2
    have h3 : c ≤ 1 / 2 * Real.exp (-(2 * π / (t / 2))) * diam (Y i) := by rw [hc]; have := hd i; gcongr
    linarith
  have far' : ∀ i, ∀ x ∈ Y i, ∀ y, ‖y - x‖ < c → y ∈ D (Y i) (P i) (t / 2) := fun i x hx y hxy => by
    by_contra h1
    have h2 := hole_dist (H.wd.bd.inner i) (by positivity) (by linarith [t8 i, H.hh i]) hx h1
    have h3 : c ≤ 1 / 2 * Real.exp (-(2 * π / (t / 2))) * diam (Y i) := by rw [hc]; have := hd i; gcongr
    linarith
  -- the point below
  have hpX : p x ∈ X := H.pt.sub j hx.2.1
  obtain ⟨x', x1, x2⟩ := H.wd.ι_img hpX
  have x1' := mem_ball1.1 x1
  have xQ : x' ∈ Yt ι (Q j) := ⟨x1', by rw [x2]; exact hx.2.1⟩
  have gQ : gg v x' ∈ Q (j + 1) := by rw [← H.pt.step j]; exact mem_image_of_mem _ xQ
  obtain ⟨f, f1, f0, f2⟩ := hch q X Y h P h₀ P₀ p hX R v a k ι e H.wd x x' hx.1 x1' x2 hpX
  -- the point `y` in the disk
  set u₀ := mob (-x) y with hu₀
  have u1 : ‖u₀‖ ≤ dd x y := by rw [dd_mob]; exact le_dd (norm_mob_lt (norm_neg_lt hx.1) hy)
  set z₀ : ℂ := u₀ / r with hz₀
  have r0' : (r : ℂ) ≠ 0 := by exact_mod_cast r0.ne'
  have nz : ‖z₀‖ = ‖u₀‖ / r := by rw [hz₀, norm_div, Complex.norm_real, Real.norm_of_nonneg r0.le]
  have z1 : ‖z₀‖ ≤ 1 / 2 := by rw [nz, div_le_iff₀ r0]; linarith
  have z1' : ‖z₀‖ < 1 := by linarith
  have rz : (r : ℂ) * z₀ = u₀ := by rw [hz₀]; field_simp
  have my : mob x (r * z₀) = y := by rw [rz]; exact mob_neg_mob hx.1 hy
  have mS : Self fun z => mob x (r * z) := by
    have h1 : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → (r : ℂ) * z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball1.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg r0.le]; have := mem_ball1.1 hz; nlinarith [norm_nonneg z])
    exact ⟨(differentiableOn_mob hx.1).comp (by fun_prop) h1, fun z hz => mapsTo_mob hx.1 (h1 z hz)⟩
  have m0 : mob x (r * 0) = x := by rw [mul_zero, mob_zero]
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball1.2 h00
  by_cases near : gg v x' ∈ D (Y (j + 1)) (P (j + 1)) (t / 2)
  · -- near the hole: `y` is in the lifted petal
    exfalso
    obtain ⟨s, K₀, Δ⟩ := exists_dl H.wd H.p1 H.p0 H.eq' H.pt j
    have q1 : √(rd K) < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using rd_lt K
    obtain ⟨c', -, -, hF⟩ := exists_fil K C' (√(rd K)) (Real.sqrt_pos.2 (rd_pos K)) q1
    obtain ⟨m, B, Ψ, F⟩ := hF q X Y h P h₀ P₀ p hX R v a k ι e H.wd hC j s K₀ Δ.dk Δ.rad (l j) (H.lf j)
    have fD : ∀ z, ‖z‖ < 1 → gg v (f z) ∈ D (Y (j + 1)) (P (j + 1)) t := fun z hz => far _ _ near _ (f2 z hz).2
    have hY : ∀ z, ‖z‖ < 1 → ι (f z) ∉ Y j := fun z hz => by rw [(f2 z hz).1]; exact H.wd.p_ne (mS.lt hz) j
    have xs : x' ∈ s '' ball 0 1 := H.in_disk ht T t8 Δ xQ (by rw [x2]; exact H.wd.p_ne hx.1 j) (D_mono (by linarith) near)
    have st : f '' ball 0 1 ⊆ s '' ball 0 1 := Δ.stay _ ((convex_ball _ _).isPreconnected.image _ f1.1.continuousOn) (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨f1.lt (mem_ball1.1 hz), D_mono (by linarith [t8 (j + 1), H.hh (j + 1)]) (fD z (mem_ball1.1 hz))⟩) ⟨x', ⟨0, b0, f0⟩, xs⟩
    set σ := Function.invFunOn s (ball 0 1) with hσ
    have g1 : ∀ z ∈ ball (0 : ℂ) 1, σ (f z) ∈ ball (0 : ℂ) 1 ∧ s (σ (f z)) = f z := fun z hz => by
      obtain ⟨ξ, a1, a2⟩ := st (mem_image_of_mem _ hz)
      rw [← a2, hσ, Δ.dk.inj.leftInvOn_invFunOn a1]; exact ⟨a1, rfl⟩
    have g2 : MapsTo (fun z => σ (f z)) (ball 0 1) (ball 0 1 \ K₀) := fun z hz => ⟨(g1 z hz).1, fun h1 => by
      have h2 := ((Δ.dk.mem _ (g1 z hz).1).1 h1).2
      rw [(g1 z hz).2] at h2; exact hY z (mem_ball1.1 hz) h2⟩
    have g3 : ContinuousOn (fun z => σ (f z)) (ball 0 1) := (inv_holo Δ.dk.self.1 Δ.dk.inj isOpen_ball).continuousOn.comp f1.1.continuousOn fun z hz => st (mem_image_of_mem _ hz)
    -- the start
    obtain ⟨w, w1, w2⟩ := F.ac.surj _ (g2 b0)
    have pw : ∀ w ∈ S m, ∀ z ∈ ball (0 : ℂ) 1, B w = σ (f z) → p (Ψ w) = p (mob x (r * z)) ∧ gg v (s (B w)) = gg v (f z) := fun w hw z hz e1 => by
      rw [F.eq w hw, e1, (g1 z hz).2, (f2 z (mem_ball1.1 hz)).1]; exact ⟨rfl, rfl⟩
    obtain ⟨e1, e2⟩ := pw w w1 0 b0 w2
    rw [m0] at e1
    have h1 := H.low_pts ht T t8 Δ F w1 (by rw [e1]; exact hx.2.1) (by rw [e2]; exact fD 0 h00)
    obtain ⟨n, hn⟩ := H.lp_tn_uniq h1 hx e1
    obtain ⟨ζ, a1, a2, -, a3⟩ := F.turn w w1
    rw [← a2, tn_l (H.sb j) a1, a3 n] at hn
    have w3 := add_int_S w1 n
    have w4 : B (w + n) = σ (f 0) := by
      have h2 := shift_int (L := B) (c := 0) (fun z hz => by rw [F.ac.period z hz, add_zero]) n w w1
      rw [mul_zero, add_zero] at h2; exact h2.trans w2
    -- the lift
    obtain ⟨M, M1, M2, M3, M4⟩ := F.ac.lift _ (convex_ball _ _) _ g3 g2 0 b0 (w + n) w3 w4
    have key := lift_eq (convex_ball (0 : ℂ) 1).isPreconnected (q := p) (f := fun z => Ψ (M z)) (g := fun z => mob x (r * z)) (F.cont.comp M1 M2) mS.1.continuousOn (fun z hz => H.U.inj_near (F.lt _ (M2 hz)))
      (fun z hz => (pw _ (M2 hz) z hz (M3 z hz)).1) b0 (by simp only [M4]; rw [m0]; exact hn.symm) z₀ (mem_ball1.2 z1')
    simp only [my] at key
    have zb := mem_ball1.2 z1'
    obtain ⟨-, e4⟩ := pw _ (M2 zb) z₀ zb (M3 z₀ zb)
    exact hyn (key ▸ H.low_pts ht T t8 Δ F (M2 zb) (by rw [key]; exact hyQ) (by rw [e4]; exact fD z₀ z1'))
  -- the point of the next level
  obtain ⟨u, v1, v2⟩ := lp_surj H.wd H.pt gQ fun h1 => near (.inl h1)
  obtain ⟨n, hn⟩ := H.ovr v1 xQ v2
  set u' := tn (l (j + 1)) (h (j + 1)) n u
  have v3 : u' ∈ Lp Y Q p (j + 1) := H.lp_tn n v1
  have v4 := lp_map H.wd H.pt H.g1 H.g0 H.p1 H.p0 H.eq j v3
  obtain ⟨n', hn'⟩ := H.lp_tn_uniq v4 hx (by rw [(H.eq _ v3.1).2, hn, x2])
  rw [← H.tn_G j n' v3.1] at hn'
  have a1 := H.lp_tn (Sy.dg j k * n') v3
  set x₁ := tn (l (j + 1)) (h (j + 1)) (Sy.dg j k * n') u'
  have a2 : pr x₁ = x' := H.wd.inj_X (H.p1.lt a1.1) x1' (by rw [← (H.eq _ a1.1).2, ← hn']; exact hpX) (by rw [← (H.eq _ a1.1).2, ← hn', x2])
  have a3 : p x₁ = gg v x' := by rw [← a2, H.eq' _ a1.1]
  -- no hole on the way
  have gΩ : MapsTo (fun z => gg v (f z)) (ball 0 1) (ball 0 1 \ ⋃ i, Y i) := fun z hz => by
    refine ⟨mem_ball1.2 (norm_mob_lt H.wd.v_lt (Wd.sq_lt (f1.lt (mem_ball1.1 hz)))), fun h1 => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    have h2 := far' i _ hi (gg v x') (by rw [norm_sub_rev]; exact (f2 z (mem_ball1.1 hz)).2)
    by_cases hij : i = j + 1
    · subst hij; exact near h2
    rcases h2 with h2 | ⟨ζ, b1, b2⟩
    · have h3 := H.pt.meet i (j + 1) hij ⟨H.pt.hole i h2, gQ⟩
      rw [mem_singleton_iff] at h3
      exact H.wd.zero_Y (h3 ▸ mem_iUnion.2 ⟨i, h2⟩)
    · have b3 : ζ ∈ S (h i / 2) := S_mono (by linarith [t8 i, H.hh i]) b1
      have b4 := half_sub (H.hh i) b3
      obtain ⟨γ, c1, c2⟩ := dc_ex H.U ((H.sb i).lt b4) a1.1 (by rw [a3, (H.lf i).2 ζ b4, b2])
      obtain ⟨e', c3, c4⟩ := H.other T c1 b3 (j := j + 1) (by rw [c2]; exact a1) fun h => absurd h hij
      have := ht i ζ b4 e' c3 c4
      linarith [b1.2]
  -- the lift
  obtain ⟨Λ, L1, L2, L3, L4⟩ := H.U.lift (fun z => gg v (f z)) (H.wd.gg_holo.comp f1.1 f1.2) gΩ 0 b0 x₁ (mem_ball1.2 a1.1) (by rw [a3, f0])
  have LS : Self Λ := ⟨L1, L2⟩
  have pL := lift_eq (convex_ball (0 : ℂ) 1).isPreconnected (q := fun x : ℂ => x ^ 2) (f := fun z => pr (Λ z)) (g := f) (H.p1.comp LS).1.continuousOn f1.1.continuousOn (fun z hz => Bus.sq_near (H.pr_ne (mem_ball1.1 (L2 hz)))) (fun z hz => by
    have h1 := mem_ball1.1 (L2 hz)
    rcases H.wd.gg_eq (H.p1.lt h1) (f1.lt (mem_ball1.1 hz)) (by rw [H.eq' _ h1, L3 z hz]) with e1 | e1
    · simp only [e1]
    · simp only [e1, neg_sq]) b0 (by simp only [L4, a2, f0])
  have hGL : ∀ z, ‖z‖ < 1 → G (Λ z) = mob x (r * z) := lft_eq H.U (H.g1.comp LS) mS (fun z hz => by
    have h1 : pr (Λ z) = f z := pL z (mem_ball1.2 hz)
    rw [(H.eq _ (LS.lt hz)).2, h1, (f2 z hz).1]) h00 (by rw [L4, m0]; exact hn'.symm)
  have yL := hGL z₀ z1'
  rw [my] at yL
  refine ⟨x₁, a1, Λ z₀, LS.lt z1', ?_, hn'.symm, yL, ?_⟩
  · rw [L3 z₀ (mem_ball1.2 z1'), ← H.pt.step j]
    exact mem_image_of_mem _ ⟨f1.lt z1', by rw [(f2 z₀ z1').1, my]; exact hyQ⟩
  · have h1 := LS.dd h00 z1'
    rw [L4] at h1
    refine (h1.trans (dd_half z1)).trans ?_
    rw [nz, show 4 * (‖u₀‖ / r) = 4 / r * ‖u₀‖ by ring]
    gcongr

/-- the system of a bush, with the height bound and the gap -/
theorem gap_sy (b : ℕ) (K : ℝ) (hK : 0 < K) : ∃ C θ κ δ C' D₀ ε : ℝ, 0 ≤ D₀ ∧ 0 < ε ∧ ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → Ptl X Y v k ι Q → ∃ pr G l, Sy C θ κ δ K X Y Q h P h₀ P₀ p hX R v a k ι e pr G l ∧ Sy.Top Y Q h p l D₀ ∧ (∀ j, h j ≤ C') ∧
      ∀ j, ∀ x ∈ Lp Y Q p j, ∀ y, ‖y‖ < 1 → p y ∈ Q j → y ∉ Lp Y Q p j → ε < dd x y := by
  obtain ⟨C, θ, κ, δ, c1, t0, t1, k0, d0, hS⟩ := exists_sy b K hK
  obtain ⟨D₁, hD⟩ := bound C θ κ δ c1 t0 t1 k0 d0
  obtain ⟨d, d0', C', -, hc⟩ := Pt.consts b K hK
  obtain ⟨r, r0, L, L1, hL⟩ := lft_of K C C' (max D₁ 0) d hK d0'
  obtain ⟨ε, e0, he⟩ := gap C (max D₁ 0) δ r L (le_max_right _ _) d0 r0 L1
  refine ⟨C, θ, κ, δ, C', max D₁ 0, ε, le_max_right _ _, e0, fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq H T => ?_⟩
  obtain ⟨pr, G, l, hs⟩ := hS q X Y Q h P h₀ P₀ p hX R v a k ι e hq H T
  have hT : Sy.Top Y Q h p l (max D₁ 0) := fun j u h1 h2 => (hD hs j u h1 h2).trans (le_max_left _ _)
  obtain ⟨k1, k2, -⟩ := hc q X Y h P h₀ P₀ p hX R v a k ι e hq H
  have hC : ∀ j, h j ≤ C' := fun j => (k2 (some j)).2
  exact ⟨pr, G, l, hs, hT, hC, he hs hT (hL hs hT hC k1)⟩

/-- **No narrow gaps**: the constants depend on `b` and `K` only -/
theorem gap_of (b : ℕ) (K : ℝ) (hK : 0 < K) : ∃ D₀ ≥ (0 : ℝ), ∃ ε > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y Q : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ) (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ),
    q ≤ b → Wd K X Y h P h₀ P₀ p hX R v a k ι e → Ptl X Y v k ι Q → ∃ l : ZMod q → ℂ → ℂ, (∀ j, CL Y Q h P p j (l j)) ∧ Sy.Top Y Q h p l D₀ ∧
      ∀ j, ∀ x ∈ Lp Y Q p j, ∀ y, ‖y‖ < 1 → p y ∈ Q j → y ∉ Lp Y Q p j → ε < dd x y := by
  obtain ⟨C, θ, κ, δ, C', D₀, ε, h0, e0, H⟩ := gap_sy b K hK
  refine ⟨D₀, h0, ε, e0, fun q _ X Y Q h P h₀ P₀ p hX R v a k ι e hq h1 T => ?_⟩
  obtain ⟨pr, G, l, hs, hT, -, hg⟩ := H q X Y Q h P h₀ P₀ p hX R v a k ι e hq h1 T
  exact ⟨l, hs.cl, hT, hg⟩

end MLC.Mx

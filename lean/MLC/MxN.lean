module

public import MLC.MxM

@[expose] public section

/-! # Deck maps and turns

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.2 and 3.3.

* `Dc p γ`: `γ` is a deck map of `p`; two that agree at a point are equal; every two points of a fibre are joined by one; they have inverses;
* `tn l h s`: the turn of the strip `l` by `s`;
* `ft l h u`: the foot of `u` on the middle line of `l`; `ft_le`: it is the nearest point of the line;
* `cross`: a segment from one side of a middle line to the other crosses it. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-- a deck map -/
def Dc (p γ : ℂ → ℂ) : Prop := Self γ ∧ ∀ u, ‖u‖ < 1 → p (γ u) = p u

section
variable {Ω : Set ℂ} {p γ γ' : ℂ → ℂ}

lemma Dc.lt (h : Dc p γ) {u : ℂ} (hu : ‖u‖ < 1) : ‖γ u‖ < 1 := h.1.lt hu
lemma Dc.comp (h : Dc p γ) (h' : Dc p γ') : Dc p fun u => γ (γ' u) := ⟨h.1.comp h'.1, fun u hu => by rw [h.2 _ (h'.lt hu), h'.2 u hu]⟩
lemma dc_id : Dc p fun u => u := ⟨⟨differentiableOn_id, fun _ h => h⟩, fun _ _ => rfl⟩

/-- two lifts that agree at a point -/
lemma lft_eq (hp : Univ Ω p) {F G : ℂ → ℂ} (hF : Self F) (hG : Self G) (h : ∀ u, ‖u‖ < 1 → p (F u) = p (G u)) {x : ℂ} (hx : ‖x‖ < 1) (h0 : F x = G x) : ∀ u, ‖u‖ < 1 → F u = G u := fun u hu =>
  lift_eq (convex_ball (0 : ℂ) 1).isPreconnected hF.1.continuousOn hG.1.continuousOn (fun _ hz => hp.inj_near (hF.lt (mem_ball1.1 hz))) (fun z hz => h z (mem_ball1.1 hz)) (mem_ball1.2 hx) h0 u (mem_ball1.2 hu)

lemma dc_eq (hp : Univ Ω p) (h : Dc p γ) (h' : Dc p γ') {x : ℂ} (hx : ‖x‖ < 1) (h0 : γ x = γ' x) : ∀ u, ‖u‖ < 1 → γ u = γ' u :=
  lft_eq hp h.1 h'.1 (fun u hu => by rw [h.2 u hu, h'.2 u hu]) hx h0

lemma dc_ex (hp : Univ Ω p) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (h : p y = p x) : ∃ γ, Dc p γ ∧ γ x = y := by
  obtain ⟨F, f1, f2, f3, f4⟩ := hp.lift p hp.diff hp.maps x (mem_ball1.2 hx) y (mem_ball1.2 hy) h
  exact ⟨F, ⟨⟨f1, f2⟩, fun u hu => f3 u (mem_ball1.2 hu)⟩, f4⟩

lemma dc_inv (hp : Univ Ω p) (h : Dc p γ) : ∃ γ', Dc p γ' ∧ (∀ u, ‖u‖ < 1 → γ' (γ u) = u) ∧ ∀ u, ‖u‖ < 1 → γ (γ' u) = u := by
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨γ', g1, g2⟩ := dc_ex hp (h.lt h0) h0 (h.2 0 h0).symm
  exact ⟨γ', g1, dc_eq hp (g1.comp h) dc_id h0 g2, dc_eq hp (h.comp g1) dc_id (h.lt h0) (by simp only [g2])⟩

lemma dc_dd (hp : Univ Ω p) (h : Dc p γ) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : dd (γ x) (γ y) = dd x y := by
  obtain ⟨γ', g1, g2, -⟩ := dc_inv hp h
  refine le_antisymm (h.1.dd hx hy) ?_
  have := g1.1.dd (h.lt hx) (h.lt hy)
  rwa [g2 x hx, g2 y hy] at this

end

/-- the coordinate in a strip -/
def co (l : ℂ → ℂ) (h : ℝ) (u : ℂ) : ℂ := Function.invFunOn l (S h) u
/-- the turn of a strip -/
def tn (l : ℂ → ℂ) (h : ℝ) (s : ℤ) (u : ℂ) : ℂ := l (co l h u + s)
/-- the foot on the middle line -/
def ft (l : ℂ → ℂ) (h : ℝ) (u : ℂ) : ℂ := l ((co l h u).re + h / 2 * I)

section
variable {l : ℂ → ℂ} {h : ℝ}

lemma co_mem (hl : Sb h l) {u : ℂ} (hu : ‖u‖ < 1) : co l h u ∈ S h ∧ l (co l h u) = u := by
  have h1 : ∃ a ∈ S h, l a = u := by have := mem_ball1.2 hu; rw [← hl.2.2] at this; exact this
  exact ⟨Function.invFunOn_mem h1, Function.invFunOn_eq h1⟩
lemma co_l (hl : Sb h l) {ζ : ℂ} (hζ : ζ ∈ S h) : co l h (l ζ) = ζ := hl.2.1.leftInvOn_invFunOn hζ
lemma tn_l (hl : Sb h l) {ζ : ℂ} (hζ : ζ ∈ S h) (s : ℤ) : tn l h s (l ζ) = l (ζ + s) := by rw [tn, co_l hl hζ]
lemma ft_l (hl : Sb h l) {ζ : ℂ} (hζ : ζ ∈ S h) : ft l h (l ζ) = l (ζ.re + h / 2 * I) := by rw [ft, co_l hl hζ]

lemma foot_mem (hh : 0 < h) (x : ℝ) : (x + h / 2 * I : ℂ).im = h / 2 ∧ (x + h / 2 * I : ℂ) ∈ S h := by
  have : (x + h / 2 * I : ℂ).im = h / 2 := by simp
  exact ⟨this, mid_mem' hh this⟩

lemma ft_line (hh : 0 < h) (u : ℂ) : ft l h u ∈ line l h := ⟨_, (foot_mem hh _).1, rfl⟩

lemma line_lt (hh : 0 < h) (hl : Sb h l) {u : ℂ} (hu : u ∈ line l h) : ‖u‖ < 1 := by obtain ⟨z, hz, rfl⟩ := hu; exact hl.lt (mid_mem' hh hz)

/-- **the foot is the nearest point of the line** -/
theorem ft_le (hh : 0 < h) (hl : Sb h l) {u w : ℂ} (hu : ‖u‖ < 1) (hw : w ∈ line l h) : dd u (ft l h u) ≤ dd u w := by
  obtain ⟨z, hz, rfl⟩ := hw
  obtain ⟨c1, c2⟩ := co_mem hl hu
  set ζ := co l h u with hζ
  have hf := (foot_mem hh ζ.re).2
  have hz' := mid_mem' hh hz
  rw [ft, ← hζ, ← c2, dd_sb hh hl c1 hf, dd_sb hh hl c1 hz']
  refine dd_le_dd (mem_ball1.1 (cs_mem hh c1)) (mem_ball1.1 (cs_mem hh hz')) ?_
  rw [pd_cs hh c1 hf, pd_cs hh c1 hz']
  -- the middle line is the imaginary axis
  have h0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have ax : ∀ w : ℂ, w.im = h / 2 → (exp (π * w / h)).re = 0 ∧ (exp (π * w / h)).im = Real.exp (π * w.re / h) := fun w hw => by
    rw [(exp_strip w).1, (exp_strip w).2, hw, show π * (h / 2) / h = π / 2 by field_simp, Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]; exact ⟨rfl, rfl⟩
  obtain ⟨a1, a2⟩ := ax _ (foot_mem hh ζ.re).1
  obtain ⟨b1, b2⟩ := ax _ hz
  rw [show (ζ.re + h / 2 * I : ℂ).re = ζ.re by simp] at a2
  have y0 := (exp_im hh c1).1
  have e1 : (exp (π * ζ / h)).re ^ 2 + (exp (π * ζ / h)).im ^ 2 = Real.exp (π * ζ.re / h) ^ 2 := by
    rw [(exp_strip ζ).1, (exp_strip ζ).2]; nlinarith [Real.sin_sq_add_cos_sq (π * ζ.im / h)]
  have r1 := Real.exp_pos (π * ζ.re / h)
  have r2 := Real.exp_pos (π * z.re / h)
  set Z := exp (π * ζ / h)
  set A := exp (π * (ζ.re + h / 2 * I : ℂ) / h)
  set B := exp (π * z / h)
  set r := Real.exp (π * ζ.re / h)
  set t := Real.exp (π * z.re / h)
  have sq : ∀ W : ℂ, ‖W‖ ^ 2 = W.re ^ 2 + W.im ^ 2 := fun W => by rw [← Complex.normSq_eq_norm_sq, normSq_apply]; ring
  have p1 : ∀ W : ℂ, 0 < W.im → 0 < ‖conj Z - W‖ := fun W hW => norm_pos_iff.2 fun e => by
    have := congrArg Complex.im e; simp at this; linarith
  rw [div_le_div_iff₀ (p1 A (a2 ▸ r1)) (p1 B (b2 ▸ r2)), ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow, mul_pow, sq, sq, sq, sq]
  simp only [sub_re, sub_im, conj_re, conj_im, a1, a2, b1, b2, sub_zero]
  have k : (Z.re ^ 2 + (Z.im - t) ^ 2) * (Z.re ^ 2 + (-Z.im - r) ^ 2) - (Z.re ^ 2 + (Z.im - r) ^ 2) * (Z.re ^ 2 + (-Z.im - t) ^ 2) = 4 * Z.im * r * (r - t) ^ 2 + 4 * Z.im * (r - t) * (Z.re ^ 2 + Z.im ^ 2 - r ^ 2) := by ring
  rw [e1, sub_self, mul_zero, add_zero] at k
  have : 0 ≤ 4 * Z.im * r * (r - t) ^ 2 := by positivity
  linarith

/-- the distance to the line is 1-Lipschitz -/
lemma ft_lip (hh : 0 < h) (hl : Sb h l) {u y : ℂ} (hu : ‖u‖ < 1) (hy : ‖y‖ < 1) : dd u (ft l h u) ≤ dd u y + dd y (ft l h y) :=
  (ft_le hh hl hu (ft_line hh y)).trans (dd_tri hu hy (line_lt hh hl (ft_line hh y)))

/-- the feet -/
lemma ft_dd (hh : 0 < h) (hl : Sb h l) (u y : ℂ) : dd (ft l h u) (ft l h y) = π / h * |(co l h u).re - (co l h y).re| := Pt.step hh hl _ _

/-- **a segment crosses the line** -/
theorem cross (hh : 0 < h) (hl : Sb h l) {w u : ℂ} (hw : ‖w‖ < 1) (hw' : w ∉ l '' S (h / 2)) (hu : u ∈ l '' S (h / 2)) : ∃ e ∈ line l h, dd w e + dd e u = dd w u := by
  have hu1 : ‖u‖ < 1 := by obtain ⟨z, hz, rfl⟩ := hu; exact hl.lt (half_sub hh hz)
  set g : ℝ → ℂ := fun t => mob w (t * mob (-w) u) with hg
  have hv := norm_mob_lt (norm_neg_lt hw) hu1
  have gs : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ seg w u := fun t ht => ray_mem hw hu1 ht
  have gc : ContinuousOn g (Icc 0 1) := by
    refine (differentiableOn_mob hw).continuousOn.comp (by fun_prop) fun t ht => mem_ball1.2 ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg (mob (-w) u)]
  have cc : ContinuousOn (co l h) (ball 0 1) := by have := (inv_holo hl.1 hl.2.1 (isOpen_S h)).continuousOn; rwa [hl.2.2] at this
  have fc : ContinuousOn (fun t => (co l h (g t)).im) (Icc 0 1) := continuous_im.comp_continuousOn (cc.comp gc fun t ht => mem_ball1.2 (gs t ht).1)
  have g0 : g 0 = w := by change mob w ((0 : ℝ) * mob (-w) u) = w; rw [ofReal_zero, zero_mul, mob_zero]
  have g1 : g 1 = u := by change mob w ((1 : ℝ) * mob (-w) u) = u; rw [ofReal_one, one_mul]; exact mob_neg_mob hw hu1
  have f0 : h / 2 ≤ (co l h (g 0)).im := by
    rw [g0]; by_contra! h1
    obtain ⟨c1, c2⟩ := co_mem hl hw
    exact hw' ⟨_, ⟨c1.1, h1⟩, c2⟩
  have f1 : (co l h (g 1)).im ≤ h / 2 := by
    rw [g1]; obtain ⟨z, hz, rfl⟩ := hu
    rw [co_l hl (half_sub hh hz)]; exact hz.2.le
  obtain ⟨t, t1, t2⟩ := intermediate_value_Icc' zero_le_one fc ⟨f1, f0⟩
  obtain ⟨h1, h2⟩ := gs t t1
  exact ⟨g t, ⟨_, t2, (co_mem hl h1).2⟩, h2⟩

end

section
variable {Ω F' : Set ℂ} {p P l : ℂ → ℂ} {h : ℝ}

lemma tn_dc (hP : ∀ z ∈ S h, P (z + 1) = P z) (hl : l ∈ Lfs p P h) (s : ℤ) : Dc p (tn l h s) := by
  have hc : MapsTo (co l h) (ball 0 1) (S h) := fun u hu => (co_mem hl.1 (mem_ball1.1 hu)).1
  have hi : DifferentiableOn ℂ (co l h) (ball 0 1) := by have := inv_holo hl.1.1 hl.1.2.1 (isOpen_S h); rwa [hl.1.2.2] at this
  refine ⟨⟨hl.1.1.comp (hi.add_const _) fun u hu => add_int_S (hc hu) s, fun u hu => mem_ball1.2 (hl.1.lt (add_int_S (hc hu) s))⟩, fun u hu => ?_⟩
  obtain ⟨c1, c2⟩ := co_mem hl.1 hu
  rw [tn, hl.2 _ (add_int_S c1 s), shift_int (L := P) (c := 0) (fun z hz => by rw [hP z hz, add_zero]) s _ c1, mul_zero, add_zero, ← hl.2 _ c1, c2]

lemma tn_add (hl : Sb h l) (s t : ℤ) {u : ℂ} (hu : ‖u‖ < 1) : tn l h s (tn l h t u) = tn l h (s + t) u := by
  obtain ⟨c1, -⟩ := co_mem hl hu
  rw [tn, tn, co_l hl (add_int_S c1 t), tn]; congr 1; push_cast; ring

lemma tn_zero (hl : Sb h l) {u : ℂ} (hu : ‖u‖ < 1) : tn l h 0 u = u := by rw [tn, Int.cast_zero, add_zero, (co_mem hl hu).2]

lemma tn_low (hl : Sb h l) (s : ℤ) {u : ℂ} (hh : 0 < h) (hu : u ∈ l '' S (h / 2)) : tn l h s u ∈ l '' S (h / 2) := by
  obtain ⟨z, hz, rfl⟩ := hu
  rw [tn_l hl (half_sub hh hz)]; exact mem_image_of_mem _ (add_int_S hz s)

lemma tn_line (hl : Sb h l) (s : ℤ) {u : ℂ} (hh : 0 < h) (hu : u ∈ line l h) : tn l h s u ∈ line l h := by
  obtain ⟨z, hz, rfl⟩ := hu
  rw [tn_l hl (mid_mem' hh hz)]; exact ⟨_, by simpa using hz, rfl⟩

lemma tn_ft (hl : Sb h l) (s : ℤ) {u : ℂ} (hu : ‖u‖ < 1) : ft l h (tn l h s u) = tn l h s (ft l h u) := by
  obtain ⟨c1, -⟩ := co_mem hl hu
  have hh : 0 < h := c1.1.trans c1.2
  rw [tn, ft_l hl (add_int_S c1 s), ft, tn_l hl (foot_mem hh _).2]; congr 1; simp; ring

end

end MLC.Mx

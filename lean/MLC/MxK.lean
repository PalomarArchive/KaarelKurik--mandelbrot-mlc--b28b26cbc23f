module

public import MLC.MxJ

@[expose] public section

/-! # Low points go to low points

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.2.
 -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus

noncomputable section
namespace MLC.Mx

/-! ## 2. The filled ring -/

section
variable {Y Ω K₀ : Set ℂ} {P f B : ℂ → ℂ} {h m : ℝ} {x₀ : ℂ}

/-- **the lift over the punctured disk**: `f` maps the disk to `Y ∪ Ω`, `K₀` to `Y`; `B` is the annular covering at `K₀`. The lift that starts low is low near `K₀`, and it commutes with the turns. -/
theorem fill_lift (A : AC Y Ω P h) {F : Filter ℂ} (A' : AF Ω F P h) (hY : Cont Y) (hd : Disjoint Y Ω) (ho : IsOpen (Y ∪ Ω)) (hce : ∀ z w : ℂ, 0 < z.im → z.im ≤ h / 2 → w ∈ S (h / 2) → P z = P w → ∃ n : ℤ, w = z + n)
    (AB : AC K₀ (ball 0 1 \ K₀) B m) (hK : Cont K₀) (hKs : K₀ ⊆ ball 0 1) (hf : DifferentiableOn ℂ f (ball 0 1)) (hfm : MapsTo f (ball 0 1 \ K₀) Ω) (hfK : MapsTo f K₀ Y) (hx : x₀ ∈ K₀) (hx1 : ∀ x, ‖x‖ < 1 → f x = f x₀ → x = x₀)
    (hx2 : deriv f x₀ ≠ 0) : ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ (S m) ∧ MapsTo Λ (S m) (S h) ∧ (∀ w ∈ S m, P (Λ w) = f (B w)) ∧ (∀ w ∈ S m, Λ (w + 1) = Λ w + 1) ∧ ∀ t > 0, ∃ ε > 0, ∀ w ∈ S m, w.im < ε → (Λ w).im < t := by
  have hh := A.h_pos
  have hm := AB.h_pos
  have hBb : MapsTo B (S m) (ball 0 1) := fun w hw => (AB.maps hw).1
  have near : ∀ t > 0, ∃ ε > 0, ∀ w ∈ S m, w.im < ε → ∃ ζ ∈ S h, ζ.im < t ∧ P ζ = f (B w) := fun t ht => by
    obtain ⟨O, o1, o2, o3⟩ := A.onto t ht
    obtain ⟨ε, e0, e1⟩ := AB.low _ (hf.continuousOn.isOpen_inter_preimage isOpen_ball o1) fun x hx => ⟨hKs hx, o2 (hfK hx)⟩
    exact ⟨ε, e0, fun w hw h1 => o3 _ (e1 w hw h1).2 fun h2 => disjoint_left.1 hd h2 (hfm (AB.maps hw))⟩
  obtain ⟨ε₀', e0', he'⟩ := near (h / 2) (by linarith)
  set ε₀ := min ε₀' m with hε₀
  have e0 : 0 < ε₀ := lt_min e0' hm
  have hs : S ε₀ ⊆ S m := S_mono (min_le_right _ _)
  have he : ∀ w ∈ S ε₀, ∃ ζ ∈ S (h / 2), P ζ = f (B w) := fun w hw => by
    obtain ⟨ζ, h1, h2, h3⟩ := he' w (hs hw) (hw.2.trans_le (min_le_left _ _)); exact ⟨ζ, ⟨h1.1, h2⟩, h3⟩
  obtain ⟨w1, -⟩ := low_mem e0
  set w₀ : ℂ := ε₀ / 2 * I
  obtain ⟨ζ₀, z1, z2⟩ := he w₀ w1
  obtain ⟨Λ, a1, a2, a3, a4⟩ := A'.lift (S m) (isOpen_S m) (convex_S m) (fun w => f (B w)) (hf.comp AB.diff hBb) (fun w hw => hfm (AB.maps hw)) w₀ (hs w1) ζ₀ ⟨z1.1, by linarith [z1.2]⟩ z2
  -- low points are low
  have low : S ε₀ ⊆ Λ ⁻¹' S (h / 2) := by
    have hO : IsOpen (S m ∩ Λ ⁻¹' S (h / 2)) := a1.continuousOn.isOpen_inter_preimage (isOpen_S m) (isOpen_S _)
    refine ((convex_S ε₀).isPreconnected.subset_of_closure_inter_subset hO ⟨w₀, w1, hs w1, by rw [mem_preimage, a4]; exact z1⟩ ?_).trans inter_subset_right
    rintro w ⟨h1, h2⟩
    refine ⟨hs h2, ?_⟩
    have hc := (a1.continuousOn w (hs h2)).continuousAt ((isOpen_S m).mem_nhds (hs h2))
    have h3 : (Λ w).im ≤ h / 2 := closure_minimal (s := Λ '' (S m ∩ Λ ⁻¹' S (h / 2))) (t := {z : ℂ | z.im ≤ h / 2}) (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2.le) (isClosed_le continuous_im continuous_const) (hc.continuousWithinAt.mem_closure_image h1)
    obtain ⟨ζ, k1, k2⟩ := he w h2
    obtain ⟨n, hn⟩ := hce _ ζ (a2 (hs h2)).1 h3 k1 (by rw [a3 w (hs h2), k2])
    have : ζ.im = (Λ w).im := by rw [hn]; simp
    exact ⟨(a2 (hs h2)).1, this ▸ k1.2⟩
  -- the turns
  obtain ⟨L, l1, l2, l3⟩ := ac_log A hY hd ho (hfK hx)
  obtain ⟨L', l1', l2', l3'⟩ := ac_log AB hK disjoint_sdiff_right (by rw [union_sdiff_cancel hKs]; exact isOpen_ball) hx
  have xb := hKs hx
  obtain ⟨g, g1, g2⟩ := Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨0, mem_ball_self one_pos⟩ (f := dslope f x₀) ((differentiableOn_dslope (isOpen_ball.mem_nhds xb)).2 hf) fun z hz h0 => by
    rcases eq_or_ne z x₀ with rfl | hne
    · rw [dslope_same] at h0; exact hx2 h0
    · rw [dslope_of_ne _ hne, slope_def_field, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact hne (hx1 z (mem_ball1.1 hz) (sub_eq_zero.1 h0))
      · exact hne (sub_eq_zero.1 h0)
  have t1 := shift_one (d := 1) (m := ε₀) (m' := h / 2) (Q := P) (B := fun w => f (B w)) (Θ := Λ) (L := L) (LB := fun w => L' w + g (B w)) (y := f x₀) (fun z hz w hw e => hce z w hz.1 hz.2.le hw e) (l1.mono (S_mono (by linarith)))
    (fun z hz => l2 z (S_mono (by linarith) hz)) (fun z hz => l3 z (S_mono (by linarith) hz)) (a1.continuousOn.mono hs) low (fun z hz => a3 z (hs hz)) (fun z hz => by simp only [Nat.cast_one, AB.period z (hs hz)])
    ((l1'.mono hs).add (g1.continuousOn.comp (AB.diff.continuousOn.mono hs) (hBb.mono_left hs))) (fun z hz => by
      have := sub_smul_dslope f x₀ (B z)
      rw [exp_add, l2' z (hs hz), g2 _ (hBb (hs hz)), ← smul_eq_mul, this]) (fun z hz => by simp only [Nat.cast_one, AB.period z (hs hz), l3' z (hs hz)]; ring)
  have ad : MapsTo (fun w : ℂ => w + 1) (S m) (S m) := fun z hz => by simpa using add_int_S hz 1
  have t2 : ∀ w ∈ S m, Λ (w + 1) = Λ w + 1 := by
    refine lift_eq (convex_S m).isPreconnected (q := P) (f := fun w => Λ (w + 1)) (g := fun w => Λ w + 1) (a1.continuousOn.comp (by fun_prop) ad) (a1.continuousOn.add continuousOn_const) (fun w hw => A'.inj_near (a2 (ad hw))) (fun w hw => ?_) (hs w1) (by simpa using t1 w₀ w1)
    rw [a3 _ (ad hw), A.period _ (a2 hw), a3 w hw, AB.period w hw]
  refine ⟨Λ, a1, a2, a3, t2, fun t ht => ?_⟩
  obtain ⟨ε, e1, e2⟩ := near (min t (h / 2)) (lt_min ht (by linarith))
  refine ⟨min ε ε₀, lt_min e1 e0, fun w hw h1 => ?_⟩
  obtain ⟨ζ, k1, k2, k3⟩ := e2 w hw (h1.trans_le (min_le_left _ _))
  have h2 := low (show w ∈ S ε₀ from ⟨hw.1, h1.trans_le (min_le_right _ _)⟩)
  obtain ⟨n, hn⟩ := hce _ ζ h2.1 h2.2.le ⟨k1.1, k2.trans_le (min_le_right _ _)⟩ (by rw [a3 w hw, k3])
  have : ζ.im = (Λ w).im := by rw [hn]; simp
  exact this ▸ k2.trans_le (min_le_left _ _)

end

/-- the angle: a sine bounded below -/
lemma sin_le_im {κ h y : ℝ} (hh : 0 < h) (hy : y < h) (h1 : κ ≤ Real.sin (π * y / h)) : y ≤ (1 - κ / π) * h := by
  have hp := Real.pi_pos
  have h2 : Real.sin (π * y / h) = Real.sin (π * (1 - y / h)) := by rw [← Real.sin_pi_sub]; congr 1; ring
  have h3 : 0 ≤ π * (1 - y / h) := mul_nonneg hp.le (by rw [sub_nonneg, div_le_one hh]; exact hy.le)
  have h4 := h1.trans (h2.le.trans (Real.sin_le h3))
  have h5 : κ / π ≤ 1 - y / h := by rw [div_le_iff₀ hp]; linarith
  have h6 : y / h ≤ 1 - κ / π := by linarith
  rwa [div_le_iff₀ hh] at h6

/-- **the lemma of Schwarz and Pick for strips** -/
lemma strip_dd {m h : ℝ} (hm : 0 < m) (hh : 0 < h) {Λ : ℂ → ℂ} (h1 : DifferentiableOn ℂ Λ (S m)) (h2 : MapsTo Λ (S m) (S h)) {z w : ℂ} (hz : z ∈ S m) (hw : w ∈ S m) : dd (cs h (Λ z)) (cs h (Λ w)) ≤ dd (cs m z) (cs m w) := by
  have hJ : Self fun u => cs h (Λ (ds m u)) := ⟨(sb_cs hh).1.comp (h1.comp (ds_diff m) fun u hu => ds_mem hm hu) fun u hu => h2 (ds_mem hm hu), fun u hu => cs_mem hh (h2 (ds_mem hm hu))⟩
  have := hJ.dd (mem_ball1.1 (cs_mem hm hz)) (mem_ball1.1 (cs_mem hm hw))
  simpa only [ds_cs hm hz, ds_cs hm hw] using this

/-- continuous lifts of holomorphic maps are holomorphic -/
lemma holo_lift {K Y U : Set ℂ} {P g G : ℂ → ℂ} {h : ℝ} (A : AC K Y P h) (hg : DifferentiableOn ℂ g U) (h1 : ContinuousOn G U) (h2 : MapsTo G U (S h)) (h3 : ∀ z ∈ U, P (G z) = g z) (hU : IsOpen U := by exact isOpen_S _) : DifferentiableOn ℂ G U := fun z hz => by
  have hP := (A.diff.differentiableAt ((isOpen_S h).mem_nhds (h2 hz))).hasDerivAt
  have hg' := (hg.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  exact (HasDerivAt.of_comp_left ((h1 z hz).continuousAt (hU.mem_nhds hz)) hP hg' (A.deriv_ne _ (h2 hz)) (by filter_upwards [hU.mem_nhds hz] with y hy using h3 y hy)).differentiableAt.differentiableWithinAt

/-- **the height on a round circle around `K₀`** -/
theorem circle_im (C ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) : ∃ c < 1, 0 < c ∧ ∀ (K₀ : Set ℂ) (B Λ : ℂ → ℂ) (h m : ℝ), h ≤ C → Cont K₀ → K₀ ⊆ closedBall 0 ρ → AC K₀ (ball 0 1 \ K₀) B m → (∀ z ∈ S m, ∀ w ∈ S m, B z = B w → ∃ n : ℤ, w = z + n) →
    DifferentiableOn ℂ Λ (S m) → MapsTo Λ (S m) (S h) → (∀ w ∈ S m, Λ (w + 1) = Λ w + 1) → ∀ w ∈ S m, ‖B w‖ = √ρ → (Λ w).im ≤ c * h := by
  have hp := Real.pi_pos
  have l0 : Real.log ρ < 0 := Real.log_neg h0 h1
  set μ := -Real.log ρ / (2 * π) with hμ
  have μ0 : 0 < μ := div_pos (by linarith) (by positivity)
  have eμ : 2 * π * μ = -Real.log ρ := by rw [hμ]; field_simp
  obtain ⟨κ, k0, hκ⟩ := mid_sin (π / μ) C
  refine ⟨max (1 - κ / π) (1 / 2), max_lt (by linarith [div_pos k0 hp]) (by norm_num), lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun K₀ B Λ h m hC hK hKρ AB hi d1 d2 d3 w hw hBw => ?_⟩
  have hm := AB.h_pos
  have hh : 0 < h := (d2 hw).1.trans (d2 hw).2
  -- the round ring
  set R : ℂ → ℂ := fun z => exp (-(2 * π * I) * z - 2 * π * μ) with hR
  have nR : ∀ z, ‖R z‖ = Real.exp (2 * π * (z.im - μ)) := fun z => by
    rw [hR, Complex.norm_exp]; congr 1; simp; ring
  have R1 : ∀ z ∈ S μ, ρ < ‖R z‖ ∧ ‖R z‖ < 1 := fun z hz => by
    rw [nR]; constructor
    · rw [← Real.exp_log h0, Real.exp_lt_exp]; nlinarith [mul_pos hp hz.1]
    · rw [Real.exp_lt_one_iff]; nlinarith [hz.2]
  have Rm : MapsTo R (S μ) (ball 0 1 \ K₀) := fun z hz => ⟨mem_ball1.2 (R1 z hz).2, fun h2 => by
    have := mem_closedBall_zero_iff.1 (hKρ h2); linarith [(R1 z hz).1]⟩
  have Rc : Continuous R := by fun_prop
  have hzμ : ((μ / 2 : ℝ) * I : ℂ) ∈ S μ := by constructor <;> simp <;> linarith
  obtain ⟨w₁, k1, k2⟩ := AB.surj _ (Rm hzμ)
  obtain ⟨ψ, p1, p2, p3, -⟩ := AB.lift (S μ) (convex_S μ) R Rc.continuousOn Rm _ hzμ w₁ k1 k2
  obtain ⟨x₀, hx⟩ := hK.conn.nonempty
  have hKb : K₀ ⊆ ball 0 1 := fun x hx => mem_ball1.2 ((mem_closedBall_zero_iff.1 (hKρ hx)).trans_lt h1)
  obtain ⟨L, l1, l2, l3⟩ := ac_log AB hK disjoint_sdiff_right (by rw [union_sdiff_cancel hKb]; exact isOpen_ball) hx
  have R0 : ∀ z, R z ≠ 0 := fun z => exp_ne_zero _
  have q1 : ∀ z ∈ S μ, 1 - x₀ / R z ∈ slitPlane := fun z hz => by
    refine .inl ?_
    have h2 : ‖x₀ / R z‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (R0 z))]; exact (mem_closedBall_zero_iff.1 (hKρ hx)).trans_lt (R1 z hz).1
    have h3 := Complex.re_le_norm (x₀ / R z)
    simp only [sub_re, one_re]; linarith
  have R2 : ∀ z, R (z + 1) = R z := fun z => by
    simp only [hR]; rw [show -(2 * π * I) * (z + 1) - 2 * π * μ = -(2 * π * I) * z - 2 * π * μ - 2 * π * I by ring, exp_sub, exp_two_pi_mul_I, div_one]
  have p4 := shift_one (d := 1) (m := μ) (m' := m) (Q := B) (B := R) (Θ := ψ) (L := L) (LB := fun z => -(2 * π * I) * z - 2 * π * μ + Complex.log (1 - x₀ / R z)) (y := x₀) hi l1 l2 l3 p1 p2 p3 (fun z _ => by simpa using R2 z)
    (ContinuousOn.add (by fun_prop) (ContinuousOn.clog (continuousOn_const.sub (continuousOn_const.div Rc.continuousOn fun z _ => R0 z)) q1)) (fun z hz => by
      rw [exp_add, exp_log (slitPlane_ne_zero (q1 z hz))]; change R z * _ = _; field_simp [R0 z]) (fun z hz => by simp only [Nat.cast_one, R2 z]; ring)
  -- the point of the circle
  obtain ⟨z, z1, z2⟩ : ∃ z : ℂ, z.im = μ / 2 ∧ R z = B w := by
    have hB0 : B w ≠ 0 := norm_pos_iff.1 (by rw [hBw]; exact Real.sqrt_pos.2 h0)
    refine ⟨(Complex.log (B w) + 2 * π * μ) / (-(2 * π * I)), ?_, ?_⟩
    · have e1 : (Complex.log (B w) + 2 * π * μ) / (-(2 * π * I)) = (Complex.log (B w) + 2 * π * μ) * I / ((2 * π : ℝ) : ℂ) := by
        push_cast; field_simp; rw [I_sq]; ring
      rw [e1, Complex.div_ofReal_im]
      have e2 : ((Complex.log (B w) + 2 * π * μ) * I).im = Real.log ‖B w‖ + 2 * π * μ := by simp [Complex.log_re]
      rw [e2, hBw, Real.log_sqrt h0.le, hμ]; field_simp; ring
    · simp only [hR]
      rw [mul_div_cancel₀ _ (by simp), add_sub_cancel_right, exp_log hB0]
  have hz : z ∈ S μ := mid_mem' μ0 z1
  have hz' : z + 1 ∈ S μ := by simpa using add_int_S hz 1
  obtain ⟨n, hn⟩ := hi _ (p2 hz) w hw (by rw [p3 z hz, z2])
  have e1 : (Λ w).im = (Λ (ψ z)).im := by
    rw [hn, shift_int (L := Λ) (c := 1) d3 n _ (p2 hz)]; simp
  -- the length of the turn
  have ψd : DifferentiableOn ℂ ψ (S μ) := holo_lift AB (by fun_prop) p1 p2 p3
  have hd := strip_dd μ0 hh (d1.comp ψd p2) (d2.comp p2) hz hz'
  have hs := step μ0 (sb_cs μ0) z.re (z.re + 1)
  have e2 : z = z.re + μ / 2 * I := eq_mid z1
  have e3 : z + 1 = ((z.re + 1 : ℝ) : ℂ) + μ / 2 * I := by push_cast; linear_combination e2
  rw [e2, show (z.re + μ / 2 * I : ℂ) + 1 = ((z.re + 1 : ℝ) : ℂ) + μ / 2 * I by push_cast; ring, hs, show |z.re - (z.re + 1)| = 1 by norm_num, mul_one, ← e3, ← e2] at hd
  simp only [Function.comp] at hd
  have p5 : ψ (z + 1) = ψ z + 1 := by simpa using p4 z hz
  rw [p5, d3 _ (p2 hz)] at hd
  have h5 := sin_le_im hh (d2 (p2 hz)).2 (hκ h hh hC (cs h) (sb_cs hh) _ (d2 (p2 hz)) hd)
  rw [e1]
  exact h5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le)

/-- **the maximum principle**: the height inside the circle -/
theorem disk_im {K₀ : Set ℂ} {B Λ : ℂ → ℂ} {h m r c : ℝ} (hr : r < 1) (hh : 0 < h) (hc : 0 < c) (AB : AC K₀ (ball 0 1 \ K₀) B m) (hK : IsClosed K₀) (hi : ∀ z ∈ S m, ∀ w ∈ S m, B z = B w → ∃ n : ℤ, w = z + n)
    (d1 : DifferentiableOn ℂ Λ (S m)) (d3 : ∀ w ∈ S m, Λ (w + 1) = Λ w + 1) (low : ∀ t > 0, ∃ ε > 0, ∀ w ∈ S m, w.im < ε → (Λ w).im < t) (circ : ∀ w ∈ S m, ‖B w‖ = r → (Λ w).im ≤ c * h) :
    ∀ w ∈ S m, ‖B w‖ ≤ r → (Λ w).im ≤ c * h := by
  intro w hw hBw
  by_contra! hlt
  have cr : ∀ {b : Set ℂ}, Convex ℝ b → b ⊆ ball 0 1 \ K₀ → ∀ w ∈ S m, B w ∈ b → ∃ G : ℂ → ℂ, ContinuousOn G b ∧ MapsTo G b (S m) ∧ (∀ y ∈ b, B (G y) = y) ∧ G (B w) = w := fun hb hs w hw h1 => AB.lift _ hb id continuousOn_id hs _ h1 w hw rfl
  have same : ∀ z ∈ S m, ∀ w ∈ S m, B z = B w → (Λ w).im = (Λ z).im := fun z hz w hw e => by
    obtain ⟨n, rfl⟩ := hi z hz w hw e
    rw [shift_int (L := Λ) (c := 1) d3 n z hz]; simp
  set U : ℂ → ℝ := fun ξ => (Λ (Function.invFunOn B (S m) ξ)).im with hU
  have U1 : ∀ w ∈ S m, U (B w) = (Λ w).im := fun w hw => by
    have h1 : ∃ a ∈ S m, B a = B w := ⟨w, hw, rfl⟩
    exact same _ hw _ (Function.invFunOn_mem h1) (Function.invFunOn_eq h1).symm
  have opn : IsOpen (ball (0 : ℂ) 1 \ K₀) := isOpen_ball.sdiff hK
  have Uc : ContinuousOn U (ball 0 1 \ K₀) := fun ξ hξ => by
    obtain ⟨δ, d0, hδ⟩ := Metric.isOpen_iff.1 opn ξ hξ
    obtain ⟨w', w1, rfl⟩ := AB.surj ξ hξ
    obtain ⟨G, g1, g2, g3, -⟩ := cr (convex_ball _ _) hδ w' w1 (mem_ball_self d0)
    have h1 : ContinuousOn (fun y => (Λ (G y)).im) (ball (B w') δ) := continuous_im.comp_continuousOn (d1.continuousOn.comp g1 g2)
    refine ((h1.congr fun y hy => ?_).continuousAt (ball_mem_nhds _ d0)).continuousWithinAt
    rw [← U1 _ (g2 hy), g3 y hy]
  obtain ⟨ε, e0, he⟩ := low (c * h) (mul_pos hc hh)
  obtain ⟨O, o1, o2, o3⟩ := AB.onto ε e0
  have Kc : IsCompact (closedBall (0 : ℂ) r \ O) := (isCompact_closedBall _ _).diff o1
  have Ks : closedBall (0 : ℂ) r \ O ⊆ ball 0 1 \ K₀ := fun x hx => ⟨mem_ball1.2 ((mem_closedBall_zero_iff.1 hx.1).trans_lt hr), fun h1 => hx.2 (o2 h1)⟩
  have out : ∀ w ∈ S m, B w ∈ O → (Λ w).im < c * h := fun w hw h1 => by
    obtain ⟨z, z1, z2, z3⟩ := o3 _ h1 (AB.maps hw).2
    rw [same z z1 w hw z3]; exact he z z1 z2
  have hwK : B w ∈ closedBall (0 : ℂ) r \ O := ⟨mem_closedBall_zero_iff.2 hBw, fun h1 => (out w hw h1).not_gt hlt⟩
  obtain ⟨ξ, x1, x2⟩ := Kc.exists_isMaxOn ⟨_, hwK⟩ (Uc.mono Ks)
  obtain ⟨w', w1, rfl⟩ := AB.surj ξ (Ks x1)
  have h1 : c * h < (Λ w').im := by have := x2 hwK; simp only [mem_ofPred_eq, U1 w hw, U1 w' w1] at this; exact hlt.trans_le this
  have h2 : ‖B w'‖ < r := lt_of_le_of_ne (mem_closedBall_zero_iff.1 x1.1) fun e => (circ w' w1 e).not_gt h1
  -- a local maximum
  have hS := (isOpen_S m).mem_nhds w1
  have hB : ContinuousAt B w' := (AB.diff.continuousOn w' w1).continuousAt hS
  have loc : ∀ᶠ z in 𝓝 w', (Λ z).im ≤ (Λ w').im := by
    filter_upwards [hS, hB.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h2))] with z hz h3
    by_cases h4 : B z ∈ O
    · exact ((out z hz h4).trans h1).le
    · have := x2 (⟨ball_subset_closedBall h3, h4⟩ : B z ∈ closedBall (0 : ℂ) r \ O); simpa only [mem_ofPred_eq, U1 z hz, U1 w' w1] using this
  have nE : ∀ z, ‖exp (-I * Λ z)‖ = Real.exp (Λ z).im := fun z => by rw [Complex.norm_exp]; congr 1; simp
  have hE : ∀ᶠ z in 𝓝 w', DifferentiableAt ℂ (fun z => exp (-I * Λ z)) z := by
    filter_upwards [hS] with z hz
    exact ((d1.differentiableAt ((isOpen_S m).mem_nhds hz)).const_mul _).cexp
  have hmax := Complex.eventually_eq_of_isLocalMax_norm hE (by filter_upwards [loc] with z hz; simp only [Function.comp, nE]; exact Real.exp_le_exp.2 hz)
  have hEd : DifferentiableOn ℂ (fun z => exp (-I * Λ z)) (S m) := ((differentiableOn_const _).mul d1).cexp
  have hcst := (hEd.analyticOnNhd (isOpen_S m)).eqOn_of_preconnected_of_eventuallyEq (g := fun _ => exp (-I * Λ w')) analyticOnNhd_const (convex_S m).isPreconnected w1 hmax
  have h5 := hcst (show w' + 1 ∈ S m by simpa using add_int_S w1 1)
  simp only [d3 w' w1] at h5
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h5
  have h6 : (1 : ℂ) = -((2 * π * n : ℝ) : ℂ) := by
    have : -I * 1 = n * (2 * π * I) := by linear_combination hn
    have h7 : I * ((1 : ℂ) + n * (2 * π)) = 0 := by linear_combination -this
    have := (mul_eq_zero.1 h7).resolve_left I_ne_zero
    push_cast; linear_combination this
  have h7 : (1 : ℝ) = -(2 * π * n) := by exact_mod_cast h6
  have h8 : (n : ℝ) < 0 := by by_contra! h; nlinarith [mul_nonneg Real.pi_pos.le h]
  have h9 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast h8 : n < 0)
  nlinarith [Real.pi_gt_three]

/-! ## 3. The filled ring of a petal -/

/-- the ring in `ball 0 1 ∖ K₀`, lifted to the disk: `B` is the covering of `ball 0 1 ∖ K₀`, `Ψ` the lift of `ι ∘ s ∘ B` that starts at the bottom of the strip `l` -/
structure Fil (p ι s l : ℂ → ℂ) (h : ℝ) (Y : Set ℂ) (K₀ : Set ℂ) (c r : ℝ) (m : ℝ) (B Ψ : ℂ → ℂ) : Prop where
  ac : AC K₀ (ball 0 1 \ K₀) B m
  inj : ∀ z ∈ S m, ∀ w ∈ S m, B z = B w → ∃ n : ℤ, w = z + n
  cont : ContinuousOn Ψ (S m)
  lt : ∀ w ∈ S m, ‖Ψ w‖ < 1
  eq : ∀ w ∈ S m, p (Ψ w) = ι (s (B w))
  turn : ∀ w ∈ S m, ∃ ζ ∈ S h, l ζ = Ψ w ∧ (‖B w‖ ≤ r → ζ.im ≤ c * h) ∧ ∀ n : ℤ, l (ζ + n) = Ψ (w + n)
  low : ∀ t > 0, ∃ ε > 0, ∀ w ∈ S m, w.im < ε → ∃ ζ ∈ S h, l ζ = Ψ w ∧ ζ.im < t

lemma nd_ball : Nd (ball (0 : ℂ) 1) :=
  ⟨isOpen_ball, ⟨⟨0, mem_ball_self one_pos⟩, (convex_ball _ _).isPreconnected⟩, isBounded_ball, by
    have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball (0 : ℂ) 1))⟩

/-- the domain without the continuum is connected -/
lemma sdiff_conn {N K₀ : Set ℂ} (hN : IsOpen N) (hNc : IsConnected N) (hNb : Bornology.IsBounded N) (hK : Cont K₀) (hKN : K₀ ⊆ N) : IsPreconnected (N \ K₀) := by
  obtain ⟨m, M, -, A⟩ := Pw.exists_annular_family hN hNc hNb (K := fun _ : Unit => K₀) (fun _ => hK.cpt) (fun _ => hK.conn) (fun _ => hK.full) (fun _ => hK.ntr) (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => hKN) ()
  rw [iUnion_const] at A
  have : N \ K₀ = M '' S m := Subset.antisymm (fun x hx => A.surj x hx) (by rintro _ ⟨z, hz, rfl⟩; exact A.maps hz)
  rw [this]; exact (convex_S m).isPreconnected.image _ A.diff.continuousOn

/-- the disk around `Yt ι (Y j)` over the funnel of `Y (j + 1)`, in a Riemann coordinate -/
structure Dk {q : ℕ} (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (v : ℂ) (ι : ℂ → ℂ) (j : ZMod q) (s : ℂ → ℂ) (K₀ : Set ℂ) : Prop where
  self : Self s
  inj : InjOn s (ball 0 1)
  val : ∀ ξ ∈ ball (0 : ℂ) 1, gg v (s ξ) ∈ D (Y (j + 1)) (P (j + 1)) (3 * h (j + 1) / 8)
  cont : Cont K₀
  sub : K₀ ⊆ ball 0 1
  mem : ∀ ξ ∈ ball (0 : ℂ) 1, ξ ∈ K₀ ↔ s ξ ∈ Yt ι (Y j)

theorem exists_fil (K C ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) : ∃ c < 1, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (X : Set ℂ) (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) (hX : ℝ) (R : ℂ → ℂ)
    (v a : ℂ) (k : ZMod q) (ι e : ℂ → ℂ), Wd K X Y h P h₀ P₀ p hX R v a k ι e → (∀ j, h j ≤ C) → ∀ (j : ZMod q) (s : ℂ → ℂ) (K₀ : Set ℂ), Dk Y h P v ι j s K₀ → K₀ ⊆ closedBall 0 ρ → ∀ l ∈ Lfs p (P j) (h j),
      ∃ m' B Ψ, Fil p ι s l (h j) (Y j) K₀ c (√ρ) m' B Ψ := by
  obtain ⟨c, c1, c0, hc⟩ := circle_im C ρ h0 h1
  refine ⟨c, c1, c0, fun q _ X Y h P h₀ P₀ p hX R v a k ι e H hC j s K₀ CP hKρ l hl => ?_⟩
  have F := H.bd.af_in hER j
  have hh := F.h_pos
  have hne : (ball 0 1 \ ⋃ j, Y j : Set ℂ).Nonempty := ⟨_, F.maps (Funnel.mid_mem F.h_pos)⟩
  have AY := FunnelFacts.AC_of (H.bd.inner j) H.bd.holes.isOpen ⟨hne, H.bd.holes.preconn hER⟩
  have hd : Disjoint (Y j) (ball 0 1 \ ⋃ j, Y j) := disjoint_left.2 fun x h1 h2 => h2.2 (mem_iUnion.2 ⟨j, h1⟩)
  obtain ⟨m', B, -, AB⟩ := Pw.exists_annular_family isOpen_ball nd_ball.conn nd_ball.bdd (K := fun _ : Unit => K₀) (fun _ => CP.cont.cpt) (fun _ => CP.cont.conn) (fun _ => CP.cont.full) (fun _ => CP.cont.ntr) (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => CP.sub) ()
  rw [iUnion_const] at AB
  have hi := Fl.ann isOpen_ball nd_ball.conn nd_ball.bdd nd_ball.hull CP.sub CP.cont.cpt CP.cont.conn CP.cont.full CP.cont.ntr AB
  -- the map
  have hf : DifferentiableOn ℂ (fun ξ => ι (s ξ)) (ball 0 1) := H.ι_holo.comp CP.self.1 CP.self.2
  have hfm : MapsTo (fun ξ => ι (s ξ)) (ball 0 1 \ K₀) (ball 0 1 \ ⋃ j, Y j) := fun ξ hξ => ⟨H.ι_maps (CP.self.2 hξ.1), fun h1 => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 h1
    have h2 : s ξ ∈ Yt ι (Y n) := ⟨CP.self.lt (mem_ball1.1 hξ.1), hn⟩
    have h3 := H.bd.hole_fn hER (H.gg_Yt h2) ((H.vd_disk (j + 1)).2.1 (CP.val ξ hξ.1))
    rw [← add_right_cancel (Option.some.inj h3)] at h2
    exact hξ.2 ((CP.mem ξ hξ.1).2 h2)⟩
  obtain ⟨x₀, xK⟩ := CP.cont.conn.nonempty
  have x1 := CP.sub xK
  have hsx := (CP.mem x₀ x1).1 xK
  have hsN : s x₀ ∈ Xt v X ∪ e '' S (1 / K) := .inl (H.Yt_sub j hsx)
  have hderiv : deriv (fun ξ => ι (s ξ)) x₀ ≠ 0 := by
    have k1 := (H.ι_holo.differentiableAt (isOpen_ball.mem_nhds (CP.self.2 x1))).hasDerivAt
    have k2 := (CP.self.1.differentiableAt (isOpen_ball.mem_nhds x1)).hasDerivAt
    have k3 : deriv (fun ξ => ι (s ξ)) x₀ = _ := (k1.comp x₀ k2).deriv
    rw [k3]
    exact mul_ne_zero (Koebe.deriv_ne_zero_of_injOn H.N_open (H.ι_holo.mono H.N_sub) H.ι_inj hsN) (Koebe.deriv_ne_zero_of_injOn isOpen_ball CP.self.1 CP.inj x1)
  obtain ⟨Λ, a1, a2, a3, a4, a5⟩ := fill_lift AY F (H.bd.ycont j) hd (H.bd.hole_nhd hER j) (fun z w h1 h2 h3 h4 => (H.bd.closed_embed hER (e := some j) (f := some j) h1 h2 h3 h4).2) AB CP.cont CP.sub hf hfm
    (fun ξ hξ => ((CP.mem ξ (CP.sub hξ)).1 hξ).2) xK (fun ξ hξ h1 => CP.inj (mem_ball1.2 hξ) x1 (H.inj_X hsx.1 (CP.self.lt hξ) (H.holes j hsx.2) (Eq.symm h1)).symm) hderiv
  have hsq : √ρ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using h1
  have k1 := disk_im hsq hh c0 AB CP.cont.cpt.isClosed hi a1 a4 a5 (hc K₀ B Λ (h j) m' (hC j) CP.cont hKρ AB hi a1 a2 a4)
  exact ⟨m', B, fun w => l (Λ w), AB, hi, hl.1.1.continuousOn.comp a1.continuousOn a2, fun w hw => hl.1.lt (a2 hw), fun w hw => by rw [hl.2 _ (a2 hw), a3 w hw],
    fun w hw => ⟨Λ w, a2 hw, rfl, k1 w hw, fun n => by simp only [shift_int (L := Λ) (c := 1) a4 n w hw, mul_one]⟩, fun t ht => by
      obtain ⟨ε, e0, he⟩ := a5 t ht; exact ⟨ε, e0, fun w hw h2 => ⟨Λ w, a2 hw, rfl, he w hw h2⟩⟩⟩

section
variable {K : ℝ} {q : ℕ} [NeZero q] {X : Set ℂ} {Y Q : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ} {hX : ℝ} {R : ℂ → ℂ} {v a : ℂ} {k : ZMod q} {ι e : ℂ → ℂ}
variable (H : Wd K X Y h P h₀ P₀ p hX R v a k ι e) (T : Ptl X Y v k ι Q)
include H T

/-- the component over `W ∖ Y j` is invariant under the turn -/
lemma cp_turn {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j) {ζ : ℂ} (hζ : ζ ∈ S (h j)) (hx : l ζ ∈ Cp p (Y j) W 0) (n : ℤ) : l (ζ + n) ∈ Cp p (Y j) W 0 := by
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  rw [← cv_cp C H.bd.univ (wy_open H hW)] at hx ⊢
  obtain ⟨w, w1, w2⟩ := hx
  exact ⟨w + n, add_int_S w1 n, (cv_turn H T hl hW h1 h2 C hζ w1 w2.symm n).symm⟩

/-- two points of the component over one point differ by a turn -/
lemma cp_uniq {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j) {ζ ζ' : ℂ} (hζ : ζ ∈ S (h j)) (hζ' : ζ' ∈ S (h j)) (hx : l ζ ∈ Cp p (Y j) W 0) (hx' : l ζ' ∈ Cp p (Y j) W 0)
    (he : p (l ζ) = p (l ζ')) : ∃ n : ℤ, ζ' = ζ + n := by
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  rw [← cv_cp C H.bd.univ (wy_open H hW)] at hx hx'
  obtain ⟨w, w1, w2⟩ := hx
  obtain ⟨w', w1', w2'⟩ := hx'
  obtain ⟨n, hn⟩ := C.inj w w1 w' w1' (by rw [← C.eq w w1, ← C.eq w' w1', w2, w2', he])
  refine ⟨n, hl.lf.1.2.1 hζ' (add_int_S hζ n) ?_⟩
  rw [cv_turn H T hl hW h1 h2 C hζ w1 w2.symm n, ← hn, w2']

/-- low points of the strip are in the component -/
lemma cp_low {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j) : ∃ t > 0, ∀ ζ ∈ S (h j), ζ.im < t → l ζ ∈ Cp p (Y j) W 0 := by
  obtain ⟨m, M, Λ, z₀, C⟩ := exists_cv' H T hW h1 h2
  obtain ⟨ε, e0, -, Θ, -, t2, t3⟩ := can_low H.bd.univ hW (H.bd.ycont j) ((T.hole j).trans h1) (acP H j) (dis j) (H.bd.hole_nhd hER j) C (cl_can H T hl hW h1 h2)
  refine ⟨ε, e0, fun ζ hζ h3 => ?_⟩
  rw [← cv_cp C H.bd.univ (wy_open H hW), (t3 ζ ⟨hζ.1, h3⟩).1]
  exact mem_image_of_mem _ (t2 ⟨hζ.1, h3⟩)

/-- **the filled ring stays in the component**, over every domain around `K₀` that `ι ∘ s` maps into `W` -/
theorem fil_cp {j : ZMod q} {l : ℂ → ℂ} (hl : CL Y Q h P p j l) {s : ℂ → ℂ} {K₀ : Set ℂ} (hK : Cont K₀) {c r m : ℝ} {B Ψ : ℂ → ℂ} (D : Fil p ι s l (h j) (Y j) K₀ c r m B Ψ) {W : Set ℂ} (hW : Nd W) (h1 : Q j ⊆ W) (h2 : W ⊆ Uo Y j)
    {N : Set ℂ} (hN : IsOpen N) (hNc : IsConnected N) (hNb : N ⊆ ball 0 1) (hKN : K₀ ⊆ N) (hNW : ∀ ξ ∈ N, ι (s ξ) ∈ W) : ∀ w ∈ S m, B w ∈ N → Ψ w ∈ Cp p (Y j) W 0 := by
  have hm := D.ac.h_pos
  have opn : IsOpen (N \ K₀) := hN.sdiff hK.cpt.isClosed
  have turn : ∀ w ∈ S m, Ψ w ∈ Cp p (Y j) W 0 → ∀ n : ℤ, Ψ (w + n) ∈ Cp p (Y j) W 0 := fun w hw h3 n => by
    obtain ⟨ζ, z1, z2, -, z3⟩ := D.turn w hw
    rw [← z3 n]; exact cp_turn H T hl hW h1 h2 z1 (z2 ▸ h3) n
  set E : Set ℂ := {ξ | ∃ w ∈ S m, B w = ξ ∧ Ψ w ∈ Cp p (Y j) W 0} with hE
  -- one point of a disk
  have key : ∀ ξ ∈ N \ K₀, ∃ δ > 0, ball ξ δ ⊆ N \ K₀ ∧ ((ball ξ δ ∩ E).Nonempty → ball ξ δ ⊆ E) := fun ξ hξ => by
    obtain ⟨δ, d0, hδ⟩ := Metric.isOpen_iff.1 opn ξ hξ
    refine ⟨δ, d0, hδ, ?_⟩
    rintro ⟨_, y1, w, w1, rfl, w2⟩
    obtain ⟨G, g1, g2, g3, g4⟩ := D.ac.lift _ (convex_ball ξ δ) id continuousOn_id (fun y hy => ⟨hNb (hδ hy).1, (hδ hy).2⟩) _ y1 w w1 rfl
    have hc := (convex_ball ξ δ).isPreconnected.image (fun y => Ψ (G y)) (D.cont.comp g1 g2)
    have hsub : (fun y => Ψ (G y)) '' ball ξ δ ⊆ ball 0 1 ∩ p ⁻¹' (W \ Y j) := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨mem_ball1.2 (D.lt _ (g2 hy)), ?_, H.p_ne (D.lt _ (g2 hy)) j⟩
      rw [D.eq _ (g2 hy), g3 y hy]; exact hNW y (hδ hy).1
    have e1 := connectedComponentIn_eq w2
    have h3 := hc.subset_connectedComponentIn (x := Ψ w) ⟨_, y1, by simp only [g4]⟩ hsub
    exact fun y hy => ⟨G y, g2 hy, g3 y hy, by
      change Ψ (G y) ∈ connectedComponentIn _ 0; rw [e1]; exact h3 (mem_image_of_mem _ hy)⟩
  have hEo : IsOpen (N \ K₀ ∩ E) := Metric.isOpen_iff.2 fun ξ hξ => by
    obtain ⟨δ, d0, d1, d2⟩ := key ξ hξ.1
    exact ⟨δ, d0, subset_inter d1 (d2 ⟨ξ, mem_ball_self d0, hξ.2⟩)⟩
  -- it starts at the bottom
  have hne : (N \ K₀ ∩ (N \ K₀ ∩ E)).Nonempty := by
    obtain ⟨t, t0, ht⟩ := cp_low H T hl hW h1 h2
    obtain ⟨ε, e0, he⟩ := D.low t t0
    obtain ⟨ε', e0', he'⟩ := D.ac.low N hN hKN
    set δ := min (min ε ε') m with hδ
    have d0 : 0 < δ := lt_min (lt_min e0 e0') hm
    obtain ⟨w1, -⟩ := low_mem d0
    set w : ℂ := δ / 2 * I
    have hw : w ∈ S m := S_mono (min_le_right _ _) w1
    have i1 : w.im < ε := w1.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have i2 : w.im < ε' := w1.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨ζ, z1, z2, z3⟩ := he w hw i1
    have hB : B w ∈ N \ K₀ := ⟨he' w hw i2, (D.ac.maps hw).2⟩
    exact ⟨B w, hB, hB, w, hw, rfl, z2 ▸ ht ζ z1 z3⟩
  have all := (sdiff_conn hN hNc (isBounded_ball.subset hNb) hK hKN).subset_of_closure_inter_subset hEo hne (by
    rintro ξ ⟨x1, x2⟩
    obtain ⟨δ, d0, d1, d2⟩ := key ξ x2
    obtain ⟨y, y1, y2⟩ := Metric.mem_closure_iff.1 x1 δ d0
    exact ⟨x2, d2 ⟨y, by rwa [mem_ball, dist_comm], y1.2⟩ (mem_ball_self d0)⟩)
  intro w hw hwN
  obtain ⟨-, w', w1, w2, w3⟩ := all ⟨hwN, (D.ac.maps hw).2⟩
  obtain ⟨n, rfl⟩ := D.inj w' w1 w hw w2
  exact turn w' w1 w3 n

end

end MLC.Mx

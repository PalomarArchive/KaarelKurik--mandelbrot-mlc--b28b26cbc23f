module

public import MLC.HyE

@[expose] public section

/-! # The cone of the unstable direction, for a hyperbolic set of a holomorphic map

* `lin_near`: a bounded holomorphic map is uniformly close to its derivative;
* `HypBlk.cone`: differences of points near the hyperbolic set in a cone around the unstable direction stay in the cone and grow;
* `HypBlk.no_cone`: so two orbits that follow the same orbit of the set do not differ by a vector of the cone. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

/-! ## 1. Uniform linearization near a compact set -/

section
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- **a bounded holomorphic map is close to its derivative at the center, with its derivative**: Schwarz's lemma twice -/
lemma lin_near {f : E → E'} {c : E} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hd : DifferentiableOn ℂ f (ball c ρ)) (hb : ∀ z ∈ ball c ρ, ‖f z - f c‖ ≤ M) {ε : ℝ} (hε : 0 < ε) (hερ : 2 * ε ≤ ρ) :
    ‖fderiv ℂ f c‖ ≤ M / ρ ∧ ∀ g ∈ ball c ε, ∀ g' ∈ ball c ε, ‖f g' - f g - fderiv ℂ f c (g' - g)‖ ≤ 16 * M / ρ ^ 2 * ε * ‖g' - g‖ := by
  have h0 : ‖fderiv ℂ f c‖ ≤ M / ρ := norm_fderiv_le_div_of_mapsTo_ball hd (fun z hz => mem_closedBall_iff_norm.2 (hb z hz)) hρ
  refine ⟨h0, fun g hg g' hg' => ?_⟩
  set A := fderiv ℂ f c with hA
  set φ : E → E' := fun z => f z - A z with hφ
  have hdc : DifferentiableAt ℂ f c := (hd c (mem_ball_self hρ)).differentiableAt (ball_mem_nhds c hρ)
  have d1 : DifferentiableOn ℂ φ (ball c ρ) := hd.sub A.differentiable.differentiableOn
  have b1 : MapsTo φ (ball c ρ) (closedBall (φ c) (2 * M)) := fun z hz => by
    rw [mem_closedBall_iff_norm]
    have e : φ z - φ c = (f z - f c) - A (z - c) := by simp only [hφ, map_sub]; abel
    rw [e]
    have h1 : ‖A (z - c)‖ ≤ M / ρ * ρ := (A.le_of_opNorm_le h0 _).trans (by gcongr; exact (mem_ball_iff_norm.1 hz).le)
    rw [div_mul_cancel₀ _ hρ.ne'] at h1
    linarith [norm_sub_le (f z - f c) (A (z - c)), hb z hz]
  have o1 : (fun z => φ z - φ c) =o[𝓝 c] fun z => ‖z - c‖ ^ 1 := by
    have := hdc.hasFDerivAt.isLittleO
    refine (this.congr_left fun z => ?_).trans_isBigO ?_
    · simp only [hφ, map_sub]; abel
    · simp only [pow_one]; exact (Asymptotics.isBigO_refl _ _).norm_right
  have q1 : ∀ z ∈ ball c (2 * ε), ‖φ z - φ c‖ ≤ 8 * M / ρ ^ 2 * ε ^ 2 := fun z hz => by
    have h1 := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO d1 b1 o1 (ball_subset_ball hερ hz)
    rw [dist_eq_norm] at h1
    refine h1.trans ?_
    have h2 : dist z c / ρ ≤ 2 * ε / ρ := by gcongr; exact (mem_ball.1 hz).le
    calc 2 * M * (dist z c / ρ) ^ (1 + 1) ≤ 2 * M * (2 * ε / ρ) ^ (1 + 1) := by gcongr
      _ = 8 * M / ρ ^ 2 * ε ^ 2 := by rw [div_pow]; ring
  have hsub : ∀ x ∈ ball c ε, ball x ε ⊆ ball c (2 * ε) := fun x hx => ball_subset_ball' (by linarith [mem_ball.1 hx])
  have dA : ∀ x ∈ ball c ε, DifferentiableAt ℂ φ x := fun x hx => (d1 x (ball_subset_ball (by linarith) hx)).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))
  have q2 : ∀ x ∈ ball c ε, ‖fderiv ℂ φ x‖ ≤ 16 * M / ρ ^ 2 * ε := fun x hx => by
    have h1 := norm_fderiv_le_div_of_mapsTo_ball (d1.mono ((hsub x hx).trans (ball_subset_ball hερ))) (R₂ := 16 * M / ρ ^ 2 * ε ^ 2) (fun z hz => by
      rw [mem_closedBall_iff_norm, show φ z - φ x = (φ z - φ c) - (φ x - φ c) by abel]
      have a1 := q1 z (hsub x hx hz)
      have a2 := q1 x (hsub x hx (mem_ball_self hε))
      have a3 := norm_sub_le (φ z - φ c) (φ x - φ c)
      calc _ ≤ 8 * M / ρ ^ 2 * ε ^ 2 + 8 * M / ρ ^ 2 * ε ^ 2 := by linarith
        _ = _ := by ring) hε
    refine h1.trans (le_of_eq ?_)
    rw [sq ε, ← mul_assoc, mul_div_assoc, div_self hε.ne', mul_one]
  have := (convex_ball c ε).norm_image_sub_le_of_norm_fderiv_le dA q2 hg hg'
  rwa [show φ g' - φ g = f g' - f g - A (g' - g) by simp only [hφ, map_sub]; abel] at this

end

/-- **uniform domains**: around the points of the hyperbolic set `f` is holomorphic and bounded on balls of one size -/
lemma hyp_unif {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] {O : Set E} {f : E → E} {h : X → E} [CompactSpace X] (opn : IsOpen O) (dif : DifferentiableOn ℂ f O) (hc : Continuous h) (mem : ∀ x, h x ∈ O) : ∃ ρ > 0, ∀ x, ball (h x) ρ ⊆ O ∧ ∀ z ∈ ball (h x) ρ, ‖f z - f (h x)‖ ≤ 1 := by
  have hK : IsCompact (range h) := isCompact_range hc
  have hf : ∀ z ∈ range h, ContinuousAt f z := by
    rintro _ ⟨x, rfl⟩
    exact (dif.continuousOn).continuousAt (opn.mem_nhds (mem x))
  choose! r hr hr' using fun z hz => Metric.continuousAt_iff.1 (hf z hz) (1 / 2) one_half_pos
  choose! s hs hs' using fun z (hz : z ∈ range h) => Metric.isOpen_iff.1 opn z (by obtain ⟨x, rfl⟩ := hz; exact mem x)
  obtain ⟨ρ, hρ, hL⟩ := lebesgue_number_lemma_of_metric (ι := range h) (c := fun z => ball z.1 (min (r z) (s z))) hK (fun _ => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (lt_min (hr z hz) (hs z hz))⟩
  refine ⟨ρ, hρ, fun x => ?_⟩
  obtain ⟨⟨z, hz⟩, h1⟩ := hL (h x) ⟨x, rfl⟩
  refine ⟨fun w hw => hs' z hz (ball_subset_ball (min_le_right _ _) (h1 hw)), fun w hw => ?_⟩
  have a1 := hr' z hz (mem_ball.1 (ball_subset_ball (min_le_left _ _) (h1 hw)))
  have a2 := hr' z hz (mem_ball.1 (ball_subset_ball (min_le_left _ _) (h1 (mem_ball_self hρ))))
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (f w) (f (h x)) (f z)]

/-! ## 2. The cone of the unstable direction -/

namespace HypBlk
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] {O : Set E} {f : E → E} {S : X → X} {h : X → E} {ℓ : X → E →L[ℂ] ℂ} {e : X → E} {C : ℝ}

/-- the estimates for the differences of the points near `h x` -/
def Cne (f : E → E) (S : X → X) (h : X → E) (ℓ : X → E →L[ℂ] ℂ) (e : X → E) (ε L W : ℝ) : Prop := ∀ x, ∀ g ∈ ball (h x) ε, ∀ g' ∈ ball (h x) ε, ‖f g' - f g‖ ≤ L * ‖g' - g‖ ∧
    (‖g' - g - ℓ x (g' - g) • e x‖ ≤ W * ‖ℓ x (g' - g)‖ → 3 / 2 * ‖ℓ x (g' - g)‖ ≤ ‖ℓ (S x) (f g' - f g)‖ ∧ ‖f g' - f g - ℓ (S x) (f g' - f g) • e (S x)‖ ≤ W * ‖ℓ (S x) (f g' - f g)‖) ∧
    (W * ‖ℓ x (g' - g)‖ ≤ ‖g' - g - ℓ x (g' - g) • e x‖ → ‖f g' - f g - ℓ (S x) (f g' - f g) • e (S x)‖ ≤ 3 / 4 * ‖g' - g - ℓ x (g' - g) • e x‖)

/-- **the cone**: the difference of two points near `h x` whose stable part is at most `W` times its height is mapped to such a difference near `h (S x)`, and its height grows by the factor `3 / 2`. The map is also Lipschitz -/
lemma cone [CompactSpace X] (H : HypBlk O f S h ℓ e C) {W : ℝ} (hW : 1 ≤ W) : ∃ ε > 0, ∃ L : ℝ, 1 ≤ L ∧ (∀ x, ball (h x) ε ⊆ O) ∧ Cne f S h ℓ e ε L W := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨1, one_pos, 1, le_rfl, fun x => hX.elim x, fun x => hX.elim x⟩
  obtain ⟨ρ, hρ, U⟩ := hyp_unif H.opn H.dif H.emb.continuous H.mem
  have hC : 0 ≤ C := (norm_nonneg _).trans (H.ang x₀).2.1
  set D := (W + C) * (1 + C * C) + 1 with hD
  have hD0 : 0 < D := by have : 0 < W := by linarith
                         positivity
  set ε := min (ρ / 2) (ρ ^ 2 / 16 / (4 * D)) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  set η := 16 * 1 / ρ ^ 2 * ε with hη
  have hη0 : 0 ≤ η := by positivity
  have hηD : η * D ≤ 1 / 4 := by
    have : ε ≤ ρ ^ 2 / 16 / (4 * D) := min_le_right _ _
    calc η * D ≤ 16 * 1 / ρ ^ 2 * (ρ ^ 2 / 16 / (4 * D)) * D := by rw [hη]; gcongr
      _ = 1 / 4 := by field_simp
  have hεn : 0 ≤ ε := hε0.le
  have h2ε : 2 * ε ≤ ρ := by linarith [min_le_left (ρ / 2) (ρ ^ 2 / 16 / (4 * D))]
  have hL1 : 1 ≤ 1 / ρ + η + 1 := by
    have : 0 ≤ 1 / ρ := by positivity
    linarith
  refine ⟨ε, hε0, 1 / ρ + η + 1, hL1, fun x => (ball_subset_ball (by linarith)).trans (U x).1, fun x g hg g' hg' => ?_⟩
  obtain ⟨n1, n2⟩ := lin_near hρ zero_le_one (H.dif.mono (U x).1) (U x).2 hε0 h2ε
  have n2 := n2 g hg g' hg'
  set v := g' - g with hv
  set A := fderiv ℂ f (h x) with hA
  set d := f g' - f g - A v with hd
  have hdv : f g' - f g = A v + d := by rw [hd]; abel
  refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · have h1 := A.le_of_opNorm_le n1 v
    calc ‖f g' - f g‖ ≤ ‖A v‖ + ‖d‖ := by rw [hdv]; exact norm_add_le _ _
      _ ≤ 1 / ρ * ‖v‖ + η * ‖v‖ := add_le_add h1 n2
      _ ≤ (1 / ρ + η + 1) * ‖v‖ := by nlinarith [norm_nonneg v]
  · set a := ℓ x v with ha
    set w := v - a • e x with hw
    obtain ⟨l1, l2, l3⟩ := H.ang x
    obtain ⟨l1', l2', l3'⟩ := H.ang (S x)
    have hw0 : ℓ x w = 0 := by rw [hw, map_sub, map_smul, l1, smul_eq_mul, mul_one, sub_self]
    obtain ⟨s1, s2⟩ := H.st x w hw0
    obtain ⟨m, m1, m2⟩ := H.un x
    have hvw : v = a • e x + w := by rw [hw]; abel
    have hAv : A v = (a * m) • e (S x) + A w := by rw [hvw, map_add, map_smul, m2, smul_smul]
    have hvn : ‖v‖ ≤ (W + C) * ‖a‖ := by
      calc ‖v‖ ≤ ‖a • e x‖ + ‖w‖ := (congrArg norm hvw).trans_le (norm_add_le _ _)
        _ ≤ ‖a‖ * C + W * ‖a‖ := add_le_add (by rw [norm_smul]; gcongr) hc
        _ = _ := by ring
    have hdn : ‖d‖ ≤ η * (W + C) * ‖a‖ := n2.trans ((mul_le_mul_of_nonneg_left hvn hη0).trans_eq (by ring))
    have hld : ‖ℓ (S x) d‖ ≤ C * (η * (W + C) * ‖a‖) := ((ℓ (S x)).le_of_opNorm_le l2' d).trans (by gcongr)
    have hl : ℓ (S x) (f g' - f g) = a * m + ℓ (S x) d := by rw [hdv, hAv, map_add, map_add, map_smul, l1', s1, smul_eq_mul, mul_one, add_zero]
    have hr : f g' - f g - ℓ (S x) (f g' - f g) • e (S x) = A w + (d - ℓ (S x) d • e (S x)) := by rw [hl, hdv, hAv, add_smul]; abel
    have ha0 := norm_nonneg a
    have t1 : C * (η * (W + C) * ‖a‖) ≤ 1 / 4 * ‖a‖ := by
      have : C * (W + C) ≤ D := by rw [hD]; nlinarith [mul_nonneg (by linarith : 0 ≤ W + C) (sq_nonneg (C - 1)), mul_nonneg (by linarith : 0 ≤ W + C) (sq_nonneg C)]
      calc C * (η * (W + C) * ‖a‖) = η * (C * (W + C)) * ‖a‖ := by ring
        _ ≤ η * D * ‖a‖ := by gcongr
        _ ≤ 1 / 4 * ‖a‖ := by gcongr
    have t2 : η * (W + C) * ‖a‖ + C * (η * (W + C) * ‖a‖) * C ≤ 1 / 4 * ‖a‖ := by
      calc η * (W + C) * ‖a‖ + C * (η * (W + C) * ‖a‖) * C = η * ((W + C) * (1 + C * C)) * ‖a‖ := by ring
        _ ≤ η * D * ‖a‖ := by gcongr; rw [hD]; linarith
        _ ≤ 1 / 4 * ‖a‖ := by gcongr
    have p1 : 3 / 2 * ‖a‖ ≤ ‖ℓ (S x) (f g' - f g)‖ := by
      rw [hl]
      have h1 : ‖a * m‖ - ‖ℓ (S x) d‖ ≤ ‖a * m + ℓ (S x) d‖ := by simpa using norm_sub_norm_le (a * m) (-ℓ (S x) d)
      have h2 : 2 * ‖a‖ ≤ ‖a * m‖ := by rw [norm_mul]; nlinarith
      linarith
    refine ⟨p1, ?_⟩
    rw [hr]
    have h1 : ‖ℓ (S x) d • e (S x)‖ ≤ C * (η * (W + C) * ‖a‖) * C := by rw [norm_smul]; gcongr
    calc ‖A w + (d - ℓ (S x) d • e (S x))‖ ≤ ‖A w‖ + (‖d‖ + ‖ℓ (S x) d • e (S x)‖) := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ 1 / 2 * (W * ‖a‖) + 1 / 4 * ‖a‖ := add_le_add (s2.trans (by gcongr)) ((add_le_add hdn h1).trans t2)
      _ ≤ W * (3 / 2 * ‖a‖) := by nlinarith [mul_nonneg (by linarith : 0 ≤ W - 1) ha0]
      _ ≤ W * ‖ℓ (S x) (f g' - f g)‖ := by gcongr
  · set a := ℓ x v with ha
    set w := v - a • e x with hw
    obtain ⟨l1, l2, l3⟩ := H.ang x
    obtain ⟨l1', l2', l3'⟩ := H.ang (S x)
    have hw0 : ℓ x w = 0 := by rw [hw, map_sub, map_smul, l1, smul_eq_mul, mul_one, sub_self]
    obtain ⟨s1, s2⟩ := H.st x w hw0
    obtain ⟨m, m1, m2⟩ := H.un x
    have hvw : v = a • e x + w := by rw [hw]; abel
    have hAv : A v = (a * m) • e (S x) + A w := by rw [hvw, map_add, map_smul, m2, smul_smul]
    have hw1 := norm_nonneg w
    have ha1 : ‖a‖ ≤ ‖w‖ := (le_mul_of_one_le_left (norm_nonneg a) hW).trans hc
    have hvn : ‖v‖ ≤ (W + C) * ‖w‖ := by
      calc ‖v‖ ≤ ‖a • e x‖ + ‖w‖ := (congrArg norm hvw).trans_le (norm_add_le _ _)
        _ ≤ ‖w‖ * C + W * ‖w‖ := add_le_add (by rw [norm_smul]; gcongr) (le_mul_of_one_le_left hw1 hW)
        _ = _ := by ring
    have hdn : ‖d‖ ≤ η * (W + C) * ‖w‖ := n2.trans ((mul_le_mul_of_nonneg_left hvn hη0).trans_eq (by ring))
    have hld : ‖ℓ (S x) d‖ ≤ C * (η * (W + C) * ‖w‖) := ((ℓ (S x)).le_of_opNorm_le l2' d).trans (by gcongr)
    have hl : ℓ (S x) (f g' - f g) = a * m + ℓ (S x) d := by rw [hdv, hAv, map_add, map_add, map_smul, l1', s1, smul_eq_mul, mul_one, add_zero]
    have hr : f g' - f g - ℓ (S x) (f g' - f g) • e (S x) = A w + (d - ℓ (S x) d • e (S x)) := by rw [hl, hdv, hAv, add_smul]; abel
    have t2 : η * (W + C) * ‖w‖ + C * (η * (W + C) * ‖w‖) * C ≤ 1 / 4 * ‖w‖ := by
      calc η * (W + C) * ‖w‖ + C * (η * (W + C) * ‖w‖) * C = η * ((W + C) * (1 + C * C)) * ‖w‖ := by ring
        _ ≤ η * D * ‖w‖ := by gcongr; rw [hD]; linarith
        _ ≤ 1 / 4 * ‖w‖ := by gcongr
    rw [hr]
    have h1 : ‖ℓ (S x) d • e (S x)‖ ≤ C * (η * (W + C) * ‖w‖) * C := by rw [norm_smul]; gcongr
    calc ‖A w + (d - ℓ (S x) d • e (S x))‖ ≤ ‖A w‖ + (‖d‖ + ‖ℓ (S x) d • e (S x)‖) := (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ 1 / 2 * ‖w‖ + 1 / 4 * ‖w‖ := add_le_add s2 ((add_le_add hdn h1).trans t2)
      _ = 3 / 4 * ‖w‖ := by ring

/-- **two orbits that follow the same orbit of the hyperbolic set do not differ in the unstable direction** -/
lemma no_cone {ε L W : ℝ} (hc : Cne f S h ℓ e ε L W)
    (H : HypBlk O f S h ℓ e C) {x : X} {g g' : E} (h1 : ∀ k, f^[k] g ∈ ball (h (S^[k] x)) ε) (h2 : ∀ k, f^[k] g' ∈ ball (h (S^[k] x)) ε) (h0 : ‖g' - g - ℓ x (g' - g) • e x‖ ≤ W * ‖ℓ x (g' - g)‖) : g' = g := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (H.ang x).2.1
  have key : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖ℓ x (g' - g)‖ ≤ ‖ℓ (S^[k] x) (f^[k] g' - f^[k] g)‖ ∧ ‖f^[k] g' - f^[k] g - ℓ (S^[k] x) (f^[k] g' - f^[k] g) • e (S^[k] x)‖ ≤ W * ‖ℓ (S^[k] x) (f^[k] g' - f^[k] g)‖ := fun k => by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      obtain ⟨a1, a2⟩ := (hc _ _ (h1 k) _ (h2 k)).2.1 ih.2
      rw [iterate_succ_apply' f k g', iterate_succ_apply' f k g, iterate_succ_apply' S k x]
      refine ⟨le_trans ?_ a1, a2⟩
      rw [pow_succ]; linarith [ih.1]
  have hb : ∀ k : ℕ, (3 / 2 : ℝ) ^ k * ‖ℓ x (g' - g)‖ ≤ C * (2 * ε) := fun k => by
    refine (key k).1.trans (((ℓ _).le_of_opNorm_le (H.ang _).2.1 _).trans ?_)
    gcongr
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (f^[k] g') (f^[k] g) (h (S^[k] x)), mem_ball.1 (h1 k), mem_ball.1 (h2 k)]
  have hz : ‖ℓ x (g' - g)‖ = 0 := by
    by_contra hne
    have hp : 0 < ‖ℓ x (g' - g)‖ := (norm_nonneg _).lt_of_ne' hne
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * (2 * ε) / ‖ℓ x (g' - g)‖) (by norm_num : (1 : ℝ) < 3 / 2)
    exact absurd (hb k) (not_le.2 ((div_lt_iff₀ hp).1 hk))
  rw [hz, norm_eq_zero.1 hz, zero_smul, sub_zero, mul_zero] at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **two backward orbits that follow the same backward orbit of the hyperbolic set do not differ in the stable direction only** -/
lemma no_back {ε L W : ℝ} (hc : Cne f S h ℓ e ε L W)
    (H : HypBlk O f S h ℓ e C) {x : ℕ → X} {g g' : ℕ → E} (hx : ∀ j, S (x (j + 1)) = x j) (hg : ∀ j, f (g (j + 1)) = g j) (hg' : ∀ j, f (g' (j + 1)) = g' j) (h1 : ∀ j, g j ∈ ball (h (x j)) ε) (h2 : ∀ j, g' j ∈ ball (h (x j)) ε)
    (h0 : ℓ (x 0) (g' 0 - g 0) = 0) : g' 0 = g 0 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (H.ang (x 0)).2.1
  have stp : ∀ j, (‖g' (j + 1) - g (j + 1) - ℓ (x (j + 1)) (g' (j + 1) - g (j + 1)) • e (x (j + 1))‖ ≤ W * ‖ℓ (x (j + 1)) (g' (j + 1) - g (j + 1))‖ → 3 / 2 * ‖ℓ (x (j + 1)) (g' (j + 1) - g (j + 1))‖ ≤ ‖ℓ (x j) (g' j - g j)‖ ∧ ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ ≤ W * ‖ℓ (x j) (g' j - g j)‖) ∧
      (W * ‖ℓ (x (j + 1)) (g' (j + 1) - g (j + 1))‖ ≤ ‖g' (j + 1) - g (j + 1) - ℓ (x (j + 1)) (g' (j + 1) - g (j + 1)) • e (x (j + 1))‖ → ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ ≤ 3 / 4 * ‖g' (j + 1) - g (j + 1) - ℓ (x (j + 1)) (g' (j + 1) - g (j + 1)) • e (x (j + 1))‖) := fun j => by
    have := (hc _ _ (h1 (j + 1)) _ (h2 (j + 1))).2
    rwa [hx, hg, hg'] at this
  have fin : ‖g' 0 - g 0 - ℓ (x 0) (g' 0 - g 0) • e (x 0)‖ = 0 → g' 0 = g 0 := fun h => by
    rw [h0, zero_smul, sub_zero, norm_eq_zero] at h
    exact sub_eq_zero.1 h
  by_cases hcone : ∃ j, ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ ≤ W * ‖ℓ (x j) (g' j - g j)‖
  · obtain ⟨j, hj⟩ := hcone
    have key : ∀ j, ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ ≤ W * ‖ℓ (x j) (g' j - g j)‖ → ‖g' 0 - g 0 - ℓ (x 0) (g' 0 - g 0) • e (x 0)‖ ≤ W * ‖ℓ (x 0) (g' 0 - g 0)‖ := fun j => by
      induction j with
      | zero => exact id
      | succ j ih => exact fun h => ih ((stp j).1 h).2
    have := key j hj
    rw [h0, norm_zero, mul_zero] at this
    refine fin (le_antisymm ?_ (norm_nonneg _))
    rwa [h0]
  · push Not at hcone
    have key : ∀ j : ℕ, ‖g' 0 - g 0 - ℓ (x 0) (g' 0 - g 0) • e (x 0)‖ ≤ (3 / 4 : ℝ) ^ j * ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ := fun j => by
      induction j with
      | zero => rw [pow_zero, one_mul]
      | succ j ih =>
        refine ih.trans ?_
        rw [pow_succ, mul_assoc]
        gcongr
        exact (stp j).2 (hcone _).le
    have hb : ∀ j, ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ ≤ 2 * ε + C * (2 * ε) * C := fun j => by
      have a1 : ‖g' j - g j‖ ≤ 2 * ε := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_right (g' j) (g j) (h (x j)), mem_ball.1 (h1 j), mem_ball.1 (h2 j)]
      have a2 := ((ℓ (x j)).le_of_opNorm_le (H.ang _).2.1 (g' j - g j)).trans (mul_le_mul_of_nonneg_left a1 hC)
      refine (norm_sub_le _ _).trans (add_le_add a1 ?_)
      rw [norm_smul]
      exact mul_le_mul a2 (H.ang _).2.2 (norm_nonneg _) ((norm_nonneg _).trans a2)
    refine fin (le_antisymm ?_ (norm_nonneg _))
    have hl : Tendsto (fun j : ℕ => (3 / 4 : ℝ) ^ j * (2 * ε + C * (2 * ε) * C)) atTop (𝓝 (0 * (2 * ε + C * (2 * ε) * C))) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    rw [zero_mul] at hl
    exact ge_of_tendsto' hl fun j => (key j).trans (by gcongr; exact hb j)

end HypBlk

/-! ## 3. Iterates -/

section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {O : Set E} {f : E → E}

/-- the domain of an iterate -/
lemma iter_dom (opn : IsOpen O) (dif : DifferentiableOn ℂ f O) (n : ℕ) : IsOpen {x | ∀ i < n, f^[i] x ∈ O} ∧ DifferentiableOn ℂ f^[n] {x | ∀ i < n, f^[i] x ∈ O} := by
  induction n with
  | zero => exact ⟨by simp, differentiableOn_id⟩
  | succ n ih =>
    have e : {x | ∀ i < n + 1, f^[i] x ∈ O} = {x | ∀ i < n, f^[i] x ∈ O} ∩ f^[n] ⁻¹' O := by
      ext x; constructor
      · exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h1 i h
        · exact h2
    rw [e]
    refine ⟨ih.2.continuousOn.isOpen_inter_preimage ih.1 opn, ?_⟩
    rw [iterate_succ']
    exact dif.comp (ih.2.mono inter_subset_left) fun x hx => hx.2

variable [TopologicalSpace X] {S : X → X} {h : X → E}

lemma conj_iter (conj : ∀ x, f (h x) = h (S x)) (k : ℕ) (x : X) : f^[k] (h x) = h (S^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', ih, conj]

/-- the chain rule along the orbits of the set -/
lemma der_iter (opn : IsOpen O) (dif : DifferentiableOn ℂ f O) (mem : ∀ x, h x ∈ O) (conj : ∀ x, f (h x) = h (S x)) (j k : ℕ) (x : X) (v : E) :
    DifferentiableAt ℂ f^[k] (h x) ∧ fderiv ℂ f^[j + k] (h x) v = fderiv ℂ f^[j] (h (S^[k] x)) (fderiv ℂ f^[k] (h x) v) := by
  have d : ∀ k x, DifferentiableAt ℂ f^[k] (h x) := fun k x => by
    obtain ⟨h1, h2⟩ := iter_dom opn dif k
    exact h2.differentiableAt (h1.mem_nhds fun i _ => by rw [conj_iter conj]; exact mem _)
  refine ⟨d k x, ?_⟩
  have h1 : DifferentiableAt ℂ f^[j] (f^[k] (h x)) := by rw [conj_iter conj]; exact d _ _
  rw [iterate_add, fderiv_comp _ h1 (d k x), conj_iter conj]; rfl

end

section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] {O : Set E} {f : E → E} {S : X ≃ₜ X} {h : X → E} {ℓ : X → E →L[ℂ] ℂ} {e : X → E} {C r : ℝ}

/-- **the iterates of a hyperbolic set** -/
lemma HypSet.blk (H : HypSet O f S h ℓ e C r) : ∃ N, ∀ n ≥ N, HypBlk {x | ∀ i < n, f^[i] x ∈ O} f^[n] S^[n] h ℓ e C := by
  obtain ⟨hC, hr, hr1⟩ := H.pos
  obtain ⟨N, hN⟩ := rate_small (C := C) hr hr1 one_half_pos
  refine ⟨N, fun n hn => ?_⟩
  have hn := hN n hn
  obtain ⟨h1, h2⟩ := iter_dom H.opn H.dif n
  refine ⟨h1, h2, H.emb, fun x i _ => ?_, fun x => conj_iter (S := S) H.conj n x, H.ang, fun x v hv => ?_, fun x => ?_⟩
  · rw [conj_iter (S := S) H.conj]; exact H.mem _
  · obtain ⟨a1, a2⟩ := H.st n x v hv
    exact ⟨a1, a2.trans (by gcongr)⟩
  · obtain ⟨m, m1, m2⟩ := H.un n x
    refine ⟨m, ?_, m1⟩
    have : C * r ^ n * ‖m‖ ≤ 1 / 2 * ‖m‖ := by gcongr
    linarith

/-- **the estimates for large iterates and the invariance for one step are enough** -/
theorem HypSet.of_ev [CompactSpace X] (opn : IsOpen O) (dif : DifferentiableOn ℂ f O) (emb : IsClosedEmbedding h) (mem : ∀ x, h x ∈ O) (conj : ∀ x, f (h x) = h (S x)) (pos : 0 < C ∧ 0 < r ∧ r < 1)
    (ang : ∀ x, ℓ x (e x) = 1 ∧ ‖ℓ x‖ ≤ C ∧ ‖e x‖ ≤ C) (st₁ : ∀ x v, ℓ x v = 0 → ℓ (S x) (fderiv ℂ f (h x) v) = 0) (un₁ : ∀ x, ∃ m : ℂ, fderiv ℂ f (h x) (e x) = m • e (S x)) {n₀ : ℕ}
    (st : ∀ k ≥ n₀, ∀ x v, ℓ x v = 0 → ‖fderiv ℂ f^[k] (h x) v‖ ≤ C * r ^ k * ‖v‖) (un : ∀ k ≥ n₀, ∀ x (m : ℂ), fderiv ℂ f^[k] (h x) (e x) = m • e (S^[k] x) → 1 ≤ C * r ^ k * ‖m‖) :
    ∃ C', HypSet O f S h ℓ e C' r := by
  obtain ⟨hC, hr, hr1⟩ := pos
  obtain ⟨ρ, hρ, U⟩ := hyp_unif opn dif emb.continuous mem
  set L := 1 / ρ + 1 with hL
  have hL1 : 1 ≤ L := by have : 0 < 1 / ρ := by positivity
                         linarith
  have hL0 : 0 < L := by linarith
  have ch := fun j k x v => (der_iter (S := S) opn dif mem conj j k x v).2
  have n1 : ∀ x, ‖fderiv ℂ f (h x)‖ ≤ L := fun x => (lin_near hρ zero_le_one (dif.mono (U x).1) (U x).2 (half_pos hρ) (by linarith)).1.trans (by linarith)
  have i0 : ∀ x : X, ∀ v, fderiv ℂ f^[0] (h x) v = v := fun x v => by rw [iterate_zero, fderiv_id]; rfl
  have nk : ∀ (k : ℕ) x v, ‖fderiv ℂ f^[k] (h x) v‖ ≤ L ^ k * ‖v‖ := fun k => by
    induction k with
    | zero => exact fun x v => by rw [i0, pow_zero, one_mul]
    | succ k ih =>
      intro x v
      rw [Nat.add_comm k 1, ch 1 k, iterate_one, pow_add, pow_one, mul_assoc]
      exact ((fderiv ℂ f _).le_of_opNorm_le (n1 _) _).trans (by gcongr; exact ih x v)
  have sk : ∀ (k : ℕ) x v, ℓ x v = 0 → ℓ (S^[k] x) (fderiv ℂ f^[k] (h x) v) = 0 := fun k => by
    induction k with
    | zero => exact fun x v hv => by rw [i0]; exact hv
    | succ k ih =>
      intro x v hv
      rw [Nat.add_comm k 1, ch 1 k, iterate_one, Nat.add_comm 1 k, iterate_succ_apply']
      exact st₁ _ _ (ih x v hv)
  have uk : ∀ (k : ℕ) x, ∃ m : ℂ, fderiv ℂ f^[k] (h x) (e x) = m • e (S^[k] x) := fun k => by
    induction k with
    | zero => exact fun x => ⟨1, by rw [i0, one_smul]; rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨m, hm⟩ := ih x
      obtain ⟨m', hm'⟩ := un₁ (S^[k] x)
      refine ⟨m * m', ?_⟩
      rw [Nat.add_comm k 1, ch 1 k, iterate_one, hm, map_smul, hm', smul_smul, Nat.add_comm 1 k, iterate_succ_apply']
  set C' := C + C * (L ^ n₀ * (C * C)) + (L / r) ^ n₀ with hC'
  have p1 : 0 < C * (L ^ n₀ * (C * C)) := by positivity
  have p2 : 0 < (L / r) ^ n₀ := by positivity
  have hCC : C ≤ C' := by linarith
  refine ⟨C', opn, dif, emb, mem, conj, ⟨by linarith, hr, hr1⟩, fun x => ⟨(ang x).1, (ang x).2.1.trans hCC, (ang x).2.2.trans hCC⟩, fun k x v hv => ⟨sk k x v hv, ?_⟩, fun k x => ?_⟩
  · rcases le_or_gt n₀ k with hk | hk
    · exact (st k hk x v hv).trans (by gcongr)
    · refine (nk k x v).trans ?_
      gcongr
      have h1 : L ^ k = (L / r) ^ k * r ^ k := by rw [← mul_pow, div_mul_cancel₀ _ hr.ne']
      have h2 : 1 ≤ L / r := by rw [one_le_div hr]; linarith
      have h3 : (L / r) ^ k ≤ (L / r) ^ n₀ := pow_le_pow_right₀ h2 hk.le
      rw [h1]
      gcongr
      linarith
  · obtain ⟨m, hm⟩ := uk k x
    refine ⟨m, hm, ?_⟩
    obtain ⟨m', hm'⟩ := uk n₀ (S^[k] x)
    have h1 : fderiv ℂ f^[n₀ + k] (h x) (e x) = (m * m') • e (S^[n₀ + k] x) := by rw [ch n₀ k, hm, map_smul, hm', smul_smul, ← iterate_add_apply]
    have h2 := un (n₀ + k) (Nat.le_add_right _ _) x _ h1
    obtain ⟨b1, b2, b3⟩ := ang (S^[k] x)
    obtain ⟨c1, c2, c3⟩ := ang (S^[n₀] (S^[k] x))
    have h3 : ‖m'‖ ≤ L ^ n₀ * (C * C) := by
      have d1 : m' = ℓ (S^[n₀] (S^[k] x)) (fderiv ℂ f^[n₀] (h (S^[k] x)) (e (S^[k] x))) := by rw [hm', map_smul, c1, smul_eq_mul, mul_one]
      rw [d1]
      calc _ ≤ C * (L ^ n₀ * C) := ((ℓ _).le_of_opNorm_le c2 _).trans (by gcongr; exact (nk _ _ _).trans (by gcongr))
        _ = _ := by ring
    have h4 : r ^ n₀ ≤ 1 := pow_le_one₀ hr.le hr1.le
    calc 1 ≤ C * r ^ (n₀ + k) * ‖m * m'‖ := h2
      _ = C * ‖m'‖ * r ^ k * ‖m‖ * r ^ n₀ := by rw [norm_mul, pow_add]; ring
      _ ≤ C * (L ^ n₀ * (C * C)) * r ^ k * ‖m‖ * 1 := by gcongr
      _ ≤ C' * r ^ k * ‖m‖ := by rw [mul_one]; gcongr; linarith

end

end MLC.Ar

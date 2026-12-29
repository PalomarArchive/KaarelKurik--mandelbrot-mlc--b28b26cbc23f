module

public import MLC.SnM

@[expose] public section

/-! # Escaping maps, XI: the points of the levels are dense near a parameter of bounded type

* `gain_hops`: the gain of a disk that omits the end of a chain `Hops`;
* **`near_nesc`: a point `z` of `Idx` with `|z - x| ≤ c d_N`, where `d_N` is the size of the copy of the level `N` around `x`, has a point of `Nesc m` at the distance `C κ^(N - m) d_N`, for all `m ≤ N`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε ε₀ B' δ' θ' τ : ℝ}

/-- the end of a chain in the covering disk -/
lemma Hops.lift {E : Set ℂ} {P : ℂ → ℂ} (U : Cusp.Univ Eᶜ P) {J : ℕ} {a p : ℂ} (h : Hops E J a p) (h0 : P 0 = a) : ∃ u ∈ ball (0 : ℂ) 1, P u = p ∧ (1 / 3 : ℝ) ^ J ≤ 1 - ‖u‖ ^ 2 := by
  induction h with
  | refl a => exact ⟨0, b0, h0, by simp⟩
  | @step J a z w ρ h hr hE hc ih =>
    obtain ⟨u, hu, hPu, h1⟩ := ih h0
    have hrC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hmb : ∀ t ∈ ball (0 : ℂ) 1, z + ρ * t ∈ ball z ρ := fun t ht => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 ht)
    obtain ⟨F, f1, f2, f3, f4⟩ := U.lift (fun t => z + ρ * t) (by fun_prop) (fun t ht => disjoint_left.1 hE (hmb t ht)) 0 b0 u hu (by simpa using hPu)
    have ht : ‖(w - z) / ρ‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]; linarith
    have ht1 : (w - z) / ρ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; linarith
    refine ⟨F ((w - z) / ρ), f2 ht1, by rw [f3 _ ht1]; field_simp; ring, ?_⟩
    have h3 := chain_step f1 f2 f4 ht rfl
    rw [pow_succ]; linarith

/-- the contraction factor -/
def hf (J : ℕ) : ℝ := 1 - ((1 / 3 : ℝ) ^ J) ^ 2 / 32

lemma hf_pos (J : ℕ) : 0 < hf J := by
  have h1 : ((1 / 3 : ℝ) ^ J) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  unfold hf; linarith

lemma hf_lt (J : ℕ) : hf J < 1 := by
  have h1 : 0 < ((1 / 3 : ℝ) ^ J) ^ 2 := by positivity
  unfold hf; linarith

lemma hf_mono {J J' : ℕ} (h : J ≤ J') : hf J ≤ hf J' := by
  have h1 : (1 / 3 : ℝ) ^ J' ≤ (1 / 3 : ℝ) ^ J := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2 : ((1 / 3 : ℝ) ^ J') ^ 2 ≤ ((1 / 3 : ℝ) ^ J) ^ 2 := by gcongr
  unfold hf; linarith

/-- **the gain of a disk that omits the end of a chain** -/
theorem gain_hops {E : Set ℂ} (hE : IsClosed E) (hn : E.Nontrivial) {J : ℕ} {a p : ℂ} (h : Hops E J a p) (ha : a ∉ E) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hm : MapsTo φ (ball 0 1) Eᶜ) (h0 : φ 0 = a) (ho : ∀ t ∈ ball (0 : ℂ) 1, φ t ≠ p) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) Eᶜ ∧ ψ 0 = a ∧ ‖deriv φ 0‖ ≤ hf J * ‖deriv ψ 0‖ := by
  obtain ⟨P, hP0, hP⟩ := Uz.exists_dcov hE.isOpen_compl (by rwa [compl_compl]) ha
  obtain ⟨u, hu, hPu, h1⟩ := h.lift hP.univ hP0
  exact ⟨P, hP.univ.diff, hP.univ.maps, hP0, gain_pt hP.univ (by positivity) (mem_ball_zero_iff.1 hu) hPu h1 hφ hm (h0.trans hP0.symm) ho⟩

/-- **a disk without points of the level `m`, seen from the level `N`** -/
theorem WU.disk {J : ℕ} (H : WU b B δ θ r ε₀ B' δ' θ' τ) (hJ : ∀ (j : Tr b B δ θ) n, J ≤ n → ∀ z : M, z ∈ Idx → ‖(z - j.x : ℂ)‖ ≤ dsc 0 j n / (J + 1) → (z : ℂ) ∉ closure (Nesc r ε₀ τ j n) →
    ∃ J' ≤ J, ∃ z', Hops (closure (Nesc r ε₀ τ j n)) J' z z' ∧ z' ∈ Nesc r ε₀ τ j (n - 1)) (j : Tr b B δ θ) {m : ℕ} (hm : J ≤ m) {z : M} (hz : z ∈ Idx) {η : ℝ} (hη : 0 < η) (hd : Disjoint (ball (z : ℂ) η) (Nesc r ε₀ τ j m))
    (hn : ∀ L, (Nesc r ε₀ τ j L).Nontrivial) (k : ℕ) (hzx : ‖(z - j.x : ℂ)‖ ≤ dsc 0 j (m + k) / (J + 1)) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (closure (Nesc r ε₀ τ j (m + k)))ᶜ ∧ φ 0 = z ∧ η ≤ hf J ^ k * ‖deriv φ 0‖ := by
  have hd' : Disjoint (ball (z : ℂ) η) (closure (Nesc r ε₀ τ j m)) := hd.closure_right isOpen_ball
  induction k with
  | zero =>
    refine ⟨fun t => z + η * t, by fun_prop, fun t ht => disjoint_left.1 hd' ?_, by simp, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hη.le]
      exact mul_lt_of_lt_one_right hη (mem_ball_zero_iff.1 ht)
    · have : HasDerivAt (fun t : ℂ => (z : ℂ) + η * t) η 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (η : ℂ)).const_add (z : ℂ)
      rw [this.deriv, Complex.norm_real, Real.norm_of_nonneg hη.le]; simp
  | succ k ih =>
    have hle : dsc 0 j (m + (k + 1)) ≤ dsc 0 j (m + k) := diam_mono (pre_le (by omega)) (copy_bdd _)
    obtain ⟨φ, f1, f2, f3, f4⟩ := ih (hzx.trans (by gcongr))
    have hzn : (z : ℂ) ∉ closure (Nesc r ε₀ τ j (m + (k + 1))) := fun h => disjoint_left.1 hd' (mem_ball_self hη) (closure_mono (nesc_anti H.ct j (by omega)) h)
    obtain ⟨J', h1, z', h2, h3⟩ := hJ j (m + (k + 1)) (by omega) z hz hzx hzn
    rw [show m + (k + 1) - 1 = m + k by omega] at h3
    obtain ⟨ψ, g1, g2, g3, g4⟩ := gain_hops isClosed_closure ((hn _).mono subset_closure) h2 hzn f1 (fun t ht h => f2 ht (closure_mono (nesc_anti H.ct j (by omega)) h)) f3 fun t ht h => f2 ht (h ▸ subset_closure h3)
    refine ⟨ψ, g1, g2, g3, f4.trans ?_⟩
    have h4 := (hf_pos J).le
    calc hf J ^ k * ‖deriv φ 0‖ ≤ hf J ^ k * (hf J * ‖deriv ψ 0‖) := by gcongr; exact g4.trans (by gcongr; exact hf_mono h1)
      _ = _ := by ring

/-- **the points of the levels are dense near `x`** -/
theorem WU.near {N : ℕ} {ρ : ℝ} (H : WU b B δ θ r ε₀ B' δ' θ' τ) (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) : ∃ (J : ℕ) (C κ : ℝ), 0 < C ∧ 0 < κ ∧ κ < 1 ∧ ∀ (j : Tr b B δ θ) m k, J ≤ m → ∀ z : M, z ∈ Idx → ‖(z - j.x : ℂ)‖ ≤ dsc 0 j (m + k) / (J + 1) →
    ∃ v ∈ Idx, v ∈ (𝕋).copy ((𝕋).pre j.l (m + 1)) ∧ ‖(z - v : ℂ)‖ ≤ C * κ ^ k * dsc 0 j (m + k) := by
  obtain ⟨J, hJ⟩ := H.chain K hT
  obtain ⟨m₀, hm₀⟩ := H.deep K hT
  obtain ⟨D, hD1, hD⟩ := diam_step b
  have hD0 : 0 < D := by linarith
  obtain ⟨C, hC, hC'⟩ := omit_two (4 * D ^ m₀)
  -- a second point of the level
  have hpt : ∀ (j : Tr b B δ θ) n, m₀ ≤ n → ∃ p ∈ Nesc r ε₀ τ j n, dsc 0 j n ≤ 4 * D ^ m₀ * ‖p - j.x‖ ∧ ‖p - j.x‖ ≤ dsc 0 j n ∧ p ≠ j.x := fun j n hn => by
    obtain ⟨y, hy, h1⟩ := exists_far ((𝕋).pre j.l (n + 1 + m₀)) j.x
    have h2 := dsc_pow hD1 hD j n m₀
    have h3 : (0 : ℝ) < dsc 0 j n := copy_pos _
    have h4 : dsc 0 j n ≤ 4 * D ^ m₀ * ‖((𝕋).comp ((𝕋).pre j.l (n + 1 + m₀)) y - j.x : ℂ)‖ := h2.trans (by
      have : D ^ m₀ * dsc m₀ j n ≤ D ^ m₀ * (4 * ‖((𝕋).comp ((𝕋).pre j.l (n + 1 + m₀)) y - j.x : ℂ)‖) := mul_le_mul_of_nonneg_left (by rw [dsc]; linarith) (by positivity)
      linarith)
    refine ⟨_, hm₀ j n hn y hy, h4, ?_, fun h => ?_⟩
    · rw [← dist_eq_norm]
      exact dist_le_diam_of_mem (copy_bdd _) (pre_le (by omega) ⟨y, rfl⟩) (tr_mem j _)
    · rw [h, sub_self, norm_zero, mul_zero] at h4; linarith
  have hnt : ∀ (j : Tr b B δ θ) L, (Nesc r ε₀ τ j L).Nontrivial := fun j L => by
    obtain ⟨p, h1, -, -, h2⟩ := hpt j (max L m₀) (le_max_right _ _)
    exact ⟨p, nesc_anti H.ct j (le_max_left _ _) h1, j.x, nesc_self H.ct j L, h2⟩
  refine ⟨J + m₀, 2 * C, hf J, by positivity, hf_pos J, hf_lt J, fun j m k hm z hz hzx => ?_⟩
  have hd0 : (0 : ℝ) < dsc 0 j (m + k) := copy_pos _
  have hzx' : ‖(z - j.x : ℂ)‖ ≤ dsc 0 j (m + k) / (J + 1) := hzx.trans (by gcongr; omega)
  set η := 2 * C * hf J ^ k * dsc 0 j (m + k) with hη
  have hη0 : 0 < η := by have := hf_pos J; positivity
  by_cases hdj : Disjoint (ball (z : ℂ) η) (Nesc r ε₀ τ j m)
  · exfalso
    obtain ⟨φ, f1, f2, f3, f4⟩ := H.disk hJ j (by omega) hz hη0 hdj (hnt j) k hzx'
    obtain ⟨p, p1, p2, p3, p4⟩ := hpt j (m + k) (by omega)
    have h1 := hC' (fun t => φ t - j.x) (p - j.x) (sub_ne_zero.2 p4) (f1.sub_const _) (fun t ht => ⟨fun h => f2 ht (sub_eq_zero.1 h ▸ subset_closure (nesc_self H.ct j _)), fun h => f2 ht (sub_left_injective h ▸ subset_closure p1)⟩) (by
      rw [f3]
      refine hzx'.trans (le_trans ?_ p2)
      exact div_le_self hd0.le (by have : (0 : ℝ) ≤ J := Nat.cast_nonneg _; linarith))
    rw [deriv_sub_const] at h1
    have h2 : 0 < hf J ^ k := pow_pos (hf_pos J) k
    have h3 : hf J ^ k * ‖deriv φ 0‖ ≤ hf J ^ k * (C * dsc 0 j (m + k)) := by gcongr; exact h1.trans (by gcongr)
    have h4 : 0 < C * hf J ^ k * dsc 0 j (m + k) := by positivity
    have h5 : η = 2 * (C * hf J ^ k * dsc 0 j (m + k)) := by rw [hη]; ring
    linarith
  · obtain ⟨p, p1, p2⟩ := not_disjoint_iff.1 hdj
    obtain ⟨w, w1, w2⟩ := p2.2.2
    obtain ⟨w', w3⟩ := nesc_copy H.ct p2
    refine ⟨w, w2, ⟨w', Subtype.ext (by rw [w1, w3])⟩, ?_⟩
    rw [w1, ← dist_eq_norm, dist_comm]; exact (mem_ball.1 p1).le

end MLC.Ar

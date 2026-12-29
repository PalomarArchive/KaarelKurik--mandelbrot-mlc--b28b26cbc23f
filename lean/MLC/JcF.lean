module

public import MLC.JcE

@[expose] public section

/-! # A connected set in a disk of bounded shape

`ψ` is a Riemann map of `V`, `K ⊆ V` a connected set with `ψ 0 ∈ K`.
* `small_pre`: if `ball (ψ u) ρ ⊆ V`, points within `ρ / 32` of `ψ u` come from points within `(1 - |u|) / 4` of `u`;
* **`chart_shape`: if `V` has size at most `D d` and contains the `β d`-neighborhood of `K`, then `K ⊆ ψ (|u| ≤ r)` with `r < 1` that depends on `β` and `D` only.** On the way to the boundary there would be too many points of `K` far from each other. -/

open Set Filter Topology Metric Complex Function

namespace MLC.Jc

/-- near `ψ u` the inverse of the Riemann map moves little -/
lemma small_pre {ψ : ℂ → ℂ} {V : Set ℂ} {a : ℂ} (h : Unif ψ V a) {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) {ρ : ℝ} (hρ : 0 < ρ) (hV : ball (ψ u) ρ ⊆ V) (huv : ‖ψ v - ψ u‖ ≤ ρ / 32) : ‖v - u‖ ≤ (1 - ‖u‖) / 4 := by
  set g : ℂ → ℂ := fun w => invFunOn ψ (ball 0 1) (ψ u + ρ * w)
  have hin : ∀ w ∈ ball (0 : ℂ) 1, ψ u + ρ * w ∈ ψ '' ball 0 1 := fun w hw => by
    rw [h.image]
    refine hV ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_lt_of_lt_one_right hρ (mem_ball_zero_iff.1 hw)
  have hgm : ∀ w ∈ ball (0 : ℂ) 1, g w ∈ ball (0 : ℂ) 1 := fun w hw => invFunOn_mem (hin w hw)
  have hge : ∀ w ∈ ball (0 : ℂ) 1, ψ (g w) = ψ u + ρ * w := fun w hw => invFunOn_eq (hin w hw)
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hgi : InjOn g (ball 0 1) := fun w hw w' hw' e => by
    have := hge w hw
    rw [e, hge w' hw'] at this
    exact (mul_left_cancel₀ hρ' (add_left_cancel this)).symm
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun w hw => by
    have h1 := hgm w hw
    have h2 := Chart.hasDerivAt_invFunOn isOpen_ball h.diff h.inj h1 (Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj h1)
    rw [hge w hw] at h2
    exact (h2.differentiableAt.comp w (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => ψ u + ρ * w) w)).differentiableWithinAt
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg0 : g 0 = u := h.inj (hgm 0 h00) hu (by rw [hge 0 h00, mul_zero, add_zero])
  have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
  -- the quarter theorem in the unit disk
  have hq : ‖deriv g 0‖ / 4 ≤ 1 - ‖u‖ := by
    by_contra! hcon
    have h1 := Chart.Koebe.quarter_unit koebe hgd hgi
    rw [hg0] at h1
    obtain ⟨e, he, hue⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ u = ‖u‖ * e := by
      by_cases h0 : u = 0
      · exact ⟨1, by simp, by simp [h0]⟩
      · have : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h0).ne'
        exact ⟨u / ‖u‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_pos_iff.2 h0).ne'], (mul_div_cancel₀ _ this).symm⟩
    have h2 : e ∈ ball u (‖deriv g 0‖ / 4) := by
      have h3 : e - u = ((1 - ‖u‖ : ℝ) : ℂ) * e := by
        conv_lhs => rw [hue]
        push_cast; ring
      rw [mem_ball, dist_eq_norm, h3, norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact hcon
    obtain ⟨w, hw, rfl⟩ := h1 h2
    have := mem_ball_zero_iff.1 (hgm w hw)
    linarith
  -- growth
  set w := (ψ v - ψ u) / ρ
  have hw : ‖w‖ ≤ 1 / 32 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]; linarith
  have hw1 : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have hgw : g w = v := h.inj (hgm w hw1) hv (by rw [hge w hw1]; show ψ u + ρ * ((ψ v - ψ u) / ρ) = ψ v; rw [mul_div_cancel₀ _ hρ', add_sub_cancel])
  have h3 := (koebe g hgd hgi w (by linarith)).1
  rw [hgw, hg0] at h3
  refine h3.trans ?_
  have h4 : (31 / 32 : ℝ) ^ 2 ≤ (1 - ‖w‖) ^ 2 := by gcongr; linarith
  have h5 := norm_nonneg (deriv g 0)
  have h6 := norm_nonneg w
  rw [div_le_iff₀ (by positivity)]
  have h7 : ‖deriv g 0‖ * ‖w‖ ≤ 4 * (1 - ‖u‖) * (1 / 32) := mul_le_mul (by linarith) hw h6 (by linarith)
  have h8 : (1 - ‖u‖) / 4 * (31 / 32 : ℝ) ^ 2 ≤ (1 - ‖u‖) / 4 * (1 - ‖w‖) ^ 2 := by gcongr
  linarith

/-- **bounded shape gives a radius** -/
theorem chart_shape {β D : ℝ} (hβ : 0 < β) : ∃ r < 1, ∀ (ψ : ℂ → ℂ) (V K : Set ℂ) (a : ℂ) (d : ℝ), Unif ψ V a → 0 < d → IsPreconnected K → a ∈ K → K ⊆ V → (∀ z ∈ K, ball z (β * d) ⊆ V) → V ⊆ closedBall a (D * d) → K ⊆ ψ '' closedBall 0 r := by
  obtain ⟨T, -, hT⟩ := (isCompact_closedBall (0 : ℂ) D).elim_nhds_subcover (fun z => ball z (β / 64)) fun z _ => ball_mem_nhds z (by positivity)
  set N := T.card
  refine ⟨1 - (1 / 2) ^ N, by have : (0 : ℝ) < (1 / 2) ^ N := by positivity
                              linarith, fun ψ V K a d hψ hd hK haK hKV hnb hVD => ?_⟩
  by_contra hcon
  obtain ⟨w, hwK, hw⟩ := not_subset.1 hcon
  have hKi : K ⊆ ψ '' ball 0 1 := by rw [hψ.image]; exact hKV
  set g := invFunOn ψ (ball 0 1)
  have hgm : ∀ z ∈ K, g z ∈ ball (0 : ℂ) 1 := fun z hz => invFunOn_mem (hKi hz)
  have hge : ∀ z ∈ K, ψ (g z) = z := fun z hz => invFunOn_eq (hKi hz)
  have hgc : ContinuousOn (fun z => ‖g z‖) K := fun z hz => by
    have h1 := hgm z hz
    have h2 := Chart.hasDerivAt_invFunOn isOpen_ball hψ.diff hψ.inj h1 (Koebe.deriv_ne_zero_of_injOn isOpen_ball hψ.diff hψ.inj h1)
    rw [hge z hz] at h2
    exact h2.continuousAt.norm.continuousWithinAt
  have hga : g a = 0 := hψ.inj (hgm a haK) (mem_ball_self one_pos) (by rw [hge a haK, hψ.zero])
  have hgw : 1 - (1 / 2 : ℝ) ^ N < ‖g w‖ := by
    by_contra! h
    exact hw ⟨g w, mem_closedBall_zero_iff.2 h, hge w hwK⟩
  -- points of `K` at the radii `1 - 2^{-j}`
  have hpt : ∀ j : Fin (N + 1), ∃ z ∈ K, ‖g z‖ = 1 - (1 / 2 : ℝ) ^ (j : ℕ) := fun j => by
    have h1 : (1 / 2 : ℝ) ^ N ≤ (1 / 2) ^ (j : ℕ) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_succ_iff.1 j.2)
    have h2 : (1 / 2 : ℝ) ^ (j : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact hK.intermediate_value haK hwK hgc ⟨by rw [hga, norm_zero]; linarith, by linarith⟩
  choose z hzK hz using hpt
  -- two of them are close to each other
  have hcov : ∀ j, ∃ x ∈ T, (z j - a) / d ∈ ball x (β / 64) := fun j => by
    have h1 := hVD (hKV (hzK j))
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 : (z j - a) / (d : ℂ) ∈ closedBall (0 : ℂ) D := by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le, div_le_iff₀ hd]; exact h1
    obtain ⟨x, hx, hx'⟩ := mem_iUnion₂.1 (hT h2)
    exact ⟨x, hx, hx'⟩
  choose x hxT hx using hcov
  obtain ⟨i, -, j, -, hij, hxe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := (Finset.univ : Finset (Fin (N + 1)))) (t := T) (by simp [N]) fun j _ => hxT j
  wlog hlt : (i : ℕ) < j generalizing i j
  · exact this j i hij.symm hxe.symm (lt_of_le_of_ne (not_lt.1 hlt) fun h => hij (Fin.ext h.symm))
  have hclose : ‖z j - z i‖ ≤ β * d / 32 := by
    have h1 := dist_triangle_right ((z j - a) / d) ((z i - a) / d) (x i)
    have h2 := mem_ball.1 (hx i)
    have h3 := mem_ball.1 (hx j)
    rw [← hxe] at h3
    have h4 : (z j - a) / d - (z i - a) / d = (z j - z i) / d := by ring
    rw [dist_eq_norm, h4, norm_div, Complex.norm_real, Real.norm_of_nonneg hd.le] at h1
    have h5 : ‖z j - z i‖ / d ≤ β / 32 := by linarith
    rw [div_le_iff₀ hd] at h5
    linarith
  have h1 := small_pre hψ (hgm _ (hzK i)) (hgm _ (hzK j)) (by positivity : 0 < β * d) (by rw [hge _ (hzK i)]; exact hnb _ (hzK i)) (by rw [hge _ (hzK i), hge _ (hzK j)]; exact hclose)
  have h2 := norm_le_norm_add_norm_sub' (g (z j)) (g (z i))
  rw [hz j, hz i] at h2
  rw [hz i] at h1
  have h3 : (1 / 2 : ℝ) ^ (j : ℕ) ≤ (1 / 2) ^ ((i : ℕ) + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  have h4 : (0 : ℝ) < (1 / 2) ^ (i : ℕ) := by positivity
  rw [pow_succ] at h3
  linarith

end MLC.Jc

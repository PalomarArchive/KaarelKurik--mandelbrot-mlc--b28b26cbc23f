module

public import MLC.ArT

@[expose] public section

/-! # Expansion along an orbit that passes many levels

`Q` closed, `f_c(Q) ⊆ Q`, `0 ∈ Q`. Disks in `ℂ ∖ Q` are pulled back by `f_c`; the pull-backs omit the points `p` with `f_c(p) ∈ Q` too.
* `Chn Ω J a p`: a chain of `J` steps in disks of `Ω` from `a` to `p`;
* `expand`: **if the orbit passes `M` points `x i` with such a chain to a point `p` with `f_c(p) ∈ Q`, the derivative is `τ⁻ᴹ` times larger than the scales tell.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC

/-- a chain of `J` steps from `a` to `p` in disks of `Ω` -/
def Chn (Ω : Set ℂ) (J : ℕ) (a p : ℂ) : Prop := ∃ (z : ℕ → ℂ) (r : ℝ), 0 < r ∧ z 0 = a ∧ z J = p ∧ (∀ i ≤ J, ball (z i) r ⊆ Ω) ∧ ∀ i < J, ‖z (i + 1) - z i‖ ≤ r / 2

/-- the contraction factor of a chain of `J` steps -/
def tau (J : ℕ) : ℝ := (gain J).choose

lemma tau_pos (J : ℕ) : 0 < tau J := (gain J).choose_spec.1
lemma tau_lt (J : ℕ) : tau J < 1 := (gain J).choose_spec.2.1

lemma gain' {J : ℕ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hn : (Ωᶜ).Nontrivial) {a p : ℂ} (h : Chn Ω J a p) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hm : MapsTo φ (ball 0 1) Ω) (h0 : φ 0 = a) (ho : ∀ t ∈ ball (0 : ℂ) 1, φ t ≠ p) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) Ω ∧ ψ 0 = a ∧ ‖deriv φ 0‖ ≤ tau J * ‖deriv ψ 0‖ := by
  obtain ⟨z, r, hr, z0, zJ, hb, hs⟩ := h
  subst z0 zJ
  exact (gain J).choose_spec.2.2 Ω φ z r hΩ hn hr hb hs hφ hm h0 ho

variable {c : ℂ} {Q : Set ℂ}

lemma inv_iter (hi : MapsTo (f c) Q Q) {z : ℂ} (hz : z ∈ Q) (n : ℕ) : (f c)^[n] z ∈ Q := hi.iterate n hz

/-- pull-back of a disk that misses `Q` -/
lemma pull_disk (hi : MapsTo (f c) Q Q) (h0 : (0 : ℂ) ∈ Q) {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hm : MapsTo φ (ball 0 1) Qᶜ) {n : ℕ} {x : ℂ} (hx : (f c)^[n] x = φ 0) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, (f c)^[n] (ψ t) = φ t) ∧ ψ 0 = x ∧ ‖deriv φ 0‖ = ‖deriv (f c)^[n] x‖ * ‖deriv ψ 0‖ := by
  obtain ⟨ψ, h1, h2, h3⟩ := Fbr.branch c hφ (fun i _ t ht h => hm ht (h ▸ inv_iter hi h0 i)) n x hx
  refine ⟨ψ, h1, h2, h3, ?_⟩
  have d1 := (h1.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have d2 : HasDerivAt (f c)^[n] (deriv (f c)^[n] (ψ 0)) (ψ 0) := (Pseudo.f_iter_diff c n _).hasDerivAt
  have d3 := (d2.comp 0 d1).congr_of_eventuallyEq (show φ =ᶠ[𝓝 0] _ by filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht using (h2 t ht).symm)
  rw [d3.deriv, norm_mul, h3]

theorem expand {J : ℕ} (hQ : IsClosed Q) (hQn : Q.Nontrivial) (hi : MapsTo (f c) Q Q) (h0 : (0 : ℂ) ∈ Q) : ∀ (M : ℕ) (x : ℕ → ℂ) (n : ℕ → ℕ) (κ : ℝ), (∀ i < M, 1 ≤ n i ∧ x (i + 1) = (f c)^[n i] (x i) ∧ ∃ p, f c p ∈ Q ∧ Chn Qᶜ J (x i) p) →
    0 < κ → ball (x M) κ ⊆ Qᶜ → ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) Qᶜ ∧ ψ 0 = x 0 ∧ κ ≤ tau J ^ M * (∏ i ∈ Finset.range M, ‖deriv (f c)^[n i] (x i)‖) * ‖deriv ψ 0‖
  | 0, x, n, κ, _, hκ, hb => by
    refine ⟨fun t => x 0 + κ * t, by fun_prop, fun t ht => hb ?_, by simp, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]
      exact mul_lt_of_lt_one_right hκ (mem_ball_zero_iff.1 ht)
    · have : HasDerivAt (fun t : ℂ => x 0 + κ * t) κ 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (κ : ℂ)).const_add (x 0)
      rw [this.deriv, Complex.norm_real, Real.norm_of_nonneg hκ.le]; simp
  | M + 1, x, n, κ, h, hκ, hb => by
    obtain ⟨ψ₁, a1, a2, a3, a4⟩ := expand hQ hQn hi h0 M (fun i => x (i + 1)) (fun i => n (i + 1)) κ (fun i hi' => h (i + 1) (by omega)) hκ hb
    obtain ⟨n1, hx, p, hp, hc⟩ := h 0 (Nat.succ_pos M)
    obtain ⟨φ, b1, b2, b3, b4⟩ := pull_disk hi h0 a1 a2 (n := n 0) (x := x 0) (by rw [a3]; exact hx.symm)
    have hφm : MapsTo φ (ball 0 1) Qᶜ := fun t ht hQt => a2 ht (b2 t ht ▸ inv_iter hi hQt _)
    have hφp : ∀ t ∈ ball (0 : ℂ) 1, φ t ≠ p := fun t ht e => a2 ht (by
      rw [← b2 t ht, e, ← Nat.sub_add_cancel n1, iterate_succ_apply]; exact inv_iter hi hp _)
    obtain ⟨ψ, c1, c2, c3, c4⟩ := gain' hQ.isOpen_compl (by rwa [compl_compl]) hc b1 hφm b3 hφp
    refine ⟨ψ, c1, c2, c3, a4.trans ?_⟩
    rw [b4, Finset.prod_range_succ', pow_succ]
    set D := ∏ i ∈ Finset.range M, ‖deriv (f c)^[n (i + 1)] (x (i + 1))‖
    have hD : 0 ≤ D := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have ht := (tau_pos J).le
    calc tau J ^ M * D * (‖deriv (f c)^[n 0] (x 0)‖ * ‖deriv φ 0‖) ≤ tau J ^ M * D * (‖deriv (f c)^[n 0] (x 0)‖ * (tau J * ‖deriv ψ 0‖)) := by gcongr
      _ = _ := by ring

/-- chains are monotone in the domain and scale well -/
lemma Chn.mono {Ω Ω' : Set ℂ} (h : Ω ⊆ Ω') {J : ℕ} {a p : ℂ} (H : Chn Ω J a p) : Chn Ω' J a p := by
  obtain ⟨z, r, hr, z0, zJ, hb, hs⟩ := H
  exact ⟨z, r, hr, z0, zJ, fun i hi => (hb i hi).trans h, hs⟩

lemma Chn.scale {Ω Ω' : Set ℂ} {J : ℕ} {a p l : ℂ} (hl : l ≠ 0) (H : Chn Ω J a p) (h : ∀ z ∈ Ω, z / l ∈ Ω') : Chn Ω' J (a / l) (p / l) := by
  obtain ⟨z, r, hr, z0, zJ, hb, hs⟩ := H
  have hl' := norm_pos_iff.2 hl
  refine ⟨fun i => z i / l, r / ‖l‖, by positivity, by simp only [z0], by simp only [zJ], fun i hi w hw => ?_, fun i hi => ?_⟩
  · have h1 : w * l ∈ ball (z i) r := by
      rw [mem_ball, dist_eq_norm] at hw ⊢
      have : w * l - z i = (w - z i / l) * l := by field_simp
      rw [this, norm_mul]; exact (lt_div_iff₀ hl').1 hw
    have h2 := h _ (hb i hi h1)
    rwa [mul_div_cancel_right₀ _ hl] at h2
  · rw [← sub_div, norm_div, div_right_comm]
    gcongr; exact hs i hi

end MLC.Ar

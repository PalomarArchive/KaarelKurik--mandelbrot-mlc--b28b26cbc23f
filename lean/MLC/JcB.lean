module

public import MLC.FbrA
public import MLC.FirstStep
public import MLC.PtE

@[expose] public section

/-! # Univalent pull-backs shrink

`notes-review/Julia-lc-plan.md`, section 2, (S).
* `esc`: a point far out moves further out, so a point that comes back often has a bounded orbit;
* **`shrink`: if `h` is univalent on the unit disk and `f^t ∘ h` is bounded by `R`, then `h (closedBall 0 r)` is small for large `t`**, if the filled Julia set has no interior;
* `branch_at`: inverse branches of `f^j` along a holomorphic map of the disk, with any base point; the critical value must be avoided only by the branches that are used. -/

open Set Filter Topology Metric Complex Function

namespace MLC.Jc

/-- far out the modulus does not decrease -/
lemma esc_step {c z : ℂ} (h : ‖c‖ + 2 ≤ ‖z‖) : ‖z‖ ≤ ‖f c z‖ := by
  have h1 : ‖z‖ ^ 2 - ‖c‖ ≤ ‖f c z‖ := by
    have := norm_sub_le (z ^ 2 + c) c
    rw [add_sub_cancel_right, norm_pow] at this
    change _ ≤ ‖z ^ 2 + c‖; linarith
  nlinarith [norm_nonneg c]

lemma esc {c z : ℂ} (h : ‖c‖ + 2 ≤ ‖z‖) (n : ℕ) : ‖z‖ ≤ ‖(f c)^[n] z‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (esc_step (h.trans ih))

/-- a point that is in a fixed disk at arbitrarily late times has a bounded orbit -/
lemma bdd_of_often {c z : ℂ} {R : ℝ} (h : ∀ N, ∃ t, N ≤ t ∧ ‖(f c)^[t] z‖ ≤ R) (m : ℕ) : ‖(f c)^[m] z‖ ≤ max R (‖c‖ + 2) := by
  by_contra! hm
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hm
  obtain ⟨t, ht, htR⟩ := h m
  have h3 := esc h2.le (t - m)
  rw [← iterate_add_apply, Nat.sub_add_cancel ht] at h3
  linarith

/-- **univalent pull-backs shrink** -/
theorem shrink {c : ℂ} (hc : interior {z | Bornology.IsBounded (range fun n : ℕ => (f c)^[n] z)} = ∅) {R r ε : ℝ} (hr : r < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ t, N ≤ t → ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) → InjOn h (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, ‖(f c)^[t] (h z)‖ ≤ R) →
      ∀ z ∈ closedBall (0 : ℂ) r, ∀ w ∈ closedBall (0 : ℂ) r, ‖h z - h w‖ < ε := by
  by_contra! hcon
  choose t ht h hd hi hR z hz w hw hzw using hcon
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hr1 : 0 < 1 - r := by linarith
  set δ := ε * (1 - r) ^ 2 / 2
  have hδ : 0 < δ := by positivity
  -- the derivatives stay away from zero
  have grow : ∀ k, ∀ u ∈ closedBall (0 : ℂ) r, ‖h k u - h k 0‖ ≤ ‖deriv (h k) 0‖ / (1 - r) ^ 2 := fun k u hu => by
    have hu' : ‖u‖ ≤ r := by simpa using hu
    refine (koebe (h k) (hd k) (hi k) u (hu'.trans_lt hr)).1.trans ?_
    have h1 : 0 < 1 - ‖u‖ := by linarith
    have h2 := norm_nonneg (deriv (h k) 0)
    gcongr
    exact mul_le_of_le_one_right h2 (hu'.trans hr.le)
  have hder : ∀ k, δ ≤ ‖deriv (h k) 0‖ := fun k => by
    have h1 : ε ≤ 2 * (‖deriv (h k) 0‖ / (1 - r) ^ 2) := by
      have := norm_sub_le (h k (z k) - h k 0) (h k (w k) - h k 0)
      rw [sub_sub_sub_cancel_right] at this
      linarith [hzw k, grow k _ (hz k), grow k _ (hw k)]
    have h2 : ε * (1 - r) ^ 2 ≤ 2 * ‖deriv (h k) 0‖ := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (1 - r))
      rwa [mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
    simp only [δ]; linarith
  -- the centers are bounded
  have hcen : ∀ k, h k 0 ∈ closedBall (0 : ℂ) (max R (‖c‖ + 2)) := fun k => by
    rw [mem_closedBall_zero_iff]
    by_contra! hk
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hk
    linarith [esc h2.le (t k), hR k 0 h00]
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : ℂ) (max R (‖c‖ + 2))).tendsto_subseq hcen
  -- a disk in the filled Julia set
  have hsub : ball a (δ / 8) ⊆ {z | Bornology.IsBounded (range fun n : ℕ => (f c)^[n] z)} := fun y hy => by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := max R (‖c‖ + 2))).subset ?_
    rintro _ ⟨m, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine bdd_of_often (fun N => ?_) m
    obtain ⟨k, hk, hkN⟩ := ((ha.eventually (ball_mem_nhds a (by positivity : 0 < δ / 8))).and (eventually_ge_atTop N)).exists
    have h1 : y ∈ ball (h (φ k) 0) (‖deriv (h (φ k)) 0‖ / 4) := by
      rw [mem_ball] at hy ⊢
      change dist (h (φ k) 0) a < δ / 8 at hk
      have := dist_triangle_right y (h (φ k) 0) a
      have := hder (φ k)
      linarith
    obtain ⟨u, hu, rfl⟩ := Chart.Koebe.quarter_unit koebe (hd _) (hi _) h1
    exact ⟨t (φ k), hkN.trans (hφ.id_le k |>.trans (ht _)), hR _ u hu⟩
  have := interior_maximal hsub isOpen_ball (mem_ball_self (by positivity))
  rw [hc] at this
  exact this

/-- inverse branches along a holomorphic map `k` of the disk, with base point `s₀` -/
theorem branch_at (c : ℂ) {k : ℂ → ℂ} (hk : DifferentiableOn ℂ k (ball 0 1)) {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) 1) (j : ℕ) :
    ∀ w : ℂ, (f c)^[j] w = k s₀ →
      (∀ i < j, ∀ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) → (∀ t ∈ ball (0 : ℂ) 1, (f c)^[i] (G t) = k t) → G s₀ = (f c)^[j - i] w → ∀ t ∈ ball (0 : ℂ) 1, G t ≠ c) →
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ (∀ t ∈ ball (0 : ℂ) 1, (f c)^[j] (G t) = k t) ∧ G s₀ = w := by
  induction j with
  | zero => exact fun w hw _ => ⟨k, hk, fun t _ => rfl, hw.symm⟩
  | succ j ih =>
    intro w hw hav
    obtain ⟨G, hG, hGr, hGw⟩ := ih (f c w) (by rwa [iterate_succ_apply] at hw) fun i hi G h1 h2 h3 => hav i (by omega) G h1 h2 (by rw [h3, ← iterate_succ_apply]; congr 2; omega)
    have h0 : ∀ t ∈ ball (0 : ℂ) 1, G t - c ≠ 0 := fun t ht h => hav j (Nat.lt_succ_self j) G hG hGr (by rw [hGw, Nat.add_sub_cancel_left]; rfl) t ht (sub_eq_zero.1 h)
    obtain ⟨l, hl, hl2⟩ := Lin.exists_log isOpen_ball (convex_ball (0 : ℂ) 1) ⟨s₀, hs₀⟩ (hG.sub_const c) h0
    have hs2 : ∀ t ∈ ball (0 : ℂ) 1, exp (l t / 2) ^ 2 = G t - c := fun t ht => by
      rw [← exp_nat_mul, ← hl2 t ht]; congr 1; push_cast; ring
    have hstep : ∀ t ∈ ball (0 : ℂ) 1, ∀ y, y ^ 2 = exp (l t / 2) ^ 2 → (f c)^[j + 1] y = k t := fun t ht y hy => by
      rw [iterate_succ_apply]; change (f c)^[j] (y ^ 2 + c) = _
      rw [hy, hs2 t ht, sub_add_cancel, hGr t ht]
    have hsw : exp (l s₀ / 2) ^ 2 = w ^ 2 := by rw [hs2 s₀ hs₀, hGw]; change w ^ 2 + c - c = _; ring
    have hs : DifferentiableOn ℂ (fun t => exp (l t / 2)) (ball 0 1) := (hl.div_const 2).cexp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsw with h | h
    · exact ⟨_, hs, fun t ht => hstep t ht _ rfl, h⟩
    · exact ⟨_, hs.neg, fun t ht => hstep t ht _ (neg_sq _), by simp only [Pi.neg_apply, h, neg_neg]⟩

/-- **a connected set over the image of `k` is in the image of the branch**, if it contains one point of it -/
theorem sub_branch {c : ℂ} {k G : ℂ → ℂ} {j : ℕ} (hki : InjOn k (ball 0 1)) (hG : DifferentiableOn ℂ G (ball 0 1)) (hGr : ∀ t ∈ ball (0 : ℂ) 1, (f c)^[j] (G t) = k t)
    {Q Y : Set ℂ} (hQ : IsCompact Q) (hQ1 : Q ⊆ ball 0 1) (hY : IsPreconnected Y) (hYQ : ∀ y ∈ Y, (f c)^[j] y ∈ k '' Q) {s₀ : ℂ} (hs₀ : s₀ ∈ Q) (hsY : G s₀ ∈ Y) : Y ⊆ G '' Q := by
  have hGi : InjOn G (ball 0 1) := fun a ha b hb h => hki ha hb (by rw [← hGr a ha, ← hGr b hb, h])
  have hop : IsOpen (G '' ball 0 1) := Pt.inj_open hG hGi isOpen_ball
  have hcl : IsClosed (G '' Q) := (hQ.image_of_continuousOn (hG.continuousOn.mono hQ1)).isClosed
  have key : ∀ y ∈ Y, y ∈ G '' ball 0 1 → y ∈ G '' Q := by
    rintro _ hy ⟨t, ht, rfl⟩
    obtain ⟨q, hq, hqt⟩ := hYQ _ hy
    rw [hGr t ht] at hqt
    exact ⟨t, hki (hQ1 hq) ht hqt ▸ hq, rfl⟩
  intro y hy
  by_contra hcon
  obtain ⟨u, hu, hu1, hu2⟩ := hY _ _ hop hcl.isOpen_compl (fun z _ => (em (z ∈ G '' Q)).imp (fun h => image_mono hQ1 h) id) ⟨_, hsY, s₀, hQ1 hs₀, rfl⟩ ⟨y, hy, hcon⟩
  exact hu2 (key u hu hu1)

end MLC.Jc

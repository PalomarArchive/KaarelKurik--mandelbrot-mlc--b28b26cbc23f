module

public import MLC.HyK

@[expose] public section

/-! # The unstable curves on the wider domains

Through `F ω` there is a holomorphic curve `ψ` in `Tan (U ω)` with a backward orbit: `ψ ω τ j t` is the point `j` steps before `ψ ω ω 0 t`, in the slice of the sequence `τ`, the shift of `ω` by `-j`. The height `Λ` is the coordinate of the curve. The curves are the images of the curves of the thin slices. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-- **the operator on limits of the levels of parameters** -/
lemma step_lim {W W' : Set ℂ} (oW : IsOpen W) (bW : Bornology.IsBounded W) (zW : (0 : ℂ) ∈ W) (oW' : IsOpen W') (bW' : Bornology.IsBounded W') (zW' : (0 : ℂ) ∈ W') {q : ℕ} (hq : 0 < q) {p p' : ℕ → ℕ} {c : ℕ → ℂ} {h : Tan W'}
    (hl : Tendsto (fun k => hR (p k) W' (c k)) atTop (𝓝 h)) (hp : ∀ᶠ k in atTop, 0 < p k ∧ p' k = p k * q ∧ MLC.HC.A (p k) (c k) ≠ 0 ∧ MLC.HC.A (p' k) (c k) ≠ 0) (H : Dop q W h) :
    Tendsto (fun k => hR (p' k) W (c k)) atTop (𝓝 (Rop q W h)) := by
  refine ((rn_diff oW bW zW oW' zW' hq H).continuousAt.tendsto.comp hl).congr' ?_
  filter_upwards [hl.eventually (dn_open oW' bW zW H), hp] with k k1 ⟨k2, k3, k4, k5⟩
  rw [k3] at k5 ⊢
  exact rop_hR bW zW oW' bW' zW' hq k2 k4 k5 k1

/-- the levels of the parameters that converge to `ω` -/
lemma lp_step {ω σ : Seqz b} {l : ℕ → (𝕋).P} {k j n : ℕ} (hl : ∀ i : ℕ, l i = ω.1 (i - k)) (hk : j + n ≤ k) (hσ : σ = Seqz.sft (-(j + n : ℕ) : ℤ) ω) : lp l (k - j) = lp l (k - (j + n)) * bq n σ.1 := by
  rw [lp, lp, bq, show k - j + 1 = k - (j + n) + 1 + n by omega, Mx.lvl_add]
  congr 2
  funext i
  rw [hl, hσ, Seqz.sft_apply]; congr 1; push_cast [Nat.cast_sub hk]; ring

/-- the curves of `Core` with the shifts of `Seqz` -/
lemma Core.lims (E : Core b) (ω : Seqz b) {t : ℂ} (ht : t ∈ ball (0 : ℂ) E.κ₀) : ∃ (l : ℕ → ℕ → (𝕋).P) (c : ℕ → ℂ), (∀ k (i : ℕ), l k i = ω.1 (i - k)) ∧ (∀ᶠ k in atTop, ∀ L ≤ k, MLC.HC.A (lp (l k) L) (c k) ≠ 0) ∧
    ∀ (j : ℕ) (σ : Seqz b), σ = Seqz.sft (-j : ℤ) ω → Tendsto (fun k => hR (lp (l k) (k - j)) (E.V σ.1) (c k)) atTop (𝓝 (E.Φ σ.1 (E.χ ω.1 j t))) := by
  obtain ⟨l, c, h1, h2, h3⟩ := E.lim ω.1 ω.2 t ht
  refine ⟨l, c, h1, h2, fun j σ hσ => ?_⟩
  have e : σ.1 = shb j ω.1 := by rw [hσ]; funext i; show ω.1 _ = ω.1 _; congr 1
  rw [e]; exact h3 j

/-- **the unstable curves** in the slices `Tan (U ω)` -/
structure Crv (b : ℕ) (κ P r : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) (Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ) (ψ : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (U τ.1)) : Prop where
  pos : 0 < κ ∧ 0 < P ∧ 0 < r ∧ r < 1
  dif : ∀ (ω τ : Seqz b) (j : ℕ), τ = Seqz.sft (-j : ℤ) ω → DifferentiableOn ℂ (ψ ω τ j) (ball 0 κ)
  /-- the backward orbit converges to the horseshoe -/
  le : ∀ (ω τ : Seqz b) (j : ℕ), τ = Seqz.sft (-j : ℤ) ω → ∀ t ∈ ball (0 : ℂ) κ, ‖ψ ω τ j t - F τ.1‖ ≤ P * r ^ j * ‖t‖
  ren : ∀ (ω τ τ' : Seqz b) (j : ℕ), τ = Seqz.sft (-j : ℤ) ω → τ' = Seqz.sft (-(j + 1 : ℕ) : ℤ) ω → ∀ t ∈ ball (0 : ℂ) κ, Dop (bq 1 τ'.1) (U τ.1) (ψ ω τ' (j + 1) t) ∧ Rop (bq 1 τ'.1) (U τ.1) (ψ ω τ' (j + 1) t) = ψ ω τ j t
  /-- the height is the coordinate of the curve -/
  lam : ∀ (ω : Seqz b), ∀ t ∈ ball (0 : ℂ) κ, Λ ω (ψ ω ω 0 t) = t

/-- **the unstable curves on the wider domains** -/
theorem Wd.crv {E : Core b} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {R : ∀ ω, Tan (U ω) →L[ℂ] Tan (E.V ω)} {n₀ : ℕ} {C r : ℝ} (H : Wd E U F R n₀ C r) :
    ∃ (κ P : ℝ) (ψ : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (U τ.1)), Crv b κ P E.r U F (fun ω h => E.L ω.1 (R ω.1 h)) ψ := by
  have := H.slc
  have hA := E.hA
  have hκ := E.hκ
  have hκ₀ := E.hκ₀
  have hP := E.hP
  have hr := E.hr
  have hr1 := E.hr1
  have hsl := fun ω : Seqz b => Slc.op (b := b) (U := U) ω.1 ω.2
  obtain ⟨ε₁, h1, H1⟩ := E.rsy.unif (U := U) n₀ fun ω => (H.renB le_rfl ω _ rfl).1
  obtain ⟨ε₂, h2, H2⟩ := H.rsy.unif (U := U) 1 fun ω => (H.ren le_rfl ω _ rfl).1
  set Q := E.A / E.κ * E.P with hQ
  have hQ0 : 0 < Q := by positivity
  set P := 1 / ε₁ * Q with hPd
  have hP0 : 0 < P := by positivity
  set κ := min E.κ₀ (min (ε₁ / Q) (ε₂ / P)) with hκd
  have hκ0 : 0 < κ := lt_min hκ₀ (lt_min (by positivity) (by positivity))
  have sκ : ∀ t ∈ ball (0 : ℂ) κ, t ∈ ball (0 : ℂ) E.κ₀ := fun t ht => ball_subset_ball (min_le_left _ _) ht
  -- the sequence `n₀` steps before `τ`
  set bk : Seqz b → Seqz b := fun τ => Seqz.sft (-n₀ : ℤ) τ with hbk
  have bk1 : ∀ τ, τ = Seqz.sft n₀ (bk τ) := fun τ => by rw [hbk]; simp only; rw [Seqz.sft_sft, neg_add_cancel, Seqz.sft_zero]
  have bk2 : ∀ (ω τ : Seqz b) (j : ℕ), τ = Seqz.sft (-j : ℤ) ω → bk τ = Seqz.sft (-(j + n₀ : ℕ) : ℤ) ω := fun ω τ j h => by rw [hbk, h]; simp only; rw [Seqz.sft_sft]; congr 1; push_cast; ring_nf
  set x : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (E.V (bk τ).1) := fun ω τ j t => E.Φ (bk τ).1 (E.χ ω.1 (j + n₀) t) with hx
  have x1 : ∀ (ω τ : Seqz b) (j : ℕ), ∀ t ∈ ball (0 : ℂ) κ, ‖x ω τ j t - E.F (bk τ).1‖ ≤ Q * E.r ^ j * ‖t‖ := fun ω τ j t ht => by
    obtain ⟨a1, a2⟩ := E.xle ω.1 ω.2 (j + n₀) t (sκ t ht)
    refine (E.up (bk τ).2 a2).trans ?_
    calc E.A / E.κ * ‖E.χ ω.1 (j + n₀) t‖ ≤ E.A / E.κ * (E.P * (E.r ^ j * 1) * ‖t‖) := by
          gcongr
          exact a1.trans (by rw [pow_add]; gcongr; exact pow_le_one₀ hr.le hr1.le)
      _ = _ := by rw [hQ]; ring
  have x2 : ∀ (ω τ : Seqz b) (j : ℕ), ∀ t ∈ ball (0 : ℂ) κ, x ω τ j t ∈ ball (E.F (bk τ).1) ε₁ := fun ω τ j t ht => by
    refine mem_ball_iff_norm.2 ((x1 ω τ j t ht).trans_lt ?_)
    have h3 : E.r ^ j ≤ 1 := pow_le_one₀ hr.le hr1.le
    calc Q * E.r ^ j * ‖t‖ ≤ Q * 1 * ‖t‖ := by gcongr
      _ < Q * 1 * (ε₁ / Q) := by gcongr; exact (mem_ball_zero_iff.1 ht).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      _ = ε₁ := by field_simp
  have op1 : ∀ τ : Seqz b, Opb (W := U τ.1) (bq n₀ (bk τ).1) (E.F (bk τ).1) ε₁ := fun τ => by have := H1 (bk τ); rwa [← bk1] at this
  have od : ∀ τ : Seqz b, DifferentiableOn ℂ (Rop (bq n₀ (bk τ).1) (U τ.1) : Tan (E.V (bk τ).1) → Tan (U τ.1)) (ball (E.F (bk τ).1) ε₁) := fun τ => by
    obtain ⟨o1, -, z1⟩ := E.op (bk τ).2
    obtain ⟨o3, b3, z3⟩ := hsl τ
    exact ((op1 τ).der o3 b3 z3 o1 z1 (bq_pos _ _) h1).1
  set ψ : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (U τ.1) := fun ω τ j t => Rop (bq n₀ (bk τ).1) (U τ.1) (x ω τ j t) with hψ
  have le1 : ∀ (ω τ : Seqz b) (j : ℕ), ∀ t ∈ ball (0 : ℂ) κ, ‖ψ ω τ j t - F τ.1‖ ≤ P * E.r ^ j * ‖t‖ := fun ω τ j t ht => by
    have a1 := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1) (od τ) (fun z hz => by rw [mem_closedBall_iff_norm]; exact ((op1 τ) z hz).2) (x2 ω τ j t ht)
    rw [dist_eq_norm, dist_eq_norm, (H.renB le_rfl _ _ (bk1 τ)).2] at a1
    refine a1.trans ?_
    calc 1 / ε₁ * ‖x ω τ j t - E.F (bk τ).1‖ ≤ 1 / ε₁ * (Q * E.r ^ j * ‖t‖) := by gcongr; exact x1 ω τ j t ht
      _ = _ := by rw [hPd]; ring
  -- the curves are limits of the levels
  have lm : ∀ ω : Seqz b, ∀ t ∈ ball (0 : ℂ) κ, ∃ (l : ℕ → ℕ → (𝕋).P) (c : ℕ → ℂ), (∀ k (i : ℕ), l k i = ω.1 (i - k)) ∧ (∀ᶠ k in atTop, ∀ L ≤ k, MLC.HC.A (lp (l k) L) (c k) ≠ 0) ∧ Tendsto (fun k => hR (lp (l k) k) (E.V ω.1) (c k)) atTop (𝓝 (E.Φ ω.1 t)) ∧
      ∀ (j : ℕ) (τ : Seqz b), τ = Seqz.sft (-j : ℤ) ω → ∀ W : Set ℂ, IsOpen W → Bornology.IsBounded W → (0 : ℂ) ∈ W → Dop (bq n₀ (bk τ).1) W (x ω τ j t) → Tendsto (fun k => hR (lp (l k) (k - j)) W (c k)) atTop (𝓝 (Rop (bq n₀ (bk τ).1) W (x ω τ j t))) := fun ω t ht => by
    obtain ⟨l, c, a1, a2, a3⟩ := E.lims ω (sκ t ht)
    have h0 := a3 0 ω (by rw [Nat.cast_zero, neg_zero, Seqz.sft_zero])
    rw [E.xzero ω.1 ω.2 t (sκ t ht)] at h0
    refine ⟨l, c, a1, a2, h0, fun j τ hτ W oW bW zW hD => ?_⟩
    obtain ⟨o1, b1, z1⟩ := E.op (bk τ).2
    refine step_lim oW bW zW o1 b1 z1 (bq_pos _ _) (a3 (j + n₀) (bk τ) (bk2 ω τ j hτ)) ?_ hD
    filter_upwards [a2, eventually_ge_atTop (j + n₀)] with k k1 k2
    exact ⟨lp_pos _ _, lp_step (a1 k) k2 (bk2 ω τ j hτ), k1 _ (Nat.sub_le _ _), k1 _ (Nat.sub_le _ _)⟩
  refine ⟨κ, P, ψ, ⟨hκ0, hP0, hr, hr1⟩, fun ω τ j hτ t ht => ?_, fun ω τ j hτ => le1 ω τ j, fun ω τ τ' j h h' t ht => ?_, fun ω t ht => ?_⟩
  · obtain ⟨-, a2⟩ := E.xle ω.1 ω.2 (j + n₀) t (sκ t ht)
    have d1 := (E.xdif ω.1 ω.2 (j + n₀)).differentiableAt (isOpen_ball.mem_nhds (sκ t ht))
    have d2 := (E.dif (bk τ).1 (bk τ).2).differentiableAt (isOpen_ball.mem_nhds a2)
    have d3 := (od τ).differentiableAt (isOpen_ball.mem_nhds (x2 ω τ j t ht))
    exact (d3.comp t (d2.comp t d1)).differentiableWithinAt
  · obtain ⟨o3, b3, z3⟩ := hsl τ
    obtain ⟨o4, b4, z4⟩ := hsl τ'
    have hτ : τ = Seqz.sft 1 τ' := by rw [h', h, Seqz.sft_sft]; congr 1; push_cast; ring_nf
    have hD : Dop (bq 1 τ'.1) (U τ.1) (ψ ω τ' (j + 1) t) := by
      have := H2 τ' (ψ ω τ' (j + 1) t) (mem_ball_iff_norm.2 ((le1 ω τ' (j + 1) t ht).trans_lt (by
        have h3 : E.r ^ (j + 1) ≤ 1 := pow_le_one₀ hr.le hr1.le
        calc P * E.r ^ (j + 1) * ‖t‖ ≤ P * 1 * ‖t‖ := by gcongr
          _ < P * 1 * (ε₂ / P) := by gcongr; exact (mem_ball_zero_iff.1 ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
          _ = ε₂ := by field_simp)))
      have h4 := this.1
      rwa [Nat.cast_one, ← hτ] at h4
    refine ⟨hD, ?_⟩
    obtain ⟨l, c, a1, a2, -, a3⟩ := lm ω t ht
    have l1 := a3 (j + 1) τ' h' (U τ'.1) o4 b4 z4 ((op1 τ') _ (x2 ω τ' (j + 1) t ht)).1
    have l2 := a3 j τ h (U τ.1) o3 b3 z3 ((op1 τ) _ (x2 ω τ j t ht)).1
    refine tendsto_nhds_unique (step_lim o3 b3 z3 o4 b4 z4 (bq_pos _ _) l1 ?_ hD) l2
    filter_upwards [a2, eventually_ge_atTop (j + 1)] with k k1 k2
    exact ⟨lp_pos _ _, lp_step (a1 k) k2 h', k1 _ (Nat.sub_le _ _), k1 _ (Nat.sub_le _ _)⟩
  · have hω : ω = Seqz.sft (-(0 : ℕ) : ℤ) ω := by rw [Nat.cast_zero, neg_zero, Seqz.sft_zero]
    obtain ⟨l, c, a1, a2, a3, a4⟩ := lm ω t ht
    obtain ⟨o1, b1, z1⟩ := E.op ω.2
    obtain ⟨p1, p2, p3⟩ := E.op (bk ω).2
    obtain ⟨-, b3, -⟩ := hsl ω
    obtain ⟨c1, c2⟩ := rop_sub p1 p3 (H.sub ω) z1 b3 (bq_pos _ _) ((op1 ω) _ (x2 ω ω 0 t ht)).1
    have e1 : R ω.1 (ψ ω ω 0 t) = Rop (bq n₀ (bk ω).1) (E.V ω.1) (x ω ω 0 t) := tan_ext fun z hz => (H.res ω _ z hz).trans (c2 z hz).symm
    have e2 : (Rop (bq n₀ (bk ω).1) (E.V ω.1) (x ω ω 0 t) : Tan (E.V ω.1)) = E.Φ ω.1 t := tendsto_nhds_unique (a4 0 ω hω (E.V ω.1) o1 b1 z1 c1) a3
    show E.L ω.1 (R ω.1 (ψ ω ω 0 t)) = t
    rw [e1, e2]
    exact (E.mem ω.1 ω.2 t (ball_subset_ball (E.hκκ.trans (by linarith)) (sκ t ht))).2

end MLC.Ar

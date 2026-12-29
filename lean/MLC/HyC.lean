module

public import MLC.HyB

@[expose] public section

/-! # The hyperbolic splitting

For the operators `R i j` of `HyB`, between the Banach slices of the sequences `sh j ω`:

* `Core.stab`: the derivative contracts the tangent space of the class, by Schwarz's lemma on curves in the class;
* `Core.unst`: the derivative expands the tangent of the unstable curve;
* `Hyp`: hyperbolicity: an invariant splitting into a closed hyperplane, which is contracted, and a line, which is expanded. The hyperplane is the tangent space of the class;
* **`exists_hyp`: for each `b`, hyperbolicity holds with constants that depend on `b` only**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-! ## 0. Contraction along a class -/

/-- a point moved along the transversal by its height is in the class -/
lemma Wi.leaf {B δ θ : ℝ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}
    (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃) {h : Tan U} (hh : h ∈ ball h₀ ρ₀) (hh' : h + Λ y₀ h • e ∈ ball h₀ ρ₀) : Λ y₀ (h + Λ y₀ h • e) = 0 :=
  (Gr.zero W.gr W.gr_y hh').2 (((W.gr_y.2 h hh).2 _ (W.gr_y.2 h hh).1.le).2 rfl)

/-- **contraction**: if the operator sends the hypersurface `L = 0` near `F` to distance `≤ c` from `F' = R F`, its derivative at `F` is at most a constant times `c` on the tangent space. By Schwarz's lemma on curves in the hypersurface -/
theorem stab_gen {U U' : Set ℂ} (o1 : IsOpen U) (o2 : Bornology.IsBounded U) (o3 : (0 : ℂ) ∈ U) (o4 : IsOpen U') (o6 : (0 : ℂ) ∈ U') {q : ℕ} (hq : 0 < q) {F e : Tan U'} {F' : Tan U} {L : Tan U' → ℂ} {ℓ : Tan U' →L[ℂ] ℂ} {ρ₀ A : ℝ} (hA : 0 < A) (hρ : A⁻¹ ≤ ρ₀)
    (hL : ∀ h ∈ ball F ρ₀, DifferentiableAt ℂ L h) (hL0 : L F = 0) (hℓ : HasFDerivAt L ℓ F) (hle : ∀ h ∈ ball F ρ₀, ‖L h‖ ≤ A * ‖h - F‖) (hen : ‖e‖ ≤ A) (hgr : ∀ h ∈ ball F ρ₀, h + L h • e ∈ ball F ρ₀ → L (h + L h • e) = 0)
    {c : ℝ} (hc : 0 ≤ c) (h1 : Rop q U F = F') (hn : ∀ h ∈ ball F ρ₀, L h = 0 → Dop q U h ∧ ‖Rop q U h - F'‖ ≤ c) {v : Tan U'} (hv : ℓ v = 0) : ‖fderiv ℂ (Rop q U : Tan U' → Tan U) F v‖ ≤ A * (1 + A * A) * c * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [map_zero, norm_zero, norm_zero, mul_zero]
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hD : Dop q U F := (hn F (mem_ball_self ((inv_pos.2 hA).trans_le hρ)) hL0).1
  set δ := (A * (1 + A * A) * ‖v‖)⁻¹ with hδd
  have hδ : 0 < δ := by positivity
  -- the curve in the class
  set g : ℂ → Tan U' := fun t => F + t • v + L (F + t • v) • e with hg
  have k1 : ∀ t ∈ ball (0 : ℂ) δ, (1 + A * A) * ‖t • v‖ < A⁻¹ := fun t ht => by
    have := mem_ball_zero_iff.1 ht
    rw [norm_smul]
    calc (1 + A * A) * (‖t‖ * ‖v‖) < (1 + A * A) * (δ * ‖v‖) := by gcongr
      _ = A⁻¹ := by rw [hδd]; field_simp
  have k2 : ∀ t ∈ ball (0 : ℂ) δ, F + t • v ∈ ball F ρ₀ := fun t ht => by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    have h2 := k1 t ht
    have h3 : 0 ≤ A * A * ‖t • v‖ := by positivity
    linarith
  have k3 : ∀ t ∈ ball (0 : ℂ) δ, g t ∈ ball F ρ₀ ∧ L (g t) = 0 := fun t ht => by
    have h2 := hle _ (k2 t ht)
    rw [add_sub_cancel_left] at h2
    have h3 : g t ∈ ball F ρ₀ := by
      rw [mem_ball_iff_norm, show g t - F = t • v + L (F + t • v) • e by simp only [hg]; abel]
      have h4 : ‖L (F + t • v) • e‖ ≤ A * ‖t • v‖ * A := by
        rw [norm_smul]; exact mul_le_mul h2 hen (norm_nonneg _) (by positivity)
      have h5 := norm_add_le (t • v) (L (F + t • v) • e)
      have h6 := k1 t ht
      linarith
    exact ⟨h3, hgr _ (k2 t ht) h3⟩
  have g0 : g 0 = F := by simp only [hg, zero_smul, add_zero]; rw [hL0, zero_smul, add_zero]
  have d1 : ∀ t : ℂ, HasDerivAt (fun t : ℂ => F + t • v) v t := fun t => by simpa using ((hasDerivAt_id t).smul_const v).const_add F
  have d2 : ∀ t ∈ ball (0 : ℂ) δ, DifferentiableAt ℂ g t := fun t ht =>
    (d1 t).differentiableAt.add (((hL _ (k2 t ht)).comp t (d1 t).differentiableAt).smul_const e)
  have d3 : HasDerivAt g v 0 := by
    have a1 : HasFDerivAt L ℓ (F + (0 : ℂ) • v) := by rw [zero_smul, add_zero]; exact hℓ
    have a2 := (d1 0).add ((a1.comp_hasDerivAt (0 : ℂ) (d1 0)).smul_const e)
    rw [hv, zero_smul, add_zero] at a2
    exact a2
  have dR : ∀ h : Tan U', Dop q U h → DifferentiableAt ℂ (Rop q U : Tan U' → Tan U) h := fun h hh => rn_diff o1 o2 o3 o4 o6 hq hh
  have d4 : HasDerivAt (fun t => (Rop q U (g t) : Tan U)) (fderiv ℂ (Rop q U : Tan U' → Tan U) F v) 0 := by
    have a1 : HasFDerivAt (Rop q U : Tan U' → Tan U) (fderiv ℂ (Rop q U : Tan U' → Tan U) F) (g 0) := by rw [g0]; exact (dR _ hD).hasFDerivAt
    exact a1.comp_hasDerivAt (0 : ℂ) d3
  have d5 : DifferentiableOn ℂ (fun t => (Rop q U (g t) : Tan U)) (ball 0 δ) := fun t ht =>
    ((dR _ (hn _ (k3 t ht).1 (k3 t ht).2).1).comp t (d2 t ht)).differentiableWithinAt
  have d6 := Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := c) d5 (fun t ht => by
    rw [g0, h1, mem_closedBall, dist_eq_norm]; exact (hn _ (k3 t ht).1 (k3 t ht).2).2) hδ
  rw [d4.deriv] at d6
  refine d6.trans (le_of_eq ?_)
  rw [hδd, div_inv_eq_mul]; ring

namespace Core
variable (E : Core b) {ω : ℤ → (𝕋).P}

/-! ## 1. The class and the curve at the center -/

/-- the function whose zero set is the class -/
abbrev L (ω : ℤ → (𝕋).P) : Tan (E.V ω) → ℂ := (E.D ω).Λ (E.y ω 0)

/-- its derivative at the center -/
def ell (ω : ℤ → (𝕋).P) : Tan (E.V ω) →L[ℂ] ℂ := fderiv ℂ (E.L ω) (E.F ω)

/-- the tangent of the unstable curve at the center -/
def tg (ω : ℤ → (𝕋).P) : Tan (E.V ω) := deriv (E.Φ ω) 0

lemma rho (hω : Bd b ω) : E.A⁻¹ ≤ (E.D ω).ρ₀ := by
  have := (E.hG ω hω).hρ'
  have := E.hA
  rwa [inv_le_iff_one_le_mul₀' this]

lemma rho_pos (hω : Bd b ω) : 0 < (E.D ω).ρ₀ := (inv_pos.2 E.hA).trans_le (E.rho hω)

lemma lam_an (hω : Bd b ω) : AnalyticOnNhd ℂ (E.L ω) (ball (E.F ω) (E.D ω).ρ₀) := by
  obtain ⟨u, n, W⟩ := E.W hω
  exact W.gr_y.1

lemma lam_zero (hω : Bd b ω) : E.L ω (E.F ω) = 0 := by
  obtain ⟨u, n, W⟩ := E.W hω
  exact W.base.2

lemma lam_maps (hω : Bd b ω) : MapsTo (E.L ω) (ball (E.F ω) (E.D ω).ρ₀) (closedBall (E.L ω (E.F ω)) (E.D ω).r₁) := fun h hh => by
  rw [E.lam_zero hω, mem_closedBall_zero_iff]
  obtain ⟨u, n, W⟩ := E.W hω
  exact (W.gr_y.2 h hh).1.le

lemma ratio (hω : Bd b ω) : (E.D ω).r₁ / (E.D ω).ρ₀ ≤ E.A := (div_le_iff₀ (E.rho_pos hω)).2 (E.hG ω hω).hr

lemma lam_le (hω : Bd b ω) {h : Tan (E.V ω)} (hh : h ∈ ball (E.F ω) (E.D ω).ρ₀) : ‖E.L ω h‖ ≤ E.A * ‖h - E.F ω‖ := by
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (E.lam_an hω).differentiableOn (E.lam_maps hω) hh
  rw [E.lam_zero hω, dist_zero_right, dist_eq_norm] at this
  exact this.trans (mul_le_mul_of_nonneg_right (E.ratio hω) (norm_nonneg _))

lemma ell_der (hω : Bd b ω) : HasFDerivAt (E.L ω) (E.ell ω) (E.F ω) := (E.lam_an hω _ (mem_ball_self (E.rho_pos hω))).differentiableAt.hasFDerivAt

lemma ell_le (hω : Bd b ω) : ‖E.ell ω‖ ≤ E.A := (Complex.norm_fderiv_le_div_of_mapsTo_ball (E.lam_an hω).differentiableOn (E.lam_maps hω) (E.rho_pos hω)).trans (E.ratio hω)

lemma tg_der (hω : Bd b ω) : HasDerivAt (E.Φ ω) (E.tg ω) 0 := ((E.dif ω hω).differentiableAt (ball_mem_nhds 0 E.hκ)).hasDerivAt

lemma tg_le (hω : Bd b ω) : ‖E.tg ω‖ ≤ E.A / E.κ := by
  have h1 : MapsTo (E.Φ ω) (ball 0 E.κ) (closedBall (E.Φ ω 0) (E.D ω).ρ₀) := fun t ht => by rw [E.zero ω hω]; exact ball_subset_closedBall (E.mem ω hω t ht).1
  refine (Complex.norm_deriv_le_div_of_mapsTo_ball (E.dif ω hω) h1 E.hκ).trans ?_
  have := (E.hG ω hω).hρ
  have := E.hκ
  gcongr

/-- the curve is transverse to the class -/
lemma ell_tg (hω : Bd b ω) : E.ell ω (E.tg ω) = 1 := by
  have h1 : HasFDerivAt (E.L ω) (E.ell ω) (E.Φ ω 0) := by rw [E.zero ω hω]; exact E.ell_der hω
  have h2 := h1.comp_hasDerivAt (0 : ℂ) (E.tg_der hω)
  refine h2.unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [ball_mem_nhds 0 E.hκ] with t ht using (E.mem ω hω t ht).2

lemma tg_low (hω : Bd b ω) : 1 ≤ E.A * ‖E.tg ω‖ := by
  have := (E.ell ω).le_of_opNorm_le (E.ell_le hω) (E.tg ω)
  rwa [E.ell_tg hω, norm_one] at this

/-! ## 2. The two estimates -/

section
variable (hω : Bd b ω) {i j : ℤ} (hD : Dop (qp ω i j) (E.V (sh i ω)) (E.F (sh j ω)))
include hω hD

lemma R_diff : DifferentiableAt ℂ (E.R ω i j) (E.F (sh j ω)) := by
  obtain ⟨o1, o2, o3⟩ := E.op (sh_bd hω i)
  obtain ⟨o4, -, o6⟩ := E.op (sh_bd hω j)
  exact rn_diff o1 o2 o3 o4 o6 (qp_pos _ _ _) hD

/-- **the operator sends the center to the center, and it expands the unstable direction** -/
theorem unst (hij : i ≤ j) : E.R ω i j (E.F (sh j ω)) = E.F (sh i ω) ∧ ∃ m : ℂ, ‖m‖ ≤ E.P * E.r ^ (j - i).toNat ∧ m • fderiv ℂ (E.R ω i j) (E.F (sh j ω)) (E.tg (sh j ω)) = E.tg (sh i ω) := by
  have hi := sh_bd hω i
  have hj := sh_bd hω j
  obtain ⟨o4, -, -⟩ := E.op hj
  obtain ⟨-, o2, o3⟩ := E.op hi
  obtain ⟨χ, x1, x2, x3⟩ := E.curve hω hij
  have h0 := mem_ball_self (x := (0 : ℂ)) E.hκ₀
  have χ0 : χ 0 = 0 := by have := (x2 0 h0).1; rw [norm_zero, mul_zero] at this; exact norm_le_zero_iff.1 this
  have e0 : E.Φ (sh j ω) (χ 0) = E.F (sh j ω) := by rw [χ0, E.zero _ hj]
  have h1 := x3 0 h0
  rw [e0, E.zero _ hi] at h1
  refine ⟨h1 hD, deriv χ 0, ?_, ?_⟩
  · refine norm_deriv_le_of_lip' (by have := E.hP; have := E.hr; positivity) ?_
    filter_upwards [ball_mem_nhds 0 E.hκ₀] with t ht
    rw [χ0, sub_zero, sub_zero]; exact (x2 t ht).1
  · have d1 : HasDerivAt χ (deriv χ 0) 0 := (x1.differentiableAt (ball_mem_nhds 0 E.hκ₀)).hasDerivAt
    have d2 : HasDerivAt (E.Φ (sh j ω)) (E.tg (sh j ω)) (χ 0) := by rw [χ0]; exact E.tg_der hj
    have d3 : HasDerivAt (fun t => E.Φ (sh j ω) (χ t)) (deriv χ 0 • E.tg (sh j ω)) 0 := d2.scomp (0 : ℂ) d1
    have d4 : HasFDerivAt (E.R ω i j) (fderiv ℂ (E.R ω i j) (E.F (sh j ω))) (E.Φ (sh j ω) (χ 0)) := by rw [e0]; exact (E.R_diff hω hD).hasFDerivAt
    have d5 := d4.comp_hasDerivAt (0 : ℂ) d3
    rw [map_smul] at d5
    refine d5.unique ((E.tg_der hi).congr_of_eventuallyEq ?_)
    have h2 : ∀ᶠ h in 𝓝 (E.Φ (sh j ω) (χ 0)), Dop (qp ω i j) (E.V (sh i ω)) h := by rw [e0]; exact dn_open o4 o2 o3 hD
    filter_upwards [ball_mem_nhds 0 E.hκ₀, d3.continuousAt.eventually h2] with t t1 t2 using x3 t t1 t2

/-- **the operator contracts the tangent space of the class** -/
theorem stab {c : ℝ} (hc : 0 ≤ c) (h1 : E.R ω i j (E.F (sh j ω)) = E.F (sh i ω))
    (hn : ∀ h ∈ ball (E.F (sh j ω)) (E.D (sh j ω)).ρ₀, E.L (sh j ω) h = 0 → Dop (qp ω i j) (E.V (sh i ω)) h ∧ ‖E.R ω i j h - E.F (sh i ω)‖ ≤ c)
    {v : Tan (E.V (sh j ω))} (hv : E.ell (sh j ω) v = 0) : ‖fderiv ℂ (E.R ω i j) (E.F (sh j ω)) v‖ ≤ E.A * (1 + E.A * E.A) * c * ‖v‖ := by
  have hj := sh_bd hω j
  obtain ⟨o1, o2, o3⟩ := E.op (sh_bd hω i)
  obtain ⟨o4, -, o6⟩ := E.op hj
  obtain ⟨u, n, W⟩ := E.W hj
  exact stab_gen o1 o2 o3 o4 o6 (qp_pos _ _ _) E.hA (E.rho hj) (fun h hh => (E.lam_an hj h hh).differentiableAt) (E.lam_zero hj) (E.ell_der hj) (fun h hh => E.lam_le hj hh) (E.hG _ hj).he (fun h hh hh' => W.leaf hh hh') hc h1 hn hv

end

/-- **the derivatives compose** -/
theorem R_comp (hω : Bd b ω) {i j k : ℤ} (hij : i ≤ j) (hjk : j ≤ k) (h1 : Dop (qp ω i j) (E.V (sh i ω)) (E.F (sh j ω))) (h2 : Dop (qp ω j k) (E.V (sh j ω)) (E.F (sh k ω))) (h3 : Dop (qp ω i k) (E.V (sh i ω)) (E.F (sh k ω))) :
    fderiv ℂ (E.R ω i k) (E.F (sh k ω)) = (fderiv ℂ (E.R ω i j) (E.F (sh j ω))).comp (fderiv ℂ (E.R ω j k) (E.F (sh k ω))) := by
  obtain ⟨oi, bi, zi⟩ := E.op (sh_bd hω i)
  obtain ⟨oj, bj, zj⟩ := E.op (sh_bd hω j)
  obtain ⟨ok, bk, zk⟩ := E.op (sh_bd hω k)
  have hF := (E.unst hω h2 hjk).1
  have d1 : HasFDerivAt (E.R ω i j) (fderiv ℂ (E.R ω i j) (E.F (sh j ω))) (E.R ω j k (E.F (sh k ω))) := by rw [hF]; exact (E.R_diff hω h1).hasFDerivAt
  have d2 := d1.comp (E.F (sh k ω)) (E.R_diff hω h2).hasFDerivAt
  refine (d2.congr_of_eventuallyEq ?_).fderiv
  have e1 : ∀ᶠ h in 𝓝 (E.R ω j k (E.F (sh k ω))), Dop (qp ω i j) (E.V (sh i ω)) h := by rw [hF]; exact dn_open oj bi zi h1
  rw [← qp_mul ω hij hjk] at h3
  filter_upwards [dn_open ok bj zj h2, (E.R_diff hω h2).continuousAt.eventually e1, dn_open ok bi zi h3] with h k1 k2 k3
  have := rn_comp ok oj zk zj zi bj bi (qp_pos _ _ _) (qp_pos _ _ _) k1 k2 k3
  rw [qp_mul ω hij hjk] at this
  exact this.symm

end Core

/-! ## 3. Hyperbolicity -/

/-- **Hyperbolicity of renormalization on the horseshoe**, for the sequences of letters of period `≤ b`, in the Banach slices `Tan (U ω)`.

`F ω` is the map of `ω` in the horseshoe, `y ω` its class, `Λ ω` a holomorphic function whose zero set is the class near `F ω`. The operator from the slice of `sh j ω` to the slice of `sh i ω` is `Rop (qp ω i j) (U (sh i ω))`: `j - i` renormalizations.
The splitting at `F ω` is the hyperplane `ker (ℓ ω)` and the line of `e ω`. -/
structure Hyp (b n₀ : ℕ) (C ε r : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (y : (ℤ → (𝕋).P) → M) (F : ∀ ω, Tan (U ω)) (Λ : ∀ ω, Tan (U ω) → ℂ) (ℓ : ∀ ω, Tan (U ω) →L[ℂ] ℂ) (e : ∀ ω, Tan (U ω)) : Prop where
  pos : 0 < C ∧ 0 < ε ∧ 0 < r ∧ r < 1
  op : ∀ ω, Bd b ω → IsOpen (U ω) ∧ Bornology.IsBounded (U ω) ∧ ball (0 : ℂ) ε ⊆ U ω
  /-- the class of `ω` has the letters `ω 1, ω 2, …` -/
  it : ∀ ω, Bd b ω → (𝕋).Itin (y ω) fun j => ω (1 + j)
  /-- the maps near `F ω` are quadratic-like, and the class is the hypersurface `Λ = 0` -/
  cls : ∀ ω, Bd b ω → ∀ h ∈ ball (F ω) ε, ∃ X Y, QL (fn h) X Y ∧ X ⊆ U ω ∧ (Cls (y ω) (fn h) X ↔ Λ ω h = 0)
  an : ∀ ω, Bd b ω → AnalyticOnNhd ℂ (Λ ω) (ball (F ω) ε) ∧ Λ ω (F ω) = 0 ∧ HasFDerivAt (Λ ω) (ℓ ω) (F ω)
  /-- the splitting has a definite angle -/
  ang : ∀ ω, Bd b ω → ‖ℓ ω‖ ≤ C ∧ ‖e ω‖ ≤ C ∧ ℓ ω (e ω) = 1
  /-- **the operator is defined and differentiable near `F`, and it permutes the maps of the horseshoe** -/
  ren : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → (∀ᶠ h in 𝓝 (F (sh j ω)), Dop (qp ω i j) (U (sh i ω)) h ∧ DifferentiableAt ℂ (Rop (qp ω i j) (U (sh i ω)) : Tan (U (sh j ω)) → _) h) ∧ Rop (qp ω i j) (U (sh i ω)) (F (sh j ω)) = F (sh i ω)
  /-- the derivatives are a cocycle -/
  coc : ∀ ω, Bd b ω → ∀ i j k : ℤ, i + n₀ ≤ j → j + n₀ ≤ k →
    fderiv ℂ (Rop (qp ω i k) (U (sh i ω))) (F (sh k ω)) = (fderiv ℂ (Rop (qp ω i j) (U (sh i ω))) (F (sh j ω))).comp (fderiv ℂ (Rop (qp ω j k) (U (sh j ω))) (F (sh k ω)))
  /-- **the hyperplanes are invariant and contracted** -/
  st : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → ∀ v, ℓ (sh j ω) v = 0 → ℓ (sh i ω) (fderiv ℂ (Rop (qp ω i j) (U (sh i ω))) (F (sh j ω)) v) = 0 ∧ ‖fderiv ℂ (Rop (qp ω i j) (U (sh i ω))) (F (sh j ω)) v‖ ≤ C * r ^ (j - i).toNat * ‖v‖
  /-- **the lines are invariant and expanded** -/
  un : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → ∃ m : ℂ, fderiv ℂ (Rop (qp ω i j) (U (sh i ω))) (F (sh j ω)) (e (sh j ω)) = m • e (sh i ω) ∧ 1 ≤ C * r ^ (j - i).toNat * ‖m‖
  /-- **the class is the stable manifold**: its maps converge to the horseshoe exponentially -/
  leaf : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → ∀ h ∈ ball (F (sh j ω)) ε, Λ (sh j ω) h = 0 → Dop (qp ω i j) (U (sh i ω)) h ∧ ‖Rop (qp ω i j) (U (sh i ω)) h - F (sh i ω)‖ ≤ C * r ^ (j - i).toNat

/-- the splitting of a slice -/
theorem Core.hyp (E : Core b) : ∃ (n₀ : ℕ) (C ε r : ℝ), Hyp b n₀ C ε r E.V (fun ω => E.y ω 0) E.F E.L E.ell E.tg := by
  obtain ⟨n₀, hn₀, C₁, r₁, hC₁, hr₁, hr₁1, near⟩ := E.near
  have hA := E.hA
  have hκ := E.hκ
  have hP := E.hP
  have hrE := E.hr
  set r := max r₁ E.r with hr
  have hr0 : 0 < r := lt_max_of_lt_left hr₁
  have hr1 : r < 1 := max_lt hr₁1 E.hr1
  set C₂ := E.A * (1 + E.A * E.A) * C₁ with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C := C₁ + C₂ + E.P + E.A + E.A / E.κ with hC
  have hq : 0 < E.A / E.κ := by positivity
  have hC0 : 0 < C := by positivity
  have hF : ∀ ω, Bd b ω → E.F ω ∈ ball (E.F ω) (E.D ω).ρ₀ := fun ω hω => mem_ball_self (E.rho_pos hω)
  have dom : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → Dop (qp ω i j) (E.V (sh i ω)) (E.F (sh j ω)) := fun ω hω i j hij => (near ω hω i j hij _ (hF _ (sh_bd hω j)) (E.lam_zero (sh_bd hω j))).1
  have le1 : ∀ n : ℕ, r₁ ^ n ≤ r ^ n := fun n => pow_le_pow_left₀ hr₁.le (le_max_left _ _) n
  have le2 : ∀ n : ℕ, E.r ^ n ≤ r ^ n := fun n => pow_le_pow_left₀ hrE.le (le_max_right _ _) n
  -- the contraction
  have st : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → ∀ v, E.ell (sh j ω) v = 0 → ‖fderiv ℂ (E.R ω i j) (E.F (sh j ω)) v‖ ≤ C * r ^ (j - i).toNat * ‖v‖ := fun ω hω i j hij v hv => by
    have hD := dom ω hω i j hij
    refine (E.stab hω hD (c := C₁ * r₁ ^ (j - i).toNat) (by positivity) (E.unst hω hD (by omega)).1 (near ω hω i j hij) hv).trans ?_
    calc E.A * (1 + E.A * E.A) * (C₁ * r₁ ^ (j - i).toNat) * ‖v‖ = C₂ * r₁ ^ (j - i).toNat * ‖v‖ := by rw [hC₂]; ring
      _ ≤ C * r ^ (j - i).toNat * ‖v‖ := by
        have := le1 (j - i).toNat
        have : C₂ ≤ C := by linarith
        gcongr
  -- the expansion
  have un : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → ∃ m : ℂ, fderiv ℂ (E.R ω i j) (E.F (sh j ω)) (E.tg (sh j ω)) = m • E.tg (sh i ω) ∧ 1 ≤ C * r ^ (j - i).toNat * ‖m‖ := fun ω hω i j hij => by
    obtain ⟨-, m, m1, m2⟩ := E.unst hω (dom ω hω i j hij) (by omega)
    have hm : m ≠ 0 := by
      rintro rfl
      have := E.ell_tg (sh_bd hω i)
      rw [← m2, zero_smul, map_zero] at this
      exact zero_ne_one this
    refine ⟨m⁻¹, by rw [← m2, inv_smul_smul₀ hm], ?_⟩
    have hmn : 0 < ‖m‖ := norm_pos_iff.2 hm
    rw [norm_inv, ← div_eq_mul_inv, one_le_div hmn]
    refine m1.trans ?_
    have := le2 (j - i).toNat
    have : E.P ≤ C := by linarith
    gcongr
  have coc : ∀ ω, Bd b ω → ∀ i j k : ℤ, i + n₀ ≤ j → j + n₀ ≤ k → fderiv ℂ (E.R ω i k) (E.F (sh k ω)) = (fderiv ℂ (E.R ω i j) (E.F (sh j ω))).comp (fderiv ℂ (E.R ω j k) (E.F (sh k ω))) := fun ω hω i j k hij hjk =>
    E.R_comp hω (by omega) (by omega) (dom ω hω i j hij) (dom ω hω j k hjk) (dom ω hω i k (by omega))
  -- the hyperplanes are invariant: another component would grow
  have inv : ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → ∀ v, E.ell (sh j ω) v = 0 → E.ell (sh i ω) (fderiv ℂ (E.R ω i j) (E.F (sh j ω)) v) = 0 := fun ω hω i j hij v hv => by
    set z := fderiv ℂ (E.R ω i j) (E.F (sh j ω)) v with hz
    set a := E.ell (sh i ω) z with ha
    set w := z - a • E.tg (sh i ω) with hw
    have hw0 : E.ell (sh i ω) w = 0 := by rw [hw, map_sub, map_smul, E.ell_tg (sh_bd hω i), smul_eq_mul, mul_one, sub_self]
    set K := C * (E.A * (C * ‖v‖ + C * ‖w‖)) with hK
    have key : ∀ n : ℕ, ‖a‖ ≤ K * r ^ (n + n₀) := fun n => by
      set h : ℤ := i - (n + n₀ : ℕ) with hh
      have hhi : h + n₀ ≤ i := by omega
      have hhj : h + n₀ ≤ j := by omega
      obtain ⟨m, m1, m2⟩ := un ω hω h i hhi
      have s1 := st ω hω h j hhj v hv
      have s2 := st ω hω h i hhi w hw0
      have e1 : fderiv ℂ (E.R ω h j) (E.F (sh j ω)) v = (a * m) • E.tg (sh h ω) + fderiv ℂ (E.R ω h i) (E.F (sh i ω)) w := by
        rw [coc ω hω h i j hhi hij, ContinuousLinearMap.comp_apply, ← hz, show z = a • E.tg (sh i ω) + w by rw [hw]; abel, map_add, map_smul, m1, smul_smul]
      have e2 : (i - h).toNat = n + n₀ := by omega
      rw [e2] at m2 s2
      have s3 : ‖fderiv ℂ (E.R ω h j) (E.F (sh j ω)) v‖ ≤ C * ‖v‖ := s1.trans (by
        have : r ^ (j - h).toNat ≤ 1 := pow_le_one₀ hr0.le hr1.le
        calc C * r ^ (j - h).toNat * ‖v‖ ≤ C * 1 * ‖v‖ := by gcongr
          _ = C * ‖v‖ := by rw [mul_one])
      have s4 : ‖fderiv ℂ (E.R ω h i) (E.F (sh i ω)) w‖ ≤ C * ‖w‖ := s2.trans (by
        have : r ^ (n + n₀) ≤ 1 := pow_le_one₀ hr0.le hr1.le
        calc C * r ^ (n + n₀) * ‖w‖ ≤ C * 1 * ‖w‖ := by gcongr
          _ = C * ‖w‖ := by rw [mul_one])
      have s5 : ‖a * m‖ * ‖E.tg (sh h ω)‖ ≤ C * ‖v‖ + C * ‖w‖ := by
        rw [← norm_smul, show (a * m) • E.tg (sh h ω) = fderiv ℂ (E.R ω h j) (E.F (sh j ω)) v - fderiv ℂ (E.R ω h i) (E.F (sh i ω)) w by rw [e1]; abel]
        exact (norm_sub_le _ _).trans (add_le_add s3 s4)
      have s6 := E.tg_low (sh_bd hω h)
      calc ‖a‖ = ‖a‖ * 1 * 1 := by ring
        _ ≤ ‖a‖ * (C * r ^ (n + n₀) * ‖m‖) * (E.A * ‖E.tg (sh h ω)‖) := by gcongr
        _ = C * (E.A * (‖a * m‖ * ‖E.tg (sh h ω)‖)) * r ^ (n + n₀) := by rw [norm_mul]; ring
        _ ≤ C * (E.A * (C * ‖v‖ + C * ‖w‖)) * r ^ (n + n₀) := by gcongr
    have hlim : Tendsto (fun n : ℕ => K * r ^ (n + n₀)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (tendsto_add_atTop_nat n₀)).const_mul K
      rwa [mul_zero] at this
    exact norm_le_zero_iff.1 (ge_of_tendsto' hlim key)
  refine ⟨n₀, C, min E.A⁻¹ E.η, r, ?_⟩
  have sub : ∀ ω, Bd b ω → ball (E.F ω) (min E.A⁻¹ E.η) ⊆ ball (E.F ω) (E.D ω).ρ₀ := fun ω hω => ball_subset_ball ((min_le_left _ _).trans (E.rho hω))
  exact {
    pos := ⟨hC0, lt_min (inv_pos.2 hA) E.hη, hr0, hr1⟩
    op := fun ω hω => ⟨(E.op hω).1, (E.op hω).2.1, (ball_subset_ball (min_le_right _ _)).trans (E.hG ω hω).sub⟩
    it := fun ω hω => by have := (E.hs ω hω).it 0; simpa using this
    cls := fun ω hω h hh => by
      obtain ⟨X, Y, a1, a2, -, a3⟩ := E.cls_iff hω (sub ω hω hh)
      exact ⟨X, Y, a1, a2, a3⟩
    an := fun ω hω => ⟨(E.lam_an hω).mono (sub ω hω), E.lam_zero hω, E.ell_der hω⟩
    ang := fun ω hω => ⟨(E.ell_le hω).trans (by linarith), (E.tg_le hω).trans (by linarith), E.ell_tg hω⟩
    ren := fun ω hω i j hij => by
      obtain ⟨o1, o2, o3⟩ := E.op (sh_bd hω i)
      obtain ⟨o4, -, o6⟩ := E.op (sh_bd hω j)
      have hD := dom ω hω i j hij
      exact ⟨(dn_open o4 o2 o3 hD).mono fun h hh => ⟨hh, rn_diff o1 o2 o3 o4 o6 (qp_pos _ _ _) hh⟩, (E.unst hω hD (by omega)).1⟩
    coc := coc
    st := fun ω hω i j hij v hv => ⟨inv ω hω i j hij v hv, st ω hω i j hij v hv⟩
    un := un
    leaf := fun ω hω i j hij h hh h0 => by
      obtain ⟨a1, a2⟩ := near ω hω i j hij h (sub _ (sh_bd hω j) hh) h0
      refine ⟨a1, a2.trans ?_⟩
      have := le1 (j - i).toNat
      have : C₁ ≤ C := by linarith
      gcongr }

lemma Hyp.mono {b b' n₀ : ℕ} (hbb : b ≤ b') {C ε r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : (ℤ → (𝕋).P) → M} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω, Tan (U ω) → ℂ} {ℓ : ∀ ω, Tan (U ω) →L[ℂ] ℂ} {e : ∀ ω, Tan (U ω)} (H : Hyp b' n₀ C ε r U y F Λ ℓ e) : Hyp b n₀ C ε r U y F Λ ℓ e :=
  have hb : ∀ {ω}, Bd b ω → Bd b' ω := fun hω j => (hω j).trans hbb
  ⟨H.pos, fun ω hω => H.op ω (hb hω), fun ω hω => H.it ω (hb hω), fun ω hω => H.cls ω (hb hω), fun ω hω => H.an ω (hb hω), fun ω hω => H.ang ω (hb hω), fun ω hω => H.ren ω (hb hω), fun ω hω => H.coc ω (hb hω), fun ω hω => H.st ω (hb hω),
    fun ω hω => H.un ω (hb hω), fun ω hω => H.leaf ω (hb hω)⟩

/-- **Renormalization is hyperbolic on the horseshoe of bounded type**: the constants depend on the bound of the periods only -/
theorem exists_hyp (b : ℕ) : ∃ (n₀ : ℕ) (C ε r : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (y : (ℤ → (𝕋).P) → M) (F : ∀ ω, Tan (U ω)) (Λ : ∀ ω, Tan (U ω) → ℂ) (ℓ : ∀ ω, Tan (U ω) →L[ℂ] ℂ) (e : ∀ ω, Tan (U ω)), Hyp b n₀ C ε r U y F Λ ℓ e := by
  obtain ⟨b', hbb, ⟨E⟩⟩ := core_all b
  obtain ⟨n₀, C, ε, r, H⟩ := E.hyp
  exact ⟨n₀, C, ε, r, _, _, _, _, _, _, H.mono hbb⟩

/-- `h` is quadratic-like on a part of its domain, with the modulus `μ`, and it has the class `x` -/
def InCls (x : M) (μ : ℝ) {V : Set ℂ} (h : Tan V) : Prop := ∃ X Y, QL (fn h) X Y ∧ Mx.ModGe X Y μ ∧ X ⊆ V ∧ Cls x (fn h) X

end MLC.Ar

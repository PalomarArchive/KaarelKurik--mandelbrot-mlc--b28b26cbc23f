module

public import MLC.HyJ

@[expose] public section

/-! # The splitting on wider domains

`Wd` describes domains `U ω` around the domains `E.V ω` of the slices of `E`, on which one renormalization is defined at the maps of the horseshoe, while the renormalizations of the maps of the thin slices are defined on `U ω` after `n₀` steps. Then the splitting of the thin slices lifts to the slices `Tan (U ω)`:
* the hyperplane is the preimage under the restriction `Tan (U ω) → Tan (E.V ω)`;
* the line is the image of the line of the thin slice, `n₀` steps before.
Both are invariant under **one** renormalization. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-- **wider domains with one renormalization** -/
structure Wd (E : Core b) (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) (R : ∀ ω, Tan (U ω) →L[ℂ] Tan (E.V ω)) (n₀ : ℕ) (C r : ℝ) : Prop where
  slc : Slc b U
  pos : 1 ≤ n₀ ∧ 0 < C ∧ 0 < r ∧ r < 1
  sub : ∀ ω : Seqz b, E.V ω.1 ⊆ U ω.1
  res : ∀ ω : Seqz b, ∀ h, ∀ z ∈ closure (E.V ω.1), fn (R ω.1 h) z = fn h z
  cen : ∀ ω : Seqz b, R ω.1 (F ω.1) = E.F ω.1
  rsy : Rsy b U F
  one : ∀ ω : Seqz b, Dop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (F ω.1) ∧ Rop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (F ω.1) = F (Seqz.sft 1 ω).1
  stp : ∀ (ω : Seqz b) (n : ℕ), n₀ ≤ n → Hyp.Stp C (C * r ^ n) E.V E.F E.ell E.tg ω.1 (Seqz.sft n ω).1 (bq n ω.1)
  near : ∀ (ω : Seqz b) (n : ℕ), n₀ ≤ n → ∀ h ∈ ball (E.F ω.1) (E.D ω.1).ρ₀, E.L ω.1 h = 0 → Dop (bq n ω.1) (U (Seqz.sft n ω).1) h ∧ ‖(Rop (bq n ω.1) (U (Seqz.sft n ω).1) h : Tan (U (Seqz.sft n ω).1)) - F (Seqz.sft n ω).1‖ ≤ C * r ^ n

/-- the derivative of the operator, with its target -/
abbrev DR (q : ℕ) (W : Set ℂ) {V : Set ℂ} (F : Tan V) : Tan V →L[ℂ] Tan W := fderiv ℂ (Rop q W : Tan V → Tan W) F

/-- the derivatives of the operator are a cocycle -/
lemma coc_of {U : (ℤ → (𝕋).P) → Set ℂ} (hU : Slc b U) {F : ∀ ω, Tan (U ω)} (hr : ∀ n : ℕ, 1 ≤ n → ∀ ω τ : Seqz b, τ = Seqz.sft n ω → Dop (bq n ω.1) (U τ.1) (F ω.1) ∧ Rop (bq n ω.1) (U τ.1) (F ω.1) = F τ.1)
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ω τ υ : Seqz b} (h1 : τ = Seqz.sft m ω) (h2 : υ = Seqz.sft n τ) (v : Tan (U ω.1)) :
    DR (bq (m + n) ω.1) (U υ.1) (F ω.1) v = DR (bq n τ.1) (U υ.1) (F τ.1) (DR (bq m ω.1) (U τ.1) (F ω.1) v) := by
  obtain ⟨i1, i2⟩ := hr m hm ω τ h1
  obtain ⟨j1, j2⟩ := hr n hn τ υ h2
  obtain ⟨o1, -, z1⟩ := hU.op _ ω.2
  obtain ⟨o2, b2, z2⟩ := hU.op _ τ.2
  obtain ⟨o3, b3, z3⟩ := hU.op _ υ.2
  have e : bq (m + n) ω.1 = bq m ω.1 * bq n τ.1 := by rw [h1]; exact Seqz.bq_sft ω m n
  rw [e]
  exact (der_comp o1 o2 o3 z1 z2 z3 b2 b3 (bq_pos _ _) (bq_pos _ _) i1 i2 j1).2 v

namespace Wd
variable {E : Core b} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {R : ∀ ω, Tan (U ω) →L[ℂ] Tan (E.V ω)} {n₀ : ℕ} {C r : ℝ} (H : Wd E U F R n₀ C r)
include H

lemma rle (ω : Seqz b) (v : Tan (U ω.1)) : ‖R ω.1 v‖ ≤ ‖v‖ := by
  have h0 := tan_dist_le (h := R ω.1 v) (h' := R ω.1 0) (norm_nonneg v) fun z hz => by
    rw [H.res ω v z hz, H.res ω 0 z hz]
    have := fn_sub_le v 0 (closure_mono (H.sub ω) hz)
    rwa [sub_zero] at this
  rwa [map_zero, sub_zero] at h0

lemma rn (ω : Seqz b) : ‖R ω.1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact H.rle ω v

/-- **all renormalizations are defined at the maps of the horseshoe** -/
lemma ren {n : ℕ} (hn : 1 ≤ n) (ω τ : Seqz b) (ht : τ = Seqz.sft n ω) : Dop (bq n ω.1) (U τ.1) (F ω.1) ∧ Rop (bq n ω.1) (U τ.1) (F ω.1) = F τ.1 := by
  induction n, hn using Nat.le_induction generalizing τ with
  | base => subst ht; exact H.one ω
  | succ n hn ih =>
    obtain ⟨i1, i2⟩ := ih (Seqz.sft n ω) rfl
    obtain ⟨j1, j2⟩ := H.one (Seqz.sft n ω)
    obtain rfl : τ = Seqz.sft 1 (Seqz.sft n ω) := by rw [ht, Seqz.sft_sft]; push_cast; rfl
    obtain ⟨o1, -, z1⟩ := H.slc.op _ ω.2
    obtain ⟨o2, b2, z2⟩ := H.slc.op _ (Seqz.sft n ω).2
    obtain ⟨o3, b3, z3⟩ := H.slc.op _ (Seqz.sft 1 (Seqz.sft n ω)).2
    rw [Seqz.bq_sft]
    have j1' := j1
    rw [← i2] at j1'
    exact ⟨i1.comp o1 o2 z1 z2 z3 b2 (bq_pos _ _) j1', (der_comp o1 o2 o3 z1 z2 z3 b2 b3 (bq_pos _ _) (bq_pos _ _) i1 i2 j1).1.trans j2⟩

lemma cocA {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ω τ υ : Seqz b} (h1 : τ = Seqz.sft m ω) (h2 : υ = Seqz.sft n τ) (v : Tan (U ω.1)) :
    DR (bq (m + n) ω.1) (U υ.1) (F ω.1) v = DR (bq n τ.1) (U υ.1) (F τ.1) (DR (bq m ω.1) (U τ.1) (F ω.1) v) := coc_of H.slc (fun _ hn => H.ren hn) hm hn h1 h2 v

/-- the operator from the thin slice -/
lemma renB {n : ℕ} (hn : n₀ ≤ n) (ω τ : Seqz b) (ht : τ = Seqz.sft n ω) : Dop (bq n ω.1) (U τ.1) (E.F ω.1) ∧ Rop (bq n ω.1) (U τ.1) (E.F ω.1) = F τ.1 := by
  subst ht
  have h1 := (H.near ω n hn _ (mem_ball_self (E.rho_pos ω.2)) (E.lam_zero ω.2)).1
  obtain ⟨o1, -, z1⟩ := H.slc.op _ ω.2
  obtain ⟨-, b3, z3⟩ := H.slc.op _ (Seqz.sft n ω).2
  obtain ⟨p1, -, p3⟩ := E.op ω.2
  have h2 := (rop_res o1 p1 (H.sub ω) z3 b3 p3 (bq_pos _ _) (h := F ω.1) (fun z hz => by rw [← H.cen ω]; exact H.res ω _ z hz) h1).2
  exact ⟨h1, by rw [← h2]; exact (H.ren (H.pos.1.trans hn) ω _ rfl).2⟩

lemma cocBA {m n : ℕ} (hm : n₀ ≤ m) (hn : 1 ≤ n) {ω τ υ : Seqz b} (h1 : τ = Seqz.sft m ω) (h2 : υ = Seqz.sft n τ) (v : Tan (E.V ω.1)) :
    DR (bq (m + n) ω.1) (U υ.1) (E.F ω.1) v = DR (bq n τ.1) (U υ.1) (F τ.1) (DR (bq m ω.1) (U τ.1) (E.F ω.1) v) := by
  obtain ⟨i1, i2⟩ := H.renB hm ω τ h1
  obtain ⟨j1, j2⟩ := H.ren hn τ υ h2
  obtain ⟨o1, -, z1⟩ := E.op ω.2
  obtain ⟨o2, b2, z2⟩ := H.slc.op _ τ.2
  obtain ⟨o3, b3, z3⟩ := H.slc.op _ υ.2
  have e : bq (m + n) ω.1 = bq m ω.1 * bq n τ.1 := by rw [h1]; exact Seqz.bq_sft ω m n
  rw [e]
  exact (der_comp o1 o2 o3 z1 z2 z3 b2 b3 (bq_pos _ _) (bq_pos _ _) i1 i2 j1).2 v

lemma cocBD {m n : ℕ} (hm : n₀ ≤ m) (hn : n₀ ≤ n) {ω τ υ : Seqz b} (h1 : τ = Seqz.sft m ω) (h2 : υ = Seqz.sft n τ) (v : Tan (E.V ω.1)) :
    DR (bq (m + n) ω.1) (U υ.1) (E.F ω.1) v = DR (bq n τ.1) (U υ.1) (E.F τ.1) (DR (bq m ω.1) (E.V τ.1) (E.F ω.1) v) := by
  have i := H.stp ω m hm
  obtain ⟨j1, j2⟩ := H.renB hn τ υ h2
  obtain ⟨o1, -, z1⟩ := E.op ω.2
  obtain ⟨o2, b2, z2⟩ := E.op τ.2
  obtain ⟨o3, b3, z3⟩ := H.slc.op _ υ.2
  have e : bq (m + n) ω.1 = bq m ω.1 * bq n τ.1 := by rw [h1]; exact Seqz.bq_sft ω m n
  rw [e]
  subst h1
  exact (der_comp o1 o2 o3 z1 z2 z3 b2 b3 (bq_pos _ _) (bq_pos _ _) i.dop i.val j1).2 v

/-- the operator factors through the restriction -/
lemma facA {n : ℕ} (hn : n₀ ≤ n) {ω τ : Seqz b} (ht : τ = Seqz.sft n ω) (v : Tan (U ω.1)) : DR (bq n ω.1) (U τ.1) (F ω.1) v = DR (bq n ω.1) (U τ.1) (E.F ω.1) (R ω.1 v) := by
  obtain ⟨i1, i2⟩ := H.renB hn ω τ ht
  obtain ⟨o1, -, z1⟩ := H.slc.op _ ω.2
  obtain ⟨o3, b3, z3⟩ := H.slc.op _ τ.2
  obtain ⟨p1, -, p3⟩ := E.op ω.2
  have hc := H.cen ω
  have d1 : HasFDerivAt (Rop (bq n ω.1) (U τ.1) : Tan (E.V ω.1) → Tan (U τ.1)) (DR (bq n ω.1) (U τ.1) (E.F ω.1)) (R ω.1 (F ω.1)) := by rw [hc]; exact (rn_diff o3 b3 z3 p1 p3 (bq_pos _ _) i1).hasFDerivAt
  have d2 := d1.comp (F ω.1) (R ω.1).hasFDerivAt
  have e : (Rop (bq n ω.1) (U τ.1) : Tan (U ω.1) → Tan (U τ.1)) =ᶠ[𝓝 (F ω.1)] (Rop (bq n ω.1) (U τ.1) : Tan (E.V ω.1) → Tan (U τ.1)) ∘ R ω.1 := by
    have h1 : ∀ᶠ h in 𝓝 (R ω.1 (F ω.1)), Dop (bq n ω.1) (U τ.1) h := by rw [hc]; exact dn_open p1 b3 z3 i1
    filter_upwards [(R ω.1).continuous.continuousAt.eventually h1] with h hh
    exact (rop_res o1 p1 (H.sub ω) z3 b3 p3 (bq_pos _ _) (H.res ω h) hh).2
  rw [DR, (d2.congr_of_eventuallyEq e).fderiv]; rfl

/-- the restriction of the operator from the thin slice is the operator of the thin slices -/
lemma facB {n : ℕ} (hn : n₀ ≤ n) {ω τ : Seqz b} (ht : τ = Seqz.sft n ω) (v : Tan (E.V ω.1)) : R τ.1 (DR (bq n ω.1) (U τ.1) (E.F ω.1) v) = DR (bq n ω.1) (E.V τ.1) (E.F ω.1) v := by
  obtain ⟨i1, i2⟩ := H.renB hn ω τ ht
  obtain ⟨o3, b3, z3⟩ := H.slc.op _ τ.2
  obtain ⟨p1, -, p3⟩ := E.op ω.2
  obtain ⟨q1, q2, q3⟩ := E.op τ.2
  have d1 := (R τ.1).hasFDerivAt.comp (E.F ω.1) (rn_diff o3 b3 z3 p1 p3 (bq_pos _ _) i1).hasFDerivAt
  have e : (Rop (bq n ω.1) (E.V τ.1) : Tan (E.V ω.1) → Tan (E.V τ.1)) =ᶠ[𝓝 (E.F ω.1)] R τ.1 ∘ (Rop (bq n ω.1) (U τ.1) : Tan (E.V ω.1) → Tan (U τ.1)) := by
    filter_upwards [dn_open p1 b3 z3 i1] with h hh
    exact tan_ext fun z hz => ((rop_sub p1 p3 (H.sub τ) q3 b3 (bq_pos _ _) hh).2 z hz).trans (H.res τ _ z hz).symm
  rw [DR, DR, (d1.congr_of_eventuallyEq e).fderiv]; rfl

/-! ## The line -/

/-- the image of the line of the thin slice has the direction of the thin slice after restriction, with a factor that is not `0` -/
lemma lineR {n : ℕ} (hn : n₀ ≤ n) {ω τ : Seqz b} (ht : τ = Seqz.sft n ω) : ∃ m : ℂ, m ≠ 0 ∧ 1 ≤ C * r ^ n * ‖m‖ ∧ R τ.1 (DR (bq n ω.1) (U τ.1) (E.F ω.1) (E.tg ω.1)) = m • E.tg τ.1 := by
  obtain ⟨m, h1, h2⟩ := (H.stp ω n hn).un
  refine ⟨m, ?_, h2, ?_⟩
  · rintro rfl
    rw [norm_zero, mul_zero] at h2
    linarith
  · rw [H.facB hn ht]
    subst ht; exact h1

/-- **the unstable vector on the wider domain** -/
lemma exists_line : ∃ e : ∀ ω : Seqz b, Tan (U ω.1), (∀ ω, R ω.1 (e ω) = E.tg ω.1) ∧ (∀ ω τ : Seqz b, τ = Seqz.sft n₀ ω → ∃ m : ℂ, ‖m‖ ≤ C * r ^ n₀ ∧ e τ = m • DR (bq n₀ ω.1) (U τ.1) (E.F ω.1) (E.tg ω.1)) ∧
    ∀ n : ℕ, n₀ + n₀ ≤ n → ∀ ω τ : Seqz b, τ = Seqz.sft n ω → ∃ m : ℂ, DR (bq n ω.1) (U τ.1) (E.F ω.1) (E.tg ω.1) = m • e τ := by
  have hs : ∀ τ : Seqz b, τ = Seqz.sft n₀ (Seqz.sft (-n₀ : ℤ) τ) := fun τ => by rw [Seqz.sft_sft, neg_add_cancel, Seqz.sft_zero]
  choose m hm hm1 hm2 using fun τ : Seqz b => H.lineR le_rfl (hs τ)
  have hm3 : ∀ τ, ‖(m τ)⁻¹‖ ≤ C * r ^ n₀ := fun τ => by
    rw [norm_inv]
    have h1 : 0 < ‖m τ‖ := norm_pos_iff.2 (hm τ)
    rw [inv_le_iff_one_le_mul₀ h1]
    exact hm1 τ
  set e : ∀ ω : Seqz b, Tan (U ω.1) := fun τ => (m τ)⁻¹ • DR (bq n₀ (Seqz.sft (-n₀ : ℤ) τ).1) (U τ.1) (E.F (Seqz.sft (-n₀ : ℤ) τ).1) (E.tg (Seqz.sft (-n₀ : ℤ) τ).1) with he
  have inv : ∀ ω τ : Seqz b, τ = Seqz.sft n₀ ω → ω = Seqz.sft (-n₀ : ℤ) τ := fun ω τ h => by rw [h, Seqz.sft_sft, add_neg_cancel, Seqz.sft_zero]
  refine ⟨e, fun τ => ?_, fun ω τ h => ?_, fun n hn ω τ h => ?_⟩
  · rw [he]; simp only
    rw [map_smul, hm2, inv_smul_smul₀ (hm τ)]
  · obtain rfl := inv ω τ h
    exact ⟨_, hm3 τ, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + n₀ := ⟨n - n₀, by omega⟩
    have hk : n₀ ≤ k := by omega
    set τ' := Seqz.sft k ω with hτ'
    have h2 : τ = Seqz.sft n₀ τ' := by rw [h, hτ', Seqz.sft_sft]; push_cast; rfl
    obtain ⟨c, c1, -⟩ := (H.stp ω k hk).un
    refine ⟨c * m τ, ?_⟩
    rw [H.cocBD hk le_rfl hτ' h2]
    have h3 : DR (bq k ω.1) (E.V τ'.1) (E.F ω.1) (E.tg ω.1) = c • E.tg τ'.1 := c1
    rw [h3, map_smul]
    have key : ∀ σ : Seqz b, σ = Seqz.sft (-n₀ : ℤ) τ → DR (bq n₀ σ.1) (U τ.1) (E.F σ.1) (E.tg σ.1) = m τ • e τ := by
      rintro _ rfl; rw [he]; simp only; rw [smul_inv_smul₀ (hm τ)]
    rw [key τ' (inv τ' τ h2), smul_smul]

end Wd

/-- **Hyperbolicity for a single renormalization**, in the slices `Tan (U ω)`. `F ω` is the map of `ω` in the horseshoe, `y ω` its class, `Λ ω` a holomorphic function whose zero set is the class near `F ω`. The operator for `n` renormalizations from the slice of `ω` is `Rop (bq n ω)`, and `τ` is the `n`-th shift of `ω`.
The splitting at `F ω` is the hyperplane `ker (ℓ ω)` and the line of `e ω`; it is invariant under one renormalization. -/
structure Hy1 (b n₀ : ℕ) (C ε r : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (y : Seqz b → M) (F : ∀ ω, Tan (U ω)) (Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ) (ℓ : ∀ ω : Seqz b, Tan (U ω.1) →L[ℂ] ℂ) (e : ∀ ω : Seqz b, Tan (U ω.1)) : Prop where
  slc : Slc b U
  pos : 1 ≤ n₀ ∧ 0 < C ∧ 0 < ε ∧ 0 < r ∧ r < 1
  rsy : Rsy b U F
  /-- the class of `ω` has the letters `ω 1, ω 2, …` -/
  it : ∀ ω, (𝕋).Itin (y ω) fun j => ω.1 (1 + j)
  /-- the maps near `F ω` are quadratic-like, and the class is the hypersurface `Λ = 0` -/
  cls : ∀ ω : Seqz b, ∀ h ∈ ball (F ω.1) ε, ∃ X Y, QL (fn h) X Y ∧ X ⊆ U ω.1 ∧ (Cls (y ω) (fn h) X ↔ Λ ω h = 0)
  an : ∀ ω : Seqz b, DifferentiableOn ℂ (Λ ω) (ball (F ω.1) ε) ∧ Λ ω (F ω.1) = 0 ∧ HasFDerivAt (Λ ω) (ℓ ω) (F ω.1) ∧ ∀ h ∈ ball (F ω.1) ε, ‖Λ ω h‖ ≤ C
  ang : ∀ ω, ‖ℓ ω‖ ≤ C ∧ ‖e ω‖ ≤ C ∧ ℓ ω (e ω) = 1
  /-- all renormalizations are defined at the maps of the horseshoe, and permute them -/
  ren : ∀ n : ℕ, 1 ≤ n → ∀ ω τ : Seqz b, τ = Seqz.sft n ω → Dop (bq n ω.1) (U τ.1) (F ω.1) ∧ Rop (bq n ω.1) (U τ.1) (F ω.1) = F τ.1
  /-- **the splitting is invariant under one renormalization** -/
  st₁ : ∀ ω τ : Seqz b, τ = Seqz.sft (1 : ℕ) ω → ∀ v, ℓ ω v = 0 → ℓ τ (DR (bq 1 ω.1) (U τ.1) (F ω.1) v) = 0
  un₁ : ∀ ω τ : Seqz b, τ = Seqz.sft (1 : ℕ) ω → ∃ m : ℂ, DR (bq 1 ω.1) (U τ.1) (F ω.1) (e ω) = m • e τ
  st : ∀ n : ℕ, n₀ ≤ n → ∀ ω τ : Seqz b, τ = Seqz.sft n ω → ∀ v, ℓ ω v = 0 → ‖DR (bq n ω.1) (U τ.1) (F ω.1) v‖ ≤ C * r ^ n * ‖v‖
  un : ∀ n : ℕ, n₀ ≤ n → ∀ ω τ : Seqz b, τ = Seqz.sft n ω → ∀ m : ℂ, DR (bq n ω.1) (U τ.1) (F ω.1) (e ω) = m • e τ → 1 ≤ C * r ^ n * ‖m‖
  /-- the maps of the class converge to the horseshoe -/
  leaf : ∀ n : ℕ, n₀ ≤ n → ∀ ω τ : Seqz b, τ = Seqz.sft n ω → ∀ h ∈ ball (F ω.1) ε, Λ ω h = 0 → Dop (bq n ω.1) (U τ.1) h ∧ ‖(Rop (bq n ω.1) (U τ.1) h : Tan (U τ.1)) - F τ.1‖ ≤ C * r ^ n

/-- a definite bound for the derivative of an operator that is defined on a ball -/
lemma Opb.der {V W : Set ℂ} (oW : IsOpen W) (bW : Bornology.IsBounded W) (zW : (0 : ℂ) ∈ W) (oV : IsOpen V) (zV : (0 : ℂ) ∈ V) {q : ℕ} (hq : 0 < q) {F : Tan V} {ε : ℝ} (hε : 0 < ε) (h : Opb (W := W) q F ε) : DifferentiableOn ℂ (Rop q W : Tan V → Tan W) (ball F ε) ∧ ‖DR q W F‖ ≤ 1 / ε := by
  have hd : DifferentiableOn ℂ (Rop q W : Tan V → Tan W) (ball F ε) := fun k hk => (rn_diff oW bW zW oV zV hq (h k hk).1).differentiableWithinAt
  exact ⟨hd, (lin_near hε zero_le_one hd (fun z hz => (h z hz).2) (half_pos hε) (by linarith)).1⟩

/-- **the splitting on the wider domains is hyperbolic for a single renormalization** -/
theorem Wd.hy1 {E : Core b} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {R : ∀ ω, Tan (U ω) →L[ℂ] Tan (E.V ω)} {n₀ : ℕ} {C r : ℝ} (H : Wd E U F R n₀ C r) :
    ∃ (C' : ℝ) (e : ∀ ω : Seqz b, Tan (U ω.1)), Hy1 b n₀ C' E.A⁻¹ r U (fun ω => E.y ω.1 0) F (fun ω h => E.L ω.1 (R ω.1 h)) (fun ω => (E.ell ω.1).comp (R ω.1)) e := by
  obtain ⟨hn, hC, hr, hr1⟩ := H.pos
  have hA := E.hA
  have hκ := E.hκ
  have := H.slc
  obtain ⟨e, e1, e2, e3⟩ := H.exists_line
  obtain ⟨ε₁, h1, H1⟩ := E.rsy.unif (U := U) n₀ fun ω => (H.renB le_rfl ω _ rfl).1
  have hinv : 0 < E.A⁻¹ := inv_pos.2 hA
  set C₁ := E.A * (1 + E.A * E.A) * C with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set C₂ := C * (1 / ε₁ * (E.A / E.κ)) with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set C' := C + C₁ + C₂ + E.A + 1 with hC'
  have hC'0 : 0 < C' := by positivity
  have sub : ∀ ω : Seqz b, ∀ h ∈ ball (F ω.1) E.A⁻¹, R ω.1 h ∈ ball (E.F ω.1) (E.D ω.1).ρ₀ := fun ω h hh => by
    rw [mem_ball_iff_norm, ← H.cen ω, ← map_sub]
    exact (H.rle ω _).trans_lt ((mem_ball_iff_norm.1 hh).trans_le (E.rho ω.2))
  have lamb : ∀ ω : Seqz b, ∀ h ∈ ball (F ω.1) E.A⁻¹, ‖E.L ω.1 (R ω.1 h)‖ ≤ 1 := fun ω h hh => by
    refine (E.lam_le ω.2 (sub ω h hh)).trans ?_
    rw [← H.cen ω, ← map_sub]
    calc E.A * ‖R ω.1 (h - F ω.1)‖ ≤ E.A * E.A⁻¹ := by gcongr; exact (H.rle ω _).trans (mem_ball_iff_norm.1 hh).le
      _ = 1 := mul_inv_cancel₀ hA.ne'
  -- the old operator between the thin slices
  have D1 : ∀ n : ℕ, n₀ ≤ n → ∀ ω τ : Seqz b, τ = Seqz.sft n ω → ∀ v, E.ell ω.1 v = 0 → E.ell τ.1 (R τ.1 (DR (bq n ω.1) (U τ.1) (E.F ω.1) v)) = 0 := fun n hn ω τ h v hv => by
    rw [H.facB hn h]; subst h
    exact ((H.stp ω n hn).st v hv).1
  refine ⟨C', e, {
    slc := H.slc
    pos := ⟨hn, hC'0, hinv, hr, hr1⟩
    rsy := H.rsy
    it := fun ω => by have := (E.hs ω.1 ω.2).it 0; simpa using this
    cls := fun ω h hh => ?_
    an := fun ω => ⟨?_, ?_, ?_, fun h hh => (lamb ω h hh).trans (by linarith)⟩
    ang := fun ω => ⟨?_, ?_, ?_⟩
    ren := fun n hn => H.ren hn
    st₁ := fun ω τ h v hv => ?_
    un₁ := fun ω τ h => ?_
    st := fun n hn ω τ h v hv => ?_
    un := fun n hn ω τ h m hm => ?_
    leaf := fun n hn ω τ h k hk h0 => ?_ }⟩
  · obtain ⟨X, Y, a1, a2, -, a3⟩ := E.cls_iff ω.2 (sub ω h hh)
    have he : EqOn (fn (R ω.1 h)) (fn h) X := fun z hz => H.res ω h z (subset_closure (a2 hz))
    refine ⟨X, Y, a1.congr he, a2.trans (H.sub ω), Iff.trans ?_ a3⟩
    have hK := Kf_congr he
    have hX : IsOpen X := a1.isOpen
    exact ⟨fun h' => h'.transfer hK hX Kf_subset fun z hz => (he hz).symm, fun h' => h'.transfer hK.symm hX Kf_subset fun z hz => he hz⟩
  · exact fun h hh => (((E.lam_an ω.2 _ (sub ω h hh)).differentiableAt).comp h (R ω.1).differentiableAt).differentiableWithinAt
  · show E.L ω.1 (R ω.1 (F ω.1)) = 0
    rw [H.cen ω, E.lam_zero ω.2]
  · have h1 : HasFDerivAt (E.L ω.1) (E.ell ω.1) (R ω.1 (F ω.1)) := by rw [H.cen ω]; exact E.ell_der ω.2
    exact h1.comp (F ω.1) (R ω.1).hasFDerivAt
  · refine ((E.ell ω.1).opNorm_comp_le _).trans ?_
    calc ‖E.ell ω.1‖ * ‖R ω.1‖ ≤ E.A * 1 := by gcongr; exacts [E.ell_le ω.2, H.rn ω]
      _ ≤ C' := by linarith
  · set σ := Seqz.sft (-n₀ : ℤ) ω with hσ
    have hs : ω = Seqz.sft n₀ σ := by rw [hσ, Seqz.sft_sft, neg_add_cancel, Seqz.sft_zero]
    obtain ⟨m, m1, m2⟩ := e2 σ ω hs
    obtain ⟨o1, -, z1⟩ := E.op σ.2
    obtain ⟨o3, b3, z3⟩ := H.slc.op _ ω.2
    have h2 : ‖DR (bq n₀ σ.1) (U ω.1) (E.F σ.1)‖ ≤ 1 / ε₁ := by
      have := H1 σ
      rw [← hs] at this
      exact (this.der o3 b3 z3 o1 z1 (bq_pos _ _) h1).2
    have h3 : r ^ n₀ ≤ 1 := pow_le_one₀ hr.le hr1.le
    rw [m2, norm_smul]
    calc ‖m‖ * ‖DR (bq n₀ σ.1) (U ω.1) (E.F σ.1) (E.tg σ.1)‖ ≤ (C * 1) * (1 / ε₁ * (E.A / E.κ)) := by
          gcongr
          · exact m1.trans (by gcongr)
          · exact ((DR _ _ _).le_of_opNorm_le h2 _).trans (by gcongr; exact E.tg_le σ.2)
      _ ≤ C' := by rw [mul_one]; linarith
  · show E.ell ω.1 (R ω.1 (e ω)) = 1
    rw [e1, E.ell_tg ω.2]
  · -- the hyperplane is invariant
    set x := DR (bq 1 ω.1) (U τ.1) (F ω.1) v with hx
    set υ := Seqz.sft n₀ τ with hυ
    have a1 : E.ell υ.1 (R υ.1 (DR (bq n₀ τ.1) (U υ.1) (F τ.1) x)) = 0 := by
      rw [hx, ← H.cocA le_rfl hn h hυ, H.facA (n := 1 + n₀) (by omega) (by rw [hυ, h, Seqz.sft_sft]; push_cast; rfl)]
      exact D1 _ (by omega) ω υ (by rw [hυ, h, Seqz.sft_sft]; push_cast; rfl) _ hv
    rw [H.facA le_rfl hυ] at a1
    set a := E.ell τ.1 (R τ.1 x) with ha
    have hw : E.ell τ.1 (R τ.1 x - a • E.tg τ.1) = 0 := by rw [map_sub, map_smul, E.ell_tg τ.2, smul_eq_mul, mul_one, sub_self]
    have a2 := D1 _ le_rfl τ υ hυ _ hw
    obtain ⟨m, hm, -, m1⟩ := H.lineR le_rfl hυ
    rw [map_sub, map_smul, map_sub, map_smul, m1, map_sub, map_smul, map_smul, E.ell_tg υ.2, a1, zero_sub, neg_eq_zero, smul_eq_mul, smul_eq_mul, mul_one] at a2
    exact (mul_eq_zero.1 a2).resolve_right hm
  · -- the line is invariant
    set σ := Seqz.sft (-(n₀ + n₀ : ℕ) : ℤ) ω with hσ
    have hs : ω = Seqz.sft (n₀ + n₀ : ℕ) σ := by rw [hσ, Seqz.sft_sft, neg_add_cancel, Seqz.sft_zero]
    have hs' : τ = Seqz.sft (n₀ + n₀ + 1 : ℕ) σ := by rw [h, hs, Seqz.sft_sft]; push_cast; rfl
    obtain ⟨m, m1⟩ := e3 _ le_rfl σ ω hs
    obtain ⟨m', m1'⟩ := e3 _ (Nat.le_succ _) σ τ hs'
    obtain ⟨m₂, hm₂, -, m3⟩ := H.lineR (n := n₀ + n₀) (by omega) hs
    have hm : m ≠ 0 := by
      rintro rfl
      rw [m1, zero_smul, map_zero] at m3
      have := congrArg (E.ell ω.1) m3
      rw [map_zero, map_smul, E.ell_tg ω.2, smul_eq_mul, mul_one] at this
      exact hm₂ this.symm
    refine ⟨m⁻¹ * m', ?_⟩
    have h5 : e ω = m⁻¹ • DR (bq (n₀ + n₀) σ.1) (U ω.1) (E.F σ.1) (E.tg σ.1) := by rw [m1, inv_smul_smul₀ hm]
    rw [h5, map_smul, ← H.cocBA (by omega) le_rfl hs h, m1', smul_smul]
  · rw [H.facA hn h]
    obtain ⟨o1, -, z1⟩ := E.op ω.2
    obtain ⟨o3, b3, z3⟩ := H.slc.op _ τ.2
    obtain ⟨u, k, W⟩ := E.W ω.2
    have h2 := stab_gen o3 b3 z3 o1 z1 (bq_pos n ω.1) (F' := F τ.1) (e := (E.D ω.1).e) (v := R ω.1 v) (c := C * r ^ n) E.hA (E.rho ω.2) (fun h hh => (E.lam_an ω.2 h hh).differentiableAt) (E.lam_zero ω.2) (E.ell_der ω.2) (fun h hh => E.lam_le ω.2 hh) (E.hG _ ω.2).he (fun h hh hh' => W.leaf hh hh') (by positivity) (H.renB hn ω τ h).2 (by subst h; exact H.near ω n hn) hv
    refine h2.trans ?_
    calc E.A * (1 + E.A * E.A) * (C * r ^ n) * ‖R ω.1 v‖ = C₁ * r ^ n * ‖R ω.1 v‖ := by rw [hC₁]; ring
      _ ≤ C' * r ^ n * ‖v‖ := by gcongr; exacts [by linarith, H.rle ω v]
  · obtain ⟨m₂, -, m2, m3⟩ := H.lineR hn h
    have h2 : E.ell τ.1 (R τ.1 (DR (bq n ω.1) (U τ.1) (F ω.1) (e ω))) = E.ell τ.1 (R τ.1 (m • e τ)) := by rw [hm]
    rw [H.facA hn h, e1, m3, map_smul, map_smul, map_smul, e1, E.ell_tg τ.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h2
    rw [← h2]
    exact m2.trans (by gcongr; linarith)
  · have hk' := sub ω k hk
    have h2 : Dop (bq n ω.1) (U τ.1) (R ω.1 k) ∧ ‖(Rop (bq n ω.1) (U τ.1) (R ω.1 k) : Tan (U τ.1)) - F τ.1‖ ≤ C * r ^ n := by subst h; exact H.near ω n hn _ hk' h0
    obtain ⟨o1, -, z1⟩ := H.slc.op _ ω.2
    obtain ⟨-, b3, z3⟩ := H.slc.op _ τ.2
    obtain ⟨p1, -, p3⟩ := E.op ω.2
    obtain ⟨c1, c2⟩ := rop_res o1 p1 (H.sub ω) z3 b3 p3 (bq_pos _ _) (H.res ω k) h2.1
    exact ⟨c1, by rw [c2]; exact h2.2.trans (by gcongr; linarith)⟩

/-! ## The wider domains exist -/

lemma Hyp.Stp.mono {C c c' : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {ℓ : ∀ ω, Tan (U ω) →L[ℂ] ℂ} {e : ∀ ω, Tan (U ω)} {ω ω' : ℤ → (𝕋).P} {q : ℕ} (H : Hyp.Stp C c U F ℓ e ω ω' q) (h : c ≤ c') {C' : ℝ} : Hyp.Stp C' c' U F ℓ e ω ω' q where
  dop := H.dop
  val := H.val
  st v hv := ⟨(H.st v hv).1, (H.st v hv).2.trans (by gcongr)⟩
  un := by
    obtain ⟨m, h1, h2⟩ := H.un
    exact ⟨m, h1, h2.trans (by gcongr)⟩

/-- **all quadratic-like maps with letters of period `≤ b` converge to the horseshoe `F`** on the domains `U`, at a uniform rate for a given modulus; the maps are in the slices `Tan V` -/
def Glob (b : ℕ) (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m > 0, ∃ C > 0, ∃ n₀ : ℕ, ∀ (ω : Seqz b) (n : ℕ), n₀ ≤ n → ∀ (V : Set ℂ) (h : Tan V) (x : M), IsOpen V → (0 : ℂ) ∈ V → InCls x m h → ((𝕋).Itin x fun j : ℕ => ω.1 (1 + j)) →
    Dop (bq n ω.1) (U (Seqz.sft n ω).1) h ∧ ‖(Rop (bq n ω.1) (U (Seqz.sft n ω).1) h : Tan (U (Seqz.sft n ω).1)) - F (Seqz.sft n ω).1‖ ≤ C * r ^ n

/-- **the same for all quadratic-like maps**, without a normalization -/
def Globq (b : ℕ) (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m > 0, ∃ C > 0, ∃ n₀ : ℕ, ∀ (ω : Seqz b) (n : ℕ), n₀ ≤ n → ∀ (g : ℂ → ℂ) (X Y : Set ℂ) (x : M), QL g X Y → Mx.ModGe X Y m → Cls x g X → ((𝕋).Itin x fun j : ℕ => ω.1 (1 + j)) →
    cf g^[bq n ω.1] ≠ 0 ∧ ∀ z ∈ closure (U (Seqz.sft n ω).1), (∀ i < bq n ω.1, g^[i] (z / cf g^[bq n ω.1]) ∈ X) ∧ ‖nm g^[bq n ω.1] z - fn (F (Seqz.sft n ω).1) z‖ ≤ C * r ^ n

lemma Globq.glob {U : (ℤ → (𝕋).P) → Set ℂ} [hU : Slc b U] {F : ∀ ω, Tan (U ω)} (G : Globq b U F) : Glob b U F := by
  obtain ⟨r, hr, hr1, H⟩ := G
  refine ⟨r, hr, hr1, fun m hm => ?_⟩
  obtain ⟨C, hC, n₁, H⟩ := H m hm
  refine ⟨C, hC, n₁ + 1, fun ω n hn V h x o3 o4 ⟨X, Y, a1, a3, a2, hc⟩ hit => ?_⟩
  obtain ⟨b1, b2⟩ := H ω n (by omega) (fn h) X Y x a1 a3 hc hit
  have hD : Dop (bq n ω.1) (U (Seqz.sft n ω).1) h := ⟨b1, fun z hz i hi => a2 ((b2 z hz).1 i hi)⟩
  obtain ⟨-, o1, o2⟩ := hU.op _ (Seqz.sft n ω).2
  refine ⟨hD, tan_dist_le (by positivity) fun z hz => ?_⟩
  rw [rn_eq o1 o2 o3 o4 (bq_pos _ _) hD z hz]
  exact (b2 z hz).2

/-- the convergence on domains inside the neighborhoods of a core -/
theorem glob_wide (E' : Core b) {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} (hUV : ∀ ω : Seqz b, closure (U ω.1) ⊆ E'.V ω.1) (hF : ∀ ω : Seqz b, ∀ z ∈ closure (U ω.1), fn (F ω.1) z = fn (E'.F ω.1) z) : Globq b U F := by
  obtain ⟨r, hr, hr1, H⟩ := tow_rate E'.K fun ω hω => ⟨_, _, E'.hs ω hω⟩
  refine ⟨r, hr, hr1, fun m hm => ?_⟩
  obtain ⟨C, hC, n₁, H⟩ := H m hm
  refine ⟨C / r, by positivity, n₁ + 1, fun ω n hn g X Y x a1 a3 hc hit => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  set τ := Seqz.sft (k + 1 : ℕ) ω with hτ
  obtain ⟨b1, b2⟩ := H g X Y a1 a3 _ _ hc hit (fun k => ω.2 _) k (by omega)
  have b2 := b2 τ.1 τ.2 (fun j => by rw [hτ, Seqz.sft_apply]; congr 1; push_cast; ring) _ _ (E'.hs _ τ.2)
  have hq : lp (fun k : ℕ => ω.1 (1 + k)) k = bq (k + 1) ω.1 := rfl
  rw [hq] at b1 b2
  have hsub : closure (U τ.1) ⊆ cthickening E'.ρ (E'.Kω τ.1) := (hUV τ).trans (subset_closure.trans (E'.v_thick τ.2))
  refine ⟨b1, fun z hz => ⟨(b2 z (hsub hz)).1, ?_⟩⟩
  rw [hF τ z hz, (E'.hG _ τ.2).at'.1 z (subset_closure (hUV τ hz)), pow_succ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hr.ne']
  exact (b2 z (hsub hz)).2

/-- the class of `ω` has the letters `ω 1, ω 2, …` -/
lemma Core.itin (E : Core b) (ω : Seqz b) : (𝕋).Itin (E.y ω.1 0) fun j : ℕ => ω.1 (1 + j) := by have := (E.hs _ ω.2).it 0; simpa using this

/-- the maps of a slice in its class have a definite modulus -/
lemma Core.src (E : Core b) (ω : Seqz b) {h : Tan (E.V ω.1)} (hh : h ∈ ball (E.F ω.1) (E.D ω.1).ρ₀) (h0 : E.L ω.1 h = 0) : InCls (E.y ω.1 0) E.A⁻¹ h := by
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := E.cls_iff ω.2 hh
  exact ⟨X, Y, a1, a3, a2, a4.2 h0⟩

/-- **the renormalizations of the maps of a thin slice on the wide domains**: as `Core.near`, with the convergence on wider domains -/
theorem near_wide (E : Core b) {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} (G : Glob b U F) :
    ∃ n₀ : ℕ, ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ (ω : Seqz b) (n : ℕ), n₀ ≤ n → ∀ h ∈ ball (E.F ω.1) (E.D ω.1).ρ₀, E.L ω.1 h = 0 → Dop (bq n ω.1) (U (Seqz.sft n ω).1) h ∧ ‖(Rop (bq n ω.1) (U (Seqz.sft n ω).1) h : Tan (U (Seqz.sft n ω).1)) - F (Seqz.sft n ω).1‖ ≤ C * r ^ n := by
  obtain ⟨r, hr, hr1, H⟩ := G
  obtain ⟨C, hC, n₀, H⟩ := H E.A⁻¹ (inv_pos.2 E.hA)
  exact ⟨n₀, C, r, hC, hr, hr1, fun ω n hn h hh h0 => H ω n hn _ h _ (E.op ω.2).1 (E.op ω.2).2.2 (E.src ω hh h0) (E.itin ω)⟩

/-- the class and the modulus of a restriction -/
lemma InCls.congr {x : M} {m : ℝ} {V V' : Set ℂ} {h : Tan V} {h' : Tan V'} (H : InCls x m h) (hV : V ⊆ V') (he : EqOn (fn h) (fn h') V) : InCls x m h' := by
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := H
  have he := he.mono a3
  exact ⟨X, Y, a1.congr he, a2, a3.trans hV, a4.transfer (Kf_congr he).symm a1.isOpen Kf_subset fun z hz => he hz⟩

lemma bq_one (ω : ℤ → (𝕋).P) : bq 1 ω = (𝕋).period (ω 1) := by
  rw [bq, TuningData.lvlPeriod, Finset.prod_range_one]; simp

/-- **the wider domains exist** -/
theorem exists_wd (b : ℕ) : ∃ b', b ≤ b' ∧ ∃ (E : Core b') (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) (R : ∀ ω, Tan (U ω) →L[ℂ] Tan (E.V ω)) (n₀ : ℕ) (C r : ℝ), Wd E U F R n₀ C r ∧ Globq b' U F := by
  obtain ⟨b', hb, E', hE⟩ := core_two b
  refine ⟨b', hb, ?_⟩
  obtain ⟨U, w, ε, hε, hw, hU⟩ := E'.exists_dom
  obtain ⟨E, hρ, hs, hy⟩ := hE (min ε E'.ρ) (lt_min hε E'.K.hρ) (min_le_right _ _)
  have hop : ∀ ω, Bd b' ω → IsOpen (U ω) ∧ Bornology.IsBounded (U ω) ∧ (0 : ℂ) ∈ U ω := fun ω hω => by
    obtain ⟨u1, u2, u3, -⟩ := hU ⟨ω, hω⟩
    exact ⟨u1, (E'.op hω).2.1.subset (subset_closure.trans u2), u3 (self_subset_cthickening _ (E'.k_zero hω))⟩
  have slc : Slc b' U := ⟨⟨w, hw⟩, hop⟩
  have sub : ∀ ω : Seqz b', E.V ω.1 ⊆ U ω.1 := fun ω => by
    refine subset_closure.trans ((E.v_thick ω.2).trans (Subset.trans ?_ (hU ω).2.2.1))
    rw [hρ, Core.Kω, Core.Kω, hs]
    exact cthickening_mono (min_le_left _ _) _
  -- the maps
  have hF : ∀ ω, ∃ F : Tan (U ω), Bd b' ω → ∀ z ∈ closure (U ω), fn F z = fn (E'.F ω) z := fun ω => by
    by_cases hω : Bd b' ω
    · obtain ⟨R, hR⟩ := MLC.PrimCopy.exists_res (subset_closure.trans (hU ⟨ω, hω⟩).2.1)
      exact ⟨R (E'.F ω), fun _ => hR _⟩
    · exact ⟨0, fun h => absurd h hω⟩
  choose F hF using hF
  have hR : ∀ ω, ∃ R : Tan (U ω) →L[ℂ] Tan (E.V ω), Bd b' ω → ∀ h, ∀ z ∈ closure (E.V ω), fn (R h) z = fn h z := fun ω => by
    by_cases hω : Bd b' ω
    · obtain ⟨R, hR⟩ := MLC.PrimCopy.exists_res (sub ⟨ω, hω⟩)
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun h => absurd h hω⟩
  choose R hR using hR
  have fe : ∀ ω : Seqz b', EqOn (fn (E'.F ω.1)) (fn (F ω.1)) (U ω.1) := fun ω z hz => (hF _ ω.2 z (subset_closure hz)).symm
  obtain ⟨n₁, C₁, ε₁, r₁, H₁⟩ := E.hyp
  have hG : Globq b' U F := glob_wide E' (fun ω => (hU ω).2.1) (fun ω => hF _ ω.2)
  obtain ⟨n₂, C₂, r₂, hC₂, hr₂, hr₂1, N⟩ := near_wide E hG.glob
  obtain ⟨hC₁, -, hr₁, hr₁1⟩ := H₁.pos
  refine ⟨E, U, F, R, max (max n₁ n₂) 1, max C₁ C₂, max r₁ r₂, {
    slc := slc
    pos := ⟨le_max_right _ _, lt_max_of_lt_left hC₁, lt_max_of_lt_left hr₁, max_lt hr₁1 hr₂1⟩
    sub := sub
    res := fun ω => hR _ ω.2
    cen := fun ω => tan_ext fun z hz => ?_
    rsy := ⟨fun ω ε hε => ?_, fun ω ω' h => ?_⟩
    one := fun ω => ?_
    stp := fun ω n hn => (H₁.stp ω.2 (((le_max_left _ _).trans (le_max_left _ _)).trans hn)).mono (by gcongr; exacts [le_max_left _ _, le_max_left _ _])
    near := fun ω n hn h hh h0 => ?_ }, hG⟩
  · rw [hR _ ω.2 _ z hz, hF _ ω.2 z (closure_mono (sub ω) hz), (E'.hG _ ω.2).at'.1 z (subset_closure ((hU ω).2.1 (closure_mono (sub ω) hz))), (E.hG _ ω.2).at'.1 z hz, hs]
  · filter_upwards [E'.g_near ω hε, ω.win w] with ω' h1 h2 z hz
    have hz' : z ∈ closure (U ω'.1) := by rw [hw _ _ h2]; exact hz
    rw [hF _ ω'.2 z hz', hF _ ω.2 z hz]
    exact h1 z (subset_closure ((hU ω).2.1 hz))
  · refine E'.rsy.inj _ _ ?_
    filter_upwards [h, (hop _ ω.2).1.mem_nhds (hop _ ω.2).2.2, (hop _ ω'.2).1.mem_nhds (hop _ ω'.2).2.2] with z h1 h2 h3
    rw [fe ω h2, fe ω' h3, h1]
  · obtain ⟨-, u2, -, u4, u5⟩ := hU ω
    obtain ⟨o1, b1, z1⟩ := hop _ ω.2
    obtain ⟨o2, b2, z2⟩ := hop _ (Seqz.sft 1 ω).2
    rw [bq_one]
    have hg : DifferentiableOn ℂ (fn (E'.F ω.1)) (U ω.1) := (fn_diff _).1.mono (subset_closure.trans u2)
    have h0 : (0 : ℂ) ∈ Wn (fn (E'.F ω.1)) (U ω.1) ((𝕋).period (ω.1 1)) := fun i hi => by
      have := u4 0 (subset_closure z2) i hi
      rwa [zero_div] at this
    have N := fun z hz => nm_congr o1 hg (fe ω) h0 (z := z) (u4 z hz)
    have hc := (N 0 (subset_closure z2)).1
    have hD : Dop ((𝕋).period (ω.1 1)) (U (Seqz.sft 1 ω).1) (F ω.1) := ⟨by rw [hc]; exact (E'.lam_ar ω).2, fun z hz i hi => by
      rw [hc]
      have a1 : (fn (F ω.1))^[i] (z / cf (fn (E'.F ω.1))^[(𝕋).period (ω.1 1)]) = _ := iter_eqOn (fe ω) i fun j hj => u4 z hz j (hj.trans hi)
      rw [a1]
      exact u4 z hz i hi⟩
    refine ⟨hD, tan_ext fun z hz => ?_⟩
    rw [rn_eq b2 z2 o1 z1 (zero_lt_two.trans_le ((𝕋).two_le_period _)) hD z hz, (N z hz).2, hF _ (Seqz.sft 1 ω).2 z hz]
    exact (u5 z hz).symm
  · obtain ⟨a1, a2⟩ := N ω n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) h hh h0
    exact ⟨a1, a2.trans (by gcongr; exacts [le_max_right _ _, le_max_right _ _])⟩

end MLC.Ar

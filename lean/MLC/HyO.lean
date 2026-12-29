module

public import MLC.HyN
public import MLC.HyQ

@[expose] public section

/-! # The horseshoe of a single renormalization: stable and unstable sets

The unstable sets of the horseshoe of bounded type are holomorphic curves (`Crv.unst`), with the unstable directions as tangents (`Crv.tan`). `exists_hy1` collects what is known for the slices of all sequences; the statement in one Banach space is `exists_hyp_one` in `HyR.lean`. `exists_eig_one`, `feigenbaum_one`: the scaling factors, and Feigenbaum's constant, are eigenvalues of one renormalization. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Hyperbolic sets -/

section
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] {O : Set E} {f : E → E} {h : X → E} {ℓ : X → E →L[ℂ] ℂ} {e : X → E} {C r : ℝ}

lemma HypSet.mono {S : X ≃ₜ X} (H : HypSet O f S h ℓ e C r) {C' r' : ℝ} (hC : C ≤ C') (hr : r ≤ r') (hr1 : r' < 1) : HypSet O f S h ℓ e C' r' := by
  obtain ⟨h1, h2, h3⟩ := H.pos
  have hC' : 0 ≤ C' := h1.le.trans hC
  have hle : ∀ k : ℕ, C * r ^ k ≤ C' * r' ^ k := fun k => by gcongr
  refine ⟨H.opn, H.dif, H.emb, H.mem, H.conj, ⟨h1.trans_le hC, h2.trans_le hr, hr1⟩, fun x => ⟨(H.ang x).1, (H.ang x).2.1.trans hC, (H.ang x).2.2.trans hC⟩, fun k x v hv => ?_, fun k x => ?_⟩
  · obtain ⟨a1, a2⟩ := H.st k x v hv
    exact ⟨a1, a2.trans (by gcongr ?_ * _; exact hle k)⟩
  · obtain ⟨m, a1, a2⟩ := H.un k x
    exact ⟨m, a1, a2.trans (by gcongr ?_ * _; exact hle k)⟩

/-- the map is Lipschitz near the set -/
lemma HypSet.lip [CompactSpace X] {S : X ≃ₜ X} (H : HypSet O f S h ℓ e C r) : ∃ ε > 0, ∃ L : ℝ, 1 ≤ L ∧ ∀ x, ball (h x) ε ⊆ O ∧ ∀ g ∈ ball (h x) ε, ∀ g' ∈ ball (h x) ε, ‖f g' - f g‖ ≤ L * ‖g' - g‖ := by
  obtain ⟨ρ, hρ, U⟩ := hyp_unif H.opn H.dif H.emb.continuous H.mem
  have hp : 0 < 1 / ρ + 16 * 1 / ρ ^ 2 * (ρ / 2) := by positivity
  refine ⟨ρ / 2, half_pos hρ, 1 + 1 / ρ + 16 * 1 / ρ ^ 2 * (ρ / 2), by linarith, fun x => ⟨(ball_subset_ball (half_le_self hρ.le)).trans (U x).1, fun g hg g' hg' => ?_⟩⟩
  obtain ⟨a1, a2⟩ := lin_near hρ zero_le_one (H.dif.mono (U x).1) (U x).2 (half_pos hρ) (by linarith)
  have a2 := a2 g hg g' hg'
  have a3 := (fderiv ℂ f (h x)).le_of_opNorm_le a1 (g' - g)
  have a4 : ‖f g' - f g‖ ≤ ‖f g' - f g - fderiv ℂ f (h x) (g' - g)‖ + ‖fderiv ℂ f (h x) (g' - g)‖ := by simpa using norm_add_le (f g' - f g - fderiv ℂ f (h x) (g' - g)) (fderiv ℂ f (h x) (g' - g))
  linarith [norm_nonneg (g' - g)]

lemma HypBlk.Cne.mono {S : X → X} {ε ε' L W : ℝ} (H : Cne f S h ℓ e ε L W) (hε : ε' ≤ ε) : Cne f S h ℓ e ε' L W := fun x g hg g' hg' => H x g (ball_subset_ball hε hg) g' (ball_subset_ball hε hg')

/-- **the unstable direction**: a vector of height `1` with bounded preimages under all iterates is the unstable vector -/
lemma HypSet.tangent {S : X ≃ₜ X} (H : HypSet O f S h ℓ e C r) {x : X} {v : E} {P : ℝ} (hv : ∀ n : ℕ, ∃ x' v', S^[n] x' = x ∧ ‖v'‖ ≤ P ∧ fderiv ℂ f^[n] (h x') v' = v) (h1 : ℓ x v = 1) : v = e x := by
  obtain ⟨hC, hr, hr1⟩ := H.pos
  have key : ∀ n : ℕ, ‖v - e x‖ ≤ C * r ^ n * (P + C * P * C) := fun n => by
    obtain ⟨x', v', rfl, a2, a3⟩ := hv n
    have hP : 0 ≤ P := (norm_nonneg _).trans a2
    set a := ℓ x' v' with ha
    obtain ⟨l1, l2, l3⟩ := H.ang x'
    have hw : ℓ x' (v' - a • e x') = 0 := by rw [map_sub, map_smul, l1, smul_eq_mul, mul_one, sub_self]
    obtain ⟨s1, s2⟩ := H.st n x' _ hw
    obtain ⟨m, m1, -⟩ := H.un n x'
    have e1 : fderiv ℂ f^[n] (h x') (v' - a • e x') = v - (a * m) • e (S^[n] x') := by rw [map_sub, a3, map_smul, m1, smul_smul]
    have e2 : a * m = 1 := by
      rw [e1, map_sub, h1, map_smul, (H.ang _).1, smul_eq_mul, mul_one] at s1
      linear_combination -s1
    rw [e1, e2, one_smul] at s2
    refine s2.trans ?_
    have b1 : ‖a‖ ≤ C * P := ((ℓ x').le_of_opNorm_le l2 _).trans (by gcongr)
    gcongr
    refine (norm_sub_le _ _).trans (add_le_add a2 ?_)
    rw [norm_smul]; gcongr
  have hl : Tendsto (fun n : ℕ => C * r ^ n * (P + C * P * C)) atTop (𝓝 (C * 0 * (P + C * P * C))) := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul C).mul_const _
  rw [mul_zero, zero_mul] at hl
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hl key))

end

/-! ## 2. The unstable sets -/

variable {b : ℕ}

lemma Crv.mono {b b' : ℕ} (hb : b ≤ b') {κ P r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω : Seqz b', Tan (U ω.1) → ℂ} {ψ : ∀ _ω τ : Seqz b', ℕ → ℂ → Tan (U τ.1)} (H : Crv b' κ P r U F Λ ψ) :
    Crv b κ P r U F (fun ω => Λ (ω.up hb)) fun ω τ => ψ (ω.up hb) (τ.up hb) where
  pos := H.pos
  dif ω τ j h := H.dif (ω.up hb) (τ.up hb) j (by subst h; rfl)
  le ω τ j h := H.le (ω.up hb) (τ.up hb) j (by subst h; rfl)
  ren ω τ τ' j h h' := H.ren (ω.up hb) (τ.up hb) (τ'.up hb) j (by subst h; rfl) (by subst h'; rfl)
  lam ω := H.lam (ω.up hb)

section
variable {n₀ : ℕ} {C ε r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : Seqz b → M} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ} {ℓ : ∀ ω : Seqz b, Tan (U ω.1) →L[ℂ] ℂ} {e : ∀ ω : Seqz b, Tan (U ω.1)} {κ P r' : ℝ} {ψ : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (U τ.1)}

lemma Crv.zero (K : Crv b κ P r' U F Λ ψ) {ω τ : Seqz b} {j : ℕ} (h : τ = Seqz.sft (-j : ℤ) ω) : ψ ω τ j 0 = F τ.1 := by
  have := K.le ω τ j h 0 (mem_ball_self K.pos.1)
  rw [norm_zero, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma sft_self (ω : Seqz b) : ω = Seqz.sft (-(0 : ℕ) : ℤ) ω := by rw [Nat.cast_zero, neg_zero, Seqz.sft_zero]

/-- the point of the curve in the Banach space, `j` steps back -/
def Bk (ψ : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (U τ.1)) (ω : Seqz b) (j : ℕ) (t : ℂ) : Sp b U := Dir (ψ ω (Seqz.sft (-j : ℤ) ω) j t)

lemma bk_zero (ω : Seqz b) (t : ℂ) : Bk ψ ω 0 t = Dir (ψ ω ω 0 t) := by
  have key : ∀ τ : Seqz b, τ = ω → (Dir (ψ ω τ 0 t) : Sp b U) = Dir (ψ ω ω 0 t) := by rintro _ rfl; rfl
  exact key _ (sft_self ω).symm

/-- **the backward orbits of the points of the curves** -/
lemma Crv.back [Slc b U] (K : Crv b κ P r' U F Λ ψ) {ε₁ ε₂ : ℝ} (hf : Rfe (b := b) F ε₁) (h2 : 0 < ε₂) (h21 : ε₂ ≤ ε₁) : ∃ κ' > 0, κ' ≤ κ ∧ ∀ ω, ∀ t ∈ ball (0 : ℂ) κ', ∀ j : ℕ, Rf b F ε₁ (Bk ψ ω (j + 1) t) = Bk ψ ω j t ∧ Bk ψ ω j t ∈ ball (jn b F (Seqz.sft (-j : ℤ) ω)) ε₂ ∧ ‖Bk ψ ω j t - jn b F (Seqz.sft (-j : ℤ) ω)‖ ≤ P * r' ^ j * ‖t‖ := by
  obtain ⟨hκ, hP, hr, hr1⟩ := K.pos
  refine ⟨min κ (ε₂ / P), lt_min hκ (by positivity), min_le_left _ _, fun ω t ht j => ?_⟩
  have ht' : t ∈ ball (0 : ℂ) κ := ball_subset_ball (min_le_left _ _) ht
  have a1 : ∀ j : ℕ, ‖Bk ψ ω j t - jn b F (Seqz.sft (-j : ℤ) ω)‖ ≤ P * r' ^ j * ‖t‖ := fun j => dir_near (K.le ω _ j rfl t ht')
  have a2 : ∀ j : ℕ, Bk ψ ω j t ∈ ball (jn b F (Seqz.sft (-j : ℤ) ω)) ε₂ := fun j => by
    refine mem_ball_iff_norm.2 ((a1 j).trans_lt ?_)
    have h3 : r' ^ j ≤ 1 := pow_le_one₀ hr.le hr1.le
    calc P * r' ^ j * ‖t‖ ≤ P * 1 * ‖t‖ := by gcongr
      _ < P * 1 * (ε₂ / P) := by gcongr; exact (mem_ball_zero_iff.1 ht).trans_le (min_le_right _ _)
      _ = ε₂ := by field_simp
  refine ⟨?_, a2 j, a1 j⟩
  set τ := Seqz.sft (-j : ℤ) ω with hτ
  set τ' := Seqz.sft (-(j + 1 : ℕ) : ℤ) ω with hτ'
  have h1 : τ = Seqz.sft 1 τ' := by rw [hτ, hτ', Seqz.sft_sft]; congr 1; push_cast; ring_nf
  have h3 := (hf τ' τ h1 _ (ball_subset_ball h21 (a2 (j + 1)))).1
  rw [Bk, dir_same] at h3
  exact h3.trans (congrArg Dir (K.ren ω τ τ' j hτ hτ' t ht').2)

/-- the curve has the height as coordinate -/
lemma Crv.der [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (K : Crv b κ P r' U F Λ ψ) (ω : Seqz b) (z : ℂ) : ℓ ω (fderiv ℂ (ψ ω ω 0) 0 z) = z := by
  have h0 := mem_ball_self (x := (0 : ℂ)) K.pos.1
  have d1 := ((K.dif ω ω 0 (sft_self ω)).differentiableAt (isOpen_ball.mem_nhds h0)).hasFDerivAt
  have d2 : HasFDerivAt (Λ ω) (ℓ ω) (ψ ω ω 0 0) := by rw [K.zero (sft_self ω)]; exact (H.an ω).2.2.1
  have d3 := d2.comp (0 : ℂ) d1
  have d4 : HasFDerivAt (Λ ω ∘ ψ ω ω 0) (ContinuousLinearMap.id ℂ ℂ) 0 := (hasFDerivAt_id (0 : ℂ)).congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds h0] with t ht using K.lam ω t ht)
  have := congrArg (fun A : ℂ →L[ℂ] ℂ => A z) (d3.unique d4)
  exact this

lemma lin_flip {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (L : V →L[ℂ] ℂ) {x y : V} (h : L (x - y) = 0) : L (y - x) = 0 := by
  rw [← neg_sub, map_neg, h, neg_zero]

/-- **the unstable sets are the curves** -/
theorem Crv.unst [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (K : Crv b κ P r' U F Λ ψ) {f : Sp b U → Sp b U} {O : Set (Sp b U)} {N : ℕ} {C' : ℝ} (HB : HypBlk O f^[N] (Seqz.sft 1)^[N] (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) C') {ε₂ L κ' : ℝ} (hκ' : 0 < κ') (hκκ : κ' ≤ κ)
    (hc : HypBlk.Cne f^[N] (Seqz.sft 1)^[N] (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) ε₂ L 1) (hb : ∀ ω, ∀ t ∈ ball (0 : ℂ) κ', ∀ j : ℕ, f (Bk ψ ω (j + 1) t) = Bk ψ ω j t ∧ Bk ψ ω j t ∈ ball (jn b F (Seqz.sft (-j : ℤ) ω)) ε₂) :
    ∃ δ > 0, ∀ ω, ∀ g ∈ ball (jn b F ω) δ, (∃ g' : ℕ → Sp b U, g' 0 = g ∧ ∀ j : ℕ, f (g' (j + 1)) = g' j ∧ g' j ∈ ball (jn b F (Seqz.sft (-j : ℤ) ω)) ε₂) ↔ ∃ t ∈ ball (0 : ℂ) κ', g = Bk ψ ω 0 t := by
  obtain ⟨hκ, hP, hr, hr1⟩ := K.pos
  obtain ⟨-, hC, -, -, -⟩ := H.pos
  set Q := 16 * (P * κ) / κ ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  set s₀ := min (κ / 2) (1 / (2 * Q * C)) with hs₀
  have h0 : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hQs : C * (Q * s₀) ≤ 1 / 2 := by
    calc C * (Q * s₀) ≤ C * (Q * (1 / (2 * Q * C))) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
  have Lψ := fun ω : Seqz b => (lin_near (f := ψ ω ω 0) (c := 0) (M := P * κ) hκ (by positivity) (K.dif ω ω 0 (sft_self ω)) (fun z hz => by
    rw [K.zero (sft_self ω)]
    refine (K.le ω ω 0 (sft_self ω) z hz).trans ?_
    rw [pow_zero, mul_one]
    gcongr; exact (mem_ball_zero_iff.1 hz).le) h0 (by linarith [min_le_left (κ / 2) (1 / (2 * Q * C))])).2
  set s := min (s₀ / 2) (κ' / 2) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  refine ⟨s / (2 * C), by positivity, fun ω g hg => ⟨fun ⟨g', e0, hg'⟩ => ?_, fun ⟨t, ht, e0⟩ => ⟨fun j => Bk ψ ω j t, e0.symm, fun j => hb ω t ht j⟩⟩⟩
  set a : Tan (U ω.1) := g (slot U ω) with ha
  have a0 : ‖a - F ω.1‖ < s / (2 * C) := by
    have h3 := slot_le ω (g - jn b F ω)
    rw [Pi.sub_apply, jn_same] at h3
    exact h3.trans_lt (mem_ball_iff_norm.1 hg)
  -- the point of the curve with the same height
  have b0 : 2 * ‖ℓ ω (ψ ω ω 0 0 - a)‖ ≤ s := by
    rw [K.zero (sft_self ω)]
    have h3 := (ℓ ω).le_of_opNorm_le (H.ang ω).1 (F ω.1 - a)
    rw [norm_sub_rev] at h3
    calc 2 * ‖ℓ ω (F ω.1 - a)‖ ≤ 2 * (C * (s / (2 * C))) := by gcongr; exact h3.trans (by gcongr)
      _ = s := by field_simp
  have hsb : ∀ t ∈ closedBall (0 : ℂ) s, t ∈ ball (0 : ℂ) s₀ := fun t ht => closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self h0)) ht
  obtain ⟨t, t1, t2⟩ := solve (φ := fun t => ℓ ω (ψ ω ω 0 t - a)) (s := s) (fun t ht t' ht' => by
    have h3 := Lψ ω t (hsb t ht) t' (hsb t' ht')
    have h4 : ℓ ω (ψ ω ω 0 t' - a) - ℓ ω (ψ ω ω 0 t - a) - (t' - t) = ℓ ω (ψ ω ω 0 t' - ψ ω ω 0 t - fderiv ℂ (ψ ω ω 0) 0 (t' - t)) := by
      rw [map_sub, map_sub, map_sub, map_sub, K.der H ω]; ring
    rw [h4]
    refine ((ℓ ω).le_of_opNorm_le (H.ang ω).1 _).trans ?_
    calc C * ‖ψ ω ω 0 t' - ψ ω ω 0 t - fderiv ℂ (ψ ω ω 0) 0 (t' - t)‖ ≤ C * (Q * s₀ * ‖t' - t‖) := by gcongr
      _ = C * (Q * s₀) * ‖t' - t‖ := by ring
      _ ≤ 1 / 2 * ‖t' - t‖ := by gcongr) b0
  have ht : t ∈ ball (0 : ℂ) κ' := mem_ball_zero_iff.2 (((t1.trans b0).trans (min_le_right _ _)).trans_lt (half_lt_self hκ'))
  refine ⟨t, ht, ?_⟩
  -- both have backward orbits near the horseshoe
  have it : ∀ (g : ℕ → Sp b U), (∀ j, f (g (j + 1)) = g j) → ∀ n j, f^[n] (g (j + n)) = g j := fun g hg n => by
    induction n with
    | zero => exact fun j => rfl
    | succ n ih => intro j; rw [iterate_succ_apply, show j + (n + 1) = j + n + 1 by ring, hg, ih]
  have e1 := HypBlk.no_back hc HB (x := fun j => Seqz.sft (-(N * j : ℕ) : ℤ) ω) (g := fun j => Bk ψ ω (N * j) t) (g' := fun j => g' (N * j)) (fun j => by
      rw [Seqz.sft_it, Seqz.sft_sft]; congr 1; push_cast; ring_nf) (fun j => it (fun j => Bk ψ ω j t) (fun j => (hb ω t ht j).1) N (N * j)) (fun j => it g' (fun j => (hg' j).1) N (N * j)) (fun j => (hb ω t ht _).2) (fun j => (hg' _).2) (by
    have h3 : ∀ τ : Seqz b, τ = ω → Lin ℓ τ (g' 0 - Bk ψ ω 0 t) = 0 := by
      rintro _ rfl
      rw [e0, bk_zero, lin_apply, Pi.sub_apply, dir_same]
      exact lin_flip _ t2
    exact h3 _ (sft_self ω).symm)
  exact e0.symm.trans e1

/-- **the unstable direction is tangent to the curves** -/
theorem Crv.tan [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (K : Crv b κ P r' U F Λ ψ) {f : Sp b U → Sp b U} {O : Set (Sp b U)} {C' ρ κ' : ℝ} (HS : HypSet O f (Seqz.sft 1) (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) C' ρ) (hκ' : 0 < κ')
    (hb : ∀ ω, ∀ t ∈ ball (0 : ℂ) κ', ∀ j : ℕ, f (Bk ψ ω (j + 1) t) = Bk ψ ω j t ∧ ‖Bk ψ ω j t - jn b F (Seqz.sft (-j : ℤ) ω)‖ ≤ P * r' ^ j * ‖t‖) (ω : Seqz b) : HasDerivAt (Bk ψ ω 0) (Dir (e ω)) 0 := by
  obtain ⟨hκ, hP, hr, hr1⟩ := K.pos
  have hd : ∀ j : ℕ, HasDerivAt (Bk ψ ω j) (Dir (deriv (ψ ω (Seqz.sft (-j : ℤ) ω) j) 0)) 0 := fun j => by
    have d1 := ((K.dif ω _ j rfl).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hκ))).hasDerivAt
    exact (ContinuousLinearMap.single ℂ (fun i : Sl b U => Tan i.1) (slot U (Seqz.sft (-j : ℤ) ω))).hasFDerivAt.comp_hasDerivAt (0 : ℂ) d1
  have z0 : ∀ j : ℕ, Bk ψ ω j 0 = jn b F (Seqz.sft (-j : ℤ) ω) := fun j => congrArg Dir (K.zero rfl)
  have hd0 := hd 0
  have hdω : HasDerivAt (Bk ψ ω 0) (Dir (deriv (ψ ω ω 0) 0)) 0 := by
    have key : ∀ τ : Seqz b, τ = ω → (Dir (deriv (ψ ω τ 0) 0) : Sp b U) = Dir (deriv (ψ ω ω 0) 0) := by rintro _ rfl; rfl
    rw [← key _ (sft_self ω).symm]; exact hd0
  have e1 : (Dir (deriv (ψ ω ω 0) 0) : Sp b U) = Dir (e ω) := by
    refine HS.tangent (x := ω) (P := P) (fun n => ⟨Seqz.sft (-n : ℤ) ω, Dir (deriv (ψ ω (Seqz.sft (-n : ℤ) ω) n) 0), ?_, ?_, ?_⟩) (by
      rw [lin_apply, dir_same, ← fderiv_apply_one_eq_deriv]; exact K.der H ω 1)
    · rw [Seqz.sft_it, Seqz.sft_sft, neg_add_cancel, Seqz.sft_zero]
    · rw [← (hd n).deriv]
      refine norm_deriv_le_of_lip' hP.le ?_
      filter_upwards [ball_mem_nhds 0 hκ'] with t ht
      rw [z0, sub_zero]
      refine (hb ω t ht n).2.trans ?_
      gcongr
      exact mul_le_of_le_one_right hP.le (pow_le_one₀ hr.le hr1.le)
    · have d1 := (der_iter (S := Seqz.sft 1) HS.opn HS.dif HS.mem HS.conj 0 n (Seqz.sft (-n : ℤ) ω) 0).1
      have d2 : HasFDerivAt f^[n] (fderiv ℂ f^[n] (jn b F (Seqz.sft (-n : ℤ) ω))) (Bk ψ ω n 0) := by rw [z0]; exact d1.hasFDerivAt
      refine (d2.comp_hasDerivAt (0 : ℂ) (hd n)).unique (hdω.congr_of_eventuallyEq ?_)
      filter_upwards [ball_mem_nhds 0 hκ'] with t ht
      have it : ∀ n j, f^[n] (Bk ψ ω (j + n) t) = Bk ψ ω j t := fun n => by
        induction n with
        | zero => exact fun j => rfl
        | succ n ih => intro j; rw [iterate_succ_apply, show j + (n + 1) = j + n + 1 by ring, (hb ω t ht _).1, ih]
      have := it n 0
      rwa [zero_add] at this
  rwa [e1] at hdω

end

/-! ## 3. The theorems -/

/-- the convergence for a smaller bound of the periods -/
lemma Globq.mono {b b' : ℕ} (hb : b ≤ b') {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} (G : Globq b' U F) : Globq b U F := by
  obtain ⟨r, hr, hr1, G⟩ := G
  refine ⟨r, hr, hr1, fun m hm => ?_⟩
  obtain ⟨C, hC, n₀, G⟩ := G m hm
  exact ⟨C, hC, n₀, fun ω => G (ω.up hb)⟩

/-- the maps of the horseshoe are quadratic-like with a definite modulus -/
lemma Wd.src {b : ℕ} {E : Core b} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {R : ∀ ω, Tan (U ω) →L[ℂ] Tan (E.V ω)} {n₀ : ℕ} {C r : ℝ} (H : Wd E U F R n₀ C r) (ω : Seqz b) : InCls (E.y ω.1 0) E.A⁻¹ (F ω.1) :=
  (E.src ω (mem_ball_self (E.rho_pos ω.2)) (E.lam_zero ω.2)).congr (H.sub ω) fun z hz => by rw [← H.cen ω]; exact H.res ω _ z (subset_closure hz)

/-- **Renormalization is hyperbolic on the horseshoe of bounded type, one step at a time**: the splitting and the unstable curves in the slices `Tan (U ω)`, with constants that depend on `b` only -/
theorem exists_hy1 (b : ℕ) : ∃ (n₀ : ℕ) (C ε r κ P r' : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (y : Seqz b → M) (F : ∀ ω, Tan (U ω)) (Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ) (ℓ : ∀ ω : Seqz b, Tan (U ω.1) →L[ℂ] ℂ) (e : ∀ ω : Seqz b, Tan (U ω.1)) (ψ : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (U τ.1)),
    Hy1 b n₀ C ε r U y F Λ ℓ e ∧ Crv b κ P r' U F Λ ψ ∧ Globq b U F ∧ LCt b ε U F Λ ∧ ∃ m > 0, ∀ ω, InCls (y ω) m (F ω.1) := by
  obtain ⟨b', hb, E, U, F, R, n₀, C₀, r₀, W, G⟩ := exists_wd b
  obtain ⟨C, e, H⟩ := W.hy1
  obtain ⟨κ₀, P, ψ, K⟩ := W.crv
  exact ⟨n₀, C, _, r₀, κ₀, P, E.r, U, _, F, _, _, _, _, H.mono hb, K.mono hb, G.mono hb, W.lct.mono hb, _, inv_pos.2 E.hA, fun ω => W.src (ω.up hb)⟩

/-- **The scaling factor is the unstable eigenvalue of one renormalization**: `exists_eig` with `n₀ = 1`. For each word `v ≠ []` with the fixed point `x`, one number `ζ` is the limit of the ratios of the distances from `x` in the parameter plane, and the unstable eigenvalue of the renormalization of period `wordPeriod v` at its fixed point. -/
theorem exists_eig_one {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧
    (∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 ζ)) ∧
    ∃ (U : Set ℂ) (F : Tan U) (ℓ : Tan U →L[ℂ] ℂ) (e : Tan U) (C r : ℝ), Eig ((𝕋).wordPeriod v) x ζ U F ℓ e 1 C r := by
  have hb : ∀ i ∈ v, (𝕋).period i ≤ (v.map (𝕋).period).sum := fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hi)
  obtain ⟨n₀, C, ε, r, κ, P, r', U, y, F, Λ, ℓ, e, ψ, H, -, G, -, m, hm, hs⟩ := exists_hy1 (v.map (𝕋).period).sum
  set ω : Seqz (v.map (𝕋).period).sum := ⟨pz v hv, pz_bd hv hb⟩ with hω
  have := H.slc
  obtain ⟨ζ, h1, h2, C', h3⟩ := H.eig G.glob (fun ω => ⟨m, hm, hs ω⟩) hv (ω := ω) (pz_one hv) (pz_sft hv _)
  obtain rfl : x = y ω := itin_eq (H.it ω) (by rw [show (fun j : ℕ => ω.1 (1 + j)) = pseq v hv from funext (pz_one hv)]; exact itin_fix hv hx)
  exact ⟨ζ, h1, h2, _, _, _, _, C', r, h3⟩

/-- **Feigenbaum's constant is the unstable eigenvalue of period doubling renormalization**: `feigenbaum_eig` for a single renormalization. There are real numbers `0 = c 0 > c 1 > c 2 > …` such that `0` is periodic with the exact period `2 ^ k` under `z ↦ z ^ 2 + c k`. The ratios of the successive distances converge to a number `δ > 1`,
and `δ` is an eigenvalue of the derivative of the renormalization operator of period `2` at a hyperbolic fixed point. -/
theorem feigenbaum_one : ∃ (c : ℕ → ℝ) (δ : ℝ), (c 0 = 0 ∧ StrictAnti c ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧
    Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ)) ∧
    ∃ (x : M) (U : Set ℂ) (F : Tan U) (ℓ : Tan U →L[ℂ] ℂ) (e : Tan U) (C r : ℝ), Eig 2 x δ U F ℓ e 1 C r := by
  obtain ⟨i, hi, hr, hu⟩ := doubling
  have hv := List.cons_ne_nil i []
  obtain ⟨x, hx, -⟩ := exists_fix hv
  obtain ⟨ζ, hζ, hl, H⟩ := exists_eig_one hv hx
  obtain ⟨c, δ, rfl, h⟩ := feig_of hi hr hu hζ (scale_diff hx hζ hl)
  have e : (𝕋).wordPeriod [i] = 2 := by simp [TuningData.wordPeriod, hi]
  rw [e] at H
  exact ⟨c, δ, h, x, H⟩

end MLC.Ar

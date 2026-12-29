module

public import MLC.HyO
public import MLC.HyP

@[expose] public section

/-! # The horseshoe of a single renormalization

* `HypBlk.back_near`, `Crv.cts`: **the unstable curves depend continuously on the point of the horseshoe**;
* `Hy1.ell_cts`: the normalization of the splitting is continuous, so by `HypSet.cont_split` the splitting is;
* `Hy1.shoe`: the maps are those of every horseshoe in the sense of `Shoe`, as germs;
* **`Horseshoe`, `exists_hyp_one`: the final statement**. In one Banach space, near the horseshoe of bounded type, one renormalization is one holomorphic map `f`; the horseshoe is a compact hyperbolic set for `f`, conjugate to the shift; its stable sets are the hybrid classes, and its unstable sets are holomorphic curves, which form a continuous family. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Pieces of backward orbits -/

namespace HypBlk
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] {O : Set E} {f : E → E} {S : X → X} {h : X → E} {ℓ : X → E →L[ℂ] ℂ} {e : X → E} {C : ℝ}

/-- **two orbits that follow the same orbit for `J` steps**: at the end their difference is in the cone of the unstable direction, or its stable part is small -/
lemma back_near {ε L W : ℝ} (hc : Cne f S h ℓ e ε L W) (H : HypBlk O f S h ℓ e C) {J : ℕ} {x : ℕ → X} {g g' : ℕ → E} (hx : ∀ j, S (x (j + 1)) = x j) (hg : ∀ j, f (g (j + 1)) = g j) (hg' : ∀ j, f (g' (j + 1)) = g' j) (h1 : ∀ j ≤ J, g j ∈ ball (h (x j)) ε) (h2 : ∀ j ≤ J, g' j ∈ ball (h (x j)) ε) :
    ‖g' 0 - g 0 - ℓ (x 0) (g' 0 - g 0) • e (x 0)‖ ≤ W * ‖ℓ (x 0) (g' 0 - g 0)‖ ∨ ‖g' 0 - g 0 - ℓ (x 0) (g' 0 - g 0) • e (x 0)‖ ≤ (3 / 4) ^ J * (2 * ε + C * (2 * ε) * C) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (H.ang (x 0)).2.1
  have stp : ∀ j, j + 1 ≤ J → _ := fun j hj => by
    have := (hc _ _ (h1 (j + 1) hj) _ (h2 (j + 1) hj)).2
    rw [hx, hg, hg'] at this
    exact this
  by_cases hcone : ∃ j ≤ J, ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ ≤ W * ‖ℓ (x j) (g' j - g j)‖
  · obtain ⟨j, hjJ, hj⟩ := hcone
    left
    induction j with
    | zero => exact hj
    | succ j ih => exact ih (by omega) ((stp j hjJ).1 hj).2
  · push Not at hcone
    right
    have key : ∀ j ≤ J, ‖g' 0 - g 0 - ℓ (x 0) (g' 0 - g 0) • e (x 0)‖ ≤ (3 / 4 : ℝ) ^ j * ‖g' j - g j - ℓ (x j) (g' j - g j) • e (x j)‖ := fun j => by
      induction j with
      | zero => intro _; rw [pow_zero, one_mul]
      | succ j ih =>
        intro hj
        refine (ih (by omega)).trans ?_
        rw [pow_succ, mul_assoc]
        gcongr
        exact (stp j hj).2 (hcone _ hj).le
    refine (key J le_rfl).trans ?_
    gcongr
    have a1 : ‖g' J - g J‖ ≤ 2 * ε := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right (g' J) (g J) (h (x J)), mem_ball.1 (h1 J le_rfl), mem_ball.1 (h2 J le_rfl)]
    have a2 := ((ℓ (x J)).le_of_opNorm_le (H.ang _).2.1 (g' J - g J)).trans (mul_le_mul_of_nonneg_left a1 hC)
    refine (norm_sub_le _ _).trans (add_le_add a1 ?_)
    rw [norm_smul]
    exact mul_le_mul a2 (H.ang _).2.2 (norm_nonneg _) ((norm_nonneg _).trans a2)

end HypBlk

/-! ## 2. Continuity in the sequence -/

variable {b : ℕ}

section
variable {n₀ : ℕ} {C ε r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : Seqz b → M} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ} {ℓ : ∀ ω : Seqz b, Tan (U ω.1) →L[ℂ] ℂ} {e : ∀ ω : Seqz b, Tan (U ω.1)} {κ P r' : ℝ} {ψ : ∀ _ω τ : Seqz b, ℕ → ℂ → Tan (U τ.1)}

/-- the functions `Λ` in the Banach space -/
def Lmb (Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ) (ω : Seqz b) (g : Sp b U) : ℂ := Λ ω (g (slot U ω))

/-- joint continuity in the Banach space -/
lemma LCt.tend [Slc b U] (H : LCt b ε U F Λ) {ω : Seqz b} {g : Sp b U} (hg : g ∈ ball (jn b F ω) ε) : Tendsto (fun p : Seqz b × Sp b U => Lmb Λ p.1 p.2) (𝓝 (ω, g)) (𝓝 (Lmb Λ ω g)) := by
  refine tendsto_of_seq_tendsto fun p hp => ?_
  have hp1 : Tendsto (fun k => (p k).1) atTop (𝓝 ω) := (continuous_fst.tendsto _).comp hp
  have hp2 : Tendsto (fun k => (p k).2) atTop (𝓝 g) := (continuous_snd.tendsto _).comp hp
  obtain ⟨m, hm⟩ := slot_loc (b := b) (U := U)
  have hgk : (g (slot U ω) : Tan (U ω.1)) ∈ ball (F ω.1) ε := by
    have h4 := slot_le ω (g - jn b F ω)
    rw [Pi.sub_apply, jn_same] at h4
    exact mem_ball_iff_norm.2 (h4.trans_lt (mem_ball_iff_norm.1 hg))
  refine H ω (fun k => (p k).1) hp1 (fun k => (p k).2 (slot U (p k).1)) (g (slot U ω)) hgk fun η hη => ?_
  filter_upwards [hp1.eventually (ω.win m), hp2.eventually (ball_mem_nhds g hη)] with k k1 k2 z hz
  have e1 : ∀ i j : Sl b U, i = j → ∀ a : Sp b U, fn (a i) z = fn (a j) z := by rintro _ _ rfl _; rfl
  have e2 : fn ((p k).2 (slot U (p k).1) : Tan (U (p k).1.1)) z = fn ((p k).2 (slot U ω) : Tan (U ω.1)) z := e1 _ _ (hm _ _ k1) _
  refine (le_of_eq (congrArg (fun a => ‖a - fn (g (slot U ω) : Tan (U ω.1)) z‖) e2)).trans ?_
  have h5 := slot_le ω ((p k).2 - g)
  rw [Pi.sub_apply] at h5
  exact (fn_sub_le _ _ hz).trans (h5.trans (mem_ball_iff_norm.1 k2).le)

/-- the difference of two heights near the horseshoe, up to a small multiple of the distance -/
lemma Hy1.lin [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) {σ : ℝ} (hσ : 0 < σ) (hσ' : 2 * σ ≤ ε) (ω : Seqz b) {g g' : Sp b U} (hg : g ∈ ball (jn b F ω) σ) (hg' : g' ∈ ball (jn b F ω) σ) :
    ‖Lmb Λ ω g' - Lmb Λ ω g - Lin ℓ ω (g' - g)‖ ≤ 16 * C / ε ^ 2 * σ * ‖g' - g‖ := by
  obtain ⟨-, hC, hε, -, -⟩ := H.pos
  obtain ⟨a1, a2, a3, a4⟩ := H.an ω
  have hs : ∀ {g : Sp b U}, g ∈ ball (jn b F ω) σ → (g (slot U ω) : Tan (U ω.1)) ∈ ball (F ω.1) σ := fun {g} hg => by
    have h4 := slot_le ω (g - jn b F ω)
    rw [Pi.sub_apply, jn_same] at h4
    exact mem_ball_iff_norm.2 (h4.trans_lt (mem_ball_iff_norm.1 hg))
  have h1 := (lin_near hε hC.le a1 (fun z hz => by rw [a2, sub_zero]; exact a4 z hz) hσ hσ').2 _ (hs hg) _ (hs hg')
  rw [a3.fderiv] at h1
  refine h1.trans ?_
  gcongr
  have h5 := slot_le ω (g' - g)
  rwa [Pi.sub_apply] at h5

/-- **the linear functions of the splitting depend continuously on `ω`, on each vector** -/
lemma Hy1.ell_cts [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (hL : LCt b ε U F Λ) (ω : Seqz b) (v : Sp b U) : Tendsto (fun ω' => Lin ℓ ω' v) (𝓝 ω) (𝓝 (Lin ℓ ω v)) := by
  obtain ⟨-, hC, hε, -, -⟩ := H.pos
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set A := ‖v‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  set Q := 16 * C / ε ^ 2 * A * A with hQ
  have hQ0 : 0 < Q := by positivity
  set t := min (ε / (2 * A)) (η / (4 * Q)) with ht
  have ht0 : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : 2 * (t * A) ≤ ε := by
    calc 2 * (t * A) ≤ 2 * (ε / (2 * A) * A) := by gcongr; exact min_le_left _ _
      _ = ε := by field_simp
  have ht2 : Q * t ≤ η / 4 := by
    calc Q * t ≤ Q * (η / (4 * Q)) := by gcongr; exact min_le_right _ _
      _ = η / 4 := by field_simp
  have htA : 0 < t * A := by positivity
  have hnt : ‖(t : ℂ) • v‖ < t * A := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht0.le]; gcongr; rw [hA]; linarith
  have hmem : ∀ ω' : Seqz b, jn b F ω' + (t : ℂ) • v ∈ ball (jn b F ω') (t * A) := fun ω' => by rw [mem_ball_iff_norm, add_sub_cancel_left]; exact hnt
  have hz : ∀ ω' : Seqz b, Lmb Λ ω' (jn b F ω') = 0 := fun ω' => by rw [Lmb, jn_same]; exact (H.an ω').2.1
  -- the linear part, from the values at one point
  have key : ∀ ω' : Seqz b, ‖Lmb Λ ω' (jn b F ω' + (t : ℂ) • v) - t * Lin ℓ ω' v‖ ≤ t * (η / 4) := fun ω' => by
    have h1 := H.lin htA ht1 ω' (mem_ball_self htA) (hmem ω')
    rw [hz, sub_zero, add_sub_cancel_left, map_smul, smul_eq_mul] at h1
    refine h1.trans ?_
    calc 16 * C / ε ^ 2 * (t * A) * ‖(t : ℂ) • v‖ ≤ 16 * C / ε ^ 2 * (t * A) * (t * A) := by gcongr
      _ = t * (Q * t) := by rw [hQ]; ring
      _ ≤ t * (η / 4) := by gcongr
  have h2 : Tendsto (fun ω' => Lmb Λ ω' (jn b F ω' + (t : ℂ) • v)) (𝓝 ω) (𝓝 (Lmb Λ ω (jn b F ω + (t : ℂ) • v))) := by
    have h3 : Tendsto (fun ω' : Seqz b => (ω', jn b F ω' + (t : ℂ) • v)) (𝓝 ω) (𝓝 (ω, jn b F ω + (t : ℂ) • v)) := tendsto_id.prodMk_nhds ((H.rsy.cont.tendsto ω).add_const _)
    exact (hL.tend (ball_subset_ball (by linarith) (hmem ω))).comp h3
  filter_upwards [h2.eventually (ball_mem_nhds _ (show 0 < t * (η / 4) by positivity))] with ω' h3
  rw [dist_eq_norm] at h3 ⊢
  have h4 : t * ‖Lin ℓ ω' v - Lin ℓ ω v‖ ≤ t * (3 * (η / 4)) := by
    have e1 : (t : ℂ) * (Lin ℓ ω' v - Lin ℓ ω v) = -(Lmb Λ ω' (jn b F ω' + (t : ℂ) • v) - t * Lin ℓ ω' v) + (Lmb Λ ω' (jn b F ω' + (t : ℂ) • v) - Lmb Λ ω (jn b F ω + (t : ℂ) • v)) + (Lmb Λ ω (jn b F ω + (t : ℂ) • v) - t * Lin ℓ ω v) := by ring
    have e2 : t * ‖Lin ℓ ω' v - Lin ℓ ω v‖ = ‖(t : ℂ) * (Lin ℓ ω' v - Lin ℓ ω v)‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    rw [e2, e1]
    refine (norm_add₃_le).trans ?_
    rw [norm_neg]
    linarith [key ω', key ω]
  have := le_of_mul_le_mul_left h4 ht0
  linarith

/-- **the unstable curves depend continuously on the point of the horseshoe** -/
theorem Crv.cts [Slc b U] (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (hL : LCt b ε U F Λ) (K : Crv b κ P r' U F Λ ψ) {f : Sp b U → Sp b U} {O : Set (Sp b U)} {N : ℕ} {C' : ℝ} (HB : HypBlk O f^[N] (Seqz.sft 1)^[N] (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) C') {ε₂ L : ℝ} (h2 : 0 < ε₂)
    (hc : HypBlk.Cne f^[N] (Seqz.sft 1)^[N] (jn b F) (Lin ℓ) (fun ω => Dir (e ω)) ε₂ L 1) : ∃ s > 0, ∀ κ' > 0, κ' ≤ κ → (∀ ω, ∀ t ∈ ball (0 : ℂ) κ', ∀ j : ℕ, f (Bk ψ ω (j + 1) t) = Bk ψ ω j t ∧ Bk ψ ω j t ∈ ball (jn b F (Seqz.sft (-j : ℤ) ω)) s) →
      ContinuousOn (fun p : Seqz b × ℂ => Bk ψ p.1 0 p.2) (univ ×ˢ ball 0 κ') := by
  obtain ⟨-, hC, hε, -, -⟩ := H.pos
  obtain ⟨hκ, hP, hr, hr1⟩ := K.pos
  rcases isEmpty_or_nonempty (Seqz b) with hem | ⟨⟨ω₀⟩⟩
  · exact ⟨1, one_pos, fun _ _ _ _ p => (hem.false p.1).elim⟩
  have hC' : 0 ≤ C' := (norm_nonneg _).trans (HB.ang ω₀).2.1
  set σ := min (ε / 2) (ε ^ 2 / (32 * C * (1 + C'))) with hσ
  have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ1 : 2 * σ ≤ ε := by linarith [min_le_left (ε / 2) (ε ^ 2 / (32 * C * (1 + C')))]
  have hσ2 : (1 + C') * (16 * C / ε ^ 2 * σ) ≤ 1 / 2 := by
    calc (1 + C') * (16 * C / ε ^ 2 * σ) ≤ (1 + C') * (16 * C / ε ^ 2 * (ε ^ 2 / (32 * C * (1 + C')))) := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp; norm_num
  set s := min (ε₂ / 2) (σ / 2) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hsε : 2 * s ≤ ε₂ := by linarith [min_le_left (ε₂ / 2) (σ / 2)]
  have hsσ : 2 * s ≤ σ := by linarith [min_le_right (ε₂ / 2) (σ / 2)]
  refine ⟨s, hs0, fun κ' hκ' hκκ hb => ?_⟩
  have hbz : ∀ ω, ∀ t ∈ ball (0 : ℂ) κ', Bk ψ ω 0 t ∈ ball (jn b F ω) s := fun ω t ht => by
    have := (hb ω t ht 0).2
    rwa [← sft_self ω] at this
  have hlam : ∀ ω, ∀ t ∈ ball (0 : ℂ) κ', Lmb Λ ω (Bk ψ ω 0 t) = t := fun ω t ht => by
    rw [Lmb, bk_zero, dir_same]; exact K.lam ω t (ball_subset_ball hκκ ht)
  have it : ∀ ω, ∀ t ∈ ball (0 : ℂ) κ', ∀ n j, f^[n] (Bk ψ ω (j + n) t) = Bk ψ ω j t := fun ω t ht n => by
    induction n with
    | zero => exact fun j => rfl
    | succ n ih => intro j; rw [iterate_succ_apply, show j + (n + 1) = j + n + 1 by ring, (hb ω t ht _).1, ih]
  -- for a fixed coordinate
  have fixt : ∀ t ∈ ball (0 : ℂ) κ', ∀ ω, Tendsto (fun ω' => Bk ψ ω' 0 t) (𝓝 ω) (𝓝 (Bk ψ ω 0 t)) := fun t ht ω => by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have hlim : Tendsto (fun J : ℕ => (3 / 4 : ℝ) ^ J * (2 * ε₂ + C' * (2 * ε₂) * C')) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_const (2 * ε₂ + C' * (2 * ε₂) * C')
    obtain ⟨J, hJ⟩ := (hlim.eventually_le_const (show 0 < η / 8 by positivity)).exists
    have e1 : ∀ᶠ ω' in 𝓝 ω, ∀ j ∈ Finset.range (J + 1), dist (jn b F (Seqz.sft (-(N * j : ℕ) : ℤ) ω')) (jn b F (Seqz.sft (-(N * j : ℕ) : ℤ) ω)) < s :=
      (Finset.eventually_all _).2 fun j _ => ((H.rsy.cont.comp (Seqz.sft (-(N * j : ℕ) : ℤ)).continuous).tendsto ω).eventually (ball_mem_nhds _ hs0)
    have e2 : Tendsto (fun ω' => Lmb Λ ω' (Bk ψ ω 0 t)) (𝓝 ω) (𝓝 t) := by
      have h3 := (hL.tend (ball_subset_ball (by linarith) (hbz ω t ht))).comp ((continuous_id.prodMk continuous_const).tendsto ω : Tendsto (fun ω' : Seqz b => (ω', Bk ψ ω 0 t)) (𝓝 ω) (𝓝 (ω, Bk ψ ω 0 t)))
      rwa [hlam ω t ht] at h3
    have e4 : ∀ᶠ ω' in 𝓝 ω, dist (jn b F ω') (jn b F ω) < s := (H.rsy.cont.tendsto ω).eventually (ball_mem_nhds _ hs0)
    filter_upwards [e1, e2.eventually (ball_mem_nhds t (show 0 < η / (8 * (1 + C')) by positivity)), e4] with ω' k1 k2 k3
    have m1 : Bk ψ ω 0 t ∈ ball (jn b F ω') σ := by
      have := mem_ball.1 (hbz ω t ht)
      rw [mem_ball]; linarith [dist_triangle_right (Bk ψ ω 0 t) (jn b F ω') (jn b F ω)]
    have m2 : Bk ψ ω' 0 t ∈ ball (jn b F ω') σ := ball_subset_ball (by linarith) (hbz ω' t ht)
    set d := Bk ψ ω' 0 t - Bk ψ ω 0 t with hd
    have hh := H.lin hσ0 hσ1 ω' m1 m2
    rw [hlam ω' t ht, ← hd] at hh
    have a0 : ‖Lin ℓ ω' d‖ ≤ η / (8 * (1 + C')) + 16 * C / ε ^ 2 * σ * ‖d‖ := by
      have e5 : Lin ℓ ω' d = (t - Lmb Λ ω' (Bk ψ ω 0 t)) - (t - Lmb Λ ω' (Bk ψ ω 0 t) - Lin ℓ ω' d) := by ring
      rw [e5]
      refine (norm_sub_le _ _).trans (add_le_add ?_ hh)
      rw [norm_sub_rev]; exact (mem_ball_iff_norm.1 k2).le
    have a1 : ‖d - Lin ℓ ω' d • Dir (e ω')‖ ≤ ‖Lin ℓ ω' d‖ + η / 8 := by
      have h5 := HypBlk.back_near hc HB (J := J) (x := fun j => Seqz.sft (-(N * j : ℕ) : ℤ) ω') (g := fun j => Bk ψ ω (N * j) t) (g' := fun j => Bk ψ ω' (N * j) t)
        (fun j => by rw [Seqz.sft_it, Seqz.sft_sft]; congr 1; push_cast; ring_nf) (fun j => it ω t ht N (N * j)) (fun j => it ω' t ht N (N * j)) (fun j hj => by
          have h6 := mem_ball.1 (hb ω t ht (N * j)).2
          have h7 := k1 j (Finset.mem_range.2 (by omega))
          rw [mem_ball]
          linarith [dist_triangle_right (Bk ψ ω (N * j) t) (jn b F (Seqz.sft (-(N * j : ℕ) : ℤ) ω')) (jn b F (Seqz.sft (-(N * j : ℕ) : ℤ) ω))]) (fun j _ => ball_subset_ball (by linarith) (hb ω' t ht (N * j)).2)
      have h8 : ∀ τ : Seqz b, τ = ω' → (‖d - Lin ℓ τ d • Dir (e τ)‖ ≤ 1 * ‖Lin ℓ τ d‖ ∨ ‖d - Lin ℓ τ d • Dir (e τ)‖ ≤ (3 / 4) ^ J * (2 * ε₂ + C' * (2 * ε₂) * C')) → ‖d - Lin ℓ ω' d • Dir (e ω')‖ ≤ ‖Lin ℓ ω' d‖ + η / 8 := by
        rintro _ rfl (h | h)
        · linarith
        · exact h.trans (hJ.trans (le_add_of_nonneg_left (norm_nonneg _)))
      exact h8 _ (sft_self ω').symm h5
    have a2 : ‖d‖ ≤ (1 + C') * ‖Lin ℓ ω' d‖ + η / 8 := by
      have h5 : ‖Lin ℓ ω' d • (Dir (e ω') : Sp b U)‖ ≤ ‖Lin ℓ ω' d‖ * C' := by rw [norm_smul]; gcongr; exact (HB.ang ω').2.2
      have h6 : d = (d - Lin ℓ ω' d • Dir (e ω')) + Lin ℓ ω' d • Dir (e ω') := by abel
      have h7 := norm_add_le (d - Lin ℓ ω' d • Dir (e ω')) (Lin ℓ ω' d • Dir (e ω'))
      rw [← h6] at h7
      linarith
    have a3 : (1 + C') * ‖Lin ℓ ω' d‖ ≤ η / 8 + 1 / 2 * ‖d‖ := by
      calc (1 + C') * ‖Lin ℓ ω' d‖ ≤ (1 + C') * (η / (8 * (1 + C')) + 16 * C / ε ^ 2 * σ * ‖d‖) := by gcongr
        _ = η / 8 + (1 + C') * (16 * C / ε ^ 2 * σ) * ‖d‖ := by field_simp
        _ ≤ η / 8 + 1 / 2 * ‖d‖ := by gcongr
    rw [dist_eq_norm]
    linarith
  -- the curves are uniformly Lipschitz
  rintro ⟨ω, t⟩ ⟨-, ht⟩
  refine ContinuousAt.continuousWithinAt (Metric.tendsto_nhds.2 fun η hη => ?_)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 isOpen_ball t ht
  have hlip : ∀ ω', ∀ t' ∈ ball t ρ, dist (Bk ψ ω' 0 t') (Bk ψ ω' 0 t) ≤ 2 * (P * κ) / ρ * dist t' t := fun ω' t' ht' => by
    have d1 : DifferentiableOn ℂ (ψ ω' ω' 0) (ball t ρ) := (K.dif ω' ω' 0 (sft_self ω')).mono (hsub.trans (ball_subset_ball hκκ))
    have b1 : ∀ z ∈ ball t ρ, ‖ψ ω' ω' 0 z - F ω'.1‖ ≤ P * κ := fun z hz => by
      have hz' := ball_subset_ball hκκ (hsub hz)
      refine (K.le ω' ω' 0 (sft_self ω') z hz').trans ?_
      rw [pow_zero, mul_one]; gcongr; exact (mem_ball_zero_iff.1 hz').le
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * (P * κ)) d1 (fun z hz => by
      rw [mem_closedBall, dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (F ω'.1)]
      exact (norm_sub_le _ _).trans (by linarith [b1 z hz, b1 t (mem_ball_self hρ)])) ht'
    rw [bk_zero, bk_zero, dist_eq_norm, ← dir_sub, dir_norm, ← dist_eq_norm]
    exact h1
  have e1 := ((continuous_fst.tendsto (ω, t)).eventually ((fixt t ht ω).eventually (ball_mem_nhds _ (half_pos hη))))
  have e2 : ∀ᶠ p : Seqz b × ℂ in 𝓝 (ω, t), p.2 ∈ ball t (min ρ (η * ρ / (4 * (P * κ)))) := (continuous_snd.tendsto (ω, t)).eventually (ball_mem_nhds _ (lt_min hρ (by positivity)))
  filter_upwards [e1, e2] with p p1 p2
  have h3 := hlip p.1 p.2 (ball_subset_ball (min_le_left _ _) p2)
  have h4 : 2 * (P * κ) / ρ * dist p.2 t < η / 2 := by
    calc 2 * (P * κ) / ρ * dist p.2 t < 2 * (P * κ) / ρ * (η * ρ / (4 * (P * κ))) := by gcongr; exact (mem_ball.1 p2).trans_le (min_le_right _ _)
      _ = η / 2 := by field_simp; norm_num
  calc _ ≤ dist (Bk ψ p.1 0 p.2) (Bk ψ p.1 0 t) + dist (Bk ψ p.1 0 t) (Bk ψ ω 0 t) := dist_triangle _ _ _
    _ < η := by linarith [mem_ball.1 p1]

/-- **the maps are those of every horseshoe in the sense of `Shoe`**, as germs at `0` -/
theorem Hy1.shoe (H : Hy1 b n₀ C ε r U y F Λ ℓ e) {m : ℝ} (hm : 0 < m) (hs : ∀ ω : Seqz b, InCls (y ω) m (F ω.1)) {F' : (ℤ → (𝕋).P) → ℂ → ℂ} {U' : (ℤ → (𝕋).P) → Set ℂ} {ν ρ : ℝ} (HS : Shoe b F' U' ν ρ) (ω : Seqz b) : fn (F ω.1) =ᶠ[𝓝 0] F' ω.1 := by
  obtain ⟨o, bd, z0⟩ := H.slc.op _ ω.2
  obtain ⟨r, hr, hr1, h⟩ := HS.rate
  obtain ⟨C, hC, n₁, h⟩ := h m hm
  filter_upwards [o.mem_nhds z0, ball_mem_nhds (0 : ℂ) HS.hρ] with z hz hz'
  have hz' : z ∈ cthickening ρ (Kf (F' ω.1) (U' ω.1)) := thickening_subset_cthickening _ _ (ball_subset_thickening (HS.zero ω.2) ρ hz')
  have key : ∀ n ≥ n₁, ‖fn (F ω.1) z - F' ω.1 z‖ ≤ C * r ^ n := fun n hn => by
    set σ := Seqz.sft (-(n + 1 : ℕ) : ℤ) ω with hσ
    have hω : ω = Seqz.sft (n + 1 : ℕ) σ := by rw [hσ, Seqz.sft_sft, neg_add_cancel, Seqz.sft_zero]
    obtain ⟨X, Y, a1, a2, a3, a4⟩ := hs σ
    obtain ⟨b1, b2⟩ := H.ren (n + 1) (Nat.le_add_left 1 n) σ ω hω
    obtain ⟨oσ, -, zσ⟩ := H.slc.op _ σ.2
    have h1 := ((h (fn (F σ.1)) X Y a1 a2 (y σ) (fun j => σ.1 (1 + j)) a4 (H.it σ) (fun k => σ.2 _) n hn).2 ω.1 ω.2 (fun j => by
      rw [hσ, Seqz.sft_apply]; congr 1; push_cast; ring_nf) z hz').2
    have h2 := rn_eq bd z0 oσ zσ (bq_pos _ _) b1 z (subset_closure hz)
    rw [b2] at h2
    rw [h2]; exact h1
  have hl : Tendsto (fun n : ℕ => C * r ^ n) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul C
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto hl (eventually_atTop.2 ⟨n₁, key⟩)))

end

/-! ## 3. The final statement -/

/-- **The horseshoe of the types of period `≤ b`, in one Banach space**: the product of the slices `Tan (U i)`, that is, of the maps `z² + h(z)` on `U i`, normalized at `0`. A two-sided sequence `ω` of letters of period `≤ b` has the slot `k ω`, the map `F ω` in this slot, the point `h ω` of the space, the parameter `y ω`, the splitting `ℓ ω`, `e ω`, and the unstable curve `Ψ ω`. -/
structure Horseshoe (b : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → Set ℂ) (k : Seqz b → ι) (F : ∀ ω, Tan (U (k ω))) (h : Seqz b → ∀ i, Tan (U i)) (O : Set (∀ i, Tan (U i))) (f : (∀ i, Tan (U i)) → ∀ i, Tan (U i)) (ℓ : Seqz b → (∀ i, Tan (U i)) →L[ℂ] ℂ) (e : Seqz b → ∀ i, Tan (U i)) (y : Seqz b → M)
    (Ψ : Seqz b → ℂ → ∀ i, Tan (U i)) (C r ε δ η κ : ℝ) : Prop where
  dom : ∀ i, IsOpen (U i) ∧ Bornology.IsBounded (U i) ∧ (0 : ℂ) ∈ U i
  complete : CompleteSpace (∀ i, Tan (U i))
  pt : ∀ ω, h ω = Pi.single (k ω) (F ω)
  /-- **the horseshoe is a compact hyperbolic set for `f`**, conjugate to the shift, with one unstable direction `e ω` -/
  hyp : HypSet O f (Seqz.sft 1) h ℓ e C r
  /-- **the splitting is continuous**, in the operator norm and in the norm -/
  cts : Continuous ℓ ∧ Continuous e
  /-- **near the horseshoe `f` is one renormalization**, of the period of the letter `ω 1` -/
  ren : ∀ ω, ∀ᶠ g in 𝓝 (h ω), Dop ((𝕋).period (ω.1 1)) (U (k (Seqz.sft 1 ω))) (g (k ω)) ∧ f g = Pi.single (k (Seqz.sft 1 ω)) (Rop ((𝕋).period (ω.1 1)) (U (k (Seqz.sft 1 ω))) (g (k ω)))
  /-- **at a periodic sequence with the word `v` the unstable multiplier is the scaling factor of `v`**, the limit of the ratios of the distances from `y ω` of the small copies with the words `v … v` -/
  mult : ∀ (v : List (𝕋).P) (hv : v ≠ []) (ω : Seqz b), (∀ j : ℕ, ω.1 (1 + j) = pseq v hv j) → Seqz.sft (v.length : ℕ) ω = ω → ∃ ζ : ℂ, 1 < ‖ζ‖ ∧
      (∀ w ∈ Idx, w ≠ y ω → Tendsto (fun k => (((𝕋).comp v)^[k] w - y ω : ℂ) / (((𝕋).comp v)^[k + 1] w - y ω)) atTop (𝓝 ζ)) ∧ fderiv ℂ f^[v.length] (h ω) (e ω) = ζ • e ω
  /-- the parameter `y ω` has the letters `ω 1, ω 2, …` -/
  itin : ∀ ω, (𝕋).Itin (y ω) fun j => ω.1 (1 + j)
  par : Continuous y
  /-- **the maps are those of every horseshoe in the sense of `Shoe`** -/
  shoe : ∀ (F' : (ℤ → (𝕋).P) → ℂ → ℂ) (U' : (ℤ → (𝕋).P) → Set ℂ) (ν ρ : ℝ), Shoe b F' U' ν ρ → ∀ ω, fn (F ω) =ᶠ[𝓝 0] F' ω.1
  pos : (0 < δ ∧ δ ≤ ε) ∧ 0 < η ∧ 0 < κ
  /-- **the stable sets are the hybrid classes**: a point near `h ω` is in the class of `y ω` if and only if its orbit stays near that of `h ω`, and then the two orbits converge exponentially -/
  stable : ∀ ω, ∀ g ∈ ball (h ω) δ, ∃ X Y, QL (fn (g (k ω))) X Y ∧ X ⊆ U (k ω) ∧
      (Cls (y ω) (fn (g (k ω))) X ↔ ∀ j : ℕ, f^[j] g ∈ ball (h (Seqz.sft j ω)) ε) ∧
      (Cls (y ω) (fn (g (k ω))) X → ∀ j : ℕ, ‖f^[j] g - h (Seqz.sft j ω)‖ ≤ C * r ^ j)
  /-- the unstable curve is holomorphic and injective, with the tangent `e ω` at `h ω`; the backward orbits of its points converge exponentially to that of `h ω` -/
  curve : ∀ ω, DifferentiableOn ℂ (Ψ ω) (ball 0 κ) ∧ InjOn (Ψ ω) (ball 0 κ) ∧ Ψ ω 0 = h ω ∧ HasDerivAt (Ψ ω) (e ω) 0 ∧
      ∀ t ∈ ball (0 : ℂ) κ, ∃ g : ℕ → ∀ i, Tan (U i), g 0 = Ψ ω t ∧ ∀ j : ℕ, f (g (j + 1)) = g j ∧ ‖g j - h (Seqz.sft (-j : ℤ) ω)‖ ≤ C * r ^ j
  /-- **the unstable curves form a continuous family** -/
  curve_cts : ContinuousOn (fun p : Seqz b × ℂ => Ψ p.1 p.2) (univ ×ˢ ball 0 κ)
  /-- **the unstable sets are the curves**: a point near `h ω` has a backward orbit near that of `h ω` if and only if it is on the curve -/
  unstable : ∀ ω, ∀ g ∈ ball (h ω) δ, (∃ g' : ℕ → ∀ i, Tan (U i), g' 0 = g ∧ ∀ j : ℕ, f (g' (j + 1)) = g' j ∧ g' j ∈ ball (h (Seqz.sft (-j : ℤ) ω)) ε) ↔ ∃ t ∈ ball (0 : ℂ) κ, g = Ψ ω t
  /-- an orbit near the horseshoe follows one orbit of it, so it is in one of the classes -/
  shadow : ∀ g, (∀ j : ℕ, ∃ ω, f^[j] g ∈ ball (h ω) η) → ∃ ω, ∀ j : ℕ, f^[j] g ∈ ball (h (Seqz.sft j ω)) δ

/-- **The horseshoe of bounded type is a hyperbolic set of the renormalization operator, for one renormalization, in one Banach space; its stable sets are the hybrid classes, and its unstable sets are holomorphic curves, which depend continuously on the point.** See `Horseshoe` for the statement. -/
theorem exists_hyp_one (b : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (U : ι → Set ℂ) (k : Seqz b → ι) (F : ∀ ω, Tan (U (k ω))) (h : Seqz b → ∀ i, Tan (U i)) (O : Set (∀ i, Tan (U i))) (f : (∀ i, Tan (U i)) → ∀ i, Tan (U i)) (ℓ : Seqz b → (∀ i, Tan (U i)) →L[ℂ] ℂ) (e : Seqz b → ∀ i, Tan (U i)) (y : Seqz b → M)
      (Ψ : Seqz b → ℂ → ∀ i, Tan (U i)) (C r ε δ η κ : ℝ), Horseshoe b U k F h O f ℓ e y Ψ C r ε δ η κ := by
  obtain ⟨n₀, C, ε₀, r₀, κ₀, P, rE, U, y, F, Λ, ℓ, e, ψ, H, K, G, LC, m, hm, hs⟩ := exists_hy1 b
  have slc : Slc b U := H.slc
  obtain ⟨-, hC, hε₀, -, -⟩ := H.pos
  obtain ⟨hκ₀, hP, hrE, hrE1⟩ := K.pos
  obtain ⟨ε₁, h1, hf, hdf, C₁, HS⟩ := H.hyp
  obtain ⟨hC₁, hr₀, hr₀1⟩ := HS.pos
  obtain ⟨ρ, hρ, L, hL, lip⟩ := HS.lip
  obtain ⟨N, HB⟩ := HS.blk
  have HB := HB N le_rfl
  obtain ⟨ε₂', h2', L₂, -, -, hc⟩ := HB.cone (W := 1) le_rfl
  -- the size of the neighborhoods in which the cone argument works
  set ε₂ := min ε₂' (min ρ ε₁) with hε₂
  have h2 : 0 < ε₂ := lt_min h2' (lt_min hρ h1)
  have h2ρ : ε₂ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have h21 : ε₂ ≤ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  have orb := fun {a : ℝ} (ha : 0 < a) (ha' : a ≤ ε₂) => H.orb hf ha (ha'.trans h21) (fun ω => (ball_subset_ball (ha'.trans h2ρ)).trans (lip ω).1) HS.conj hL fun ω g hg => (lip ω).2 _ (mem_ball_self hρ) g (ball_subset_ball (ha'.trans h2ρ) hg)
  obtain ⟨δ₁, hδ₁, C₃, -, o1⟩ := orb h2 le_rfl
  obtain ⟨ε₃, h3, h32, cv⟩ := H.conv HB h2 hδ₁ (hc.mono (min_le_left _ _)) fun ω g hg h0 j => (o1 ω g hg h0 j).1
  obtain ⟨δ₂, hδ₂, C₂, hC₂, o2⟩ := orb h3 h32
  obtain ⟨s, hs0, cts⟩ := K.cts H LC HB h2 (hc.mono (min_le_left _ _))
  obtain ⟨κ, hκ, hκκ, bk'⟩ := K.back hf (lt_min h3 hs0) ((min_le_left _ _).trans (h32.trans h21))
  have bk := fun ω t ht j => (bk' ω t ht j).imp_right fun a => a.imp_left fun a => ball_subset_ball (min_le_left _ _) a
  have cts := cts κ hκ hκκ fun ω t ht j => (bk' ω t ht j).imp_right fun a => ball_subset_ball (min_le_right _ _) a.1
  obtain ⟨δ₃, hδ₃, un⟩ := K.unst H HB hκ hκκ (hc.mono (h32.trans (min_le_left _ _))) fun ω t ht j => ⟨(bk ω t ht j).1, (bk ω t ht j).2.1⟩
  set δ := min (min δ₂ ε₃) (min ε₀ δ₃) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₂ h3) (lt_min hε₀ hδ₃)
  obtain ⟨η, hη, sh⟩ := Seqz.shadow (n := 1) H.rsy.cont H.rsy.injv one_pos HS.conj hρ hL (fun ω g hg => by rw [dist_eq_norm, dist_eq_norm]; exact (lip ω).2 _ (mem_ball_self hρ) g hg) hδ0
  set C' := C₁ + C₂ + P * κ with hC'
  set r := max r₀ rE with hr
  have hr0 : 0 < r := lt_max_of_lt_left hr₀
  have hr1 : r < 1 := max_lt hr₀1 hrE1
  have hPκ : 0 < P * κ := by positivity
  have HS' := HS.mono (C' := C') (r' := r) (by linarith) (le_max_left _ _) hr1
  refine ⟨Sl b U, inferInstance, inferInstance, fun i => i.1, slot U, fun ω => F ω.1, jn b F, Od b F ε₁, Rf b F ε₁, Lin ℓ, fun ω => Dir (e ω), y, fun ω => Bk ψ ω 0, C', r, ε₃, δ, η, κ, {
    dom := sl_op
    complete := sp_complete
    pt := fun ω => rfl
    hyp := HS'
    cts := HS'.cont_split fun ω => by have h4 := H.ell_cts LC ω (Dir (e ω)); rwa [(HS.ang ω).1] at h4
    ren := fun ω => ?_
    mult := fun v hv ω hω hp => ?_
    itin := H.it
    par := itin_cts H.it
    shoe := fun F' U' ν ρ HF ω => H.shoe hm hs HF ω
    pos := ⟨⟨hδ0, (min_le_left _ _).trans (min_le_right _ _)⟩, hη, hκ⟩
    stable := fun ω g hg => ?_
    curve := fun ω => ⟨?_, fun t ht t' ht' ee => ?_, ?_, ?_, fun t ht => ?_⟩
    curve_cts := cts
    unstable := fun ω g hg => ?_
    shadow := fun g hg => ?_ }⟩
  · filter_upwards [ball_mem_nhds (jn b F ω) h1, HS.opn.mem_nhds (HS.mem ω)] with g g1 g2
    obtain ⟨a1, a2⟩ := hf ω _ rfl g g1
    rw [bq_one] at a1 a2
    exact ⟨a2 g2, a1⟩
  · obtain ⟨ζ, z1, z2, z3⟩ := H.scal G.glob (fun ω => ⟨m, hm, hs ω⟩) hv hω hp
    refine ⟨ζ, z1, z2, (hdf v.length (len_pos hv) ω ω hp.symm _).trans ?_⟩
    have z4 := z3 1 le_rfl
    rw [pow_one, pow_one, ← bq_word hv hω] at z4
    exact (congrArg (fun x => (Dir (DR (bq v.length ω.1) (U ω.1) (F ω.1) x) : Sp b U)) (dir_same (e ω))).trans ((congrArg Dir z4).trans (dir_smul ζ (e ω)))
  · have hgk : (g (slot U ω) : Tan (U ω.1)) ∈ ball (F ω.1) ε₀ := by
      have h4 := slot_le ω (g - jn b F ω)
      rw [Pi.sub_apply, jn_same] at h4
      exact mem_ball_iff_norm.2 (h4.trans_lt ((mem_ball_iff_norm.1 hg).trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    obtain ⟨X, Y, a1, a2, a3⟩ := H.cls ω _ hgk
    have hg2 : g ∈ ball (jn b F ω) δ₂ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hg
    refine ⟨X, Y, a1, a2, ⟨fun h j => (o2 ω g hg2 (a3.1 h) j).1, fun h => a3.2 (cv ω g h)⟩, fun h j => (o2 ω g hg2 (a3.1 h) j).2.trans ?_⟩
    gcongr; exacts [by linarith, le_max_left _ _]
  · intro t ht
    have h4 : (Bk ψ ω 0 : ℂ → Sp b U) = fun t => Dir (ψ ω ω 0 t) := funext fun t => bk_zero ω t
    show DifferentiableWithinAt ℂ (Bk ψ ω 0) (ball 0 κ) t
    rw [h4]
    have d1 := (K.dif ω ω 0 (sft_self ω)).differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hκκ ht))
    exact ((ContinuousLinearMap.single ℂ (fun i : Sl b U => Tan i.1) (slot U ω)).differentiableAt.comp t d1).differentiableWithinAt
  · have e1 : (Dir (ψ ω ω 0 t) : Sp b U) = Dir (ψ ω ω 0 t') := (bk_zero ω t).symm.trans (ee.trans (bk_zero ω t'))
    have e2 : ψ ω ω 0 t = ψ ω ω 0 t' := (dir_same _).symm.trans ((congrFun e1 (slot U ω)).trans (dir_same _))
    rw [← K.lam ω t (ball_subset_ball hκκ ht), ← K.lam ω t' (ball_subset_ball hκκ ht'), e2]
  · exact (bk_zero ω 0).trans (congrArg Dir (K.zero (sft_self ω)))
  · exact K.tan H HS hκ (fun ω t ht j => ⟨(bk ω t ht j).1, (bk ω t ht j).2.2⟩) ω
  · refine ⟨fun j => Bk ψ ω j t, rfl, fun j => ⟨(bk ω t ht j).1, (bk ω t ht j).2.2.trans ?_⟩⟩
    calc P * rE ^ j * ‖t‖ ≤ P * r ^ j * κ := by gcongr; exacts [le_max_right _ _, (mem_ball_zero_iff.1 ht).le]
      _ = P * κ * r ^ j := by ring
      _ ≤ C' * r ^ j := by gcongr; linarith
  · exact un ω g (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hg)
  · obtain ⟨ω, hω⟩ := sh g hg
    refine ⟨ω, fun j => ?_⟩
    have := hω j
    rwa [Seqz.sft_iter, one_mul] at this

end MLC.Ar

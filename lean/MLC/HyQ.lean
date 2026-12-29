module

public import MLC.HyM
public import MLC.HyL

@[expose] public section

/-! # The classes and their heights depend continuously on the sequence

* `Core.y_cts`: the parameter with the letters `ω 1, ω 2, …` depends continuously on `ω`;
* **`LCt`: the functions `Λ ω`, whose zero sets are the hybrid classes, depend continuously on `ω` and on the map**; `Wd.lct`: this holds for the slices of the horseshoe. The functions are defined on different slices, so the convergence of the maps is stated with their values. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

instance : FirstCountableTopology (Seqz b) := by
  letI : TopologicalSpace (𝕋).P := ⊥
  haveI : DiscreteTopology (𝕋).P := ⟨rfl⟩
  exact TopologicalSpace.firstCountableTopology_induced (Seqz b) (ℤ → (𝕋).P) Subtype.val

/-- a parameter with given letters depends continuously on the letters -/
lemma itin_cts {y : Seqz b → M} (hy : ∀ ω, (𝕋).Itin (y ω) fun j : ℕ => ω.1 (1 + j)) : Continuous y := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  refine continuous_iff_seqContinuous.2 fun w ω hw => tendsto_of_subseq_tendsto fun ν hν => ?_
  obtain ⟨y₀, -, φ, hφ, hl⟩ := isCompact_univ.tendsto_subseq fun k => mem_univ (y (w (ν k)))
  have h1 := itin_lim (l := fun k (j : ℕ) => (w (ν (φ k))).1 (1 + j)) (l₀ := fun j : ℕ => ω.1 (1 + j)) (.of_forall fun k => hy (w (ν (φ k)))) (fun j => (hν.comp hφ.tendsto_atTop).eventually (Seqz.tend.1 hw (1 + j))) hl
  have h2 : y ω = y₀ := itin_eq h1 (hy ω)
  exact ⟨φ, by rw [h2]; exact hl⟩

lemma Core.y_cts (E : Core b) : Continuous fun ω : Seqz b => E.y ω.1 0 := itin_cts E.itin

/-- **the functions `Λ ω` on the balls of radius `ε` around `F ω` depend continuously on `ω` and on the map** -/
def LCt (b : ℕ) (ε : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) (Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ) : Prop :=
  ∀ (ω : Seqz b) (w : ℕ → Seqz b), Tendsto w atTop (𝓝 ω) → ∀ (h : ∀ k, Tan (U (w k).1)) (h' : Tan (U ω.1)), h' ∈ ball (F ω.1) ε →
    (∀ η > 0, ∀ᶠ k in atTop, ∀ z ∈ closure (U ω.1), ‖fn (h k) z - fn h' z‖ ≤ η) → Tendsto (fun k => Λ (w k) (h k)) atTop (𝓝 (Λ ω h'))

lemma LCt.mono {b b' : ℕ} (hb : b ≤ b') {ε : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω : Seqz b', Tan (U ω.1) → ℂ} (H : LCt b' ε U F Λ) : LCt b ε U F fun ω => Λ (ω.up hb) := fun ω w hw h h' hh' hl =>
  H (ω.up hb) (fun k => (w k).up hb) (((Seqz.up_cont hb).tendsto ω).comp hw) h h' hh' hl

/-- a map of the slice `D'`, as a map of the slice `D = D'` -/
lemma dat_cast {D D' : Dat} (h : D' = D) (r' : Tan D'.U) : ∃ r : Tan D.U, (∀ z, fn r z = fn r' z) ∧ ∀ y, D'.Λ y r' = D.Λ y r := by
  subst h; exact ⟨r', fun _ => rfl, fun _ => rfl⟩

/-- **the functions for the classes of the horseshoe are continuous in the sequence** -/
theorem Wd.lct {E : Core b} {U : (ℤ → (𝕋).P) → Set ℂ} {F : ∀ ω, Tan (U ω)} {R : ∀ ω, Tan (U ω) →L[ℂ] Tan (E.V ω)} {n₀ : ℕ} {C r : ℝ} (H : Wd E U F R n₀ C r) :
    LCt b E.A⁻¹ U F fun ω h => E.L ω.1 (R ω.1 h) := fun ω w hw h h' hh' hl => by
  obtain ⟨u, n, W⟩ := E.W ω.2
  have hD : ∀ᶠ k in atTop, E.D (w k).1 = E.D ω.1 := hw.eventually ((ω.win E.w).mono fun ω' h => E.loc _ _ h)
  have hex : ∀ k, ∃ r : Tan (E.D ω.1).U, E.D (w k).1 = E.D ω.1 → (∀ z, fn r z = fn (R (w k).1 (h k)) z) ∧ ∀ y, (E.D (w k).1).Λ y (R (w k).1 (h k)) = (E.D ω.1).Λ y r := fun k => by
    by_cases hk : E.D (w k).1 = E.D ω.1
    · obtain ⟨r, hr⟩ := dat_cast hk (R (w k).1 (h k))
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose r hr using hex
  have hh : R ω.1 h' ∈ ball (E.F ω.1) (E.D ω.1).ρ₀ := by
    rw [mem_ball_iff_norm, ← H.cen ω, ← map_sub]
    exact (H.rle ω _).trans_lt ((mem_ball_iff_norm.1 hh').trans_le (E.rho ω.2))
  have hrl : Tendsto r atTop (𝓝 (R ω.1 h')) := Metric.tendsto_nhds.2 fun η hη => by
    filter_upwards [hD, hl _ (half_pos hη)] with k k1 k2
    rw [dist_eq_norm]
    refine (tan_dist_le (half_pos hη).le fun z hz => ?_).trans_lt (half_lt_self hη)
    have hz' : z ∈ closure (E.V (w k).1) := by show z ∈ closure (E.D (w k).1).U; rw [k1]; exact hz
    rw [(hr k k1).1 z, H.res (w k) (h k) z hz', H.res ω h' z hz]
    exact k2 z (closure_mono (H.sub ω) hz)
  have hy : Tendsto (fun k => E.y (w k).1 0) atTop (𝓝 (E.y ω.1 0)) := (E.y_cts.tendsto ω).comp hw
  have hfr : ∀ k, E.y (w k).1 0 ∈ Idx := fun k => by obtain ⟨u, n, W⟩ := E.W (w k).2; exact .inl W.fr
  have hG := (tendsto_nhdsWithin_iff.2 ⟨hy, .of_forall hfr⟩).eventually W.gr.graph
  refine (Graph.jc W.gr W.uo W.qu W.tc W.tq hy hG W.gr_y hrl hh).congr' ?_
  filter_upwards [hD] with k k1 using ((hr k k1).2 _).symm

end MLC.Ar

module

public import MLC.ArA

@[expose] public section

/-! # The area of the boundary of `M`, II: infinitely renormalizable parameters with size estimates

* `rootBd`: [Jaswal, (3.2)] for satellite words: the root of a satellite of `T.main w` is within `C s` of the center of `T.main w`, `s` its conformal radius;
* `prim_adm`: [Jaswal, Proposition 5.2], infinitely many primitive levels; the disks are in the interior of `M`, that is, in hyperbolic components;
* `sat_adm`: [Jaswal, Proposition 5.3(a)], all levels satellite and arbitrarily late weak records of size at least `p₀`. -/

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.Wr MLC.Bd MLC.Fib MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.Lit
open MLC.Tn (Sys TT KK)

variable {T : TuningData}

/-! ## 1. The disk in the component -/

lemma unif_deriv {ψ : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a) : 0 < ‖deriv ψ 0‖ :=
  norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball h.diff h.inj (mem_ball_self one_pos))

/-- the disk of radius `s / 4` about the center is in the interior of `M` -/
lemma unif_int {ψ : ℂ → ℂ} {H : Set ℂ} {a : ℂ} (h : Unif ψ H a) (hM : H ⊆ M) : ball a (‖deriv ψ 0‖ / 4) ⊆ interior M := by
  refine interior_maximal ?_ isOpen_ball
  have := Cusp.quarter h.diff h.inj
  rw [h.zero, h.image] at this
  exact this.trans hM

/-- **levels whose distance from `c` is at most proportional to their conformal radius**: disks in the interior of `M` -/
theorem adm_levels (F : TuningFacts T) {l : ℕ → T.P} {c : ℂ} {ψ : ℕ → ℂ → ℂ} (hψ : ∀ n, Unif (ψ n) (T.main (T.pre l n)) (T.center (T.pre l n))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∃ᶠ n in atTop, ‖c - T.center (T.pre l n)‖ ≤ C * ‖deriv (ψ n) 0‖) : ∃ κ > 0, Adm κ (interior M)ᶜ c := by
  have h1 : Tendsto (fun n => ‖deriv (ψ n) 0‖ / 4) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_level_radius F l hψ).div_const 4, Eventually.of_forall fun n => div_pos (unif_deriv (hψ n)) four_pos⟩
  exact ⟨_, by positivity, Adm.of_near (C := 4 * C) (by positivity) h1 (h.mono fun n hn => ⟨hn.trans (by linarith), disjoint_compl_right_iff_subset.2 (unif_int (hψ n) (T.main_subset_M _))⟩)⟩

lemma pre_snoc (l : ℕ → T.P) (n : ℕ) : T.pre l (n + 1) = T.pre l n ++ [l n] := by rw [T.pre_add]; simp [TuningData.pre]

/-! ## 2. Infinitely many primitive levels -/

theorem prim_adm (O : Out₀ T) {l : ℕ → T.P} {c : M} (hc : T.Itin c l) (hp : ∃ᶠ n in atTop, ¬ T.satellite (l n)) : ∃ κ > 0, Adm κ (interior M)ᶜ c := by
  choose ψ hψ using fun n => O.tuning.unif (T.pre l n)
  obtain ⟨C, hC⟩ := O.primitive
  refine adm_levels O.tuning hψ (abs_nonneg C) ((tendsto_add_atTop_nat 1).frequently (hp.mono fun n hn => ?_))
  have h1 := hψ (n + 1)
  have h2 := hc (n + 1)
  rw [pre_snoc] at h1 h2 ⊢
  exact (hC _ _ hn _ h1 _ h2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))

/-! ## 3. Satellite levels -/

/-- the root of a satellite of `T.main w` is within `C s` of the center of `T.main w` -/
def RootBd (T : TuningData) (C : ℝ) : Prop := ∀ w, (∀ i ∈ w, T.satellite i) → ∃ ψ, Unif ψ (T.main w) (T.center w) ∧ ∀ i, T.satellite i → ‖T.root (w ++ [i]) - T.center w‖ ≤ C * ‖deriv ψ 0‖

/-- **levels whose distance from `c` is at most proportional to their conformal radius, for satellite nests** -/
theorem sat_lvl (O : Out₀ T) {C₀ : ℝ} (hB : RootBd T C₀) : ∃ p₀ : ℕ, ∀ {l : ℕ → T.P} {c : M}, T.Itin c l → (∀ n, T.satellite (l n)) →
    (∀ m, ∃ n, m ≤ n ∧ p₀ ≤ T.period (l n) ∧ ∀ k < n, T.period (l k) ≤ T.period (l n)) →
    ∃ (ψ : ℕ → ℂ → ℂ) (C : ℝ), (∀ n, Unif (ψ n) (T.main (T.pre l n)) (T.center (T.pre l n))) ∧ 0 ≤ C ∧ ∃ᶠ n in atTop, ‖(c : ℂ) - T.center (T.pre l n)‖ ≤ C * ‖deriv (ψ n) 0‖ := by
  obtain ⟨rot, θ, C, p₀, h0, h1, hrec⟩ := O.record
  refine ⟨p₀, fun {l c} hc hs hu => ?_⟩
  choose ψ hψ hr using fun n => hB (T.pre l n) fun i hi => by
    simp only [TuningData.pre, List.mem_map] at hi
    obtain ⟨k, -, rfl⟩ := hi; exact hs k
  refine ⟨ψ, 1 + |C| + |C₀|, hψ, by positivity, frequently_atTop.2 fun m => ?_⟩
  obtain ⟨n, hn, hp, hmax⟩ := hu (max m 1)
  refine ⟨n, (le_max_left _ _).trans hn, ?_⟩
  obtain ⟨ha, hb⟩ := hrec l hs n ((le_max_right _ _).trans hn) hp hmax (ψ n) (hψ n)
  have hroot := hr n (l n) (hs n)
  have hcn := hc (n + 1)
  rw [pre_snoc] at ha hb hcn
  set s := ‖deriv (ψ n) 0‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hp1 : (1 : ℝ) ≤ T.period (l n) := by exact_mod_cast (one_le_two.trans (T.two_le_period (l n)))
  have hCs : 0 ≤ |C| * s := by positivity
  have key : ‖(c : ℂ) - T.root (T.pre l n ++ [l n])‖ ≤ (1 + |C|) * s := by
    by_cases hcase : (T.period (l (n - 1)) : ℝ) < (T.period (l n) : ℝ) ^ θ ∨ (T.period (l n) : ℝ) ^ (-θ) < |rot (l n)|
    · have hle : (T.period (l n) : ℝ) ^ (-(1 / 5) : ℝ) * s ≤ s :=
        mul_le_of_le_one_left hs0 (Real.rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num))
      linarith [ha hcase _ hcn]
    · push Not at hcase
      refine (hb hcase _ hcn _ (⟨_, rfl⟩ : T.comp (T.pre l n ++ [l n]) ⟨1 / 4, quarter_mem_M⟩ ∈ T.copy (T.pre l n ++ [l n]))).trans ?_
      have hfl : (1 : ℝ) ≤ ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by
        exact_mod_cast Nat.le_floor (by simpa using Real.one_le_rpow hp1 (by linarith))
      calc C * s / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊
          ≤ |C| * s / ⌊(T.period (l n) : ℝ) ^ (θ / 2)⌋₊ := by gcongr; exact le_abs_self C
        _ ≤ |C| * s := div_le_self hCs hfl
        _ ≤ (1 + |C|) * s := by linarith
  calc ‖(c : ℂ) - T.center (T.pre l n)‖ ≤ ‖(c : ℂ) - T.root (T.pre l n ++ [l n])‖ + ‖T.root (T.pre l n ++ [l n]) - T.center (T.pre l n)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (1 + |C|) * s + |C₀| * s := add_le_add key (hroot.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) hs0))
    _ = _ := by ring

theorem sat_adm (O : Out₀ T) {C₀ : ℝ} (hB : RootBd T C₀) : ∃ p₀ : ℕ, ∀ {l : ℕ → T.P} {c : M}, T.Itin c l → (∀ n, T.satellite (l n)) →
    (∀ m, ∃ n, m ≤ n ∧ p₀ ≤ T.period (l n) ∧ ∀ k < n, T.period (l k) ≤ T.period (l n)) → ∃ κ > 0, Adm κ (interior M)ᶜ c := by
  obtain ⟨p₀, h⟩ := sat_lvl O hB
  refine ⟨p₀, fun {l c} hc hs hu => ?_⟩
  obtain ⟨ψ, C, hψ, hC, hf⟩ := h hc hs hu
  exact adm_levels O.tuning hψ hC hf

end MLC.Ar

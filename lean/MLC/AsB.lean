module

public import MLC.AsA

@[expose] public section

/-! # Nested pieces that lose area at each level

`tree_null`: each `c ∈ X` has open pieces `R 0 c ⊇ R 1 c ⊇ …`; pieces of one level are equal or disjoint. In `R j c` the pieces of level `j + 1` of the points of `X` have together at most the area `|R j c| / t j c`, where `1 ≤ t j c` depends only on the piece.
If `∏ t j c = ∞` for all `c ∈ X`, then `X` has area zero. `X` need not be measurable.

`gain`: from `|I| ≤ a |R ∖ I|` to `(1 + 1/a) |I| ≤ |R|`; `prod_top`: from a divergent sum to a divergent product. -/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace MLC.Yoc

/-- pieces of the points of `X` -/
structure Tree (X : Set ℂ) (R : ℕ → ℂ → Set ℂ) (t : ℕ → ℂ → ℝ≥0∞) : Prop where
  opn : ∀ j, ∀ c ∈ X, IsOpen (R j c)
  mem : ∀ j, ∀ c ∈ X, c ∈ R j c
  anti : ∀ j, ∀ c ∈ X, R (j + 1) c ⊆ R j c
  eq : ∀ j, ∀ c ∈ X, ∀ c' ∈ X, (R j c ∩ R j c').Nonempty → R j c = R j c'
  one : ∀ j, ∀ c ∈ X, 1 ≤ t j c
  wt : ∀ j, ∀ c ∈ X, ∀ c' ∈ X, R j c = R j c' → t j c = t j c'
  loss : ∀ j, ∀ c ∈ X, t j c * volume (⋃ c' ∈ X ∩ R j c, R (j + 1) c') ≤ volume (R j c)

namespace Tree
variable {X : Set ℂ} {R : ℕ → ℂ → Set ℂ} {t : ℕ → ℂ → ℝ≥0∞} (T : Tree X R t)
include T

/-- the weight of a piece -/
lemma prod_eq (j : ℕ) {c c' : ℂ} (hc : c ∈ X) (hc' : c' ∈ X) (h : R j c = R j c') : ∏ i ∈ Finset.range j, t i c = ∏ i ∈ Finset.range j, t i c' := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : R j c = R j c' := T.eq j c hc c' hc' ⟨c, T.mem j c hc, T.anti j c' hc' (h ▸ T.mem (j + 1) c hc)⟩
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih h1, T.wt j c hc c' hc' h1]

/-- the weight as a function on the plane -/
lemma fn (j : ℕ) : ∃ q : ℂ → ℝ≥0∞, Measurable q ∧ (∀ c ∈ X, ∀ z ∈ R j c, q z = ∏ i ∈ Finset.range j, t i c) ∧ ∀ z, (∀ c ∈ X, z ∉ R j c) → q z = 0 := by
  classical
  refine ⟨fun z => ⨆ c ∈ X, (R j c).indicator (fun _ => ∏ i ∈ Finset.range j, t i c) z, ?_, fun c hc z hz => ?_, fun z hz => ?_⟩
  · refine LowerSemicontinuous.measurable ?_
    exact lowerSemicontinuous_iSup fun c => lowerSemicontinuous_iSup fun hc => (T.opn j c hc).lowerSemicontinuous_indicator zero_le
  · refine le_antisymm (iSup₂_le fun c' hc' => ?_) (le_iSup₂_of_le c hc (by rw [indicator_of_mem hz]))
    by_cases hz' : z ∈ R j c'
    · rw [indicator_of_mem hz', T.prod_eq j hc' hc (T.eq j c' hc' c hc ⟨z, hz', hz⟩)]
    · rw [indicator_of_notMem hz']; exact zero_le
  · simp only [ENNReal.iSup_eq_zero]
    exact fun c hc => indicator_of_notMem (hz c hc) _

lemma cnt (j : ℕ) : (R j '' X).Countable := by
  refine PairwiseDisjoint.countable_of_isOpen (s := id) (fun A hA B hB hne => ?_) (by rintro _ ⟨c, hc, rfl⟩; exact T.opn j c hc) (by rintro _ ⟨c, hc, rfl⟩; exact ⟨c, T.mem j c hc⟩)
  obtain ⟨c, hc, rfl⟩ := hA; obtain ⟨c', hc', rfl⟩ := hB
  by_contra h
  exact hne (T.eq j c hc c' hc' (not_disjoint_iff_nonempty_inter.1 h))

/-- the integral over the pieces of one level -/
lemma int_eq (j : ℕ) {q : ℂ → ℝ≥0∞} (hq : ∀ z, (∀ c ∈ X, z ∉ R j c) → q z = 0) : ∫⁻ z, q z = ∑' A : R j '' X, ∫⁻ z in A, q z := by
  have hd : (R j '' X).PairwiseDisjoint id := fun A hA B hB hne => by
    obtain ⟨c, hc, rfl⟩ := hA; obtain ⟨c', hc', rfl⟩ := hB
    by_contra h
    exact hne (T.eq j c hc c' hc' (not_disjoint_iff_nonempty_inter.1 h))
  have h1 := lintegral_biUnion (μ := volume) (T.cnt j) (s := id) (by rintro _ ⟨c, hc, rfl⟩; exact (T.opn j c hc).measurableSet) hd q
  rw [show ∑' A : R j '' X, ∫⁻ z in (A : Set ℂ), q z = ∑' A : R j '' X, ∫⁻ z in id (A : Set ℂ), q z from rfl, ← h1]
  refine (setLIntegral_eq_of_support_subset fun z hz => ?_).symm
  by_contra h
  refine hz (hq z fun c hc hzc => h ?_)
  exact mem_biUnion (mem_image_of_mem _ hc) hzc

/-- **the weighted area does not grow** -/
lemma step (j : ℕ) {q q' : ℂ → ℝ≥0∞} (h1 : ∀ c ∈ X, ∀ z ∈ R j c, q z = ∏ i ∈ Finset.range j, t i c) (h2 : ∀ z, (∀ c ∈ X, z ∉ R j c) → q z = 0)
    (h1' : ∀ c ∈ X, ∀ z ∈ R (j + 1) c, q' z = ∏ i ∈ Finset.range (j + 1), t i c) (h2' : ∀ z, (∀ c ∈ X, z ∉ R (j + 1) c) → q' z = 0) : ∫⁻ z, q' z ≤ ∫⁻ z, q z := by
  rw [T.int_eq j h2, T.int_eq j (q := q') fun z hz => h2' z fun c hc h => hz c hc (T.anti j c hc h)]
  refine tsum_le_tsum ?_
  rintro ⟨_, c, hc, rfl⟩
  have hU : IsOpen (⋃ c' ∈ X ∩ R j c, R (j + 1) c') := isOpen_biUnion fun c' hc' => T.opn _ c' hc'.1
  calc ∫⁻ z in R j c, q' z ≤ ∫⁻ z in R j c, (⋃ c' ∈ X ∩ R j c, R (j + 1) c').indicator (fun _ => ∏ i ∈ Finset.range (j + 1), t i c) z := by
        refine setLIntegral_mono' (T.opn j c hc).measurableSet fun z hz => ?_
        by_cases h : ∃ c' ∈ X, z ∈ R (j + 1) c'
        · obtain ⟨c', hc', hz'⟩ := h
          have he : R j c' = R j c := T.eq j c' hc' c hc ⟨z, T.anti j c' hc' hz', hz⟩
          rw [indicator_of_mem (mem_biUnion (show c' ∈ X ∩ R j c from ⟨hc', he ▸ T.mem j c' hc'⟩) hz'), h1' c' hc' z hz', Finset.prod_range_succ, Finset.prod_range_succ, T.prod_eq j hc' hc he, T.wt j c' hc' c hc he]
        · push Not at h; rw [h2' z h]; exact zero_le
    _ ≤ ∫⁻ z, (⋃ c' ∈ X ∩ R j c, R (j + 1) c').indicator (fun _ => ∏ i ∈ Finset.range (j + 1), t i c) z := setLIntegral_le_lintegral _ _
    _ = (∏ i ∈ Finset.range j, t i c) * (t j c * volume (⋃ c' ∈ X ∩ R j c, R (j + 1) c')) := by rw [lintegral_indicator_const hU.measurableSet, Finset.prod_range_succ, mul_assoc]
    _ ≤ (∏ i ∈ Finset.range j, t i c) * volume (R j c) := by gcongr; exact T.loss j c hc
    _ = ∫⁻ z in R j c, q z := by rw [setLIntegral_congr_fun (T.opn j c hc).measurableSet (h1 c hc), setLIntegral_const]

/-- **area zero** -/
theorem null {A : Set ℂ} (hA : Bornology.IsBounded A) (hRA : ∀ c ∈ X, R 0 c ⊆ A) (hdiv : ∀ c ∈ X, ∀ C : ℝ≥0∞, C ≠ ⊤ → ∃ j, C ≤ ∏ i ∈ Finset.range j, t i c) : volume X = 0 := by
  choose q hqm hq1 hq2 using T.fn
  have hE : ∀ j, ∫⁻ z, q j z ≤ volume (closure A) := fun j => by
    induction j with
    | zero =>
      calc ∫⁻ z, q 0 z ≤ ∫⁻ z, (closure A).indicator (fun _ => 1) z := lintegral_mono fun z => by
            by_cases h : ∃ c ∈ X, z ∈ R 0 c
            · obtain ⟨c, hc, hz⟩ := h
              simp only [hq1 0 c hc z hz, Finset.range_zero, Finset.prod_empty, indicator_of_mem (subset_closure (hRA c hc hz)), le_refl]
            · push Not at h; rw [hq2 0 z h]; exact zero_le
        _ = _ := by rw [lintegral_indicator_const isClosed_closure.measurableSet, one_mul]
    | succ j ih => exact (T.step j (hq1 j) (hq2 j) (hq1 (j + 1)) (hq2 (j + 1))).trans ih
  have hfin : volume (closure A) ≠ ⊤ := hA.closure.measure_lt_top.ne
  -- Markov's inequality
  have key : ∀ C : ℝ≥0∞, C ≠ 0 → C ≠ ⊤ → volume X ≤ volume (closure A) / C := fun C h0 hT => by
    have hmono : Monotone fun j => {c | c ∈ X ∧ C ≤ ∏ i ∈ Finset.range j, t i c} := monotone_nat_of_le_succ fun j c hc => ⟨hc.1, hc.2.trans (by
      rw [Finset.prod_range_succ]; exact le_mul_of_one_le_right' (T.one j c hc.1))⟩
    have hX : X ⊆ ⋃ j, {c | c ∈ X ∧ C ≤ ∏ i ∈ Finset.range j, t i c} := fun c hc => by
      obtain ⟨j, hj⟩ := hdiv c hc C hT; exact mem_iUnion.2 ⟨j, hc, hj⟩
    refine (measure_mono hX).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun j => ?_
    calc volume {c | c ∈ X ∧ C ≤ ∏ i ∈ Finset.range j, t i c} ≤ volume {z | C ≤ q j z} := measure_mono fun c hc => by
          rw [mem_ofPred_eq, hq1 j c hc.1 c (T.mem j c hc.1)]; exact hc.2
      _ ≤ (∫⁻ z, q j z) / C := meas_ge_le_lintegral_div (hqm j).aemeasurable h0 hT
      _ ≤ _ := by gcongr; exact hE j
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  refine (key (volume (closure A) / ε + 1) (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top hfin hε', ENNReal.one_ne_top⟩)).trans ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_add, ENNReal.mul_div_cancel hε' ENNReal.coe_ne_top]
  exact le_self_add

end Tree

/-- from the energy estimate to the loss of area -/
lemma gain {I V : Set ℂ} (hI : MeasurableSet I) (hIV : I ⊆ V) {a : ℝ} (ha : 0 < a) (h : volume I ≤ ENNReal.ofReal a * volume (V \ I)) : (1 + ENNReal.ofReal (1 / a)) * volume I ≤ volume V := by
  have h1 : ENNReal.ofReal (1 / a) * volume I ≤ volume (V \ I) := by
    refine (mul_le_mul_right h _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel ha.ne', ENNReal.ofReal_one, one_mul]
  rw [add_mul, one_mul]
  calc _ ≤ volume I + volume (V \ I) := by gcongr
    _ = volume V := by
        have := measure_inter_add_sdiff (μ := volume) V hI
        rwa [inter_eq_self_of_subset_right hIV] at this

/-- a divergent sum gives a divergent product -/
lemma prod_top {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (h : ¬ Summable a) (C : ℝ≥0∞) (hC : C ≠ ⊤) : ∃ j, C ≤ ∏ i ∈ Finset.range j, (1 + ENNReal.ofReal (a i)) := by
  have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha).1 h
  obtain ⟨j, hj⟩ := (h1.eventually_ge_atTop C.toReal).exists
  refine ⟨j, ?_⟩
  have h2 : ∀ j, ENNReal.ofReal (∑ i ∈ Finset.range j, a i) ≤ ∏ i ∈ Finset.range j, (1 + ENNReal.ofReal (a i)) := fun j => by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ha i]
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 : (1 : ℝ≥0∞) ≤ ∏ i ∈ Finset.range j, (1 + ENNReal.ofReal (a i)) := Finset.one_le_prod fun i _ => le_self_add
      rw [Finset.sum_range_succ, Finset.prod_range_succ, mul_add, mul_one]
      exact add_le_add ih (le_mul_of_one_le_left' h3)
  rw [← ENNReal.ofReal_toReal hC]
  exact (ENNReal.ofReal_le_ofReal hj).trans (h2 j)

end MLC.Yoc

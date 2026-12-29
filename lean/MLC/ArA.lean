module

public import MLC.HypB

@[expose] public section

/-! # The area of the boundary of `M`, I: disks of hyperbolic parameters at small scales

[Jaswal, *The Mandelbrot set is locally connected*, Section 5]. `Adm κ S c`: there are arbitrarily small `R > 0` such that `D(c, R)` contains a disk of radius `κ R` that does not meet `S`.

* `adm_null`: if some `κ > 0` (depending on the point) is admissible at each point of `A ⊆ S`, then `A` has area zero (Lebesgue's density theorem);
* `Adm.of_near`: disks `D(a, s)` off `S` with `‖c - a‖ ≤ C s` and `s → 0` give an admissible number. -/

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Ar

/-- `κ` is admissible at `c`, for the set `S` -/
def Adm (κ : ℝ) (S : Set ℂ) (c : ℂ) : Prop := ∃ᶠ R in 𝓝[>] (0 : ℝ), ∃ a, closedBall a (κ * R) ⊆ closedBall c R \ S

/-- a disk of radius `κ R` in `D(c, R)` off `S` takes the part `κ²` of the area -/
lemma ratio_le {κ R : ℝ} {S : Set ℂ} {a c : ℂ} (hκ : 0 < κ) (hR : 0 < R) (h : closedBall a (κ * R) ⊆ closedBall c R \ S) :
    volume (S ∩ closedBall c R) / volume (closedBall c R) ≤ 1 - ENNReal.ofReal (κ ^ 2) := by
  have h0 : volume (closedBall c R) ≠ 0 := (measure_closedBall_pos _ _ hR).ne'
  have ht : volume (closedBall c R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h1 : volume (closedBall a (κ * R)) = ENNReal.ofReal (κ ^ 2) * volume (closedBall c R) := by
    rw [Complex.volume_closedBall, Complex.volume_closedBall, ENNReal.ofReal_mul hκ.le, mul_pow, ENNReal.ofReal_pow hκ.le, mul_assoc]
  have h2 : volume (S ∩ closedBall c R) + volume (closedBall a (κ * R)) ≤ volume (closedBall c R) := by
    have hd : Disjoint (S ∩ closedBall c R) (closedBall a (κ * R)) := disjoint_left.2 fun x hx hx' => (h hx').2 hx.1
    rw [← measure_union hd measurableSet_closedBall]
    exact measure_mono (union_subset inter_subset_right (h.trans sdiff_subset))
  refine ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.mul_div_cancel_right h0 ht (a := ENNReal.ofReal (κ ^ 2)), ← ENNReal.add_div, ← h1]
  exact ENNReal.div_le_of_le_mul (by rwa [one_mul])

/-- **a set with an admissible number at each point has area zero** -/
theorem adm_null {A S : Set ℂ} (hAS : A ⊆ S) (h : ∀ c ∈ A, ∃ κ > 0, Adm κ S c) : volume A = 0 := by
  have h1 := Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℂ) A
  have h2 : ∀ᵐ c ∂volume.restrict A, c ∉ A := by
    filter_upwards [h1] with c hc hcA
    obtain ⟨κ, hκ, hf⟩ := h c hcA
    have h3 : (1 : ENNReal) - ENNReal.ofReal (κ ^ 2) < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨R, ⟨a, ha⟩, h4, h5⟩ := (hf.and_eventually ((hc.eventually (lt_mem_nhds h3)).and self_mem_nhdsWithin)).exists
    exact absurd ((ratio_le hκ h5 (ha.trans (sdiff_subset_sdiff_right hAS))).trans_lt h4) (lt_irrefl _)
  have h3 := ae_iff.1 h2
  simp only [not_not, ofPred_mem_eq] at h3
  rwa [Measure.restrict_apply_self] at h3

lemma Adm.anti {κ : ℝ} {S S' : Set ℂ} {c : ℂ} (h : Adm κ S' c) (hS : S ⊆ S') : Adm κ S c :=
  h.mono fun _ ⟨a, ha⟩ => ⟨a, ha.trans (sdiff_subset_sdiff_right hS)⟩

/-- disks off `S` whose distance from `c` is at most proportional to their radius -/
lemma Adm.of_near {ι : Type*} {l : Filter ι} [l.NeBot] {S : Set ℂ} {c : ℂ} {a : ι → ℂ} {s : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hs : Tendsto s l (𝓝[>] 0))
    (h : ∃ᶠ i in l, ‖c - a i‖ ≤ C * s i ∧ Disjoint (ball (a i) (s i)) S) : Adm (1 / (2 * (C + 1))) S c := by
  have hC1 : 0 < C + 1 := by linarith
  have h1 : Tendsto (fun i => (C + 1) * s i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs).const_mul (C + 1), ?_⟩
    filter_upwards [hs.eventually self_mem_nhdsWithin] with i hi using mul_pos hC1 hi
  refine h1.frequently ((h.and_eventually (hs.eventually self_mem_nhdsWithin)).mono ?_)
  rintro i ⟨⟨h2, h3⟩, h4⟩
  have h4 : 0 < s i := h4
  have e : 1 / (2 * (C + 1)) * ((C + 1) * s i) = s i / 2 := by field_simp
  refine ⟨a i, fun x hx => ?_⟩
  rw [e] at hx
  have h5 : x ∈ ball (a i) (s i) := closedBall_subset_ball (by linarith) hx
  refine ⟨?_, disjoint_left.1 h3 h5⟩
  rw [mem_closedBall_iff_norm]
  calc ‖x - c‖ ≤ ‖x - a i‖ + ‖a i - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ s i + C * s i := by
      rw [norm_sub_rev (a i) c]
      exact add_le_add (mem_ball_iff_norm.1 h5).le h2
    _ = (C + 1) * s i := by ring

end MLC.Ar

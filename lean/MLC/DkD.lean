module

public import MLC.DkA
public import MLC.DkC
public import MLC.HypB

@[expose] public section

/-! # [Jaswal, *The Mandelbrot set is locally connected*, Theorem 1.2], second and third statements

* **`disks_inf`: at every infinitely renormalizable `c` there are `κ > 0` and a sequence `R i → 0` such that `D(c, R i)` contains a disk of radius `κ R i` in a hyperbolic component of `M`**;
* **`disks_bdd`: if the relative periods of `c` are `≤ b`, then for all `0 < R ≤ 1` the disk `D(c, R)` contains a disk of radius `κ R` in a hyperbolic component of `M`, with `κ > 0` that depends on `b` only.**

A hyperbolic component is a component of the set of parameters with an attracting cycle. This set is the interior of `M` (`Hyp.interior_eq`). -/

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg

local notation "𝕋" => MLC.Tn.TT Tn.dht

/-- **at an infinitely renormalizable parameter there are disks of comparable radius in the interior of `M` at arbitrarily small scales** -/
theorem inf_int {c : ℂ} (hc : c ∈ M) (h : (renPeriods c).Infinite) : ∃ κ > 0, Adm κ (interior M)ᶜ c := by
  obtain ⟨l, hl⟩ := (Wr.infRen_of (c := ⟨c, hc⟩) Hyp.out.ren h).exists_itin _
  rcases inf_cases hl with h | ⟨b, h⟩ | ⟨w, x, ⟨x', e, l', h1, h2, h3⟩, hw⟩
  · exact prim_adm Hyp.out hl h
  · exact adm_feig hc h
  · obtain rfl := Subtype.ext e
    exact satU_int (c := ⟨c, hc⟩) w (Subtype.ext hw) h1 h2 h3

/-- a disk in the interior of `M` is in one hyperbolic component -/
lemma ball_comp {a c : ℂ} {t R : ℝ} (ht : 0 < t) (h : closedBall a t ⊆ closedBall c R ∩ interior M) :
    HasAttractingCycle a ∧ closedBall a t ⊆ closedBall c R ∩ connectedComponentIn {c | HasAttractingCycle c} a := by
  have e : interior M = {c | HasAttractingCycle c} := Hyp.interior_eq
  rw [e] at h
  have ha := mem_closedBall_self (x := a) ht.le
  exact ⟨(h ha).2, subset_inter (h.trans inter_subset_left) ((convex_closedBall a t).isPreconnected.subset_connectedComponentIn ha (h.trans inter_subset_right))⟩

theorem disks_inf {c : ℂ} (hc : c ∈ M) (h : (renPeriods c).Infinite) : ∃ κ > 0, ∃ R : ℕ → ℝ, (∀ i, 0 < R i) ∧ Tendsto R atTop (𝓝 0) ∧
    ∀ i, ∃ a, HasAttractingCycle a ∧ closedBall a (κ * R i) ⊆ closedBall c (R i) ∩ connectedComponentIn {c | HasAttractingCycle c} a := by
  obtain ⟨κ, hκ, H⟩ := inf_int hc h
  have h1 : ∀ i : ℕ, ∃ R : ℝ, (∃ a, closedBall a (κ * R) ⊆ closedBall c R \ (interior M)ᶜ) ∧ R ∈ Ioo (0 : ℝ) (1 / ((i : ℝ) + 1)) := fun i =>
    (H.and_eventually (Ioo_mem_nhdsGT (by positivity))).exists
  choose R hR hR' using h1
  refine ⟨κ, hκ, R, fun i => (hR' i).1, squeeze_zero (fun i => (hR' i).1.le) (fun i => (hR' i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat, fun i => ?_⟩
  obtain ⟨a, ha⟩ := hR i
  rw [sdiff_compl] at ha
  exact ⟨a, ball_comp (mul_pos hκ (hR' i).1) ha⟩

theorem disks_bdd (b : ℕ) : ∃ κ > 0, ∀ c ∈ M, TuningData.FeigType (renPeriods c) b → ∀ R : ℝ, 0 < R → R ≤ 1 →
    ∃ a, HasAttractingCycle a ∧ closedBall a (κ * R) ⊆ closedBall c R ∩ connectedComponentIn {c | HasAttractingCycle c} a := by
  obtain ⟨κ, hκ, H⟩ := disk_scale b
  refine ⟨κ, hκ, fun c hc hF R hR hR1 => ?_⟩
  obtain ⟨a, ha⟩ := H c hc ((Ck.feig_iff c b).1 hF) R hR hR1
  exact ⟨a, ball_comp (mul_pos hκ hR) ha⟩

end MLC.Ar

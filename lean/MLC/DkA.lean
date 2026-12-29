module

public import MLC.SnC
public import MLC.SmD
public import MLC.DkB

@[expose] public section

/-! # Disks in hyperbolic components at small scales, I

[Jaswal, *The Mandelbrot set is locally connected*, Theorem 1.2, second statement]: at an infinitely renormalizable `c` there are `κ > 0` and arbitrarily small `R` such that `D(c, R)` contains a disk of radius `κ R` in a hyperbolic component of `M`. In terms of `Adm` (`ArA.lean`): `Adm κ (interior M)ᶜ c`. The interior of `M` consists of the hyperbolic components (`Hyp.interior_eq`), and a disk is connected.

* `prim_int`: infinitely many primitive levels;
* `sat_levels`, `sat_int`: all levels satellite, periods unbounded;
* **`push_int`: tuning maps preserve the property**, for disks around centers. `push_ball`: the largest disk around `τ(a)` in `τ(interior M)` has a point `τ(p)`, `p ∈ ∂M`, on its boundary; so its radius is comparable with the distance from `τ(a)` to `τ(x)`, as `τ` is quasisymmetric near `x` (`tau_qs`). For primitive copies the preprint uses a quasiconformal extension of `τ` here; this covers satellite copies too.
* `satU_int`: satellite levels with unbounded periods after finitely many levels of any kind. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly MLC.Wr MLC.Bd MLC.Fib
open MLC.Tun (q4)

local notation "𝕋" => MLC.Tn.TT Tn.dht

/-! ## 1. Tuning maps and disks -/

lemma ce_inj (v : List (𝕋).P) : InjOn (ce v) M := fun z hz z' hz' h => by
  have h1 := ce_eq v ⟨z, hz⟩
  have h2 := ce_eq v ⟨z', hz'⟩
  exact congrArg Subtype.val ((𝕋).comp_injective v (Subtype.ext (h1.symm.trans (h.trans h2))))

lemma ce_open (v : List (𝕋).P) : IsOpen (ce v '' interior M) := by
  obtain ⟨σ, s1, -⟩ := Fl.exists_inv isOpen_interior (comp_hol v) ((ce_inj v).mono interior_subset)
  exact s1

lemma ce_int (v : List (𝕋).P) : ce v '' interior M ⊆ interior M := by
  refine interior_maximal ?_ (ce_open v)
  rintro _ ⟨z, hz, rfl⟩
  rw [ce_eq v ⟨z, interior_subset hz⟩]; exact Subtype.coe_prop _

/-- **the largest disk around the image of a point of the interior** -/
lemma push_ball (v : List (𝕋).P) {x a : M} (hx : (x : ℂ) ∉ interior M) (ha : (a : ℂ) ∈ interior M) :
    ∃ ρ > 0, ∃ p : M, (p : ℂ) ∈ frontier M ∧ ball ((𝕋).comp v a : ℂ) ρ ⊆ interior M ∧ ‖((𝕋).comp v a - (𝕋).comp v p : ℂ)‖ = ρ ∧ ρ ≤ ‖((𝕋).comp v a - (𝕋).comp v x : ℂ)‖ := by
  set U := ce v '' interior M with hU
  have hUo : IsOpen U := ce_open v
  have hin : ∀ z : M, ((𝕋).comp v z : ℂ) ∈ U → (z : ℂ) ∈ interior M := fun z ⟨z', h1, h2⟩ => by
    rw [← ce_eq v z] at h2
    rwa [← ce_inj v (interior_subset h1) z.2 h2]
  have hxU : ((𝕋).comp v x : ℂ) ∈ Uᶜ := fun h => hx (hin x h)
  have haU : ((𝕋).comp v a : ℂ) ∈ U := ⟨a, ha, ce_eq v a⟩
  obtain ⟨q, hq, hd⟩ := hUo.isClosed_compl.exists_infDist_eq_dist ⟨_, hxU⟩ ((𝕋).comp v a : ℂ)
  have hρ : 0 < dist ((𝕋).comp v a : ℂ) q := dist_pos.2 fun h => hq (h ▸ haU)
  have hball : ball ((𝕋).comp v a : ℂ) (dist ((𝕋).comp v a : ℂ) q) ⊆ U := fun z hz => by
    by_contra h
    have h1 := infDist_le_dist_of_mem (x := ((𝕋).comp v a : ℂ)) (show z ∈ Uᶜ from h)
    rw [hd, dist_comm _ z] at h1
    exact absurd (mem_ball.1 hz) (not_lt.2 h1)
  have hcl : IsClosed (range fun z : M => ((𝕋).comp v z : ℂ)) := by
    have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
    exact (isCompact_range (continuous_subtype_val.comp ((𝕋).continuous_comp v))).isClosed
  have hUr : U ⊆ range fun z : M => ((𝕋).comp v z : ℂ) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, interior_subset hz⟩, (ce_eq v _).symm⟩
  have hqc : q ∈ closure (ball ((𝕋).comp v a : ℂ) (dist ((𝕋).comp v a : ℂ) q)) := by
    rw [closure_ball _ hρ.ne', mem_closedBall, dist_comm]
  obtain ⟨p, rfl⟩ := closure_minimal (hball.trans hUr) hcl hqc
  refine ⟨_, hρ, p, ⟨subset_closure p.2, fun h => hq ⟨p, h, ce_eq v p⟩⟩, hball.trans (ce_int v), (dist_eq_norm _ _).symm, ?_⟩
  rw [← hd, ← dist_eq_norm]
  exact infDist_le_dist_of_mem hxU

/-- **tuning maps take disks around centers, at distances comparable with their radii, to such disks** -/
theorem push_int (w : List (𝕋).P) (i : (𝕋).P) {x : M} (hx4 : x ≠ q4) (hx : (x : ℂ) ∈ frontier M) {a : ℕ → M} {s : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n, ∃ q, 0 < q ∧ (f (a n))^[q] 0 = 0) (hl : Tendsto a atTop (𝓝 x))
    (h : ∃ᶠ n in atTop, 0 < s n ∧ ‖(x - a n : ℂ)‖ ≤ C * s n ∧ ball (a n : ℂ) (s n) ⊆ interior M) : ∃ κ > 0, Adm κ (interior M)ᶜ (pt 𝕋 w i x) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨K, A, hK, hA, N, hN, H⟩ := tau_qs w i hx4 hx
  have hai : ∀ n, (a n : ℂ) ∈ interior M := fun n => by obtain ⟨q, q1, q2⟩ := ha n; exact center_off q1 q2
  choose ρ hρ p hp hb he hle using fun n => push_ball (w ++ [i]) (x := x) (a := a n) hx.2 (hai n)
  have hT : Continuous fun z : M => ((𝕋).comp (w ++ [i]) z : ℂ) := continuous_subtype_val.comp ((𝕋).continuous_comp _)
  have hTa := (hT.tendsto x).comp hl
  have hTn : Tendsto (fun n => ‖((𝕋).comp (w ++ [i]) (a n) - (𝕋).comp (w ++ [i]) x : ℂ)‖) atTop (𝓝 0) := by
    simpa using (hTa.sub_const ((𝕋).comp (w ++ [i]) x : ℂ)).norm
  have hρ0 : Tendsto ρ atTop (𝓝 0) := squeeze_zero (fun n => (hρ n).le) hle hTn
  -- the points on the boundary tend to `x`
  have hpl : Tendsto p atTop (𝓝 x) := by
    have hemb : IsClosedEmbedding fun z : M => ((𝕋).comp (w ++ [i]) z : ℂ) := hT.isClosedEmbedding (Subtype.val_injective.comp ((𝕋).comp_injective _))
    rw [hemb.isInducing.tendsto_nhds_iff]
    have h1 : Tendsto (fun n => ((𝕋).comp (w ++ [i]) (a n) - (𝕋).comp (w ++ [i]) (p n) : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]; exact hρ0.congr fun n => (he n).symm
    have h2 := hTa.sub h1
    rw [sub_zero] at h2
    exact h2.congr fun n => sub_sub_cancel _ _
  have hxN := mem_of_mem_nhds hN
  have hG : 0 ≤ K * Gg A C := mul_nonneg (by linarith) (gg_nonneg hC)
  refine ⟨_, by positivity, Adm.of_near (a := fun n => pt 𝕋 w i (a n)) hG (tendsto_nhdsWithin_iff.2 ⟨hρ0, .of_forall hρ⟩) ((h.and_eventually ((hl.eventually hN).and (hpl.eventually hN))).mono fun n ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨?_, ?_⟩)⟩
  · have hne : a n ≠ p n := fun e => (hp n).2 (e ▸ hai n)
    have h6 : s n ≤ ‖(a n - p n : ℂ)‖ := by
      by_contra! h7
      exact (hp n).2 (h3 (by rw [mem_ball, dist_comm, dist_eq_norm]; exact h7))
    have h8 := H _ h4 _ hxN _ h5 (.inr (ha n)) (.inl hx) (.inl (hp n)) hne
    have h9 : ‖(a n - x : ℂ)‖ / ‖(a n - p n : ℂ)‖ ≤ C := by
      rw [div_le_iff₀ (h1.trans_le h6), norm_sub_rev]
      exact h2.trans (mul_le_mul_of_nonneg_left h6 hC)
    have e : ‖pt 𝕋 w i (a n) - pt 𝕋 w i (p n)‖ = ρ n := he n
    rw [e] at h8
    show ‖pt 𝕋 w i x - pt 𝕋 w i (a n)‖ ≤ _
    rw [norm_sub_rev]
    exact h8.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gg_mono hA (by positivity) h9) (by linarith)) (hρ n).le)
  · exact disjoint_compl_right_iff_subset.2 (hb n)

/-! ## 2. The components of the levels -/

lemma q4_ne {x : M} {l : ℕ → (𝕋).P} (hl : (𝕋).Itin x l) : x ≠ q4 := fun h => by
  have hQ := quarterI Tn.dht
  obtain ⟨d, hd⟩ := hl 1
  exact hQ.quarter_notMem (l 0) d (by have := congrArg Subtype.val (hd.trans h); exact this.trans (by simp [q4]))

/-- **satellite levels with unbounded periods, after finitely many levels of any kind** -/
theorem satU_int {c x : M} {l : ℕ → (𝕋).P} (w : List (𝕋).P) (hw : (𝕋).comp w x = c) (hl : (𝕋).Itin x l) (hs : ∀ n, (𝕋).satellite (l n)) (hu : ∀ b, ∃ n, b < (𝕋).period (l n)) : ∃ κ > 0, Adm κ (interior M)ᶜ c := by
  obtain ⟨C₀, hC₀⟩ := rootBd Tn.dht
  obtain ⟨p₀, h⟩ := sat_lvl Hyp.out hC₀
  obtain ⟨ψ, C, hψ, hC, hf⟩ := h hl hs fun m => by
    obtain ⟨n, a1, a2, a3⟩ := exists_record hu m p₀
    exact ⟨n, a1, a2, fun k hk => (a3 k hk).le⟩
  rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
  · obtain rfl : x = c := hw
    exact adm_levels Hyp.out.tuning hψ hC hf
  rw [List.concat_eq_append] at hw
  have h0 : ∃ q, 0 < q ∧ (f ((⟨0, zero_mem_M⟩ : M) : ℂ))^[q] 0 = 0 := ⟨1, one_pos, by simp [f]⟩
  have hs0 := tendsto_level_radius Hyp.out.tuning l hψ
  have hb := fun {a : ℕ → M} => nest_tendsto (a := a) hl
  obtain ⟨κ, hκ, h1⟩ := push_int w' i (q4_ne hl) (itin_frontier hl) (a := fun n => (𝕋).comp ((𝕋).pre l n) ⟨0, zero_mem_M⟩) (s := fun n => ‖deriv (ψ n) 0‖ / 4) (C := 4 * C) (by positivity)
    (fun n => by obtain ⟨q, q1, q2⟩ := h0; exact comp_center _ q1 q2) (hb fun n => ⟨_, rfl⟩) (hf.mono fun n hn => ⟨div_pos (unif_deriv (hψ n)) four_pos, hn.trans (by linarith), unif_int (hψ n) ((𝕋).main_subset_M _)⟩)
  rw [show pt 𝕋 w' i x = c from congrArg Subtype.val hw] at h1
  exact ⟨κ, hκ, h1⟩

end MLC.Ar

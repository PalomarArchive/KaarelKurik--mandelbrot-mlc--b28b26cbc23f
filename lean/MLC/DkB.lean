module

public import MLC.CpB

@[expose] public section

/-! # Disks in hyperbolic components at the levels of a nest of bounded type

* `nest_tendsto`: the copies of a nest shrink to its parameter;
* **`Wi.disk`: at the levels `n k` of the towers `u k`, there is a disk in the interior of `M` around the copy of one center `w`; the copies of all classes near `y₀`, and the parameter `x (u k)`, are at a distance from its center that is at most proportional to its radius**;
* **`adm_feig`: near a parameter of bounded type there are disks in the interior of `M` of size comparable with the distance from it**; **`feig_null`: these parameters have area zero.** -/

open Set Filter Topology Metric Complex Function MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

/-- **the copies of a nest shrink to its parameter** -/
lemma nest_tendsto {x : M} {l : ℕ → (𝕋).P} (hl : (𝕋).Itin x l) {a : ℕ → M} (ha : ∀ n, a n ∈ (𝕋).copy ((𝕋).pre l n)) : Tendsto a atTop (𝓝 x) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun _ => mem_univ _) fun y _ hy => itin_eq hl fun m => ?_
  have hcl : IsClosed ((𝕋).copy ((𝕋).pre l m)) := (isCompact_range ((𝕋).continuous_comp _)).isClosed
  by_contra h
  obtain ⟨n, h1, h2⟩ := ((hy.frequently (hcl.isOpen_compl.mem_nhds h)).and_eventually (eventually_ge_atTop m)).exists
  exact h1 (pre_le h2 (ha n))

/-- a disk that does not meet `∂M`, around a point of `M`, is in the interior of `M` -/
lemma ball_int {a : ℂ} {t : ℝ} (ht : 0 < t) (ha : a ∈ M) (h : Disjoint (ball a t) (frontier M)) : ball a t ⊆ interior M := by
  have h1 : (ball a t ∩ interior M).Nonempty := ⟨a, mem_ball_self ht, by_contra fun h1 => disjoint_left.1 h (mem_ball_self ht) ⟨subset_closure ha, h1⟩⟩
  have h2 : ball a t ⊆ interior M ∪ (closure M)ᶜ := fun z hz => by
    by_contra h3
    rw [mem_union, not_or, mem_compl_iff, not_not] at h3
    exact disjoint_left.1 h hz ⟨h3.2, h3.1⟩
  exact (convex_ball a t).isPreconnected.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left interior_subset_closure) h2 h1

section
variable (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

theorem Wi.disk : ∃ C > 0, ∃ w : M, ∃ V ∈ 𝓝 y₀, ∀ᶠ k in atTop, ∃ t > 0, ball ((𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) w : ℂ) t ⊆ interior M ∧
    ‖(x (u k) - (𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) w : ℂ)‖ ≤ C * t ∧
    ∀ v ∈ V, v ∈ Idx → ‖((𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) v - (𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) w : ℂ)‖ ≤ C * t := by
  obtain ⟨κ, hκ, ψ, h1⟩ := W.coord
  obtain ⟨w, hw, ⟨q, hq, hq0⟩, h2⟩ := W.center (by positivity : 0 < κ / 4 / 4)
  obtain ⟨ν, hν, h3⟩ := W.att hw hq hq0
  obtain ⟨V, hV, h4⟩ := W.pts (by positivity : 0 < κ / 8) (by linarith : κ / 8 < κ) h1
  have hρ := W.gr.hρ
  set s : ℝ := min (κ / 4) (ν * κ / (4 * ρ₀)) with hs
  have hs0 : 0 < s := lt_min (by positivity) (by positivity)
  have hs1 : s ≤ κ / 4 := min_le_left _ _
  have hs2 : s ≤ ν * κ / (4 * ρ₀) := min_le_right _ _
  refine ⟨24 * κ / s, by positivity, w, V, hV, ?_⟩
  filter_upwards [h1, h2, h3, h4, W.near, W.diff, W.zero] with k k1 k2 k3 k4 k5 k6 k7
  obtain ⟨t₀, ht₀, hz₀, he⟩ := W.key (by positivity : 0 < κ / 4) (by linarith) hw k1 k2 k6 k7
  obtain ⟨p1, p2, p3, p4, p5⟩ := k1
  rw [← he]
  set γ : ℂ → Tan U := fun t => hR (lp (l (u k)) (n k)) U (ψ k t) with hγ
  have ht₀n := mem_closedBall_zero_iff.1 ht₀
  have hb2 : ball t₀ (κ / 2) ⊆ ball 0 κ := ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hbs : ball t₀ s ⊆ ball 0 κ := (ball_subset_ball (by linarith)).trans hb2
  have ht₀κ : t₀ ∈ ball (0 : ℂ) κ := closedBall_subset_ball (by linarith) ht₀
  -- Schwarz's lemma in the slice
  have hγd : DifferentiableOn ℂ γ (ball t₀ (κ / 2)) := fun t ht => ((hR_diff _ U ((p3 (hb2 ht)).2 _ le_rfl).1).comp t ((p1 t (hb2 ht)).differentiableAt (isOpen_ball.mem_nhds (hb2 ht)))).differentiableWithinAt
  have hγm : MapsTo γ (ball t₀ (κ / 2)) (closedBall (γ t₀) ρ₀) := fun t ht => by
    have h4 := k5 _ (p3 (hb2 ht))
    have h5 := k5 _ (p3 ht₀κ)
    rw [mem_closedBall] at h4 h5 ⊢
    linarith [dist_triangle_right (γ t) (γ t₀) h₀]
  have hoff : ∀ t ∈ ball t₀ s, ψ k t ∉ frontier M := fun t ht => by
    have h4 := dist_le_div_mul_dist_of_mapsTo_ball hγd hγm (ball_subset_ball (by linarith) ht)
    refine k3 _ (p3 ht₀κ) _ (p3 (hbs ht)) hz₀ ?_
    rw [dist_eq_norm] at h4
    refine h4.trans ?_
    have h5 : dist t t₀ ≤ ν * κ / (4 * ρ₀) := (mem_ball.1 ht).le.trans hs2
    calc ρ₀ / (κ / 2) * dist t t₀ ≤ ρ₀ / (κ / 2) * (ν * κ / (4 * ρ₀)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = ν / 2 := by field_simp; ring
      _ ≤ ν := by linarith
  -- Koebe
  have hn0 : 0 < ‖deriv (ψ k) t₀‖ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball p1 p2 ht₀κ)
  have g1 := (Two.koebe_disk hs0 (p1.mono hbs) (p2.mono hbs)).1
  have g2 : ∀ t : ℂ, ‖t‖ ≤ κ / 8 → ‖ψ k t - ψ k t₀‖ ≤ 24 * κ / s * (s * ‖deriv (ψ k) t₀‖ / 4) := fun t ht => by
    refine ((Two.koebe_disk (by positivity : 0 < κ / 2) (p1.mono hb2) (p2.mono hb2)).2 (3 / 4) (by norm_num) t (by linarith [norm_sub_le t t₀])).trans (le_of_eq ?_)
    field_simp; ring
  have ht : 0 < s * ‖deriv (ψ k) t₀‖ / 4 := by positivity
  refine ⟨_, ht, ball_int ht (by rw [he]; exact Subtype.coe_prop _) (disjoint_left.2 fun c hc => ?_), ?_, fun v hv hvI => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := g1 hc; exact hoff t ht
  · rw [← p4]; exact g2 0 (by rw [norm_zero]; positivity)
  · obtain ⟨-, t, ht, -, he'⟩ := k4 v hv hvI
    rw [← he']; exact g2 t (mem_closedBall_zero_iff.1 ht)

end

/-- **disks in the interior of `M` near parameters of bounded type** -/
theorem adm_feig {c : ℂ} (hc : c ∈ M) {b : ℕ} (h : Ck.Feig c b) : ∃ κ > 0, Adm κ (interior M)ᶜ c := by
  obtain ⟨l, hl, hb⟩ := feig_itin hc h
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := exists_lv b
  obtain ⟨S, d, T⟩ := H _ l hl hb
  obtain ⟨φ, r, ε, B', δ', θ', τ, y₀, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, hφ, W⟩ := exists_wi hδ hθ (fun _ : Unit => T) (fun _ => ()) tendsto_id
  obtain ⟨C, hC, w, V, -, h1⟩ := W.disk
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  choose t t0 h2 h3 h4 using fun k => hN (k + N) (Nat.le_add_left _ _)
  have h5 : Tendsto (fun k => ‖(c - (𝕋).comp ((𝕋).pre l (φ (k + N) + 1)) w : ℂ)‖) atTop (𝓝 0) := by
    have h6 := (nest_tendsto hl (a := fun n => (𝕋).comp ((𝕋).pre l n) w) fun n => ⟨w, rfl⟩).comp ((tendsto_add_atTop_nat 1).comp (hφ.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
    simpa using (((continuous_subtype_val.tendsto _).comp h6).const_sub c).norm
  have h6 : ∀ k, t k ≤ ‖(c - (𝕋).comp ((𝕋).pre l (φ (k + N) + 1)) w : ℂ)‖ := fun k => by
    by_contra! h7
    exact (itin_frontier hl).2 (h2 k (by rw [mem_ball, dist_eq_norm]; exact h7))
  exact ⟨_, by positivity, Adm.of_near hC.le (tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k => (t0 k).le) h6 h5, .of_forall t0⟩) (Frequently.of_forall fun k => ⟨h3 k, disjoint_compl_right_iff_subset.2 (h2 k)⟩)⟩

/-- **the infinitely renormalizable parameters of bounded type have area zero** -/
theorem feig_null (b : ℕ) : volume {c : ℂ | c ∈ M ∧ Ck.Feig c b} = 0 :=
  adm_null (S := frontier M) (fun c hc => by obtain ⟨l, hl, -⟩ := feig_itin hc.1 hc.2; exact itin_frontier hl) fun c hc => by
    obtain ⟨κ, h1, h2⟩ := adm_feig hc.1 hc.2; exact ⟨κ, h1, h2.anti fun z hz => hz.2⟩

end MLC.Ar

module

public import MLC.SnB

@[expose] public section

/-! # Tuning maps are quasisymmetric, III: uniform constants

`BT b`: the parameters of type `≤ b`.
* `bt_compact`: this set is compact;
* `tau_unif`: **near all these parameters all tuning maps of period `≤ b` are quasisymmetric with the same constants.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.Lg MLC.Ly
open MLC.Tun (q4)

local notation "𝕋" => MLC.Tn.TT Tn.dht

/-- the parameters of type `≤ b` -/
def BT (b : ℕ) : Set M := {x | ∃ l : ℕ → (𝕋).P, (𝕋).Itin x l ∧ ∀ n, (𝕋).period (l n) ≤ b}

theorem bt_compact (b : ℕ) : IsCompact (BT b) := by
  letI : TopologicalSpace (𝕋).P := ⊥
  haveI : DiscreteTopology (𝕋).P := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have h1 : IsCompact (univ.pi fun _ : ℕ => {i : (𝕋).P | (𝕋).period i ≤ b}) := isCompact_univ_pi fun _ => (fin_letters b).isCompact
  have hpre : ∀ n, Continuous fun l : ℕ → (𝕋).P => (𝕋).pre l n := fun n => by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun l => ⟨⋂ k ∈ Finset.range n, {l' | l' k = l k}, isOpen_biInter_finset fun k _ => (isOpen_discrete {l k}).preimage (continuous_apply (A := fun _ => (𝕋).P) k), by simp, fun l' hl' => ?_⟩)
    exact List.map_congr_left fun k hk => mem_iInter₂.1 hl' k (Finset.mem_range.2 (List.mem_range.1 hk))
  have h2 : IsClosed {p : M × (ℕ → (𝕋).P) | (𝕋).Itin p.1 p.2} := by
    simp only [TuningData.Itin, ofPred_forall]
    refine isClosed_iInter fun n => isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    have h3 : ∀ᶠ q : M × (ℕ → (𝕋).P) in 𝓝 p, (𝕋).pre q.2 n = (𝕋).pre p.2 n := ((hpre n).comp continuous_snd).continuousAt.eventually_mem ((isOpen_discrete {(𝕋).pre p.2 n}).mem_nhds rfl)
    have h4 : ∀ᶠ q : M × (ℕ → (𝕋).P) in 𝓝 p, q.1 ∈ ((𝕋).copy ((𝕋).pre p.2 n))ᶜ := continuous_fst.continuousAt.eventually_mem ((copy_closed _).isOpen_compl.mem_nhds hp)
    filter_upwards [h3, h4] with q a1 a2 h
    exact a2 (a1 ▸ h)
  convert ((isCompact_univ.prod h1).inter_right h2).image (continuous_fst (X := M) (Y := ℕ → (𝕋).P)) using 1
  ext x; constructor
  · rintro ⟨l, hx, hl⟩; exact ⟨(x, l), ⟨⟨mem_univ _, fun n _ => hl n⟩, hx⟩, rfl⟩
  · rintro ⟨⟨x, l⟩, ⟨⟨-, hl⟩, hx⟩, rfl⟩; exact ⟨l, hx, fun n => hl n (mem_univ _)⟩

lemma gg_exp {A A' ρ : ℝ} (hA : 1 ≤ A) (h : A ≤ A') (hρ : 0 ≤ ρ) : Gg A ρ ≤ Gg A' ρ := by
  have hA' := hA.trans h
  rcases le_total ρ 1 with h1 | h1
  · rw [gg_small hA hρ h1, gg_small hA' hρ h1]
    exact Real.rpow_le_rpow_of_exponent_ge' hρ h1 (by positivity) (inv_anti₀ (by linarith) h)
  · rw [gg_large hA h1, gg_large hA' h1]; exact Real.rpow_le_rpow_of_exponent_le h1 h

/-- one map of the family, with the constants `K`, `A`, on the set `N` -/
def Qsm (K A : ℝ) (i : (𝕋).P) (N : Set M) : Prop := ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, x ∈ Idx → y ∈ Idx → z ∈ Idx → x ≠ z →
  ‖((𝕋).τ i x - (𝕋).τ i y : ℂ)‖ ≤ K * Gg A (‖(x - y : ℂ)‖ / ‖(x - z : ℂ)‖) * ‖((𝕋).τ i x - (𝕋).τ i z : ℂ)‖

lemma Qsm.mono {K A K' A' : ℝ} {i : (𝕋).P} {N N' : Set M} (h : Qsm K A i N) (hK : 0 ≤ K) (hA : 1 ≤ A) (h1 : K ≤ K') (h2 : A ≤ A') (h3 : N' ⊆ N) : Qsm K' A' i N' := fun x hx y hy z hz ix iy iz hxz => by
  refine (h x (h3 hx) y (h3 hy) z (h3 hz) ix iy iz hxz).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_mul h1 (gg_exp hA h2 (by positivity)) (gg_nonneg (by positivity)) (hK.trans h1)

/-- **near all parameters of type `≤ b` all tuning maps of period `≤ b` are quasisymmetric with the same constants** -/
theorem tau_unif (b : ℕ) : ∃ K A ρ : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ 0 < ρ ∧ ∀ c ∈ BT b, ∀ i, (𝕋).period i ≤ b → Qsm K A i (ball c ρ) := by
  have hQ := quarterI Tn.dht
  have h1 : ∀ c ∈ BT b, ∃ K A : ℝ, 1 ≤ K ∧ 1 ≤ A ∧ ∃ N ∈ 𝓝 c, ∀ i, (𝕋).period i ≤ b → Qsm K A i N := fun c hc => by
    obtain ⟨l, hl, -⟩ := hc
    have hcf := itin_frontier hl
    have hc4 : c ≠ q4 := fun h => by
      obtain ⟨x, hx⟩ := hl 1
      exact ((𝕋).quarter_notMem (l 0) x) (by have := congrArg Subtype.val (hx.trans h); exact this.trans (by simp [q4]))
    choose K A hK hA N hN H using fun i : (𝕋).P => tau_qs [] i hc4 hcf
    set S := (fin_letters b).toFinset
    have hKs : ∀ i, (𝕋).period i ≤ b → K i ≤ ∑ j ∈ S, K j := fun i hi => Finset.single_le_sum (f := K) (fun j _ => by linarith [hK j]) ((fin_letters b).mem_toFinset.2 hi)
    have hAs : ∀ i, (𝕋).period i ≤ b → A i ≤ ∑ j ∈ S, A j := fun i hi => Finset.single_le_sum (f := A) (fun j _ => by linarith [hA j]) ((fin_letters b).mem_toFinset.2 hi)
    have h0 : 0 ≤ ∑ j ∈ S, K j := Finset.sum_nonneg fun j _ => by linarith [hK j]
    have h0' : 0 ≤ ∑ j ∈ S, A j := Finset.sum_nonneg fun j _ => by linarith [hA j]
    refine ⟨1 + ∑ j ∈ S, K j, 1 + ∑ j ∈ S, A j, by linarith, by linarith, ⋂ i ∈ S, N i, (Filter.biInter_finset_mem S).2 fun i _ => hN i, fun i hi => ?_⟩
    have h2 : Qsm (K i) (A i) i (N i) := H i
    exact h2.mono (by linarith [hK i]) (hA i) (by linarith [hKs i hi]) (by linarith [hAs i hi]) (biInter_subset_of_mem ((fin_letters b).mem_toFinset.2 hi))
  choose! K A hK hA N hN H using h1
  have h2 : ∀ c ∈ BT b, ∃ ρ > 0, ball c (2 * ρ) ⊆ N c := fun c hc => by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 (hN c hc)
    exact ⟨ε / 2, half_pos hε, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩
  choose! ρ hρ hρN using h2
  obtain ⟨t, htc⟩ := (bt_compact b).elim_nhds_subcover' (fun c _ => ball c (ρ c)) fun c hc => ball_mem_nhds c (hρ c hc)
  have hKs : ∀ c ∈ t, K c ≤ ∑ j ∈ t, K j := fun c hc => Finset.single_le_sum (f := fun j : BT b => K j) (fun j _ => by linarith [hK j j.2]) hc
  have hAs : ∀ c ∈ t, A c ≤ ∑ j ∈ t, A j := fun c hc => Finset.single_le_sum (f := fun j : BT b => A j) (fun j _ => by linarith [hA j j.2]) hc
  have h0 : 0 ≤ ∑ j ∈ t, K j := Finset.sum_nonneg fun j _ => by linarith [hK j j.2]
  have h0' : 0 ≤ ∑ j ∈ t, A j := Finset.sum_nonneg fun j _ => by linarith [hA j j.2]
  obtain ⟨σ, hσ, hσt⟩ : ∃ σ > 0, ∀ c ∈ t, σ ≤ ρ c := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨t.inf' hne fun c => ρ c, (Finset.lt_inf'_iff _).2 fun c _ => hρ c c.2, fun c hc => Finset.inf'_le _ hc⟩
  refine ⟨1 + ∑ j ∈ t, K j, 1 + ∑ j ∈ t, A j, σ, by linarith, by linarith, hσ, fun c hc i hi => ?_⟩
  obtain ⟨c₀, hc₀, hcc⟩ := mem_iUnion₂.1 (htc hc)
  refine (H c₀ c₀.2 i hi).mono (by linarith [hK c₀ c₀.2]) (hA c₀ c₀.2) (by linarith [hKs c₀ hc₀]) (by linarith [hAs c₀ hc₀]) (subset_trans (fun x hx => ?_) (hρN c₀ c₀.2))
  rw [mem_ball] at hx hcc ⊢
  linarith [dist_triangle x c c₀, hσt c₀ hc₀]

end MLC.Ar

module

public import MLC.UdE
public import MLC.CpK
public import MLC.UcH

@[expose] public section

/-! # Copies of primitive words shrink exponentially, for unbounded periods

* `disk_diam`: the disks of `disk_at` are not larger than a multiple of the copy;
* **`equi`: the tuning maps of primitive copies, in units of the diameter of the copy, are equicontinuous at `∂M`**, uniformly in the copy;
* `big_letters`: for `δ > 0` only finitely many primitive letters have a copy of diameter `≥ δ`;
* `prim_half`, **`prim_geo`: the diameter of the copy `w ++ v` is at most `C r ^ n` times that of the copy `w`, for every word `w` and every primitive word `v` of length `n`**, with absolute `C` and `r < 1`. There is no condition on the
  periods. For bounded periods, satellite letters included, this is `Ar.copy_geo`. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize

local notation "𝕋" => Tn.TT Tn.dht

/-- `equi` near one class -/
lemma equi_at (y : FM) {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 (y : M), ∀ w i, ¬ (𝕋).satellite i → ∀ y' ∈ V, ‖pt 𝕋 w i y' - pt 𝕋 w i y‖ ≤ ε * diam ((𝕋).copy (w ++ [i])) := by
  obtain ⟨b, hb, D, hD, θ, hθ, N8⟩ := new8T
  obtain ⟨L₀, hL₀⟩ := size_base
  set L := max L₀ (2 * (D ^ 2 / b ^ 2) + 1) with hLd
  have hL : 2 * (D ^ 2 / b ^ 2) < L := (lt_add_one _).trans_le (le_max_right _ _)
  obtain ⟨ρ, hρ, r, hr, hV⟩ := One.disk_at hb hD hθ hL (lit8At y) N8 (ne_zero_of_frontier y.2) (hL₀ L (le_max_left _ _)) Fbr.base.riemann
  obtain ⟨x, -, hx2⟩ := Ar.exists_idx y.2
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 Btt.conn_M.isPreconnected
  obtain ⟨κ, hκ, h⟩ := One.part_ge (B := L) hb hD hθ (lit8At y) N8 (ne_zero_of_frontier y.2) hρ (C := univ) isPreconnected_univ (mem_univ _) (mem_univ (x 0)) (hx2 0)
  set N := max 1 (1 / (κ * ε)) with hN
  have hN0 : 0 < N := lt_max_of_lt_left one_pos
  obtain ⟨V, hV1, hV2⟩ := hV N (le_max_left _ _)
  refine ⟨V, hV1, fun w i hi y' hy' => (hV2 w i hi y' hy').trans ?_⟩
  obtain ⟨h1, h2⟩ := hr w i hi
  obtain ⟨m, -, h3⟩ := h w i hi _ h1 h2
  have h4 : ‖pt 𝕋 w i m - pt 𝕋 w i y‖ ≤ diam ((𝕋).copy (w ++ [i])) := by
    rw [← dist_eq_norm]; exact dist_le_diam_of_mem (Ar.copy_bdd _) ⟨m, rfl⟩ ⟨_, rfl⟩
  have h5 : 1 ≤ κ * ε * N := by
    calc (1 : ℝ) = κ * ε * (1 / (κ * ε)) := by field_simp
      _ ≤ κ * ε * N := by gcongr; exact le_max_right _ _
  rw [div_le_iff₀ hN0]
  calc r w i = 1 * r w i := (one_mul _).symm
    _ ≤ κ * ε * N * r w i := by gcongr
    _ = ε * N * (κ * r w i) := by ring
    _ ≤ ε * N * diam ((𝕋).copy (w ++ [i])) := by gcongr; exact h3.trans h4
    _ = _ := by ring

/-- **The tuning maps of primitive copies, in units of the diameter, are equicontinuous at `∂M`**, uniformly in the copy. -/
theorem equi {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w i, ¬ (𝕋).satellite i → ∀ y y' : M, (y : ℂ) ∈ frontier M → dist y' y < δ → ‖pt 𝕋 w i y' - pt 𝕋 w i y‖ ≤ ε * diam ((𝕋).copy (w ++ [i])) := by
  choose V hV h using fun y : FM => equi_at y (half_pos hε)
  choose s hs hsV using fun y : FM => Metric.mem_nhds_iff.1 (hV y)
  obtain ⟨t, ht⟩ := (isCompact_univ (X := FM)).elim_nhds_subcover (fun z => {m : FM | (m : M) ∈ ball (z : M) (s z / 2)}) fun z _ => (continuous_subtype_val.tendsto z).eventually (ball_mem_nhds _ (half_pos (hs z)))
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ z ∈ t, δ ≤ s z / 2 := by
    have : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ z ∈ t, e ≤ s z / 2 := (Filter.eventually_all_finset t).2 fun z _ => nhdsWithin_le_nhds (Iic_mem_nhds (half_pos (hs z)))
    obtain ⟨e, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨e, h2, h1⟩
  refine ⟨δ, hδ, fun w i hi y y' hy hyy => ?_⟩
  obtain ⟨z, hz, hm⟩ := mem_iUnion₂.1 (ht.2 (mem_univ (⟨y, hy⟩ : FM)))
  have hm : dist y (z : M) < s z / 2 := hm
  have h2 := h z w i hi y (hsV z (mem_ball.2 (by linarith [hs z])))
  have h3 := h z w i hi y' (hsV z (mem_ball.2 (by linarith [dist_triangle y' y (z : M), h1 z hz])))
  have h4 := norm_sub_le_norm_sub_add_norm_sub (pt 𝕋 w i y') (pt 𝕋 w i z) (pt 𝕋 w i y)
  rw [norm_sub_rev (pt 𝕋 w i z)] at h4
  linarith

/-- every copy contains a point of `∂M` -/
lemma copy_fr (v : List (𝕋).P) : ∃ u : M, (((𝕋).comp v u : M) : ℂ) ∈ frontier M := by
  rcases eq_or_ne v [] with rfl | hv
  · obtain ⟨i, -, -⟩ := exists_prim_letter Nat.prime_three (by norm_num)
    obtain ⟨x, hx, -⟩ := Mx.exists_feig (b := (𝕋).period i) (fun _ => i) fun _ => le_rfl
    exact ⟨x, Ar.itin_frontier hx⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ i ∈ v, (𝕋).period i ≤ b := ⟨(v.map (𝕋).period).sum, fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hi)⟩
  obtain ⟨l, h1, h2⟩ := Ar.ext_word hv hb
  obtain ⟨x, hx, -⟩ := Mx.exists_feig l h1
  obtain ⟨u, hu⟩ := hx v.length
  rw [h2] at hu
  exact ⟨u, by rw [hu]; exact Ar.itin_frontier hx⟩

/-- **a small copy makes the copy after a primitive letter smaller** -/
lemma small_half : ∃ δ > 0, ∀ (w v : List (𝕋).P) (i : (𝕋).P), ¬ (𝕋).satellite i → diam ((𝕋).copy v) < δ → diam ((𝕋).copy (w ++ [i] ++ v)) ≤ diam ((𝕋).copy (w ++ [i])) / 2 := by
  obtain ⟨δ, hδ, h⟩ := equi (ε := 1 / 4) (by norm_num)
  refine ⟨δ, hδ, fun w v i hi hv => ?_⟩
  obtain ⟨u, hu⟩ := copy_fr v
  have hd := Ar.copy_pos (w ++ [i])
  have h1 : ∀ m : M, dist (((𝕋).comp (w ++ [i] ++ v) m : M) : ℂ) (pt 𝕋 w i ((𝕋).comp v u)) ≤ 1 / 4 * diam ((𝕋).copy (w ++ [i])) := fun m => by
    rw [dist_eq_norm, (𝕋).comp_append]
    exact h w i hi _ _ hu ((dist_le_diam_of_mem (Ar.copy_bdd v) ⟨m, rfl⟩ ⟨u, rfl⟩).trans_lt hv)
  refine diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
  have := dist_triangle_right (((𝕋).comp (w ++ [i] ++ v) m : M) : ℂ) ((𝕋).comp (w ++ [i] ++ v) m' : M) (pt 𝕋 w i ((𝕋).comp v u))
  rw [Subtype.dist_eq]
  linarith [h1 m, h1 m']

/-- **only finitely many primitive letters have a copy that is not small** -/
theorem big_letters {δ : ℝ} (hδ : 0 < δ) : {i : (𝕋).P | ¬ (𝕋).satellite i ∧ δ ≤ diam ((𝕋).copy [i])}.Finite := by
  by_contra hinf
  have hinf : {i : (𝕋).P | ¬ (𝕋).satellite i ∧ δ ≤ diam ((𝕋).copy [i])}.Infinite := hinf
  set j := hinf.natEmbedding with hj
  have O := Ck.out
  choose ψ hψ using fun n => O.tuning.unif [((j n : (𝕋).P))]
  obtain ⟨C, hC⟩ := O.primitive
  have hsub : ∀ i : (𝕋).P, (𝕋).main [i] ⊆ Subtype.val '' range ((𝕋).τ i) := fun i => by
    rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint fun n => (𝕋).main [((j n : (𝕋).P))]) := fun m n hmn => by
    have h1 := (𝕋).disj _ _ (fun h => hmn (j.injective (Subtype.ext h)))
    exact ((disjoint_image_iff Subtype.val_injective).2 h1).mono (hsub _) (hsub _)
  have ht := (tendsto_confRadius hψ hd (fun n => (𝕋).main_subset_M _) volume_M_ne_top).const_mul C
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (show (0 : ℝ) < δ / 2 by positivity)).exists
  obtain ⟨h1, h2⟩ := (j n).2
  have h3 := hC [] _ h1 (ψ n) (by simpa using hψ n)
  simp only [List.nil_append] at h3
  have h4 : diam ((𝕋).copy [((j n : (𝕋).P))]) ≤ 2 * (C * ‖deriv (ψ n) 0‖) := by
    have h0 : 0 ≤ C * ‖deriv (ψ n) 0‖ := (norm_nonneg _).trans (h3 _ ⟨⟨0, zero_mem_M⟩, rfl⟩)
    refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    have := dist_triangle_right (x : ℂ) y ((𝕋).center [((j n : (𝕋).P))])
    rw [dist_eq_norm (x : ℂ) ((𝕋).center _), dist_eq_norm (y : ℂ) ((𝕋).center _)] at this
    rw [Subtype.dist_eq]
    linarith [h3 x hx, h3 y hy]
  linarith

/-- **a definite number of primitive letters makes a copy half as large** -/
theorem prim_half : ∃ m : ℕ, ∀ (w v : List (𝕋).P) (i : (𝕋).P), ¬ (𝕋).satellite i → (∀ j ∈ v, ¬ (𝕋).satellite j) → m ≤ v.length → diam ((𝕋).copy (w ++ [i] ++ v)) ≤ diam ((𝕋).copy (w ++ [i])) / 2 := by
  obtain ⟨δ, hδ, h⟩ := small_half
  obtain ⟨b, hb⟩ : ∃ b, ∀ i ∈ {i : (𝕋).P | ¬ (𝕋).satellite i ∧ δ ≤ diam ((𝕋).copy [i])}, (𝕋).period i ≤ b := by
    obtain ⟨b, hb⟩ := ((big_letters hδ).image (𝕋).period).bddAbove
    exact ⟨b, fun i hi => hb (mem_image_of_mem _ hi)⟩
  obtain ⟨m, hm⟩ := Ar.copy_small b (half_pos hδ)
  refine ⟨m, fun w v i hi hv hvm => ?_⟩
  by_cases hE : ∀ j ∈ v, δ ≤ diam ((𝕋).copy [j])
  · -- all letters have bounded periods
    refine h w v i hi ((diam_le_of_forall_dist_le (half_pos hδ).le fun x hx y hy => ?_).trans_lt (half_lt_self hδ))
    exact (hm v (fun j hj => hb j ⟨hv j hj, hE j hj⟩) hvm x hx y hy).le
  · push Not at hE
    obtain ⟨j, hj, hjd⟩ := hE
    obtain ⟨u, v', rfl⟩ := List.append_of_mem hj
    -- the letter before `j` is primitive
    obtain ⟨w', i', hi', e⟩ : ∃ w' i', ¬ (𝕋).satellite i' ∧ w ++ [i] ++ u = w' ++ [i'] := by
      rcases List.eq_nil_or_concat u with rfl | ⟨u', k, rfl⟩
      · exact ⟨w, i, hi, by simp⟩
      · exact ⟨w ++ [i] ++ u', k, hv k (by simp), by simp⟩
    have h1 := h w' [j] i' hi' hjd
    rw [← e] at h1
    have h2 : diam ((𝕋).copy (w ++ [i] ++ (u ++ j :: v'))) ≤ diam ((𝕋).copy (w ++ [i] ++ u ++ [j])) := by
      have : w ++ [i] ++ (u ++ j :: v') = (w ++ [i] ++ u ++ [j]) ++ v' := by simp
      rw [this]; exact diam_mono ((𝕋).copy_append_subset _ _) (Ar.copy_bdd _)
    have h3 : diam ((𝕋).copy (w ++ [i] ++ u)) ≤ diam ((𝕋).copy (w ++ [i])) := diam_mono ((𝕋).copy_append_subset _ _) (Ar.copy_bdd _)
    linarith

/-- **Copies of primitive words shrink exponentially**, with absolute constants; no condition on the periods. -/
theorem prim_geo : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ w v : List (𝕋).P, (∀ i ∈ v, ¬ (𝕋).satellite i) → diam ((𝕋).copy (w ++ v)) ≤ C * r ^ v.length * diam ((𝕋).copy w) := by
  obtain ⟨m₀, hm₀⟩ := prim_half
  set m := m₀ + 1 with hm
  set r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / m) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hmR : (0 : ℝ) < m := by positivity
  have hrm : r ^ m = 1 / 2 := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hmR.ne', Real.rpow_one]
  refine ⟨2, r, two_pos, hr0, hr1, ?_⟩
  have key : ∀ N, ∀ w v : List (𝕋).P, v.length = N → (∀ i ∈ v, ¬ (𝕋).satellite i) → diam ((𝕋).copy (w ++ v)) ≤ 2 * r ^ v.length * diam ((𝕋).copy w) := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w v hN hv
      have hD : 0 < diam ((𝕋).copy w) := Ar.copy_pos w
      rcases le_or_gt v.length m with h | h
      · refine (diam_mono ((𝕋).copy_append_subset w v) (Ar.copy_bdd _)).trans ?_
        have h1 : r ^ m ≤ r ^ v.length := pow_le_pow_of_le_one hr0.le hr1.le h
        rw [hrm] at h1
        nlinarith
      · -- the last `m₀` letters and the letter before them
        have e := List.take_append_drop (v.length - m₀) v
        set v₁ := v.take (v.length - m₀) with hv₁
        set v₂ := v.drop (v.length - m₀) with hv₂
        have h3 : v₁.length = v.length - m₀ := by rw [hv₁, List.length_take]; omega
        have h3' : v₂.length = m₀ := by rw [hv₂, List.length_drop]; omega
        obtain ⟨v₃, k, e₁⟩ : ∃ v₃ k, v₁ = v₃ ++ [k] := by
          rcases List.eq_nil_or_concat v₁ with h0 | ⟨u, k, h0⟩
          · rw [h0] at h3; simp at h3; omega
          · exact ⟨u, k, by simpa using h0⟩
        have hk : k ∈ v := List.mem_of_mem_take (show k ∈ v₁ by rw [e₁]; simp)
        have h4 : v₃.length = v.length - m := by rw [e₁] at h3; simp at h3; omega
        have h1 := ih v₃.length (by omega) w v₃ rfl fun i hi => hv i (List.mem_of_mem_take (show i ∈ v₁ by rw [e₁]; simp [hi]))
        have h2 := hm₀ (w ++ v₃) v₂ k (hv k hk) (fun i hi => hv i (List.mem_of_mem_drop hi)) h3'.ge
        have h5 : diam ((𝕋).copy (w ++ v₃ ++ [k])) ≤ diam ((𝕋).copy (w ++ v₃)) := diam_mono ((𝕋).copy_append_subset _ _) (Ar.copy_bdd _)
        have h6 : w ++ v = w ++ v₃ ++ [k] ++ v₂ := by rw [← e, e₁]; simp
        rw [h6]
        rw [h4] at h1
        have h7 : r ^ v.length = r ^ (v.length - m) * (1 / 2) := by rw [← hrm, ← pow_add, Nat.sub_add_cancel h.le]
        rw [h7]; linarith
  exact fun w v hv => key _ w v rfl hv

end MLC.Ub

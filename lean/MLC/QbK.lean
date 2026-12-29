module

public import MLC.QbJ

@[expose] public section

/-! # The rate of convergence, III: the theorem

* `unif`: the contraction with one depth and one size for all towers, by compactness of the space of sequences;
* `rate_two`: **the renormalizations of two maps of one class approach each other at an exponential rate**, with a base that depends on `b` alone;
* `tow_rate`: **the renormalizations of a map converge to the maps of the towers at an exponential rate**: the map of a tower is itself a renormalization of any depth of a map of the same class, a level of the tower. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen
open MLC.Mx (ModGe)

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ ρ : ℝ}

/-- `Near` for a near map, with other sets -/
lemma Near.tr {O O' K K' : Set ℂ} {g g' F : ℂ → ℂ} {η η' ε : ℝ} {x : M} (H : Near O K g η x F) (hO : O' ⊆ O) (hg : ∀ z ∈ O', ‖g z - g' z‖ ≤ ε) (hK : K ⊆ thickening ε K') (h : η + ε ≤ η') : Near O' K' g' η' x F := by
  obtain ⟨S, V, h1, h2, h3⟩ := H.cls
  refine ⟨H.diff.mono hO, fun z hz => ?_, H.nrm, S, V, h1, h2, h3.trans ((thickening_subset_of_subset _ hK).trans ((thickening_thickening_subset _ _ _).trans (thickening_mono h _)))⟩
  linarith [norm_sub_le_norm_sub_add_norm_sub (F z) (g z) (g' z), H.near z (hO hz), hg z hz]

/-- **the contraction, uniform over all towers** -/
theorem unif (K : Tc b B δ θ N ρ) (hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y) : ∃ η > 0, ∃ m : ℕ, ∀ ω, Bd b ω → ∀ s y, Tow b B δ θ ω s y → ∀ (F F' : ℂ → ℂ) (x : M) (l : ℕ → (𝕋).P),
    Near (thickening ρ (Kf (G (s 0)) (src (s 0)))) (Kf (G (s 0)) (src (s 0))) (G (s 0)) η x F → Near (thickening ρ (Kf (G (s 0)) (src (s 0)))) (Kf (G (s 0)) (src (s 0))) (G (s 0)) η x F' → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) →
    ∀ Δ > 0, (∀ z ∈ thickening ρ (Kf (G (s 0)) (src (s 0))), ‖F z - F' z‖ ≤ Δ) → ∀ ω', Bd b ω' → (∀ j : ℕ, ω' (j - m) = l j) → ∀ s' y', Tow b B δ θ ω' s' y' →
      ∀ z ∈ cthickening ρ (Kf (G (s' 0)) (src (s' 0))), ‖nm F^[lp l m] z - nm F'^[lp l m] z‖ ≤ 1 / 2 * Δ := by
  have hρ := K.hρ
  by_contra! hcon
  choose ω hω s y T F F' x l hF hF' hl hb Δ hΔ hFF ω' hω' hωl s' y' T' z hz hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity) k
  obtain ⟨φ, ω₀, hφ, hb₀, hω₀⟩ := seq_cpt hω
  obtain ⟨s₀, y₀, T₀⟩ := hex ω₀ hb₀
  set K₀ := Kf (G (s₀ 0)) (src (s₀ 0)) with hK₀
  have hO : thickening (ρ / 2) K₀ ⊆ src (s₀ 0) := fun z hz => K.th _ (T₀.pr 0).b₁ _ (T₀.pr 0).c₁ (thickening_subset_cthickening _ _ (thickening_mono (by linarith) _ hz)) 0 (Nat.zero_le _)
  obtain ⟨η, hη, hloc⟩ := loc K hex (T₀.pr 0).b₁ (T₀.pr 0).c₁ isOpen_thickening (self_subset_thickening (half_pos hρ) _) hO
  obtain ⟨n₁, hn₁⟩ := hloc (1 / 2) (by norm_num)
  have ht := hφ.tendsto_atTop
  have hs : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  obtain ⟨k, ⟨k1, -⟩, ⟨-, k2⟩, ⟨-, -, k3⟩, k4, k5⟩ := ((tow_kf K (fun k => T (φ k)) T₀ hω₀ (half_pos hρ)).and ((tow_kf K (fun k => T (φ k)) T₀ hω₀ (half_pos hη)).and ((tow_cv K (fun k => T (φ k)) T₀ hω₀ (half_pos hη)).and
    ((ht.eventually_ge_atTop n₁).and (hs.eventually_lt_const (half_pos hη)))))).exists
  set κ := φ k
  have hsub : thickening (ρ / 2) K₀ ⊆ thickening ρ (Kf (G (s κ 0)) (src (s κ 0))) := by
    refine (thickening_subset_of_subset _ k1).trans ((thickening_thickening_subset _ _ _).trans ?_)
    rw [add_halves]
  have hc : ∀ z ∈ thickening (ρ / 2) K₀, ‖G (s κ 0) z - G (s₀ 0) z‖ ≤ η / 2 := fun z hz => k3 z (thickening_subset_cthickening _ _ (thickening_mono (by linarith) _ hz))
  exact absurd (hn₁ (F κ) (F' κ) (x κ) (l κ) ((hF κ).tr hsub hc k2 (by linarith)) ((hF' κ).tr hsub hc k2 (by linarith)) (hl κ) (hb κ) (Δ κ) (hΔ κ) (fun z hz => hFF κ z (hsub hz)) κ k4 (ω' κ) (hω' κ) (hωl κ) (s' κ) (y' κ) (T' κ) (z κ) (hz κ)) (not_le.2 (hne κ))

lemma lp_nil (l : ℕ → (𝕋).P) : lp l 0 = (𝕋).period (l 0) := by simp [lp, TuningData.lvlPeriod]

/-- the period of a level, from that of an earlier one -/
lemma lp_shift (l : ℕ → (𝕋).P) (a m : ℕ) : lp l (a + 1 + m) = lp l a * lp (fun j => l (a + 1 + j)) m := by
  induction m with
  | zero => rw [lp_nil]; exact lp_succ l a
  | succ m ih => rw [← Nat.add_assoc, lp_succ, ih, lp_succ, mul_assoc]; rfl

/-- **the renormalizations of two maps of one class approach each other at an exponential rate** -/
theorem rate_two (K : Tc b B δ θ N ρ) (hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ > 0, ∃ C > 0, ∃ n₁ : ℕ, ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y μ → QL g' X' Y' → ModGe X' Y' μ →
    ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g X → Cls x g' X' → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁, ∀ ω, Bd b ω → (∀ j : ℕ, ω (j - n) = l j) → ∀ s y, Tow b B δ θ ω s y →
      ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))), ‖nm g^[lp l n] z - nm g'^[lp l n] z‖ ≤ C * r ^ n := by
  obtain ⟨η, hη, m, hU⟩ := unif K hex
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ (m + 1) = 1 / 2 := ⟨(1 / 2 : ℝ) ^ (((m + 1 : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by norm_num) (Nat.succ_ne_zero m)⟩
  have hr1 : r < 1 := by
    by_contra h
    have := one_le_pow₀ (not_lt.1 h) (n := m + 1)
    rw [hr] at this; norm_num at this
  refine ⟨r, hr0, hr1, fun μ hμ => ?_⟩
  obtain ⟨n₁, hA⟩ := attr_nm K hex hμ hη
  refine ⟨4 * η / r ^ n₁, by positivity, n₁, fun g g' X Y X' Y' hQ hM hQ' hM' x l hc hc' hl hb => ?_⟩
  have A := hA g X Y hQ hM x l hc hl hb
  have A' := hA g' X' Y' hQ' hM' x l hc' hl hb
  -- the levels in steps of `m + 1`
  have key : ∀ i n : ℕ, n₁ + i * (m + 1) ≤ n → ∀ ω, Bd b ω → (∀ j : ℕ, ω (j - n) = l j) → ∀ s y, Tow b B δ θ ω s y → ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))), ‖nm g^[lp l n] z - nm g'^[lp l n] z‖ ≤ 2 * η * (1 / 2) ^ i := fun i => by
    induction i with
    | zero =>
      intro n hn ω hω hωl s y T z hz
      have h1 := (((A n (by omega)).2 ω hω hωl s y T).2 z hz).2
      have h2 := (((A' n (by omega)).2 ω hω hωl s y T).2 z hz).2
      rw [norm_sub_rev] at h2
      linarith [norm_sub_le_norm_sub_add_norm_sub (nm g^[lp l n] z) (G (s 0) z) (nm g'^[lp l n] z)]
    | succ i ih =>
      intro n hn ω hω hωl s y T z hz
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 + m := ⟨n - (m + 1), by rw [Nat.succ_mul] at hn; omega⟩
      have hn' : n₁ + i * (m + 1) ≤ n' := by rw [Nat.succ_mul] at hn; omega
      have hn₁ : n₁ ≤ n' := (Nat.le_add_right _ _).trans hn'
      have hω₀ : Bd b fun j : ℤ => l (j + n').toNat := fun j => hb _
      have hωl₀ : ∀ j : ℕ, (fun j : ℤ => l (j + n').toNat) (j - n') = l j := fun j => by simp
      obtain ⟨s₀, y₀, T₀⟩ := hex _ hω₀
      obtain ⟨a1, a2⟩ := A n' hn₁
      obtain ⟨a1', a2'⟩ := A' n' hn₁
      obtain ⟨⟨d, d1, d2⟩, -⟩ := a2 _ hω₀ hωl₀ s₀ y₀ T₀
      obtain ⟨⟨d', d1', d2'⟩, -⟩ := a2' _ hω₀ hωl₀ s₀ y₀ T₀
      obtain rfl := itin_eq d1 d1'
      have h1 := hU _ hω₀ s₀ y₀ T₀ _ _ _ _ d2 d2' d1 (fun k => hb _) (2 * η * (1 / 2) ^ i) (by positivity) (fun z hz => ih n' hn' _ hω₀ hωl₀ s₀ y₀ T₀ z (thickening_subset_cthickening _ _ hz)) ω hω
        (fun j => by rw [← hωl (n' + 1 + j)]; congr 1; push_cast; ring) s y T z hz
      rw [nm_iter a1, nm_iter a1', ← iterate_mul, ← iterate_mul, ← lp_shift] at h1
      refine h1.trans (le_of_eq ?_); rw [pow_succ]; ring
  intro n hn ω hω hωl s y T z hz
  set i := (n - n₁) / (m + 1) with hi
  have i1 : i * (m + 1) ≤ n - n₁ := Nat.div_mul_le_self _ _
  have i2 : n - n₁ < (m + 1) * (i + 1) := Nat.lt_mul_div_succ _ (Nat.succ_pos m)
  refine (key i n (by omega) ω hω hωl s y T z hz).trans ?_
  have h1 : r ^ (n₁ + (m + 1) * (i + 1)) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
  rw [pow_add, pow_mul, hr] at h1
  calc 2 * η * (1 / 2) ^ i = 4 * η / r ^ n₁ * (r ^ n₁ * (1 / 2) ^ (i + 1)) := by rw [pow_succ]; field_simp; ring
    _ ≤ 4 * η / r ^ n₁ * r ^ n := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- the map of a tower is a normalized iterate of the map of each level -/
lemma tow_nm (K : Tc b B δ θ N ρ) {ω : ℤ → (𝕋).P} {s : ℕ → Co} {y : ℕ → M} (T : Tow b B δ θ ω s y) {l : ℕ → (𝕋).P} {n : ℕ} (hωl : ∀ j : ℕ, ω (j - n) = l j) {z : ℂ} (hz : z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0)))) : nm (G (s (n + 1)))^[lp l n] z = G (s 0) z := by
  have hδ := K.hδ
  have hθ := K.hθ
  have H := K.hi _ _ _ _ T.pr
  have hw : ∀ m ≤ n, l (n - m) = ω (-(m : ℤ)) := fun m hm => by rw [← hωl]; congr 1; push_cast [Nat.cast_sub hm]; ring
  have hp : lp l n = prd (fun m : ℕ => ω (-(m : ℤ))) 0 (n + 1) := by
    rw [lp_prd (ι := fun m : ℕ => ω (-(m : ℤ))) n le_rfl fun m hm => hw m hm.le, prd_succ, Nat.sub_self, lp_nil, mul_comm, Nat.zero_add, ← hw n le_rfl, Nat.sub_self]
  have hS : z ∈ Stay (G (s 0)) (src (s 0)) (2 * N + 2) := stay_mono (Nat.le_succ _) (K.th _ (T.pr 0).b₁ _ (T.pr 0).c₁ (cthickening_mono (by linarith [K.hρ]) _ hz))
  obtain ⟨r1, r2⟩ := H.ren_eq hδ hθ (n + 1)
  have hA : ar (lp l n) (G (s (n + 1))) ≠ 0 := by rw [hp, r1]; exact H.scl_ne 0 _
  have hs := (T.pr n).b₀
  obtain ⟨-, c⟩ := nm_box hδ hθ hs (T.pr n).c₀.1 one_ne_zero (h := G (s (n + 1))) (fun w _ => by simp [sc]) (lp_pos l n) hA
  rw [← (c z fun i hi => ?_).1, hp]
  · exact r2 hS
  · have := (H.twice (n + 1) hS).1 i (by rwa [← hp]) 0 (Nat.zero_le _)
    rwa [← r1, ← hp, div_eq_inv_mul] at this

/-- **the renormalizations converge to the maps of the towers at an exponential rate** -/
theorem tow_rate (K : Tc b B δ θ N ρ) (hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ > 0, ∃ C > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ →
    ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g X → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁, cf g^[lp l n] ≠ 0 ∧ ∀ ω, Bd b ω → (∀ j : ℕ, ω (j - n) = l j) → ∀ s y, Tow b B δ θ ω s y →
      ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))), (∀ i < lp l n, g^[i] (z / cf g^[lp l n]) ∈ X) ∧ ‖nm g^[lp l n] z - G (s 0) z‖ ≤ C * r ^ n := by
  obtain ⟨r, hr0, hr1, H⟩ := rate_two K hex
  obtain ⟨ν, hν, hJ⟩ := box_jql (B := B) K.hδ K.hθ
  refine ⟨r, hr0, hr1, fun μ hμ => ?_⟩
  obtain ⟨C, hC, n₁, H⟩ := H (min μ ν) (lt_min hμ hν)
  obtain ⟨n₂, A⟩ := attr_nm K hex hμ one_pos
  refine ⟨C, hC, max n₁ n₂, fun g X Y hQ hM x l hc hl hb n hn => ?_⟩
  obtain ⟨a1, a2⟩ := A g X Y hQ hM x l hc hl hb n ((le_max_right _ _).trans hn)
  refine ⟨a1, fun ω hω hωl s y T z hz => ⟨((a2 ω hω hωl s y T).2 z hz).1, ?_⟩⟩
  obtain rfl : x = y (n + 1) := T.cls_eq (n + 1) (by
    refine (iff_of_eq ?_).1 hl
    congr 1; funext j; rw [← hωl]; congr 1; push_cast; ring)
  obtain ⟨X', Y', j1, j2, j3, -⟩ := hJ _ (T.pr n).b₀ _ (T.pr n).c₀
  have hc' : Cls (y (n + 1)) (G (s (n + 1))) X' := by have := (T.pr n).c₀; unfold Cls at this ⊢; rwa [j2]
  obtain ⟨m, hm, hm'⟩ := hM
  obtain ⟨m₁, hm₁, hm₁'⟩ := j3
  have := H g _ X Y X' Y' hQ ⟨m, (min_le_left _ _).trans hm, hm'⟩ j1.ql ⟨m₁, (min_le_right _ _).trans hm₁, hm₁'⟩ _ l hc hc' hl hb n ((le_max_left _ _).trans hn) ω hω hωl s y T z hz
  rwa [tow_nm K T hωl hz] at this

end MLC.Ar

module

public import MLC.CpA

@[expose] public section

/-! # Small copies of bounded type shrink exponentially

* `Wi.size`: at the levels `n k` of the towers `u k` there are numbers `D k` such that the copy of the level has diameter `≥ a D k`, and its points with classes near `y₀` are at distance `≤ η D k` from `x (u k)`;
* **`copy_half`: for each `b` there is `m` such that `m` more letters with periods `≤ b` halve the diameter of a copy**, whatever the first letters with periods `≤ b` are;
* **`copy_exp`: the diameter of a copy with letters of periods `≤ b` is at most `C r ^ n` for `n` letters**, with `r < 1`; `C` and `r` depend on `b` only. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u u' : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

section
variable (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

/-- **a parameter with a class other than `y₀` has a height bounded below** -/
theorem Wi.apart {w : M} (hw : w ∈ Gr Q h₀ e ρ₀ r₁ Λ) (hne : w ≠ y₀) :
    ∃ a > 0, ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), Λ w (hR (lp (l (u k)) (n k)) U c) = 0 → a ≤ ‖Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ := by
  by_contra! hcon
  have h1 : ∀ j : ℕ, ∃ k ≥ j, ∃ c ∈ On l S r ε x τ (u k) (n k), Λ w (hR (lp (l (u k)) (n k)) U c) = 0 ∧ ‖Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ < 1 / ((j : ℝ) + 1) := fun j =>
    (frequently_atTop.1 (hcon (1 / ((j : ℝ) + 1)) (by positivity))) j
  choose κ hκ c hc h2 h3 using h1
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono hκ tendsto_id
  obtain ⟨φ, hφ, m, m1, m2⟩ := W.subl hκt hc
  have hφt := hφ.tendsto_atTop
  have h5 : Λ w m = 0 := by
    have := Graph.jc W.gr W.uo W.qu W.tc W.tq (tendsto_const_nhds (x := w)) (.of_forall fun _ => hw) hw m2 m1
    exact tendsto_nhds_unique this (tendsto_const_nhds.congr fun j => (h2 (φ j)).symm)
  have h6 : Λ y₀ m = 0 := by
    have h7 := Graph.jc W.gr W.uo W.qu W.tc W.tq (W.hd.comp (hκt.comp hφt)) ((hκt.comp hφt).eventually W.gr_d) W.gr_y m2 m1
    exact tendsto_nhds_unique h7 (squeeze_zero_norm (fun j => (h3 (φ j)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφt))
  exact hne (Gr.inj W.gr hw W.gr_y m1 (h5.trans h6.symm))

/-- `ψ` is the inverse of the height at the level `n k`, on the disk of radius `κ` -/
def Crd {J : Type} (x : J → M) (l : J → ℕ → (𝕋).P) (S : J → ℕ → Co) (d : J → ℕ → M) (u : ℕ → J) (n : ℕ → ℕ) (r : ℕ) (ε τ : ℝ) {U : Set ℂ} (Λ : M → Tan U → ℂ) (κ : ℝ) (ψ : ℂ → ℂ) (k : ℕ) : Prop :=
  DifferentiableOn ℂ ψ (ball 0 κ) ∧ InjOn ψ (ball 0 κ) ∧ MapsTo ψ (ball 0 κ) (On l S r ε x τ (u k) (n k)) ∧ ψ 0 = x (u k) ∧
    ∀ t ∈ ball (0 : ℂ) κ, Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U (ψ t)) = t

/-- `Wi.section`, with the coordinates chosen -/
lemma Wi.coord : ∃ κ > 0, ∃ ψ : ℕ → ℂ → ℂ, ∀ᶠ k in atTop, Crd x l S d u n r ε τ Λ κ (ψ k) k := by
  obtain ⟨κ, hκ, h1⟩ := W.section
  have h1' := fun k (h : ∃ ψ : ℂ → ℂ, Crd x l S d u n r ε τ Λ κ ψ k) => h
  choose! ψ hψ using h1'
  exact ⟨κ, hκ, ψ, h1.mono fun k hk => hψ k hk⟩

/-- a class whose height is near the height of the level has a parameter -/
lemma Wi.key {κ η : ℝ} (hη : 0 < η) (hηκ : η < κ) {w : M} (hw : w ∈ Gr Q h₀ e ρ₀ r₁ Λ) {k : ℕ} {ψ : ℂ → ℂ} (hψ : Crd x l S d u n r ε τ Λ κ ψ k)
    (k1 : ∀ c ∈ On l S r ε x τ (u k) (n k), ‖Λ w (hR (lp (l (u k)) (n k)) U c) - Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ < η / 4)
    (k3 : ∀ w ∈ Gr Q h₀ e ρ₀ r₁ Λ, DifferentiableOn ℂ (fun c => Λ w (hR (lp (l (u k)) (n k)) U c)) (On l S r ε x τ (u k) (n k)))
    (k4 : ∀ c ∈ On l S r ε x τ (u k) (n k), ∀ w ∈ Gr Q h₀ e ρ₀ r₁ Λ, Λ w (hR (lp (l (u k)) (n k)) U c) = 0 ↔ Cls w (Ret (lp (l (u k)) (n k)) c) (Stay (G (S (u k) (n k))) (src (S (u k) (n k))) r)) :
    ∃ t ∈ closedBall (0 : ℂ) η, Λ w (hR (lp (l (u k)) (n k)) U (ψ t)) = 0 ∧ ψ t = ((𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) w : M) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hψ
  obtain ⟨t, ht, ht0⟩ := zero_near (F := fun t => Λ w (hR (lp (l (u k)) (n k)) U (ψ t))) hη hηκ ((k3 w hw).comp p1 p3) fun t ht => by have := k1 _ (p3 ht); rwa [p5 t ht] at this
  have htκ : t ∈ ball (0 : ℂ) κ := closedBall_subset_ball hηκ ht
  exact ⟨t, ht, ht0, om_param W.K _ (p3 htκ) ((k4 _ (p3 htκ) w hw).1 ht0)⟩

/-- **the copies of the classes near `y₀` are in the coordinate disk**, near `0` -/
theorem Wi.pts {κ η : ℝ} (hη : 0 < η) (hηκ : η < κ) {ψ : ℕ → ℂ → ℂ} (hψ : ∀ᶠ k in atTop, Crd x l S d u n r ε τ Λ κ (ψ k) k) : ∃ V ∈ 𝓝 y₀, ∀ᶠ k in atTop, ∀ w ∈ V, w ∈ Idx → w ∈ Gr Q h₀ e ρ₀ r₁ Λ ∧
    ∃ t ∈ closedBall (0 : ℂ) η, Λ w (hR (lp (l (u k)) (n k)) U (ψ k t)) = 0 ∧ ψ k t = ((𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) w : M) := by
  obtain ⟨V, hV, h2⟩ := W.unif (by positivity : 0 < η / 4)
  refine ⟨V, hV, ?_⟩
  filter_upwards [hψ, h2, W.diff, W.zero] with k k1 k2 k3 k4 w hw hwI
  obtain ⟨hwG, k5⟩ := k2 w hw hwI
  exact ⟨hwG, W.key hη hηκ hwG k1 k5 k3 k4⟩

/-- **the size of the copies at the levels `n k`** -/
theorem Wi.size : ∃ D : ℕ → ℝ, (∀ᶠ k in atTop, 0 < D k) ∧ (∃ a > 0, ∀ᶠ k in atTop, ∃ w : M, a * D k ≤ dist ((𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) w : ℂ) (x (u k))) ∧
    ∀ η > 0, ∃ V ∈ 𝓝 y₀, ∀ᶠ k in atTop, ∀ w ∈ V, w ∈ Idx → dist ((𝕋).comp ((𝕋).pre (l (u k)) (n k + 1)) w : ℂ) (x (u k)) ≤ η * D k := by
  obtain ⟨κ, hκ, ψ, h1⟩ := W.coord
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  refine ⟨fun k => ‖deriv (ψ k) 0‖, ?_, ?_, fun η hη => ?_⟩
  · filter_upwards [h1] with k k1
    obtain ⟨p1, p2, -⟩ := k1
    exact norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball p1 p2 h0m)
  · obtain ⟨w, hw, ⟨q, hq, hq0⟩, h2⟩ := W.center (by positivity : 0 < κ / 2 / 4)
    have hne : w ≠ y₀ := by rintro rfl; exact W.fr.2 (center_off hq hq0)
    obtain ⟨a, ha, h3⟩ := W.apart hw hne
    refine ⟨a / 4, by positivity, ?_⟩
    filter_upwards [h1, h2, h3, W.diff, W.zero] with k k1 k2 k3 k4 k5
    obtain ⟨t, ht, ht0, he⟩ := W.key (by positivity : 0 < κ / 2) (by linarith) hw k1 k2 k4 k5
    obtain ⟨p1, p2, p3, p4, p5⟩ := k1
    have htκ : t ∈ ball (0 : ℂ) κ := closedBall_subset_ball (by linarith) ht
    have h4 := k3 _ (p3 htκ) ht0
    rw [p5 t htκ] at h4
    refine ⟨w, ?_⟩
    rw [← he, ← p4]
    have hsub : ball (0 : ℂ) ‖t‖ ⊆ ball 0 κ := ball_subset_ball (mem_ball_zero_iff.1 htκ).le
    have h5 := (Two.koebe_disk (ha.trans_le h4) (p1.mono hsub) (p2.mono hsub)).1
    have h6 : ψ k t ∉ ball (ψ k 0) (‖t‖ * ‖deriv (ψ k) 0‖ / 4) := fun h => by
      obtain ⟨t', h7, h8⟩ := h5 h
      rw [p2 (hsub h7) htκ h8, mem_ball_zero_iff] at h7
      exact lt_irrefl _ h7
    rw [mem_ball, not_lt] at h6
    refine le_trans ?_ h6
    have := mul_le_mul_of_nonneg_right h4 (norm_nonneg (deriv (ψ k) 0))
    linarith
  · set η' := min (κ / 2) (η / 4) with hη'
    have e1 : 0 < η' := lt_min (by positivity) (by positivity)
    have e2 : η' ≤ κ / 2 := min_le_left _ _
    have e3 : η' ≤ η / 4 := min_le_right _ _
    obtain ⟨V, hV, h2⟩ := W.pts e1 (by linarith : η' < κ) h1
    refine ⟨V, hV, ?_⟩
    filter_upwards [h1, h2] with k k1 k2 w hw hwI
    obtain ⟨p1, p2, p3, p4, p5⟩ := k1
    obtain ⟨-, t, ht, -, he⟩ := k2 w hw hwI
    rw [← he, ← p4, dist_eq_norm]
    have hq : η' / κ ≤ 1 / 2 := by rw [div_le_iff₀ hκ]; linarith
    have hq0 : 0 ≤ η' / κ := by positivity
    refine ((Two.koebe_disk hκ p1 p2).2 (η' / κ) (by linarith) t (by rw [sub_zero, div_mul_cancel₀ _ hκ.ne']; exact mem_closedBall_zero_iff.1 ht)).trans ?_
    have h5 : 1 / 4 ≤ (1 - η' / κ) ^ 2 := by nlinarith
    have hD := norm_nonneg (deriv (ψ k) 0)
    rw [div_le_iff₀ (by linarith)]
    have h6 : κ * ‖deriv (ψ k) 0‖ * (η' / κ) = η' * ‖deriv (ψ k) 0‖ := by field_simp
    rw [h6]
    calc η' * ‖deriv (ψ k) 0‖ ≤ η / 4 * ‖deriv (ψ k) 0‖ := mul_le_mul_of_nonneg_right e3 hD
      _ = η * ‖deriv (ψ k) 0‖ * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end

/-! ## Words -/

lemma copy_bdd (w : List (𝕋).P) : Bornology.IsBounded ((𝕋).copy w) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  exact (isCompact_range ((𝕋).continuous_comp w)).isBounded

lemma copy_pos (w : List (𝕋).P) : 0 < diam ((𝕋).copy w) := by
  have h0 : (⟨0, zero_mem_M⟩ : M) ≠ Tun.q4 := fun h => by have := congrArg Subtype.val h; norm_num [Tun.q4] at this
  exact dist_pos.2 ((𝕋).comp_injective w |>.ne h0) |>.trans_le (dist_le_diam_of_mem (copy_bdd w) ⟨_, rfl⟩ ⟨_, rfl⟩)

/-- **`m` more letters halve the diameter of a copy** -/
theorem copy_half (b : ℕ) : ∃ m, ∀ w v : List (𝕋).P, (∀ i ∈ w, (𝕋).period i ≤ b) → (∀ i ∈ v, (𝕋).period i ≤ b) → m ≤ v.length → diam ((𝕋).copy (w ++ v)) ≤ diam ((𝕋).copy w) / 2 := by
  by_contra! hcon
  choose w v hw hv hm hd using fun m => hcon (m + 1)
  have hwv : ∀ k, ∀ i ∈ w k ++ v k, (𝕋).period i ≤ b := fun k i hi => (List.mem_append.1 hi).elim (hw k i) (hv k i)
  have hne : ∀ k, w k ++ v k ≠ [] := fun k h => by have := hm k; rw [(List.append_eq_nil_iff.1 h).2] at this; simp at this
  choose l hlb hlw using fun k => ext_word (hne k) (hwv k)
  choose x hx _ using fun k => Mx.exists_feig (l k) (hlb k)
  rcases top_or_const (fun k => (w k).length) with htop | ⟨m, φ, hφ, hφm⟩
  swap
  · -- short words `w`
    obtain ⟨ψ, x₀, ι, hψ, -, -, -, h2⟩ := itin_cpt (fun k => hx (φ k)) fun k => hlb (φ k)
    obtain ⟨N, hN⟩ := copy_small b (half_pos (copy_pos ((𝕋).pre ι m)))
    obtain ⟨k, k1, k2⟩ := ((h2 m).and (eventually_ge_atTop N)).exists
    set j := φ (ψ k) with hj
    have hjk : k ≤ j := (hψ.le_apply).trans (hφ.le_apply)
    have e : w j = (𝕋).pre ι m := by
      rw [← pre_app (hlw j), hφm]
      exact List.map_congr_left fun i hi => k1 i (List.mem_range.1 hi)
    refine absurd (hd j) (not_lt.2 ?_)
    refine diam_le_of_forall_dist_le (by have := copy_pos (w j); positivity) fun y hy y' hy' => ?_
    rw [e]
    exact (hN _ (hwv j) (by rw [List.length_append]; have := hm j; omega) y hy y' hy').le
  -- long words `w`
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := exists_lv b
  choose S d T using fun k => H (x k) (l k) (hx k) (hlb k)
  obtain ⟨φ, r, ε, B', δ', θ', τ, y₀, U, Q, T₁, h₀, e, ρ₀, r₁, Λ, r₃, hφ, W⟩ := exists_wi hδ hθ T id ((tendsto_sub_atTop_nat 1).comp htop)
  have hφt := hφ.tendsto_atTop
  obtain ⟨D, hD, ⟨a, ha, h1⟩, h2⟩ := W.size
  obtain ⟨V, hV, h3⟩ := h2 (a / 8) (by positivity)
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := copy_small b (half_pos hs)
  obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := (hD.and (h1.and (h3.and ((W.hd.eventually (ball_mem_nhds y₀ (half_pos hs))).and ((hφt.eventually (htop.eventually_ge_atTop 1)).and (eventually_ge_atTop N)))))).exists
  set j := φ k with hj
  have hjk : k ≤ j := hφ.le_apply
  have en : (𝕋).pre (l j) ((w j).length - 1 + 1) = w j := by
    have k5 : 1 ≤ (w j).length := k5
    rw [Nat.sub_add_cancel k5]; exact pre_app (hlw j)
  simp only [id, comp_apply] at k2 k3 k4
  rw [en] at k2 k3
  -- the class of `x j`
  have hxj : (𝕋).comp (w j) (d j ((w j).length - 1)) = x j := by have := (T j).comp ((w j).length - 1); rwa [en] at this
  obtain ⟨z, hz⟩ : ∃ z, (𝕋).comp (v j) z = d j ((w j).length - 1) := by
    obtain ⟨z, hz⟩ := hx j (w j ++ v j).length
    rw [hlw j, (𝕋).comp_append, comp_apply, ← hxj] at hz
    exact ⟨z, (𝕋).comp_injective _ hz⟩
  have hvV : ∀ y, (𝕋).comp (v j) y ∈ V := fun y => hsV (by
    have h4 := hN (v j) (hv j) (by have := hm j; omega) _ ⟨y, rfl⟩ _ ⟨z, rfl⟩
    rw [hz] at h4
    rw [mem_ball]
    linarith [dist_triangle ((𝕋).comp (v j) y) (d j ((w j).length - 1)) y₀])
  have h4 := copy_far (w j ++ v j) (a := x j) (ρ := a / 8 * D k) fun y ⟨q, hq, hq0⟩ => by
    rw [(𝕋).comp_append]
    exact k3 _ (hvV y) (.inr (comp_center (v j) hq hq0))
  have h5 : diam ((𝕋).copy (w j ++ v j)) ≤ a / 4 * D k := by
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
    have := dist_triangle_right ((𝕋).comp (w j ++ v j) y : ℂ) ((𝕋).comp (w j ++ v j) y') (x j)
    rw [Subtype.dist_eq]
    linarith [h4 y, h4 y']
  obtain ⟨y, hy⟩ := k2
  have h6 : a * D k ≤ diam ((𝕋).copy (w j)) := hy.trans (by
    rw [← Subtype.dist_eq]
    exact dist_le_diam_of_mem (copy_bdd _) ⟨y, rfl⟩ ⟨_, hxj⟩)
  have h7 := hd j
  have h8 : 0 < a * D k := by positivity
  linarith

/-- **the copies of bounded type shrink exponentially** -/
theorem copy_exp (b : ℕ) : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ w : List (𝕋).P, (∀ i ∈ w, (𝕋).period i ≤ b) → diam ((𝕋).copy w) ≤ C * r ^ w.length := by
  obtain ⟨m₀, hm₀⟩ := copy_half b
  set m := m₀ + 1 with hm
  set D₀ := diam ((𝕋).copy []) with hD₀
  have hD0 : 0 < D₀ := copy_pos []
  have hsub : ∀ w, diam ((𝕋).copy w) ≤ D₀ := fun w => diam_mono (by have := (𝕋).copy_append_subset [] w; simpa using this) (copy_bdd _)
  set r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / m) with hr
  have hmR : (0 : ℝ) < m := by positivity
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hrm : r ^ m = 1 / 2 := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hmR.ne', Real.rpow_one]
  refine ⟨2 * D₀, r, by positivity, hr0, hr1, ?_⟩
  have key : ∀ N, ∀ w : List (𝕋).P, w.length = N → (∀ i ∈ w, (𝕋).period i ≤ b) → diam ((𝕋).copy w) ≤ 2 * D₀ * r ^ w.length := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w hN hw
      rcases lt_or_ge w.length m with h | h
      · refine (hsub w).trans ?_
        have h1 : r ^ m ≤ r ^ w.length := pow_le_pow_of_le_one hr0.le hr1.le h.le
        rw [hrm] at h1
        nlinarith
      · have e := List.take_append_drop (w.length - m) w
        have h1 := ih (w.take (w.length - m)).length (by rw [List.length_take]; omega) _ rfl fun i hi => hw i (List.mem_of_mem_take hi)
        have h2 := hm₀ (w.take (w.length - m)) (w.drop (w.length - m)) (fun i hi => hw i (List.mem_of_mem_take hi)) (fun i hi => hw i (List.mem_of_mem_drop hi)) (by rw [List.length_drop]; omega)
        rw [e] at h2
        have h3 : (w.take (w.length - m)).length = w.length - m := by rw [List.length_take]; omega
        rw [h3] at h1
        have h4 : r ^ w.length = r ^ (w.length - m) * (1 / 2) := by rw [← hrm, ← pow_add, Nat.sub_add_cancel h]
        rw [h4]; linarith
  exact fun w hw => key _ w rfl hw

end MLC.Ar

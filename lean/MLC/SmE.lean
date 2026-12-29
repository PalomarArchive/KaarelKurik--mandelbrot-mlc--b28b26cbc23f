module

public import MLC.SmD

@[expose] public section

/-! # Conformality along the copies, V: the theorem

* `tau_low`: the finitely many tuning maps of period `≤ b` are uniformly injective;
* **`diam_step`: the diameters of the nested copies around `x` decrease by a bounded factor at each step**, uniformly over the parameters of type `≤ b`;
* `geo_lim`: a sequence with quotients exponentially near `1`;
* **`self_sim`: every tuning map `τ_i` of period `≤ b` is conformal at every parameter `x` of type `≤ b` along the small copies around `x`, with uniform constants: `|τ_i z - τ_i x - a (z - x)| ≤ C rⁿ |z - x|` for all `z` in the copy of depth `n` around `x`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-! ## 1. The sizes of the copies -/

/-- **uniform injectivity** -/
lemma tau_low (b : ℕ) {η : ℝ} (hη : 0 < η) : ∃ c > 0, ∀ i, (𝕋).period i ≤ b → ∀ z u : M, η ≤ dist z u → c ≤ dist ((𝕋).τ i z) ((𝕋).τ i u) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have one : ∀ i : (𝕋).P, ∃ c : ℝ, 0 < c ∧ ∀ z u : M, η ≤ dist z u → c ≤ dist ((𝕋).τ i z) ((𝕋).τ i u) := fun i => by
    set S : Set (M × M) := {q | η ≤ dist q.1 q.2} with hS
    have hc : IsCompact S := (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z u hzu => absurd (show (z, u) ∈ S from hzu) (by rw [h]; exact notMem_empty _)⟩
    · have hf : Continuous fun q : M × M => dist ((𝕋).τ i q.1) ((𝕋).τ i q.2) := (((𝕋).cont i).comp continuous_fst).dist (((𝕋).cont i).comp continuous_snd)
      obtain ⟨q, hq, hm⟩ := hc.exists_isMinOn h hf.continuousOn
      refine ⟨_, dist_pos.2 fun h1 => ?_, fun z u hzu => hm (show (z, u) ∈ S from hzu)⟩
      have h2 : η ≤ dist q.1 q.2 := hq
      rw [(𝕋).inj i h1, dist_self] at h2; linarith
  choose c hc H using one
  obtain ⟨c₀, h0, h1⟩ := fin_low (fin_letters b).toFinset c hc
  exact ⟨c₀, h0, fun i hi z u h => (h1 i ((fin_letters b).mem_toFinset.2 hi)).trans (H i z u h)⟩

/-- the copies of one depth have diameters bounded from below -/
lemma diam_low (b n : ℕ) : ∃ c > 0, ∀ w : List (𝕋).P, w.length = n → (∀ i ∈ w, (𝕋).period i ≤ b) → c ≤ diam ((𝕋).copy w) := by
  have h0 : (⟨0, zero_mem_M⟩ : M) ≠ Tun.q4 := fun h => by have := congrArg Subtype.val h; norm_num [Tun.q4] at this
  suffices ∃ c > 0, ∀ w : List (𝕋).P, w.length = n → (∀ i ∈ w, (𝕋).period i ≤ b) → c ≤ dist ((𝕋).comp w ⟨0, zero_mem_M⟩) ((𝕋).comp w Tun.q4) by
    obtain ⟨c, hc, h⟩ := this
    exact ⟨c, hc, fun w h1 h2 => (h w h1 h2).trans (dist_le_diam_of_mem (copy_bdd w) ⟨_, rfl⟩ ⟨_, rfl⟩)⟩
  induction n with
  | zero => exact ⟨_, dist_pos.2 h0, fun w hw _ => by rw [List.length_eq_zero_iff.1 hw]; exact le_rfl⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', h'⟩ := tau_low b hc
    refine ⟨c', hc', fun w hw hb => ?_⟩
    obtain ⟨i, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    exact h' i (hb i (by simp)) _ _ (h w (by simpa using hw) fun j hj => hb j (by simp [hj]))

lemma pre_per {l : ℕ → (𝕋).P} (hl : ∀ k, (𝕋).period (l k) ≤ b) (n : ℕ) : ∀ i ∈ (𝕋).pre l n, (𝕋).period i ≤ b := fun i hi => by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hi; exact hl _

/-- **one step of the nest of copies costs a bounded factor** -/
theorem diam_step (b : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n, diam ((𝕋).copy ((𝕋).pre l n)) ≤ K * diam ((𝕋).copy ((𝕋).pre l (n + 1))) := by
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tcv b
  have hT : HT b B δ θ := hT
  have hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y := fun ω hω => tcv_tow K hT hω
  obtain ⟨s, y, hs⟩ : ∃ (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M), ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω) := by
    classical
    exact ⟨fun ω => if h : Bd b ω then (hex ω h).choose else fun _ => 0, fun ω => if h : Bd b ω then (hex ω h).choose_spec.choose else fun _ => ⟨0, zero_mem_M⟩, fun ω h => by
      simp only [dite_eq_left h]; exact (hex ω h).choose_spec.choose_spec⟩
  have loc : ∀ ω₀ : {ω // Bd b ω}, ∃ m : ℕ, ∀ q ≥ m, ∀ ω, Bd b ω → Ws ω₀.1 m ω → ∃ (m' : ℕ) (C : ℝ), 0 < C ∧ ∀ (j : Tr b B δ θ) n, Win ω m' j n → dsc q j n ≤ C * dsc (q + 1) j n := fun ⟨ω₀, hω₀⟩ => by
    obtain ⟨D, hD⟩ := exists_dat K hs hω₀
    obtain ⟨h₀, H⟩ := hD ω₀ hω₀ (ws_self _ _)
    obtain ⟨κ, hκ, m₁, k1⟩ := chart_ex H
    obtain ⟨m₂, k2⟩ := chart_up H hκ
    refine ⟨D.m + m₁ + m₂, fun q hq ω hω hw => ?_⟩
    obtain ⟨h₁, H'⟩ := hD ω hω (hw.mono (by omega))
    obtain ⟨m₃, k3⟩ := chart_low hs hω H' hκ (q + 1)
    refine ⟨D.m + m₁ + m₂ + m₃, m₃ + 1, by positivity, fun j n hj => ?_⟩
    have w1 : Win ω₀ (D.m + m₁ + m₂) j n := (hj.mono (by omega)).trans hw
    obtain ⟨ψ, c1⟩ := k1 j n (w1.mono (by omega))
    exact (dsc_anti (by omega) j n).trans ((k2 j n (w1.mono (by omega)) ψ c1).trans (k3 j n (hj.mono (by omega)) ψ c1))
  choose m hm using loc
  obtain ⟨Ω, hΩ⟩ := cover m
  set q := Ω.sup m with hq
  have loc' : ∀ ω : {ω // Bd b ω}, ∃ (m' : ℕ) (C : ℝ), 0 < C ∧ ∀ (j : Tr b B δ θ) n, Win ω.1 m' j n → dsc q j n ≤ C * dsc (q + 1) j n := fun ⟨ω, hω⟩ => by
    obtain ⟨ω₀, h1, h2⟩ := hΩ ω hω
    exact hm ω₀ q (Finset.le_sup h1) ω hω h2
  choose m' C hC H using loc'
  obtain ⟨Ω', hΩ'⟩ := cover m'
  obtain ⟨C₀, hC₀, h1⟩ := fin_up Ω' C
  -- the first levels
  choose c hc hcl using diam_low b
  obtain ⟨c₀, hc₀, h2⟩ := fin_low (Finset.range (Ω'.sup m' + q + 3)) c hc
  set D₀ := diam ((𝕋).copy []) with hD₀
  have hD0 : 0 < D₀ := copy_pos []
  refine ⟨1 + C₀ + D₀ / c₀, by have : 0 < D₀ / c₀ := by positivity
                               linarith, fun x l hx hl n => ?_⟩
  have hd := copy_pos ((𝕋).pre l (n + 1))
  have hq0 : 0 < D₀ / c₀ := by positivity
  by_cases hn : n < Ω'.sup m' + q + 1
  · have h3 : c₀ ≤ diam ((𝕋).copy ((𝕋).pre l (n + 1))) := (h2 (n + 1) (Finset.mem_range.2 (by omega))).trans (hcl _ _ ((𝕋).pre_length _ _) (pre_per hl _))
    have h4 : diam ((𝕋).copy ((𝕋).pre l n)) ≤ D₀ := diam_mono (by have := (𝕋).copy_append_subset [] ((𝕋).pre l n); simpa using this) (copy_bdd _)
    calc _ ≤ D₀ := h4
      _ = D₀ / c₀ * c₀ := by field_simp
      _ ≤ (1 + C₀ + D₀ / c₀) * diam ((𝕋).copy ((𝕋).pre l (n + 1))) := by gcongr; linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 + q := ⟨n - 1 - q, by omega⟩
    obtain ⟨T, rfl, rfl⟩ := hT.tr hx hl
    obtain ⟨ω₀, h3, h4⟩ := hΩ' (seen T.l k) fun p => hl _
    have h5 := H ω₀ T k ((win_seen ((Finset.le_sup h3).trans (by omega : Ω'.sup m' ≤ k))).trans h4)
    refine h5.trans ?_
    have h6 : (0 : ℝ) ≤ dsc (q + 1) T k := diam_nonneg
    exact mul_le_mul_of_nonneg_right ((h1 _ h3).trans (by linarith)) h6

/-! ## 2. Limits -/

/-- **a sequence whose quotients are exponentially near `1` converges**, with the same rate -/
lemma geo_lim {u : ℕ → ℂ} {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hr1 : r < 1) {n₁ : ℕ} (hn₁ : 4 * C * r ^ n₁ ≤ 1 - r) (h0 : ∀ n, u n ≠ 0) (h : ∀ n ≥ n₁, ‖u (n + 1) / u n - 1‖ ≤ C * r ^ n) :
    ∃ a, ∀ n ≥ n₁, ‖a / u n - 1‖ ≤ 2 * C / (1 - r) * r ^ n := by
  have hr' : 0 < 1 - r := by linarith
  have hd : ∀ n ≥ n₁, ‖u (n + 1) - u n‖ ≤ C * r ^ n * ‖u n‖ := fun n hn => by
    have h1 := h n hn
    rwa [div_sub_one (h0 n), norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 n))] at h1
  have key : ∀ n ≥ n₁, ∀ k, ‖u (n + k) - u n‖ ≤ 2 * C / (1 - r) * r ^ n * (1 - r ^ k) * ‖u n‖ := fun n hn k => by
    have hs : 2 * C / (1 - r) * r ^ n ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr']
      have : C * r ^ n ≤ C * r ^ n₁ := by gcongr 1; exact pow_le_pow_of_le_one hr.le hr1.le hn
      have : 0 < C * r ^ n₁ := by positivity
      linarith
    induction k with
    | zero => simp
    | succ k ih =>
      have hrk : 0 < r ^ k := by positivity
      have hrk1 : r ^ k ≤ 1 := pow_le_one₀ hr.le hr1.le
      have h1 : ‖u (n + k)‖ ≤ 2 * ‖u n‖ := by
        have h2 : 2 * C / (1 - r) * r ^ n * (1 - r ^ k) * ‖u n‖ ≤ 1 / 2 * 1 * ‖u n‖ := by gcongr; linarith
        linarith [norm_sub_norm_le (u (n + k)) (u n), norm_nonneg (u n)]
      have h3 := hd (n + k) (by omega)
      have h4 : C * r ^ (n + k) * ‖u (n + k)‖ ≤ C * r ^ (n + k) * (2 * ‖u n‖) := by gcongr
      calc _ ≤ ‖u (n + k + 1) - u (n + k)‖ + ‖u (n + k) - u n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * r ^ (n + k) * (2 * ‖u n‖) + 2 * C / (1 - r) * r ^ n * (1 - r ^ k) * ‖u n‖ := add_le_add (h3.trans h4) ih
        _ = _ := by rw [pow_add, pow_succ]; field_simp; ring
  have hc : CauchySeq u := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    have ht : Tendsto (fun n => 2 * C / (1 - r) * r ^ n * (2 * ‖u n₁‖)) atTop (𝓝 (2 * C / (1 - r) * 0 * (2 * ‖u n₁‖))) := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul _).mul_const _
    rw [mul_zero, zero_mul] at ht
    obtain ⟨n, h1, h2⟩ := ((ht.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop n₁)).exists
    refine ⟨n, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h2
    have hs : 2 * C / (1 - r) * r ^ n₁ ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr']
      have : 0 < C * r ^ n₁ := by positivity
      linarith
    have h3 : ‖u (n₁ + k')‖ ≤ 2 * ‖u n₁‖ := by
      have h4 := key n₁ le_rfl k'
      have h5 : 0 < r ^ k' := by positivity
      have h6 : r ^ k' ≤ 1 := pow_le_one₀ hr.le hr1.le
      have h7 : 2 * C / (1 - r) * r ^ n₁ * (1 - r ^ k') * ‖u n₁‖ ≤ 1 / 2 * 1 * ‖u n₁‖ := by gcongr; linarith
      linarith [norm_sub_norm_le (u (n₁ + k')) (u n₁), norm_nonneg (u n₁)]
    rw [dist_eq_norm]
    refine ((key _ h2 k).trans ?_).trans_lt h1
    have h5 : 0 < r ^ k := by positivity
    calc _ ≤ 2 * C / (1 - r) * r ^ (n₁ + k') * 1 * (2 * ‖u n₁‖) := by gcongr; linarith
      _ = _ := by rw [mul_one]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, fun n hn => ?_⟩
  have hp := norm_pos_iff.2 (h0 n)
  rw [div_sub_one (h0 n), norm_div, div_le_iff₀ hp]
  have h1 : Tendsto (fun k => ‖u (n + k) - u n‖) atTop (𝓝 ‖a - u n‖) := ((ha.comp (tendsto_add_atTop_nat n |>.congr fun k => Nat.add_comm _ _)).sub_const _).norm
  refine le_of_tendsto h1 (.of_forall fun k => (key n hn k).trans ?_)
  have h5 : 0 < r ^ k := by positivity
  calc _ ≤ 2 * C / (1 - r) * r ^ n * 1 * ‖u n‖ := by gcongr; linarith
    _ = _ := by rw [mul_one]

/-! ## 3. The theorem -/

/-- a center of the copy far from `x` -/
lemma exists_far (w : List (𝕋).P) (x : M) : ∃ y ∈ Idx, diam ((𝕋).copy w) / 4 ≤ ‖((𝕋).comp w y - x : ℂ)‖ := by
  by_contra! hcon
  have hd := copy_pos w
  have h1 : ∀ y : M, dist ((𝕋).comp w y : ℂ) x ≤ diam ((𝕋).copy w) / 4 := copy_far w fun y hy => by rw [dist_eq_norm]; exact (hcon y (.inr hy)).le
  have h2 : diam ((𝕋).copy w) ≤ diam ((𝕋).copy w) / 2 := diam_le_of_forall_dist_le (by positivity) fun p ⟨y, hy⟩ q ⟨y', hy'⟩ => by
    rw [← hy, ← hy', Subtype.dist_eq]
    linarith [dist_triangle_right ((𝕋).comp w y : ℂ) ((𝕋).comp w y') x, h1 y, h1 y']
  linarith

/-- the letters of the point of the copy that is sent to `x` -/
lemma itin_down {x x' : M} {l : ℕ → (𝕋).P} (hx : (𝕋).Itin x l) {n : ℕ} (h : (𝕋).comp ((𝕋).pre l n) x' = x) : (𝕋).Itin x' fun k => l (n + k) := fun k => by
  obtain ⟨y, hy⟩ := hx (n + k)
  rw [(𝕋).pre_add, (𝕋).comp_append, ← h] at hy
  exact ⟨y, (𝕋).comp_injective _ hy⟩

/-- **Conformality of the tuning maps along the small copies**: for `x` of type `≤ b` with the letters `l` and a letter `i` with period `≤ b` there is `a` with `1/C ≤ |a| ≤ C`, and `τ_i z = τ_i x + a (z - x) + O(rⁿ) (z - x)` for all points `z` of the copy of depth `n ≥ n₀` around `x`. The numbers `C`, `r < 1`, `n₀` depend only on `b`. -/
theorem self_sim (b : ℕ) : ∃ (C r : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ i, (𝕋).period i ≤ b →
    ∃ a : ℂ, C⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ C ∧ ∀ n ≥ n₀, ∀ z ∈ (𝕋).copy ((𝕋).pre l n), ‖((𝕋).τ i z - (𝕋).τ i x - a * (z - x) : ℂ)‖ ≤ C * r ^ n * ‖(z - x : ℂ)‖ := by
  obtain ⟨K, hK, hstep⟩ := diam_step b
  obtain ⟨C₁, r, n₀, hC₁, hr, hr1, hcmp⟩ := copy_var b (κ := 4 * K) (by linarith)
  obtain ⟨C₂, r₂, hC₂, hr₂, hr₂', hexp⟩ := copy_exp b
  have hr' : 0 < 1 - r := by linarith
  obtain ⟨n₂, hn₂⟩ := rate_small (C := 4 * C₁) hr hr1 hr'
  set C₃ := 2 * C₁ / (1 - r) with hC₃
  have hC3 : 0 < C₃ := by positivity
  obtain ⟨n₃, hn₃⟩ := rate_small (C := 4 * (C₁ + C₃)) hr hr1 one_pos
  set n₁ := n₀ + n₂ + n₃ with hn₁
  obtain ⟨c₁, hc₁, hlow⟩ := diam_low b n₁
  obtain ⟨c₂, hc₂, hinj⟩ := tau_low b (by positivity : 0 < c₁ / 4)
  set A : ℝ := 24 / c₁ + 8 / c₂ with hA
  have hA0 : 0 < A := by positivity
  have hAc : 0 < 24 / c₁ := by positivity
  have hAc' : 0 < 8 / c₂ := by positivity
  set E : ℝ := 2 * C₁ + 2 * C₃ + 2 * C₁ with hE
  refine ⟨A * (1 + E), r, n₁, by positivity, hr, hr1, fun x l hx hl i hi => ?_⟩
  -- the reference points
  have hv := fun n => exists_far ((𝕋).pre l n) x
  choose w hw hfar using hv
  set v : ℕ → M := fun n => (𝕋).comp ((𝕋).pre l n) (w n) with hvd
  set d : ℕ → ℝ := fun n => diam ((𝕋).copy ((𝕋).pre l n)) with hd
  have hd0 : ∀ n, 0 < d n := fun n => copy_pos _
  have hdist : ∀ n, ∀ z ∈ (𝕋).copy ((𝕋).pre l n), ‖(z - x : ℂ)‖ ≤ d n := fun n z hz => by
    rw [← dist_eq_norm]; exact dist_le_diam_of_mem (copy_bdd _) hz (hx n)
  have hanti : ∀ {m n}, m ≤ n → d n ≤ d m := fun h => diam_mono (pre_le h) (copy_bdd _)
  have hvx : ∀ n, v n ≠ x := fun n h => by
    have h1 := hfar n
    rw [show (𝕋).comp ((𝕋).pre l n) (w n) = x from h, sub_self, norm_zero] at h1
    linarith [hd0 n]
  have hsub : ∀ {z : M}, z ≠ x → (z - x : ℂ) ≠ 0 := fun h => sub_ne_zero.2 fun e => h (Subtype.ext e)
  have hsub' : ∀ {z : M}, z ≠ x → ((𝕋).τ i z - (𝕋).τ i x : ℂ) ≠ 0 := fun h => sub_ne_zero.2 fun e => h ((𝕋).inj i (Subtype.ext e))
  set R : M → ℂ := fun z => ((𝕋).τ i z - (𝕋).τ i x : ℂ) / (z - x) with hR
  have hR0 : ∀ {z : M}, z ≠ x → R z ≠ 0 := fun h => div_ne_zero (hsub' h) (hsub h)
  have deep : ∀ {n N : ℕ}, n ≤ N → ∃ w' ∈ Idx, v N = (𝕋).comp ((𝕋).pre l n) w' := fun {n N} h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨(𝕋).comp ((𝕋).pre (fun j => l (n + j)) k) (w (n + k)), idx_comp _ (hw _), by simp only [hvd]; rw [(𝕋).pre_add, (𝕋).comp_append]; rfl⟩
  have hK0 : 0 < K := by linarith
  -- two points at comparable distances
  have cmp : ∀ n ≥ n₀, ∀ N ≥ n, ∀ w' ∈ Idx, ∀ z : M, z = (𝕋).comp ((𝕋).pre l n) w' → z ≠ x → d (N + 1) / 4 ≤ ‖(z - x : ℂ)‖ → ‖(z - x : ℂ)‖ ≤ d N → ‖R z / R (v N) - 1‖ ≤ C₁ * r ^ n := fun n hn N hN w' hw' z hz hzx h1 h2 => by
    obtain ⟨w'', a1, a2⟩ := deep hN
    have h3 : d N / 4 ≤ ‖(v N - x : ℂ)‖ := hfar N
    have h4 : ‖(v N - x : ℂ)‖ ≤ d N := hdist N _ ⟨w N, rfl⟩
    have h5 : d N ≤ K * d (N + 1) := hstep x l hx hl N
    have h6 : K * d (N + 1) ≤ K * (4 * ‖(z - x : ℂ)‖) := by gcongr; linarith
    have h7 : 4 * ‖(v N - x : ℂ)‖ ≤ K * (4 * ‖(v N - x : ℂ)‖) := le_mul_of_one_le_left (by positivity) hK
    have h8 := hcmp x l hx hl i hi n hn w' hw' w'' a1 z (v N) hz a2 hzx (hvx N) (by linarith) (by linarith)
    have e : R z / R (v N) = ((𝕋).τ i z - (𝕋).τ i x : ℂ) / ((𝕋).τ i (v N) - (𝕋).τ i x) / ((z - x) / (v N - x)) := by simp only [hR]; field_simp
    rw [e]; exact h8
  obtain ⟨a, ha⟩ := geo_lim (u := fun n => R (v n)) hC₁ hr hr1 (n₁ := n₁) (hn₂ n₁ (by omega)) (fun n => hR0 (hvx n)) fun n hn => by
    obtain ⟨w', a1, a2⟩ := deep (n := n) (N := n + 1) (by omega)
    exact cmp n (by omega) n le_rfl w' a1 (v (n + 1)) a2 (hvx _) (hfar (n + 1)) (hdist n _ ⟨w', a2.symm⟩)
  have hsm : ∀ n ≥ n₁, 4 * (C₁ + C₃) * r ^ n ≤ 1 := fun n hn => hn₃ n (by omega)
  have hrn : ∀ n : ℕ, 0 < r ^ n := fun n => by positivity
  have ha' : ∀ n ≥ n₁, ‖a / R (v n) - 1‖ ≤ 1 / 2 := fun n hn => (ha n hn).trans (by have := hsm n hn; have := mul_pos hC₁ (hrn n); linarith)
  -- the bounds of `a`
  have hRp := norm_pos_iff.2 (hR0 (hvx n₁))
  have b1 : ‖a‖ ≤ 3 / 2 * ‖R (v n₁)‖ := by
    have h1 := norm_add_le (a / R (v n₁) - 1) 1
    rw [sub_add_cancel, norm_one, norm_div, div_le_iff₀ hRp] at h1
    refine h1.trans ?_
    gcongr; linarith [ha' n₁ le_rfl]
  have b2 : ‖R (v n₁)‖ ≤ 2 * ‖a‖ := by
    have h1 := half_le (ha' n₁ le_rfl) le_rfl
    rw [norm_div, le_div_iff₀ hRp] at h1; linarith
  have hM : ∀ p q : M, ‖(p - q : ℂ)‖ ≤ 4 := fun p q => (norm_sub_le _ _).trans (by linarith [mem_closedBall_zero_iff.1 (M_subset p.2), mem_closedBall_zero_iff.1 (M_subset q.2)])
  have b3 : c₁ / 4 ≤ ‖(v n₁ - x : ℂ)‖ := (by have := hlow _ ((𝕋).pre_length l n₁) (pre_per hl _); linarith : c₁ / 4 ≤ d n₁ / 4).trans (hfar n₁)
  have b4 : c₂ ≤ ‖((𝕋).τ i (v n₁) - (𝕋).τ i x : ℂ)‖ := by
    have := hinj i hi (v n₁) x (by rw [Subtype.dist_eq, dist_eq_norm]; exact b3)
    rwa [Subtype.dist_eq, dist_eq_norm] at this
  have b5 : ‖R (v n₁)‖ ≤ 16 / c₁ := by
    simp only [hR]; rw [norm_div]
    calc _ ≤ 4 / (c₁ / 4) := by gcongr; exact hM _ _
      _ = _ := by field_simp; norm_num
  have b6 : c₂ / 4 ≤ ‖R (v n₁)‖ := by
    simp only [hR]; rw [norm_div]
    exact div_le_div₀ (norm_nonneg _) b4 (norm_pos_iff.2 (hsub (hvx _))) (hM _ _)
  have a1 : ‖a‖ ≤ A := b1.trans (by
    have : 3 / 2 * (16 / c₁) = 24 / c₁ := by ring
    linarith)
  have a2 : A⁻¹ ≤ ‖a‖ := by
    have h1 : A⁻¹ ≤ (8 / c₂)⁻¹ := inv_anti₀ hAc' (by linarith)
    rw [inv_div] at h1; linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) a2)
  have hE0 : 0 < E := by positivity
  have hAE : A ≤ A * (1 + E) := le_mul_of_one_le_right hA0.le (by linarith)
  refine ⟨a, (inv_anti₀ hA0 hAE).trans a2, a1.trans hAE, fun n hn z hz => ?_⟩
  obtain ⟨x', hx'⟩ := hx n
  obtain ⟨w', rfl⟩ := hz
  have key := from_idx (itin_down hx hx') (i :: (𝕋).pre l n) ((𝕋).pre l n) a (E := A * (1 + E) * r ^ n) (fun w₁ hw₁ => ?_) w'
  · have e1 : ∀ p, (𝕋).comp (i :: (𝕋).pre l n) p = (𝕋).τ i ((𝕋).comp ((𝕋).pre l n) p) := fun p => rfl
    rw [e1, e1, hx'] at key; exact key
  have e1 : ∀ p, (𝕋).comp (i :: (𝕋).pre l n) p = (𝕋).τ i ((𝕋).comp ((𝕋).pre l n) p) := fun p => rfl
  rw [e1, e1, hx']
  set z := (𝕋).comp ((𝕋).pre l n) w₁ with hz
  rcases eq_or_ne z x with h | hzx
  · rw [h]; simp
  -- the scale of `z`
  have hzp := norm_pos_iff.2 (hsub hzx)
  have ht : Tendsto (fun k => d (n + k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => C₂ * r₂ ^ (n + k)) atTop (𝓝 (C₂ * 0)) := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr₂.le hr₂').comp (tendsto_add_atTop_nat n |>.congr fun k => Nat.add_comm _ _)).const_mul _
    rw [mul_zero] at h1
    exact squeeze_zero (fun k => (hd0 _).le) (fun k => by have := hexp _ (pre_per hl (n + k)); rwa [(𝕋).pre_length] at this) h1
  classical
  have hP : ∃ k, d (n + k) < ‖(z - x : ℂ)‖ := (ht.eventually (gt_mem_nhds hzp)).exists
  have hk1 := Nat.find_spec hP
  have hk2 := fun k h => Nat.find_min (m := k) hP h
  set k := Nat.find hP with hk
  have hk0 : k ≠ 0 := fun h => by
    rw [h] at hk1; exact absurd (hdist n z ⟨w₁, rfl⟩) (not_le.2 hk1)
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have h1 := cmp n (by omega) (n + k') (by omega) w₁ hw₁ z hz hzx (by
    rw [hk', Nat.succ_eq_add_one, ← Nat.add_assoc] at hk1
    linarith [hd0 (n + k' + 1)]) (not_lt.1 (hk2 k' (by omega)))
  have h2 := (ha (n + k') (by omega)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le (Nat.le_add_right n k')) hC3.le)
  have h3 := hsm n hn
  have p1 := mul_pos hC₁ (hrn n)
  have p2 := mul_pos hC3 (hrn n)
  have h4 := one_mul' h1 (one_inv' h2 (by linarith)) (by linarith)
  have e2 : R z / R (v (n + k')) * (a / R (v (n + k')))⁻¹ = R z / a := by
    have := hR0 (hvx (n + k'))
    field_simp
  rw [e2] at h4
  have e3 : ((𝕋).τ i z - (𝕋).τ i x - a * (z - x) : ℂ) = a * (R z / a - 1) * (z - x) := by
    have := hsub hzx
    simp only [hR]; field_simp
  rw [e3, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  calc ‖a‖ * ‖R z / a - 1‖ ≤ A * (E * r ^ n) := by
        gcongr
        refine h4.trans ?_
        rw [hE]; nlinarith
    _ ≤ A * (1 + E) * r ^ n := by nlinarith [mul_pos hA0 (hrn n)]

end MLC.Ar

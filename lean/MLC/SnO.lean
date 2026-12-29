module

public import MLC.SnN
public import MLC.SnC

@[expose] public section

/-! # Self-similarity of the Mandelbrot set at parameters of bounded type

**`self_sim_all`: for `x` of type `≤ b` and a letter `i` with period `≤ b` there is `a ≠ 0` with `τ_i z = τ_i x + a (z - x) + O(|z - x|^(1 + δ))` for ALL `z ∈ M`**, with `δ` and the constants depending only on `b`.

For `z` in the small copies around `x` this is `self_sim`. In general let `d_N` be the size of the copy of depth `N` around `x`, `|z - x| ≍ d_N`. There is a point `v` of the copy of depth `N/2` with `|z - v| ≤ C κ^(N/2) |z - x|` (`WU.near`); `self_sim` holds at `v`, and `|τ_i z - τ_i v|` is small, compared to `|τ_i z - τ_i x|`, as `τ_i` is quasisymmetric (`tau_unif`). This is done for `z ∈ ∂M` and centers, the maximum principle gives the other points. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

lemma m_bdd (z w : M) : ‖(z - w : ℂ)‖ ≤ 4 := by
  have h : ∀ z : M, ‖(z : ℂ)‖ ≤ 2 := fun z => mem_closedBall_zero_iff.1 (M_subset z.2)
  exact (norm_sub_le _ _).trans (by linarith [h z, h w])

/-- the estimate from a point `v` near `z` -/
lemma sim_via {b : ℕ} {i : (𝕋).P} {K A ρ : ℝ} (hK : 1 ≤ K) (hA : 1 ≤ A) {x z v : M} (hQ : Qsm K A i (ball x ρ)) (hx : x ∈ Idx) (hz : z ∈ Idx) (hv : v ∈ Idx) (hzx : z ≠ x) (dz : dist z x < ρ) (dv : dist v x < ρ) {C₁ e₁ s : ℝ} {a : ℂ} (hC₁ : 0 < C₁) (ha : ‖a‖ ≤ C₁)
    (h1 : ‖((𝕋).τ i v - (𝕋).τ i x - a * (v - x) : ℂ)‖ ≤ C₁ * e₁ * ‖(v - x : ℂ)‖) (he0 : 0 ≤ e₁) (he1 : e₁ ≤ 1) (hs : ‖(z - v : ℂ)‖ ≤ s * ‖(z - x : ℂ)‖) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : K * s ^ A⁻¹ ≤ 1 / 2) :
    ‖((𝕋).τ i z - (𝕋).τ i x - a * (z - x) : ℂ)‖ ≤ (8 * C₁ * (K * s ^ A⁻¹) + 2 * C₁ * e₁ + C₁ * s) * ‖(z - x : ℂ)‖ := by
  have hd : 0 < ‖(z - x : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hzx (Subtype.ext h))
  have hρ : 0 < ρ := dist_nonneg.trans_lt dz
  set d := ‖(z - x : ℂ)‖ with hdd
  have hg0 : 0 ≤ K * s ^ A⁻¹ := by positivity
  have h2 : ‖((𝕋).τ i z - (𝕋).τ i v : ℂ)‖ ≤ K * s ^ A⁻¹ * ‖((𝕋).τ i z - (𝕋).τ i x : ℂ)‖ := by
    refine (hQ z dz v dv x (mem_ball_self hρ) hz hv hx hzx).trans ?_
    gcongr
    rw [← gg_small hA hs0 hs1]
    exact gg_mono hA (by positivity) ((div_le_iff₀ hd).2 hs)
  have h3 : ‖(v - x : ℂ)‖ ≤ 2 * d := by
    have e : (v - x : ℂ) = (z - x) - (z - v) := by ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    have : s * d ≤ 1 * d := by gcongr
    linarith
  have h4 : ‖((𝕋).τ i v - (𝕋).τ i x : ℂ)‖ ≤ 4 * C₁ * d := by
    have e : ((𝕋).τ i v - (𝕋).τ i x : ℂ) = ((𝕋).τ i v - (𝕋).τ i x - a * (v - x)) + a * (v - x) := by ring
    rw [e]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h5 : C₁ * e₁ * ‖(v - x : ℂ)‖ ≤ C₁ * 1 * (2 * d) := by gcongr
    have h6 : ‖a‖ * ‖(v - x : ℂ)‖ ≤ C₁ * (2 * d) := by gcongr
    linarith
  have h5 : ‖((𝕋).τ i z - (𝕋).τ i x : ℂ)‖ ≤ 8 * C₁ * d := by
    have e : ((𝕋).τ i z - (𝕋).τ i x : ℂ) = ((𝕋).τ i z - (𝕋).τ i v) + ((𝕋).τ i v - (𝕋).τ i x) := by ring
    have h6 := norm_add_le ((𝕋).τ i z - (𝕋).τ i v : ℂ) ((𝕋).τ i v - (𝕋).τ i x)
    rw [← e] at h6
    have h7 : K * s ^ A⁻¹ * ‖((𝕋).τ i z - (𝕋).τ i x : ℂ)‖ ≤ 1 / 2 * ‖((𝕋).τ i z - (𝕋).τ i x : ℂ)‖ := by gcongr
    linarith
  have e : ((𝕋).τ i z - (𝕋).τ i x - a * (z - x) : ℂ) = ((𝕋).τ i z - (𝕋).τ i v) + ((𝕋).τ i v - (𝕋).τ i x - a * (v - x)) - a * (z - v) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul]
  have q1 : ‖((𝕋).τ i z - (𝕋).τ i v : ℂ)‖ ≤ K * s ^ A⁻¹ * (8 * C₁ * d) := h2.trans (by gcongr)
  have q2 : C₁ * e₁ * ‖(v - x : ℂ)‖ ≤ C₁ * e₁ * (2 * d) := by gcongr
  have q3 : ‖a‖ * ‖(z - v : ℂ)‖ ≤ C₁ * (s * d) := by gcongr
  linarith

/-- **self-similarity at the points of `∂M` and the centers**, with powers -/
theorem self_sim_idx (b : ℕ) : ∃ (C : ℝ) (q : ℕ), 1 ≤ C ∧ 0 < q ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ i, (𝕋).period i ≤ b →
    ∃ a : ℂ, C⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ C ∧ ∀ z ∈ Idx, ‖((𝕋).τ i z - (𝕋).τ i x - a * (z - x) : ℂ)‖ ^ q ≤ C * ‖(z - x : ℂ)‖ ^ (q + 1) := by
  obtain ⟨C₁, r₁, n₀, hC₁, hr₁, hr₁', hsim⟩ := self_sim b
  obtain ⟨D₀, hD₀, hD'⟩ := diam_step b
  set D := max D₀ 2 with hDd
  have hD2 : 2 ≤ D := le_max_right _ _
  have hD : ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n, diam ((𝕋).copy ((𝕋).pre l n)) ≤ D * diam ((𝕋).copy ((𝕋).pre l (n + 1))) := fun x l h1 h2 n => (hD' x l h1 h2 n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg)
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tcv b
  have hT : HT b B δ θ := hT
  obtain ⟨r, ε₀, B', δ', θ', τ, H⟩ := exists_wu b B K.hδ K.hθ
  obtain ⟨J, C₂, κ, hC₂, hκ, hκ1, hnear⟩ := H.near K hT
  obtain ⟨K₃, A, ρ₃, hK₃, hA, hρ₃, hqs⟩ := tau_unif b
  obtain ⟨Ce, re, hCe, hre, hre1, hexp⟩ := copy_exp b
  obtain ⟨c₀, hc₀, hlow⟩ := diam_low b 1
  -- constants
  set C₄ := C₂ * D * (J + 1) with hC₄
  have hC₄0 : 0 < C₄ := by positivity
  set σ := κ ^ A⁻¹ with hσ
  have hA0 : 0 < A⁻¹ := by positivity
  have hσ0 : 0 < σ := Real.rpow_pos_of_pos hκ _
  have hσ1 : σ < 1 := Real.rpow_lt_one hκ.le hκ1 hA0
  set C₅ := K₃ * C₄ ^ A⁻¹ with hC₅
  have hC₅0 : 0 < C₅ := by have := Real.rpow_pos_of_pos hC₄0 A⁻¹; positivity
  have hpw : ∀ k : ℕ, K₃ * (C₄ * κ ^ k) ^ A⁻¹ = C₅ * σ ^ k := fun k => by
    rw [Real.mul_rpow hC₄0.le (by positivity), ← Real.rpow_natCast κ k, ← Real.rpow_mul hκ.le, mul_comm (k : ℝ), Real.rpow_mul hκ.le, Real.rpow_natCast, hC₅]; ring
  set μ := max σ (max r₁ κ) with hμ
  have hμ0 : 0 < μ := hσ0.trans_le (le_max_left _ _)
  have hμ1 : μ < 1 := max_lt hσ1 (max_lt hr₁' hκ1)
  obtain ⟨q', hq'⟩ := exists_pow_lt_of_lt_one (show 0 < (D ^ 2)⁻¹ by positivity) hμ1
  set q := q' + 1 with hqd
  have hq : μ ^ q ≤ (D ^ 2)⁻¹ := (pow_le_pow_of_le_one hμ0.le hμ1.le (Nat.le_succ _)).trans hq'.le
  have tz : ∀ {c t : ℝ}, 0 < t → t < 1 → Tendsto (fun k : ℕ => c * t ^ k) atTop (𝓝 0) := fun {c t} h1 h2 => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h1.le h2).const_mul c
    rwa [mul_zero] at this
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (J + n₀)).and (((tz (c := C₄) hκ hκ1).eventually_le_const one_pos).and (((tz (c := C₅) hσ0 hσ1).eventually_le_const one_half_pos).and ((tz (c := Ce) hre hre1).eventually_lt_const hρ₃))))
  obtain ⟨c₁, hc₁, hlow₁⟩ := diam_low b (2 * k₀ + 1)
  set C₆ := 8 * C₁ * C₅ + 2 * C₁ + C₁ * C₄ with hC₆
  have hC₆0 : 0 < C₆ := by positivity
  set C₇ := C₆ ^ q * (D ^ 2 * (J + 1) / c₀) with hC₇
  set η := c₁ / (J + 1) with hη
  have hη0 : 0 < η := by positivity
  set C₈ := (4 + 4 * C₁) ^ q / η ^ (q + 1) with hC₈
  have hC₇0 : 0 < C₇ := by positivity
  have hC₈0 : 0 < C₈ := by positivity
  refine ⟨1 + C₁ + C₇ + C₈, q, by linarith, Nat.succ_pos _, fun x l hx hl i hi => ?_⟩
  obtain ⟨a, ha1, ha2, ha⟩ := hsim x l hx hl i hi
  refine ⟨a, (inv_anti₀ hC₁ (by linarith)).trans ha1, ha2.trans (by linarith), fun z hz => ?_⟩
  rcases eq_or_ne z x with rfl | hzx
  · simp [hqd]
  have hd : 0 < ‖(z - x : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hzx (Subtype.ext h))
  set d := ‖(z - x : ℂ)‖ with hdd
  have fin : ∀ {X : ℝ}, 0 ≤ X → X ≤ C₇ + C₈ → X * d ^ (q + 1) ≤ (1 + C₁ + C₇ + C₈) * d ^ (q + 1) := fun h1 h2 => by gcongr; linarith
  obtain ⟨j, rfl, rfl⟩ := hT.tr hx hl
  have hJ1 : (0 : ℝ) < J + 1 := by positivity
  by_cases hbig : dsc 0 j (2 * k₀) / (J + 1) < d
  · -- far from `x`
    have h1 : η ≤ d := le_trans (by rw [hη]; gcongr; exact hlow₁ _ ((𝕋).pre_length _ _) (pre_per hl _)) hbig.le
    have h2 : ‖((𝕋).τ i z - (𝕋).τ i j.x - a * (z - j.x) : ℂ)‖ ≤ 4 + 4 * C₁ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h3 : ‖a‖ * ‖(z - j.x : ℂ)‖ ≤ C₁ * 4 := by gcongr; exact m_bdd _ _
      linarith [m_bdd ((𝕋).τ i z) ((𝕋).τ i j.x)]
    refine le_trans ?_ (fin hC₈0.le (by linarith))
    calc _ ≤ (4 + 4 * C₁) ^ q := by gcongr
      _ = C₈ * η ^ (q + 1) := by rw [hC₈]; field_simp
      _ ≤ _ := by gcongr
  -- the scale of `z`
  have hex : ∃ k, dsc 0 j (2 * k₀ + k) / (J + 1) < d := by
    obtain ⟨k, hk⟩ := ((tz (c := Ce) hre hre1).eventually_lt_const hd).exists
    refine ⟨k, (div_le_self diam_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J])).trans_lt (lt_of_le_of_lt ?_ hk)⟩
    refine (hexp _ (pre_per hl _)).trans ?_
    rw [(𝕋).pre_length]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hre.le hre1.le (by omega)) hCe.le
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hbig (by have := Nat.find_spec hex; rwa [h] at this)
  have hlt := Nat.find_spec hex
  rw [hn] at hlt
  have hge : d ≤ dsc 0 j (2 * k₀ + n) / (J + 1) := not_lt.1 (Nat.find_min hex (by omega))
  set k := (2 * k₀ + n) / 2 with hk
  set m := (2 * k₀ + n) - k with hm
  have hmk : m + k = 2 * k₀ + n := by omega
  have hkm : k ≤ m := by omega
  obtain ⟨k1, k2, k3, k4⟩ := hk₀ k (by omega)
  rw [← hmk] at hge
  obtain ⟨v, hv, hvc, hzv⟩ := hnear j m k (by omega) z hz hge
  have hdm : dsc 0 j (m + k) ≤ D * (J + 1) * d := by
    have h1 : dsc 0 j (m + k) ≤ D * dsc 0 j (2 * k₀ + (n + 1)) := by rw [hmk]; exact hD _ _ hx hl _
    have h2 := (div_lt_iff₀ hJ1).1 hlt
    calc _ ≤ _ := h1
      _ ≤ D * (d * (J + 1)) := by gcongr
      _ = _ := by ring
  have hs : ‖(z - v : ℂ)‖ ≤ C₄ * κ ^ k * d := hzv.trans (by
    calc C₂ * κ ^ k * dsc 0 j (m + k) ≤ C₂ * κ ^ k * (D * (J + 1) * d) := by gcongr
      _ = _ := by rw [hC₄]; ring)
  have hsz : ∀ L, k ≤ L → diam ((𝕋).copy ((𝕋).pre j.l L)) < ρ₃ := fun L hL => by
    refine (hexp _ (pre_per hl _)).trans_lt (lt_of_le_of_lt ?_ k4)
    rw [(𝕋).pre_length]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hre.le hre1.le hL) hCe.le
  have dz : dist z j.x < ρ₃ := by
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (hge.trans (div_le_self diam_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) J]))).trans_lt (hsz _ (by omega))
  have dv : dist v j.x < ρ₃ := (dist_le_diam_of_mem (copy_bdd _) hvc (tr_mem j _)).trans_lt (hsz _ (by omega))
  have h1 := sim_via (b := b) hK₃ hA (hqs j.x ⟨_, hx, hl⟩ i hi) (.inl (itin_frontier hx)) hz hv hzx dz dv hC₁ ha2 (ha (m + 1) (by omega) v hvc) (by positivity) (pow_le_one₀ hr₁.le hr₁'.le) hs (by positivity) k2 (by rw [hpw]; exact k3)
  rw [hpw] at h1
  have h2 : ‖((𝕋).τ i z - (𝕋).τ i j.x - a * (z - j.x) : ℂ)‖ ≤ C₆ * μ ^ k * d := h1.trans (by
    have e1 : σ ^ k ≤ μ ^ k := by gcongr; exact le_max_left _ _
    have e2 : r₁ ^ (m + 1) ≤ μ ^ k := (pow_le_pow_of_le_one hr₁.le hr₁'.le (by omega : k ≤ m + 1)).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
    have e3 : κ ^ k ≤ μ ^ k := by gcongr; exact (le_max_right _ _).trans (le_max_right _ _)
    have e4 : 8 * C₁ * (C₅ * σ ^ k) + 2 * C₁ * r₁ ^ (m + 1) + C₁ * (C₄ * κ ^ k) ≤ 8 * C₁ * (C₅ * μ ^ k) + 2 * C₁ * μ ^ k + C₁ * (C₄ * μ ^ k) := by gcongr
    have e5 : 8 * C₁ * (C₅ * μ ^ k) + 2 * C₁ * μ ^ k + C₁ * (C₄ * μ ^ k) = C₆ * μ ^ k := by rw [hC₆]; ring
    exact mul_le_mul_of_nonneg_right (e4.trans e5.le) hd.le)
  -- the scale in terms of `d`
  have h3 : c₀ ≤ D ^ (2 * k + 2) * ((J + 1) * d) := by
    have g : ∀ L, dsc 0 j 0 ≤ D ^ L * dsc 0 j L := fun L => by
      induction L with
      | zero => simp
      | succ L ih =>
        refine ih.trans ?_
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hD _ _ hx hl _) (by positivity)
    have h4 := (div_lt_iff₀ hJ1).1 hlt
    calc c₀ ≤ dsc 0 j 0 := hlow _ ((𝕋).pre_length _ _) (pre_per hl _)
      _ ≤ _ := g (2 * k₀ + (n + 1))
      _ ≤ D ^ (2 * k + 2) * (d * (J + 1)) := mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) h4.le diam_nonneg (by positivity)
      _ = _ := by ring
  have h4 : (μ ^ k) ^ q ≤ D ^ 2 * (J + 1) / c₀ * d := by
    rw [← pow_mul, mul_comm k q, pow_mul]
    have h5 : (μ ^ q) ^ k ≤ ((D ^ 2)⁻¹) ^ k := by gcongr
    refine h5.trans ?_
    rw [inv_pow, ← pow_mul, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₀, one_mul]
    refine h3.trans (le_of_eq ?_)
    rw [pow_add]; ring
  refine le_trans ?_ (fin hC₇0.le (by linarith))
  calc _ ≤ (C₆ * μ ^ k * d) ^ q := by gcongr
    _ = C₆ ^ q * (μ ^ k) ^ q * d ^ q := by rw [mul_pow, mul_pow]
    _ ≤ C₆ ^ q * (D ^ 2 * (J + 1) / c₀ * d) * d ^ q := by gcongr
    _ = _ := by rw [hC₇, pow_succ]; ring

/-- **Self-similarity of the Mandelbrot set at the parameters of bounded type**: for `x` of type `≤ b` and a letter `i` with period `≤ b` there is `a ≠ 0` with `τ_i z = τ_i x + a (z - x) + O(|z - x|^(1 + δ))` for all `z ∈ M`. The numbers `δ > 0` and `C`, which bounds the error, `|a|` and `1/|a|`, depend only on `b`. -/
theorem self_sim_all (b : ℕ) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ i, (𝕋).period i ≤ b →
    ∃ a : ℂ, C⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ C ∧ ∀ z : M, ‖((𝕋).τ i z - (𝕋).τ i x - a * (z - x) : ℂ)‖ ≤ C * ‖(z - x : ℂ)‖ ^ (1 + δ) := by
  obtain ⟨C, q, hC, hq, h⟩ := self_sim_idx b
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨C, 1 / q, by linarith, by positivity, fun x l hx hl i hi => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := h x l hx hl i hi
  refine ⟨a, a1, a2, fun z => ?_⟩
  have h1 := from_idx_pow hx [i] [] a (q + 1) q (E := C) a3 z
  have h1 : ‖((𝕋).τ i z - (𝕋).τ i x - a * (z - x) : ℂ)‖ ^ q ≤ C * ‖(z - x : ℂ)‖ ^ (q + 1) := h1
  refine le_of_pow_le_pow_left₀ hq.ne' (by positivity) (h1.trans ?_)
  have e : (‖(z - x : ℂ)‖ ^ (1 + 1 / (q : ℝ))) ^ q = ‖(z - x : ℂ)‖ ^ (q + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast]
    congr 1; push_cast; field_simp
  rw [mul_pow, e]
  gcongr
  exact le_self_pow₀ hC hq.ne'

/-- **Theorem D of Dudko and Lyubich**: for `c` of type `≤ b` with the first letter `l 0`, the straightening map `χ = τ⁻¹` from the copy of `l 0` onto `M` is `C^(1+δ)`-conformal at `c`: `χ(w) = χ(c) + a (w - c) + O(|w - c|^(1 + δ))` for all `w = τ z` of the copy, with constants that depend only on `b`. -/
theorem straight_sim (b : ℕ) : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ (c : M) (l : ℕ → (𝕋).P), (𝕋).Itin c l → (∀ k, (𝕋).period (l k) ≤ b) →
    ∃ (x : M) (a : ℂ), (𝕋).τ (l 0) x = c ∧ C⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ C ∧ ∀ z : M, ‖(z - x - a * ((𝕋).τ (l 0) z - c) : ℂ)‖ ≤ C * ‖((𝕋).τ (l 0) z - c : ℂ)‖ ^ (1 + δ) := by
  obtain ⟨C, δ, hC, hδ, h⟩ := self_sim_all b
  set η := (C⁻¹ / 2 / C) ^ δ⁻¹ with hη
  have hη0 : 0 < η := by positivity
  have hηδ : η ^ δ = C⁻¹ / 2 / C := Real.rpow_inv_rpow (by positivity) hδ.ne'
  obtain ⟨c₁, hc₁, hlow⟩ := tau_low b hη0
  set K := 2 * C + 4 / c₁ with hK
  have hK0 : 0 < K := by positivity
  refine ⟨C + C * C * K ^ (1 + δ), δ, by positivity, hδ, fun c l hc hl => ?_⟩
  obtain ⟨x, hx⟩ := hc 1
  have hx' : (𝕋).τ (l 0) x = c := hx
  obtain ⟨a, a1, a2, a3⟩ := h x _ (itin_down hc hx) (fun k => hl _) (l 0) (hl 0)
  have ha : 0 < ‖a‖ := (inv_pos.2 hC).trans_le a1
  have hle : C ≤ C + C * C * K ^ (1 + δ) := by have : 0 < C * C * K ^ (1 + δ) := by positivity
                                               linarith
  refine ⟨x, a⁻¹, hx', ?_, ?_, fun z => ?_⟩
  · rw [norm_inv]; exact (inv_anti₀ hC hle).trans (inv_anti₀ ha a2)
  · rw [norm_inv]; exact (inv_le_of_inv_le₀ hC a1).trans hle
  subst hx'
  have h1 := a3 z
  set w : ℂ := ((𝕋).τ (l 0) z - (𝕋).τ (l 0) x : ℂ) with hw
  -- the distances are comparable
  have h2 : ‖(z - x : ℂ)‖ ≤ K * ‖w‖ := by
    rcases lt_or_ge ‖(z - x : ℂ)‖ η with h3 | h3
    · have h4 : C * ‖(z - x : ℂ)‖ ^ (1 + δ) ≤ C⁻¹ / 2 * ‖(z - x : ℂ)‖ := by
        rcases eq_or_lt_of_le (norm_nonneg (z - x : ℂ)) with h0 | h0
        · rw [← h0, Real.zero_rpow (by positivity)]; simp
        rw [Real.rpow_add h0, Real.rpow_one]
        have h5 : ‖(z - x : ℂ)‖ ^ δ ≤ C⁻¹ / 2 / C := hηδ ▸ Real.rpow_le_rpow h0.le h3.le hδ.le
        calc C * (‖(z - x : ℂ)‖ * ‖(z - x : ℂ)‖ ^ δ) ≤ C * (‖(z - x : ℂ)‖ * (C⁻¹ / 2 / C)) := by gcongr
          _ = _ := by field_simp
      have h5 : ‖a * (z - x : ℂ)‖ ≤ ‖w‖ + C⁻¹ / 2 * ‖(z - x : ℂ)‖ := by
        have e : a * (z - x : ℂ) = w - (w - a * (z - x)) := by ring
        rw [e]; exact (norm_sub_le _ _).trans (by linarith)
      rw [norm_mul] at h5
      have h6 : C⁻¹ * ‖(z - x : ℂ)‖ ≤ ‖a‖ * ‖(z - x : ℂ)‖ := by gcongr
      have h7 : C⁻¹ / 2 * ‖(z - x : ℂ)‖ ≤ ‖w‖ := by linarith
      calc ‖(z - x : ℂ)‖ = 2 * C * (C⁻¹ / 2 * ‖(z - x : ℂ)‖) := by field_simp
        _ ≤ 2 * C * ‖w‖ := by gcongr
        _ ≤ _ := by gcongr; rw [hK]; have : 0 < 4 / c₁ := by positivity
                    linarith
    · have h4 := hlow (l 0) (hl 0) z x (by rw [Subtype.dist_eq, dist_eq_norm]; exact h3)
      rw [Subtype.dist_eq, dist_eq_norm] at h4
      calc ‖(z - x : ℂ)‖ ≤ 4 / c₁ * c₁ := by rw [div_mul_cancel₀ _ hc₁.ne']; exact m_bdd _ _
        _ ≤ 4 / c₁ * ‖w‖ := by gcongr
        _ ≤ _ := by gcongr; rw [hK]; linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 ha
  have e : (z - x - a⁻¹ * w : ℂ) = -a⁻¹ * (w - a * (z - x)) := by field_simp; ring
  rw [e, norm_mul, norm_neg, norm_inv]
  calc ‖a‖⁻¹ * ‖w - a * (z - x)‖ ≤ C * (C * (K * ‖w‖) ^ (1 + δ)) := by
        gcongr
        · exact inv_le_of_inv_le₀ hC a1
        · exact h1.trans (by gcongr)
    _ = C * C * K ^ (1 + δ) * ‖w‖ ^ (1 + δ) := by rw [Real.mul_rpow hK0.le (norm_nonneg _)]; ring
    _ ≤ _ := by gcongr; linarith

end MLC.Ar

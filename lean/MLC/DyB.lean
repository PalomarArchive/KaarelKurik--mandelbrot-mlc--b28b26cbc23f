module

public import MLC.DyA
public import MLC.UwB
public import MLC.QchA

@[expose] public section

/-! # Feigenbaum's constant `α`

* `dbl_sign`: for real `c` in the Mandelbrot set, the numbers `f_c^n(0)` and `f_(τ c)^(2 n)(0)`, `τ` the period doubling map, have opposite signs;
* **`feigenbaum_alpha`: at the limit `c'` of the period doubling cascade the ratios `f^(2 ^ n)(0) / f^(2 ^ (n + 1))(0)` converge to a number `α < -1`**, and to the same `α` in every family `z ^ 2 + z ^ 3 * u z + a`, `u` small;
* `feigenbaum_alpha_ql`: and for every quadratic-like map whose types are eventually those of period doubling. -/

open Set Filter Topology Metric Complex Function Asymptotics

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly
open MLC.PrimCopy (f_ql f_cls norm_two)

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Signs -/

/-- a continuous function whose zeros are isolated without a change of the sign, in a neighborhood of each zero, does not change its sign -/
lemma sign_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {φ : X → ℝ} (hc : Continuous φ) (h : ∀ t, φ t = 0 → (∀ᶠ x in 𝓝[≠] t, 0 < φ x) ∨ ∀ᶠ x in 𝓝[≠] t, φ x < 0) {t₀ : X} (h0 : φ t₀ < 0) (t : X) : φ t ≤ 0 := by
  set T : Set X := {t | ∀ᶠ x in 𝓝 t, φ x ≤ 0} with hT
  have ho : IsOpen T := isOpen_iff_mem_nhds.2 fun t ht => eventually_eventually_nhds.2 ht
  have hcl : IsOpen Tᶜ := isOpen_iff_mem_nhds.2 fun t ht => by
    rcases lt_trichotomy (φ t) 0 with h1 | h1 | h1
    · exact absurd ((hc.tendsto t).eventually_le_const h1) ht
    · rcases h t h1 with h2 | h2
      · filter_upwards [eventually_nhdsWithin_iff.1 h2] with x hx hxT
        by_cases hxt : x = t
        · exact ht (hxt ▸ hxT)
        · exact not_le.2 (hx hxt) (mem_of_mem_nhds (show {y | φ y ≤ 0} ∈ 𝓝 x from hxT))
      · refine absurd ?_ ht
        filter_upwards [eventually_nhdsWithin_iff.1 h2] with x hx
        by_cases hxt : x = t
        · rw [hxt, h1]
        · exact (hx hxt).le
    · filter_upwards [(hc.tendsto t).eventually_const_lt h1] with x hx hxT
      exact not_le.2 hx (mem_of_mem_nhds (show {y | φ y ≤ 0} ∈ 𝓝 x from hxT))
  have hu : T = univ := (show IsClopen T from ⟨⟨hcl⟩, ho⟩).eq_univ ⟨t₀, (hc.tendsto t₀).eventually_le_const h0⟩
  exact mem_of_mem_nhds (show {y | φ y ≤ 0} ∈ 𝓝 t from (hu ▸ mem_univ t : t ∈ T))

/-- the critical orbit of `u ^ 2 + t` on the real line -/
def Rz (n : ℕ) (t : ℝ) : ℝ := (fun u : ℝ => u ^ 2 + t)^[n] 0

lemma rz_succ (n : ℕ) (t : ℝ) : Rz (n + 1) t = Rz n t ^ 2 + t := iterate_succ_apply' _ _ _

lemma rz_eval (n : ℕ) (t : ℝ) : Polynomial.aeval t (LitRen.Zz n) = Rz n t := by
  induction n with
  | zero => simp [LitRen.Zz, Rz]
  | succ n ih => rw [LitRen.Zz, rz_succ, ← ih]; simp

lemma rz_cast (n : ℕ) (t : ℝ) : (f (t : ℂ))^[n] 0 = (Rz n t : ℂ) := orb_real t n

lemma rz_cont (n : ℕ) : Continuous (Rz n) := by
  have : Rz n = fun t => Polynomial.aeval t (LitRen.Zz n) := funext fun t => (rz_eval n t).symm
  rw [this]; exact Polynomial.continuous_aeval _

/-- the zeros in the parameter are simple, so the sign changes -/
lemma rz_flip {n : ℕ} (hn : 0 < n) {t : ℝ} (h : Rz n t = 0) : ∃ d : ℝ, d ≠ 0 ∧ ∀ᶠ s in 𝓝[≠] t, 0 < d * (Rz n s * (s - t)) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set d : ℝ := Polynomial.aeval t (Polynomial.derivative (LitRen.Zz (n + 1))) with hd
  have hd0 : d ≠ 0 := fun h0 => by
    refine Qch.gleason n (c := (t : ℂ)) (by rw [rz_cast, h, Complex.ofReal_zero]) ?_
    have := Polynomial.aeval_algebraMap_apply ℂ t (Polynomial.derivative (LitRen.Zz (n + 1)))
    rw [Complex.coe_algebraMap] at this
    rw [this, ← hd, h0, Complex.ofReal_zero]
  have h1 : HasDerivAt (Rz (n + 1)) d t := by
    have := Polynomial.hasDerivAt_aeval (LitRen.Zz (n + 1)) t
    exact this.congr_of_eventuallyEq (.of_forall fun s => (rz_eval _ s).symm)
  refine ⟨d, hd0, ?_⟩
  have h2 := (hasDerivAt_iff_tendsto_slope.1 h1).const_mul d
  filter_upwards [h2.eventually_const_lt (mul_self_pos.2 hd0), self_mem_nhdsWithin] with s h3 (h4 : s ≠ t)
  have h5 : 0 < (s - t) ^ 2 := by have := sub_ne_zero.2 h4; positivity
  rw [slope_def_field, h, sub_zero] at h3
  have h6 := mul_pos h3 h5
  have h7 := sub_ne_zero.2 h4
  have e : d * (Rz (n + 1) s / (s - t)) * (s - t) ^ 2 = d * (Rz (n + 1) s * (s - t)) := by field_simp
  rwa [e] at h6

lemma rz_cusp {n : ℕ} (hn : 0 < n) : 0 < Rz n (1 / 4) := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [rz_succ]; positivity

lemma rz_root {n : ℕ} (hn : 0 < n) : Rz (2 * n) (-3 / 4) < 0 := by
  have key : ∀ k : ℕ, Rz (2 * (k + 1)) (-3 / 4) ∈ Icc (-1 / 2 : ℝ) (-3 / 16) := fun k => by
    induction k with
    | zero => rw [show 2 * (0 + 1) = 0 + 1 + 1 from rfl, rz_succ, rz_succ]; norm_num [Rz]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 1 + 1 from rfl, rz_succ, rz_succ]
      set u := Rz (2 * (k + 1)) (-3 / 4)
      have h3 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have h4 : 0 ≤ u ^ 2 := sq_nonneg u
      constructor <;> nlinarith
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  linarith [(key n).2]

/-- **the period doubling map reverses the signs**: `f_t^n(0)` and `f_(τ t)^(2 n)(0)` have opposite signs, or both are `0` -/
theorem dbl_sign {i : (𝕋).P} (hi : (𝕋).period i = 2) (hr : (((𝕋).τ i Tun.q4 : M) : ℂ) = -3 / 4) (hu : ∀ j, (𝕋).period j = 2 → j = i) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (1 / 4)) :
    Rz n t * Rz (2 * n) (((𝕋).τ i (rM t) : M) : ℂ).re ≤ 0 := by
  set T : ℝ → ℝ := fun t => (((𝕋).τ i (rM t) : M) : ℂ).re with hT
  have hTc : Continuous T := Complex.continuous_re.comp (continuous_subtype_val.comp (((𝕋).cont i).comp rM_cont))
  have hmono : StrictMonoOn T (Icc (-2) (1 / 4)) := tau_mono hi hr hu
  have hTr : ∀ t, ((T t : ℝ) : ℂ) = (((𝕋).τ i (rM t) : M) : ℂ) := fun t => Complex.ext (by simp [hT]) (by simp [tau_real hi hr hu (show ((rM t : M) : ℂ).im = 0 by rw [rM]; exact Complex.ofReal_im _)])
  have h4 : (1 / 4 : ℝ) ∈ Icc (-2 : ℝ) (1 / 4) := by norm_num
  have e4 : rM (1 / 4) = Tun.q4 := Subtype.ext (by rw [rM_of h4]; simp [Tun.q4])
  have hT4 : T (1 / 4) = -3 / 4 := by simp only [hT, e4, hr]; norm_num
  have : PreconnectedSpace (Icc (-2 : ℝ) (1 / 4)) := Subtype.preconnectedSpace isPreconnected_Icc
  refine sign_const (X := Icc (-2 : ℝ) (1 / 4)) (φ := fun t => Rz n t * Rz (2 * n) (T t)) (by have := rz_cont n; have := rz_cont (2 * n); fun_prop) (fun s hs => ?_) (t₀ := ⟨1 / 4, h4⟩) (by simp only [hT4]; exact mul_neg_of_pos_of_neg (rz_cusp hn) (rz_root hn)) ⟨t, ht⟩
  -- a zero
  have hz : Rz n s = 0 ↔ Rz (2 * n) (T s) = 0 := by
    by_cases hs4 : (s : ℝ) = 1 / 4
    · rw [hs4, hT4]; exact iff_of_false (rz_cusp hn).ne' (rz_root hn).ne
    · have h1 := tau_two hi (y := rM s) (fun h => hs4 (by
        have := congrArg Subtype.val h; rw [rM_of s.2] at this
        have h2 : ((s : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by rw [this]; simp [Tun.q4]
        exact_mod_cast h2)) n
      rw [← hTr, rM_of s.2, rz_cast, rz_cast, Complex.ofReal_eq_zero, Complex.ofReal_eq_zero] at h1
      exact h1.symm
  have z1 : Rz n s = 0 := (mul_eq_zero.1 hs).elim id hz.2
  obtain ⟨d, hd, k1⟩ := rz_flip hn z1
  obtain ⟨d', hd', k2⟩ := rz_flip (by omega) (hz.1 z1)
  have l1 : Tendsto (fun x : Icc (-2 : ℝ) (1 / 4) => (x : ℝ)) (𝓝[≠] s) (𝓝[≠] (s : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto s).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using fun h => hx (Subtype.ext h)⟩
  have l2 : Tendsto (fun x : Icc (-2 : ℝ) (1 / 4) => T x) (𝓝[≠] s) (𝓝[≠] (T s)) :=
    tendsto_nhdsWithin_iff.2 ⟨((hTc.comp continuous_subtype_val).tendsto s).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx using fun h => hx (Subtype.ext (hmono.injOn x.2 s.2 h))⟩
  have key : ∀ᶠ x : Icc (-2 : ℝ) (1 / 4) in 𝓝[≠] s, 0 < d * d' * (Rz n x * Rz (2 * n) (T x)) := by
    filter_upwards [l1.eventually k1, l2.eventually k2, self_mem_nhdsWithin] with x a1 a2 (a3 : x ≠ s)
    have a4 : 0 < ((x : ℝ) - s) * (T x - T s) := by
      rcases lt_or_gt_of_ne (fun h => a3 (Subtype.ext h) : (x : ℝ) ≠ s) with h | h
      · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (hmono x.2 s.2 h))
      · exact mul_pos (sub_pos.2 h) (sub_pos.2 (hmono s.2 x.2 h))
    have a5 := mul_pos a1 a2
    rw [show d * (Rz n x * (x - s)) * (d' * (Rz (2 * n) (T x) * (T x - T s))) = d * d' * (Rz n x * Rz (2 * n) (T x)) * (((x : ℝ) - s) * (T x - T s)) by ring] at a5
    exact (mul_pos_iff_of_pos_right a4).1 a5
  rcases lt_or_gt_of_ne (mul_ne_zero hd hd') with h | h
  · right; filter_upwards [key] with x hx using (neg_iff_neg_of_mul_pos hx).1 h
  · left; filter_upwards [key] with x hx using (mul_pos_iff_of_pos_left h).1 hx

/-! ## 2. The factor of period doubling -/

/-- **Feigenbaum's `α`.** There is a number `α < -1`, such that for the fixed point `x` of the period doubling map, and every quadratic-like map `g` of a class with the types `w` and then period doubling for ever, `w` with the period `p`, the ratios `g^(p 2 ^ n)(0) / g^(p 2 ^ (n + 1))(0)` converge to `α`, at an exponential rate -/
theorem feigenbaum_alpha_ql {i : (𝕋).P} (hi : (𝕋).period i = 2) (hr : (((𝕋).τ i Tun.q4 : M) : ℂ) = -3 / 4) (hu : ∀ j, (𝕋).period j = 2 → j = i) {x : M} (hx : (𝕋).comp [i] x = x) : ∃ α r : ℝ, α < -1 ∧ 0 < r ∧ r < 1 ∧
    (∃ (F : ℂ → ℂ) (U : Set ℂ), CvF 2 x F U α) ∧
    ∀ (g : ℂ → ℂ) (X Y : Set ℂ) (w : List (𝕋).P), QL g X Y → Cls ((𝕋).comp w x : M) g X → (fun n => g^[(𝕋).wordPeriod w * 2 ^ n] 0 / g^[(𝕋).wordPeriod w * 2 ^ (n + 1)] 0 - α) =O[atTop] fun n => r ^ n := by
  have hv := List.cons_ne_nil i []
  have hw : (𝕋).wordPeriod [i] = 2 := by rw [show (𝕋).wordPeriod [i] = (𝕋).period i * 1 from rfl, hi]
  obtain ⟨F, U, a, r, H, ha, hr0, hr1, D⟩ := exists_dyn_orb hv hx
  rw [hw] at H D
  have hF0 : F 0 ≠ 0 := H.crit (itin_fix hv hx) one_pos
  have D₁ : ∀ (g : ℂ → ℂ) (X Y : Set ℂ) (w : List (𝕋).P), QL g X Y → Cls ((𝕋).comp w x : M) g X → (fun n => g^[(𝕋).wordPeriod w * 2 ^ n] 0 / g^[(𝕋).wordPeriod w * 2 ^ (n + 1)] 0 - a) =O[atTop] fun n => r ^ n := fun g X Y w h1 h2 => by
    obtain ⟨-, -, -, h3⟩ := D g X Y w h1 h2
    simpa only [mul_one, iterate_one, mul_div_assoc, div_self hF0] using h3 1
  -- the parameter is real
  have hxr : (x : ℂ).im = 0 := by
    have h1 := tau_conj hi hr hu x
    rw [show (𝕋).τ i x = x from hx] at h1
    exact Complex.conj_eq_iff_im.1 (congrArg Subtype.val ((exists_fix hv).choose_spec.2.2 _ h1 |>.trans ((exists_fix hv).choose_spec.2.2 _ hx).symm))
  set t : ℝ := (x : ℂ).re with ht
  have hxt : (t : ℂ) = x := Complex.ext (by simp [ht]) (by simp [hxr])
  have htI : t ∈ Icc (-2 : ℝ) (1 / 4) := real_mem.1 (by rw [hxt]; exact x.2)
  have hrM : rM t = x := Subtype.ext (by rw [rM_of htI, hxt])
  -- the signs alternate
  have hsg : ∀ n : ℕ, Rz (2 ^ n) t / Rz (2 ^ (n + 1)) t ≤ 0 := fun n => by
    have h1 := dbl_sign hi hr hu (pow_pos two_pos n) htI
    rw [hrM, show (𝕋).τ i x = x from hx, ← ht, ← pow_succ'] at h1
    rcases eq_or_ne (Rz (2 ^ (n + 1)) t) 0 with h2 | h2
    · rw [h2, div_zero]
    · rw [← mul_div_mul_right _ _ h2]; exact div_nonpos_of_nonpos_of_nonneg h1 (mul_self_nonneg _)
  have h1 := D₁ (f x) (ball 0 8) (ball x 64) [] (f_ql (norm_two x.2)) (f_cls x.2 (Lg.fj_conn x.2))
  have h2 : Tendsto (fun n : ℕ => ((Rz (2 ^ n) t / Rz (2 ^ (n + 1)) t : ℝ) : ℂ)) atTop (𝓝 a) := by
    refine (tend_of_rate hr0 hr1 h1).congr fun n => ?_
    rw [show (𝕋).wordPeriod [] = 1 from rfl, one_mul, one_mul, ← hxt, rz_cast, rz_cast, Complex.ofReal_div]
  have h3 : Tendsto (fun n : ℕ => Rz (2 ^ n) t / Rz (2 ^ (n + 1)) t) atTop (𝓝 a.re) := ((Complex.continuous_re.tendsto a).comp h2).congr fun n => Complex.ofReal_re _
  have h4 : ((a.re : ℝ) : ℂ) = a := tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp h3) h2
  have h5 : a.re ≤ 0 := le_of_tendsto' h3 hsg
  have h6 : a.re < -1 := by
    rw [← h4, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos h5] at ha
    linarith
  rw [← h4] at H D₁
  exact ⟨a.re, r, h6, hr0, hr1, ⟨F, U, H⟩, D₁⟩

/-- **Feigenbaum's `α` is universal** (Feigenbaum, Coullet-Tresser). Let `0 = c 0 > c 1 > c 2 > …` be the parameters of `feigenbaum`, for which `0` has the exact period `2 ^ k` under `z ↦ z ^ 2 + c k`, and `c'` their limit. There is a number `α < -1`, such that under `P z = z ^ 2 + c'`
the ratios `P^(2 ^ n)(0) / P^(2 ^ (n + 1))(0)` converge to `α`. For every `u`, holomorphic on the disk of radius `5` with `|u| ≤ 1 / 100`, there are parameters `a k` for which `0` has the exact period `2 ^ k` under `z ^ 2 + z ^ 3 * u z + a k`, with a limit `a'`, and **under `z ^ 2 + z ^ 3 * u z + a'` the ratios converge to the same `α`**. -/
theorem feigenbaum_alpha : ∃ (c : ℕ → ℝ) (c' α : ℝ), (c 0 = 0 ∧ StrictAnti c ∧ Tendsto c atTop (𝓝 c') ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k)) ∧ α < -1 ∧
    Tendsto (fun n => (fun z : ℝ => z ^ 2 + c')^[2 ^ n] 0 / (fun z : ℝ => z ^ 2 + c')^[2 ^ (n + 1)] 0) atTop (𝓝 α) ∧
    ∀ u : ℂ → ℂ, DifferentiableOn ℂ u (ball 0 5) → (∀ z ∈ ball (0 : ℂ) 5, ‖u z‖ ≤ 1 / 100) → ∃ (a : ℕ → ℂ) (a' : ℂ), (∀ k, ‖a k‖ < 3) ∧ Tendsto a atTop (𝓝 a') ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + z ^ 3 * u z + a k) 0 = 2 ^ k) ∧
      Tendsto (fun n => (fun z : ℂ => z ^ 2 + z ^ 3 * u z + a')^[2 ^ n] 0 / (fun z : ℂ => z ^ 2 + z ^ 3 * u z + a')^[2 ^ (n + 1)] 0) atTop (𝓝 (α : ℂ)) := by
  obtain ⟨i, hi, hr, hu⟩ := doubling
  obtain ⟨x, hx, -⟩ := exists_fix (List.cons_ne_nil i [])
  obtain ⟨α, r, h1, hr0, hr1, -, D⟩ := feigenbaum_alpha_ql hi hr hu hx
  obtain ⟨c, c', δ, hfx, ⟨c0, c1, c2, c3, -⟩, H⟩ := feigenbaum_pert_fix
  have hxc := hfx i hi x hx
  have D₁ : ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → Cls (c' : ℂ) g X → Tendsto (fun n => g^[2 ^ n] 0 / g^[2 ^ (n + 1)] 0) atTop (𝓝 (α : ℂ)) := fun g X Y k1 k2 => by
    have k3 := tend_of_rate hr0 hr1 (D g X Y [] k1 (by rw [show (𝕋).comp [] x = x from rfl, hxc]; exact k2))
    simpa only [show (𝕋).wordPeriod [] = 1 from rfl, one_mul] using k3
  refine ⟨c, c', α, ⟨c0, c1, c2, c3⟩, h1, ?_, fun u hu hb => ?_⟩
  · have h2 := D₁ (f x) (ball 0 8) (ball x 64) (f_ql (norm_two x.2)) (hxc ▸ f_cls x.2 (Lg.fj_conn x.2))
    refine ((Complex.continuous_re.tendsto _).comp h2).congr fun n => ?_
    rw [comp_apply, hxc, orb_real, orb_real, ← Complex.ofReal_div, Complex.ofReal_re]
  · obtain ⟨a, a', ⟨h2, h3⟩, h4, h5, h6, -⟩ := H u hu hb
    exact ⟨a, a', h4, h5, h6, D₁ _ _ _ ((⟨hu, hb⟩ : Pt u).ql (mem_ball_zero_iff.2 h2) (by norm_num) le_rfl) h3⟩

end MLC.Ar

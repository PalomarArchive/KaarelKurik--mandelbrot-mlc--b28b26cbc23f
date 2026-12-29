module

public import MLC.CpF
public import MLC.LitB
public import MLC.StrF

@[expose] public section

/-! # The period doubling cascade

* `doubling`: the letter of period doubling: its period is `2`, the root of its copy is `-3/4`, it is the only letter of period `2`;
* `tau_conj`: its tuning map commutes with the complex conjugation, `tau_mono`: so it maps `M ∩ ℝ = [-2, 1/4]` into itself, and it is increasing there;
* `dbl_per`: the `k`-th image of `0` is the parameter of a critical orbit of period `2 ^ k`;
* **`feigenbaum`: there are real numbers `c_0 = 0 > c_1 > c_2 > …` such that `0` has the period `2 ^ k` under `z ↦ z² + c_k`, and `(c_k - c_{k+1}) / (c_{k+1} - c_{k+2})` converges to a number `> 1`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht
local notation "σ" => (starRingEnd ℂ)

/-! ## 1. The letter -/

/-- **the letter of period doubling** -/
theorem doubling : ∃ i : (𝕋).P, (𝕋).period i = 2 ∧ (((𝕋).τ i Tun.q4 : M) : ℂ) = -3 / 4 ∧ ∀ j, (𝕋).period j = 2 → j = i := by
  have Sy := Tn.sys Tn.dht
  obtain ⟨i, hi, hr⟩ := (Sy.angleTuning Tn.dht TnI.tuneRay).all 2 le_rfl
  obtain ⟨h1, h2⟩ := Sy.rot i hi
  have h3 : Chart.e (1 / (2 : ℕ)) = -1 := by
    rw [Chart.e, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  rw [hr, h3] at h1 h2
  have hp : (𝕋).period i = 2 := h1.unique (IsPrimitiveRoot.neg_one 0 (by norm_num))
  have hroot : ∀ j : (𝕋).P, (((𝕋).τ j Tun.q4 : M) : ℂ) = (𝕋).root [j] := fun j => (Sy.tu j).root
  refine ⟨i, hp, by rw [hroot, h2, Chart.cardioid]; norm_num, fun j hj => ?_⟩
  -- the two angles of period `2`
  have ang : ∀ {t : ℝ} {m : ℤ}, 0 < t → t < 1 → 2 ^ 2 * t = t + m → t = 1 / 3 ∨ t = 2 / 3 := fun {t m} h0 h1 h => by
    have h4 : 3 * t = m := by linarith
    have h5 : (0 : ℝ) < m := by linarith
    have h6 : (m : ℝ) < 3 := by linarith
    have h7 : m = 1 ∨ m = 2 := by
      have : 0 < m := by exact_mod_cast h5
      have : m < 3 := by exact_mod_cast h6
      omega
    rcases h7 with rfl | rfl
    · left; push_cast at h4; linarith
    · right; push_cast at h4; linarith
  have key : ∀ k : (𝕋).P, (𝕋).period k = 2 → k.1.2.1 = 1 / 3 ∧ k.1.2.2.1 = 2 / 3 := fun k hk => by
    have P := Sy.po k
    rw [hk] at P
    obtain ⟨m, hm⟩ := P.per
    obtain ⟨m', hm'⟩ := P.per'
    have a1 : k.1.2.1 = 1 / 3 ∨ k.1.2.1 = 2 / 3 := ang P.pos (P.lt.trans P.lt_one) hm
    have a2 : k.1.2.2.1 = 1 / 3 ∨ k.1.2.2.1 = 2 / 3 := ang (P.pos.trans P.lt) P.lt_one hm'
    have a3 : k.1.2.1 < k.1.2.2.1 := P.lt
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · exfalso; linarith
    · exact ⟨a1, a2⟩
    · exfalso; linarith
    · exfalso; linarith
  obtain ⟨i1, i2⟩ := key i hp
  obtain ⟨j1, j2⟩ := key j hj
  have hL : ∀ k : (𝕋).P, Fib.PLands Btt.Phi k.1.2.1 k.1.2.2.2 := fun k => k.2.1.lands
  have h4 : j.1.2.2.2 = i.1.2.2.2 := by
    have a1 := hL j
    have a2 := hL i
    rw [j1] at a1; rw [i1] at a2
    exact tendsto_nhds_unique a1 a2
  exact Subtype.ext (Prod.ext (hj.trans hp.symm) (Prod.ext (j1.trans i1.symm) (Prod.ext (j2.trans i2.symm) h4)))

lemma conj_mem {c : ℂ} (h : c ∈ M) : σ c ∈ M := by
  rw [mem_M_iff] at h ⊢
  intro n
  rw [Lit.it, map_zero, Complex.norm_conj]
  exact h n

/-- the conjugate parameter -/
def cM (y : M) : M := ⟨σ y, conj_mem y.2⟩

section
variable {i : (𝕋).P} (hi : (𝕋).period i = 2) (hr : (((𝕋).τ i Tun.q4 : M) : ℂ) = -3 / 4) (hu : ∀ j, (𝕋).period j = 2 → j = i)
include hi hr hu

/-- **the tuning map of period doubling commutes with the conjugation** -/
theorem tau_conj (y : M) : (𝕋).τ i (cM y) = cM ((𝕋).τ i y) := by
  have hrc : σ (-3 / 4 : ℂ) = -3 / 4 := by
    have h : (-3 / 4 : ℂ) = ((-3 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.conj_ofReal]
  by_cases hy : y = Tun.q4
  · subst hy
    have h1 : cM Tun.q4 = Tun.q4 := Subtype.ext (by
      show σ (1 / 4 : ℂ) = 1 / 4
      have h : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.conj_ofReal])
    rw [h1]
    exact Subtype.ext ((hr.trans hrc.symm).trans (congrArg σ hr.symm))
  have R := ren_pt i hy
  rw [hi] at R
  obtain ⟨u, y', h1, h2, h3⟩ := Lit.ren_copy Hyp.out.ren (Lit.renorm_conj R)
  -- the word is the letter
  obtain rfl : u = [i] := by
    obtain ⟨j, w, rfl⟩ := List.exists_cons_of_ne_nil h1
    have e : (𝕋).wordPeriod (j :: w) = (𝕋).period j * (𝕋).wordPeriod w := by simp [TuningData.wordPeriod]
    rw [e] at h2
    have hj := (𝕋).two_le_period j
    have hw : w = [] := by
      by_contra hw
      obtain ⟨j', w', rfl⟩ := List.exists_cons_of_ne_nil hw
      have e' : (𝕋).wordPeriod (j' :: w') = (𝕋).period j' * (𝕋).wordPeriod w' := by simp [TuningData.wordPeriod]
      rw [e'] at h2
      have hj' := (𝕋).two_le_period j'
      rcases Nat.eq_zero_or_pos ((𝕋).wordPeriod w') with h0 | h0
      · rw [h0] at h2; simp at h2
      · nlinarith [Nat.mul_le_mul hj (Nat.mul_le_mul hj' h0)]
    subst hw
    rw [show (𝕋).wordPeriod [] = 1 by simp [TuningData.wordPeriod], mul_one] at h2
    rw [hu j h2]
  have h3 : (((𝕋).τ i y' : M) : ℂ) = σ ((𝕋).τ i y : M) := h3
  have hy' : y' ≠ Tun.q4 := by
    rintro rfl
    refine hy ((𝕋).inj i (Subtype.ext ?_))
    rw [hr] at h3
    rw [hr, ← Complex.conj_conj ((((𝕋).τ i y : M) : ℂ)), ← h3, hrc]
  have Sy := Tn.sys Tn.dht
  obtain ⟨U, V, q1, q2⟩ := (Sy.tu i).cls y (.inl hy)
  obtain ⟨U', V', q1', q2'⟩ := (Sy.tu i).cls y' (.inl hy')
  rw [h3] at q1' q2'
  have e : cM y = y' := Lit.cls_unique McL.mcM71 Str.strUnique (by rw [hi]; norm_num) (Lit.QL_conj q1) q1' (Lit.cls_conj q2) q2'
  exact Subtype.ext (by rw [e, h3]; rfl)

lemma tau_real {y : M} (hy : (y : ℂ).im = 0) : (((𝕋).τ i y : M) : ℂ).im = 0 := by
  have h1 : cM y = y := Subtype.ext (Complex.conj_eq_iff_im.2 hy)
  have h2 := tau_conj hi hr hu y
  rw [h1] at h2
  exact Complex.conj_eq_iff_im.1 (congrArg Subtype.val h2).symm

omit hr hu in
lemma tau_two {y : M} (hy : y ≠ Tun.q4) (n : ℕ) : (f ((𝕋).τ i y : M))^[2 * n] 0 = 0 ↔ (f (y : ℂ))^[n] 0 = 0 := by
  obtain ⟨U, V, q1, q2⟩ := ((Tn.sys Tn.dht).tu i).cls y (.inl hy)
  rw [hi] at q1 q2
  rw [iterate_mul]
  exact Lg.cls_per q1 q2 n

omit hr hu in
/-- the image of `0` is `-1` -/
lemma tau_zero : (((𝕋).τ i ⟨0, zero_mem_M⟩ : M) : ℂ) = -1 := by
  have hy : (⟨0, zero_mem_M⟩ : M) ≠ Tun.q4 := fun h => by have := congrArg Subtype.val h; norm_num [Tun.q4] at this
  have h1 := (tau_two hi hy 1).2 (by simp [f])
  have h2 := ren_pt i hy
  rw [hi] at h2
  have h3 := A_ne h2
  set c : ℂ := (((𝕋).τ i ⟨0, zero_mem_M⟩ : M) : ℂ)
  have h4 : c ≠ 0 := fun h => h3 (by rw [A, h]; simp [f])
  have h5 : c * (c + 1) = 0 := by
    have : (f c)^[2] 0 = c ^ 2 + c := by simp [f]
    rw [mul_one, this] at h1
    linear_combination h1
  linear_combination (mul_eq_zero.1 h5).resolve_left h4

/-! ## 2. Periods -/

omit hr hu in
/-- **the critical orbit of the `k`-th image of `0` has the period `2 ^ k`** -/
theorem dbl_per (k : ℕ) : ∀ n, (f (((𝕋).τ i)^[k] ⟨0, zero_mem_M⟩ : M))^[n] 0 = 0 ↔ 2 ^ k ∣ n := by
  induction k with
  | zero => exact fun n => ⟨fun _ => by simp, fun _ => iterate_fixed (by simp [f]) n⟩
  | succ k ih =>
    intro n
    have hy : ((𝕋).τ i)^[k] (⟨0, zero_mem_M⟩ : M) ≠ Tun.q4 := fun h => by
      have h1 := (ih (2 ^ k)).2 dvd_rfl
      rw [h] at h1
      exact TnE.quart (center_off (by positivity) h1)
    have h2 := fun m => (tau_two hi hy m).trans (ih m)
    rw [iterate_succ_apply']
    constructor
    · intro h
      -- the period is even
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [pow_succ']; exact Nat.mul_dvd_mul_left 2 ((h2 m).1 h)
      · exfalso
        have h3 : 2 ^ k ∣ 2 * m + 1 := (h2 _).1 (by rw [Nat.mul_comm, iterate_mul]; exact iterate_fixed h 2)
        have h4 : k = 0 := by
          by_contra hk
          have := (dvd_pow_self 2 hk).trans h3
          omega
        subst h4
        have h5 := (h2 m).2 (by simp)
        rw [iterate_succ_apply', h5] at h
        have h6 := tau_zero hi
        simp only [iterate_zero, id, f] at h
        rw [h6] at h
        norm_num at h
    · rintro ⟨m, rfl⟩
      rw [pow_succ', Nat.mul_assoc]
      exact (h2 _).2 (dvd_mul_right _ _)

end

/-! ## 3. Real parameters -/

lemma orb_real (t : ℝ) (n : ℕ) : (f (t : ℂ))^[n] 0 = (((fun u : ℝ => u ^ 2 + t)^[n] 0 : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, f]; push_cast; ring

/-- **`M ∩ ℝ = [-2, 1/4]`** -/
theorem real_mem {t : ℝ} : (t : ℂ) ∈ M ↔ t ∈ Icc (-2 : ℝ) (1 / 4) := by
  constructor
  · intro h
    have h1 := Btt.M_bdd h
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le] at h1
    refine ⟨h1.1, ?_⟩
    by_contra! ht
    have h2 : ∀ n : ℕ, n * (t - 1 / 4) ≤ (fun u : ℝ => u ^ 2 + t)^[n] 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply']
        push_cast
        nlinarith [sq_nonneg ((fun u : ℝ => u ^ 2 + t)^[n] 0 - 1 / 2)]
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (t - 1 / 4))
    rw [div_lt_iff₀ (by linarith)] at hn
    have h3 := mem_M_iff.1 h n
    rw [orb_real, Complex.norm_real, Real.norm_eq_abs] at h3
    linarith [le_abs_self ((fun u : ℝ => u ^ 2 + t)^[n] 0), h2 n]
  · rintro ⟨h1, h2⟩
    set s := √(1 - 4 * t) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 1 - 4 * t := Real.sq_sqrt (by linarith)
    have hs3 : s ≤ 3 := by nlinarith
    set β := (1 + s) / 2 with hβ
    have hβ1 : β ^ 2 + t = β := by rw [hβ]; nlinarith
    have hβ2 : -β ≤ t := by
      rw [hβ]
      have : t = (1 - s ^ 2) / 4 := by linarith
      rw [this]; nlinarith
    have hβ0 : 0 ≤ β := by positivity
    have h3 : ∀ n : ℕ, |(fun u : ℝ => u ^ 2 + t)^[n] 0| ≤ β := fun n => by
      induction n with
      | zero => simpa using hβ0
      | succ n ih =>
        rw [iterate_succ_apply', abs_le]
        have h4 := sq_le_sq' (abs_le.1 ih).1 (abs_le.1 ih).2
        exact ⟨by nlinarith [sq_nonneg ((fun u : ℝ => u ^ 2 + t)^[n] 0)], by linarith⟩
    refine mem_M_iff.2 fun n => ?_
    rw [orb_real, Complex.norm_real, Real.norm_eq_abs]
    exact (h3 n).trans (by rw [hβ]; linarith)

/-- a real point of `M`, for each real number -/
def rM (t : ℝ) : M := ⟨((projIcc (-2 : ℝ) (1 / 4) (by norm_num) t : ℝ) : ℂ), real_mem.2 (projIcc _ _ _ t).2⟩

lemma rM_cont : Continuous rM := Continuous.subtype_mk (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)) _

lemma rM_of {t : ℝ} (ht : t ∈ Icc (-2 : ℝ) (1 / 4)) : (rM t : ℂ) = t := congrArg (fun x : Icc (-2 : ℝ) (1 / 4) => ((x : ℝ) : ℂ)) (projIcc_of_mem _ ht)

/-- **the tuning map of period doubling is increasing on `M ∩ ℝ`** -/
theorem tau_mono {i : (𝕋).P} (hi : (𝕋).period i = 2) (hr : (((𝕋).τ i Tun.q4 : M) : ℂ) = -3 / 4) (hu : ∀ j, (𝕋).period j = 2 → j = i) :
    StrictMonoOn (fun t : ℝ => (((𝕋).τ i (rM t) : M) : ℂ).re) (Icc (-2) (1 / 4)) := by
  have him : ∀ t, (((𝕋).τ i (rM t) : M) : ℂ).im = 0 := fun t => tau_real hi hr hu (by rw [rM]; exact Complex.ofReal_im _)
  have hc : Continuous fun t : ℝ => (((𝕋).τ i (rM t) : M) : ℂ).re := Complex.continuous_re.comp (continuous_subtype_val.comp (((𝕋).cont i).comp rM_cont))
  have hinj : InjOn (fun t : ℝ => (((𝕋).τ i (rM t) : M) : ℂ).re) (Icc (-2) (1 / 4)) := fun t ht t' ht' h => by
    have h1 : rM t = rM t' := (𝕋).inj i (Subtype.ext (Complex.ext h ((him t).trans (him t').symm)))
    have h2 := congrArg Subtype.val h1
    rw [rM_of ht, rM_of ht'] at h2
    exact_mod_cast h2
  refine (hc.continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) hinj).resolve_right fun h => ?_
  have h0 : (0 : ℝ) ∈ Icc (-2 : ℝ) (1 / 4) := by norm_num
  have h4 : (1 / 4 : ℝ) ∈ Icc (-2 : ℝ) (1 / 4) := by norm_num
  have e0 : rM 0 = ⟨0, zero_mem_M⟩ := Subtype.ext (by rw [rM_of h0]; simp)
  have e4 : rM (1 / 4) = Tun.q4 := Subtype.ext (by rw [rM_of h4]; simp [Tun.q4])
  have h5 := h h0 h4 (by norm_num)
  simp only [e0, e4, tau_zero hi, hr] at h5
  norm_num at h5

/-! ## 4. The cascade -/

/-- **the factor `ζ` of the period doubling map is a real number `δ > 1`**, and it is the limit of the ratios for the real centers of the periods `2 ^ k`, the images of `0` under the powers of the period doubling map -/
theorem feig_pts {i : (𝕋).P} (hi : (𝕋).period i = 2) (hr : (((𝕋).τ i Tun.q4 : M) : ℂ) = -3 / 4) (hu : ∀ j, (𝕋).period j = 2 → j = i) {ζ : ℂ} (hζ : 1 < ‖ζ‖)
    (hl : ∀ w ∈ Idx, (𝕋).comp [i] w ≠ w → Tendsto (fun k => (((𝕋).comp [i])^[k] w - ((𝕋).comp [i])^[k + 1] w : ℂ) / (((𝕋).comp [i])^[k + 1] w - ((𝕋).comp [i])^[k + 2] w)) atTop (𝓝 ζ)) :
    ∃ (c : ℕ → ℝ) (δ : ℝ), ζ = δ ∧ (∀ k, (c k : ℂ) = (((𝕋).comp [i])^[k] ⟨0, zero_mem_M⟩ : M)) ∧ c 0 = 0 ∧ StrictAnti c ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧
    Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ) := by
  set z : M := ⟨0, zero_mem_M⟩ with hz
  set p : ℕ → M := fun k => ((𝕋).τ i)^[k] z with hp
  have hps : ∀ k, p (k + 1) = (𝕋).τ i (p k) := fun k => iterate_succ_apply' _ _ _
  have him : ∀ k, (p k : ℂ).im = 0 := fun k => by
    induction k with
    | zero => simp [hp, hz]
    | succ k ih => rw [hps]; exact tau_real hi hr hu ih
  set c : ℕ → ℝ := fun k => (p k : ℂ).re with hc
  have hcp : ∀ k, (c k : ℂ) = p k := fun k => Complex.ext (by simp [hc]) (by simp [him k])
  have hcI : ∀ k, c k ∈ Icc (-2 : ℝ) (1 / 4) := fun k => real_mem.1 (by rw [hcp]; exact (p k).2)
  have hrM : ∀ k, rM (c k) = p k := fun k => Subtype.ext (by rw [rM_of (hcI k), hcp])
  have hmono := tau_mono hi hr hu
  have hlt : ∀ k, c (k + 1) < c k := fun k => by
    induction k with
    | zero =>
      have h1 : p 1 = (𝕋).τ i z := rfl
      simp only [hc, Nat.zero_add, h1, hz, tau_zero hi]
      simp [hp, hz]
    | succ k ih =>
      have := hmono (hcI _) (hcI _) ih
      simp only [hrM, ← hps] at this
      exact this
  have hne : (𝕋).comp [i] z ≠ z := fun h => by
    have h1 := congrArg Subtype.val h
    rw [show (𝕋).comp [i] z = (𝕋).τ i z from rfl, tau_zero hi] at h1
    norm_num [hz] at h1
  have h1 := hl z (.inr ⟨1, one_pos, by simp [f, hz]⟩) hne
  have e : ∀ k, (((𝕋).comp [i])^[k] z : M) = p k := fun k => rfl
  simp only [e, ← hcp] at h1
  -- the limit is real and not negative
  have h2 : Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 ζ.re) := by
    refine ((Complex.continuous_re.tendsto ζ).comp h1).congr fun k => ?_
    rw [comp_apply, ← Complex.ofReal_re ((c k - c (k + 1)) / (c (k + 1) - c (k + 2)))]
    push_cast; rfl
  have h3 : ζ = (ζ.re : ℂ) := by
    refine tendsto_nhds_unique h1 (((Complex.continuous_ofReal.tendsto _).comp h2).congr fun k => ?_)
    simp only [comp_apply]; push_cast; rfl
  have h4 : 0 ≤ ζ.re := ge_of_tendsto h2 (.of_forall fun k => (div_pos (sub_pos.2 (hlt k)) (sub_pos.2 (hlt (k + 1)))).le)
  refine ⟨c, ζ.re, h3, hcp, by simp [hc, hp, hz], strictAnti_nat_of_succ_lt hlt, fun k => ?_, ?_, h2⟩
  · have h5 := dbl_per hi k
    have h6 : (fun w : ℂ => w ^ 2 + c k) = f (p k) := funext fun w => by rw [f, hcp]
    rw [h6]
    exact Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ((h5 _).2 dvd_rfl)) ((h5 _).1 iterate_minimalPeriod)
  · rw [h3, Complex.norm_real, Real.norm_of_nonneg h4] at hζ
    exact hζ

/-- the same without the names of the centers -/
theorem feig_of {i : (𝕋).P} (hi : (𝕋).period i = 2) (hr : (((𝕋).τ i Tun.q4 : M) : ℂ) = -3 / 4) (hu : ∀ j, (𝕋).period j = 2 → j = i) {ζ : ℂ} (hζ : 1 < ‖ζ‖)
    (hl : ∀ w ∈ Idx, (𝕋).comp [i] w ≠ w → Tendsto (fun k => (((𝕋).comp [i])^[k] w - ((𝕋).comp [i])^[k + 1] w : ℂ) / (((𝕋).comp [i])^[k + 1] w - ((𝕋).comp [i])^[k + 2] w)) atTop (𝓝 ζ)) :
    ∃ (c : ℕ → ℝ) (δ : ℝ), ζ = δ ∧ c 0 = 0 ∧ StrictAnti c ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧
    Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ) := by
  obtain ⟨c, δ, h1, -, h⟩ := feig_pts hi hr hu hζ hl
  exact ⟨c, δ, h1, h⟩

/-- **Period doubling is universal in the quadratic family** (Feigenbaum, Coullet-Tresser): there are real numbers `0 = c 0 > c 1 > c 2 > …` such that `0` is periodic with the exact period `2 ^ k` under `z ↦ z ^ 2 + c k`, and the ratios of the successive distances converge to a number `δ > 1`. -/
theorem feigenbaum : ∃ (c : ℕ → ℝ) (δ : ℝ), c 0 = 0 ∧ StrictAnti c ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧
    Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ) := by
  obtain ⟨i, hi, hr, hu⟩ := doubling
  obtain ⟨ζ, hζ, hl⟩ := exists_feigenbaum (List.cons_ne_nil i [])
  obtain ⟨c, δ, -, h⟩ := feig_of hi hr hu hζ hl
  exact ⟨c, δ, h⟩

end MLC.Ar

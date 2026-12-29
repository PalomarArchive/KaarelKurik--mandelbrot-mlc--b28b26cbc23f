module

public import MLC.HyC
public import MLC.CpG

@[expose] public section

/-! # The scaling factor is the unstable eigenvalue

`v ≠ []` is a word of period `q`, `x` the fixed point of its tuning map, `ζ` the scaling factor of `exists_scale`: the limit of the ratios of the distances from `x` of the copies with the words `v v … v`.
In the Banach slice at the renormalization fixed point `F` of `v`, `n ≥ n₀` renormalizations of period `q` are the operator `Rop (q ^ n) U : Tan U → Tan U` near `F`.

* `spec_split`: the spectrum of an operator with an invariant line and an invariant hyperplane;
* `Frm.att`, `Frm.near`: the maps of the class converge to `F`; `Frm.unst`: the operator on the unstable curve;
* `Eig`: `F` is a hyperbolic fixed point, and **`ζ ^ n` is an eigenvalue of the derivative of `n` renormalizations**; `Eig.spec`: the other points of the spectrum are at most `C' r ^ n`;
* **`exists_eig`: this holds for each word**;
* **`feigenbaum_eig`: for period doubling, Feigenbaum's `δ` of the real quadratic family is the unstable eigenvalue**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. The spectrum of a split operator -/

theorem spec_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {D : E →L[ℂ] E} {ℓ : E →L[ℂ] ℂ} {e : E} {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (h1 : ℓ e = 1) (h2 : D e = z • e) (h3 : ∀ v, ℓ v = 0 → ℓ (D v) = 0 ∧ ‖D v‖ ≤ c * ‖v‖) :
    z ∈ spectrum ℂ D ∧ spectrum ℂ D ⊆ insert z (closedBall 0 (c * (1 + ‖ℓ‖ * ‖e‖))) := by
  have he : e ≠ 0 := by rintro rfl; rw [map_zero] at h1; exact zero_ne_one h1
  have : Nontrivial E := ⟨e, 0, he⟩
  refine ⟨fun hu => ?_, fun l hl => ?_⟩
  · obtain ⟨u, hu⟩ := hu
    have h4 : (u : E →L[ℂ] E) e = 0 := by rw [hu]; simp [h2, Algebra.algebraMap_eq_smul_one]
    have h5 : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) ((u : E →L[ℂ] E) e) = e := by rw [← ContinuousLinearMap.mul_apply, Units.inv_mul]; rfl
    rw [h4, map_zero] at h5
    exact he h5.symm
  · by_contra hcon
    rw [mem_insert_iff, not_or, mem_closedBall_zero_iff, not_le] at hcon
    obtain ⟨hlz, hln⟩ := hcon
    have hl0 : l ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) hln)
    set P : E →L[ℂ] E := ℓ.smulRight e with hP
    have hPv : ∀ v, P v = ℓ v • e := fun v => rfl
    set T : E →L[ℂ] E := D - z • P with hT
    have hTv : ∀ v, T v = D (v - ℓ v • e) := fun v => by
      rw [map_sub, map_smul, h2, hT, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hPv, smul_comm]
    have hk : ∀ v, ℓ (v - ℓ v • e) = 0 := fun v => by rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
    have hTn : ‖T‖ ≤ c * (1 + ‖ℓ‖ * ‖e‖) := T.opNorm_le_bound (by positivity) fun v => by
      rw [hTv]
      refine ((h3 _ (hk v)).2).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      have a1 := norm_sub_le v (ℓ v • e)
      have a2 : ‖ℓ v • e‖ ≤ ‖ℓ‖ * ‖v‖ * ‖e‖ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (ℓ.le_opNorm v) (norm_nonneg _)
      linarith
    have hu1 : IsUnit (algebraMap ℂ (E →L[ℂ] E) l - T) := by
      by_contra h
      exact absurd (mem_closedBall_zero_iff.1 (spectrum.subset_closedBall_norm T h)) (not_le.2 (hTn.trans_lt hln))
    have hTe : T e = 0 := by rw [hTv, h1, one_smul, sub_self, map_zero]
    set a : ℂ := z / l with ha
    have ha1 : 1 - a ≠ 0 := sub_ne_zero.2 fun h => hlz ((div_eq_one_iff_eq hl0).1 h.symm).symm
    have hPP : P * P = P := ContinuousLinearMap.ext fun v => by rw [ContinuousLinearMap.mul_apply, hPv, hPv, map_smul, h1, smul_eq_mul, mul_one]
    have hu2 : IsUnit (1 - a • P) := by
      refine ⟨⟨1 - a • P, 1 + (a / (1 - a)) • P, ?_, ?_⟩, rfl⟩
      · have : (1 - a • P) * (1 + (a / (1 - a)) • P) = 1 + (a / (1 - a) - a - a * (a / (1 - a))) • P := by
          simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPP, smul_smul]; module
        rw [this, show a / (1 - a) - a - a * (a / (1 - a)) = 0 by field_simp; ring, zero_smul, add_zero]
      · have : (1 + (a / (1 - a)) • P) * (1 - a • P) = 1 + (a / (1 - a) - a - a * (a / (1 - a))) • P := by
          simp only [mul_sub, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPP, smul_smul]; module
        rw [this, show a / (1 - a) - a - a * (a / (1 - a)) = 0 by field_simp; ring, zero_smul, add_zero]
    refine hl ?_
    show IsUnit (algebraMap ℂ (E →L[ℂ] E) l - D)
    have : algebraMap ℂ (E →L[ℂ] E) l - D = (algebraMap ℂ (E →L[ℂ] E) l - T) * (1 - a • P) := ContinuousLinearMap.ext fun v => by
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, Algebra.algebraMap_eq_smul_one, hPv, map_sub, map_smul, hTe, smul_zero, sub_zero]
      rw [smul_smul, smul_smul, show a * ℓ v * l = z * ℓ v by rw [ha]; field_simp, hT, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hPv, smul_smul]
      abel
    rw [this]; exact hu1.mul hu2

/-! ## 2. The slice of a repeated word -/

lemma lp_per {v : List (𝕋).P} (hv : v ≠ []) (k : ℕ) : lp (pseq v hv) (nq v k) = (𝕋).wordPeriod v ^ (k + 1) := by
  induction k with
  | zero =>
    have hq := len_pos hv
    have h1 : (𝕋).pre (pseq v hv) v.length = v := List.ext_getElem (by simp) fun j h1 h2 => by
      simp [TuningData.pre, pseq, Nat.mod_eq_of_lt h2, List.getElem?_eq_getElem h2]
    have h3 : nq v 0 + 1 = v.length := by rw [nq]; omega
    rw [lp, Lit.lvl_eq, h3, h1, zero_add, pow_one]
  | succ k ih => rw [lp_nq, ih, ← pow_succ]

section
variable {U : Set ℂ} {v : List (𝕋).P} {hv : v ≠ []} {x : M} {b : ℕ} {B δ θ : ℝ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {S : Unit → ℕ → Co} {d : Unit → ℕ → M} {Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}
  {κ : ℝ} {ψ : ℕ → ℂ → ℂ} {μ : ℂ} {t : ℕ → ℕ → ℂ} {s : ℕ → ℂ} {m : ℕ → Tan U} (F : Frm v hv x b B δ θ r ε B' δ' θ' τ S d Q T h₀ e ρ₀ r₁ Λ r₃ κ ψ μ t s m)
include F

/-- **all quadratic-like maps of the class converge to the fixed point**, at a uniform rate for a given modulus -/
theorem Frm.att (hx : (𝕋).comp v x = x) : ∃ r' : ℝ, 0 < r' ∧ r' < 1 ∧ ∀ m > 0, ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Set ℂ) (h : Tan V), IsOpen V → (0 : ℂ) ∈ V → InCls x m h →
    Dop ((𝕋).wordPeriod v ^ n) U h ∧ ‖(Rop ((𝕋).wordPeriod v ^ n) U h : Tan U) - h₀‖ ≤ C * r' ^ n := by
  have W := F.W
  obtain ⟨N, ρ, ω, σ, y, K, hex, hb, hω, T₁, hU, hfn⟩ := F.tk
  obtain ⟨r', hr, hr1, H⟩ := tow_rate K hex
  refine ⟨r', hr, hr1, fun m hm => ?_⟩
  obtain ⟨C, hC, n₁, H⟩ := H m hm
  have hq := len_pos hv
  have hbd : Bd b ω := fun j => by obtain ⟨k, hk⟩ := (hω j).exists; rw [← hk]; exact hb _
  refine ⟨C / r', by positivity, n₁ + 1, fun n hn V h oV zV ⟨X, Y, a1, a4, a2, hcl⟩ => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hkn : k ≤ nq v k := by have := Nat.le_mul_of_pos_left (k + 1) hq; rw [nq]; omega
  have hlet : ∀ j : ℕ, ω (j - nq v k) = pseq v hv j := fun j => by
    obtain ⟨k', h1, h2⟩ := ((hω (j - nq v k)).and (eventually_ge_atTop k)).exists
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
    have e : nq v (k + i) = nq v k + v.length * i := by
      have : 0 < v.length * (k + 1) := Nat.mul_pos hq k.succ_pos
      rw [nq, nq, show k + i + 1 = k + 1 + i by ring, Nat.mul_add]; omega
    rw [← h1, e, show (((nq v k + v.length * i : ℕ) : ℤ) + (j - nq v k)).toNat = v.length * i + j by omega, pseq, pseq, Nat.mul_add_mod]
  obtain ⟨b1, b2⟩ := H (fn h) X Y a1 a4 x _ hcl (itin_fix hv hx) hb (nq v k) (by omega)
  have b2 := b2 ω hbd hlet _ _ T₁
  rw [lp_per] at b1 b2
  have hD : Dop ((𝕋).wordPeriod v ^ (k + 1)) U h := ⟨b1, fun z hz i hi => a2 ((b2 z (hU hz)).1 i hi)⟩
  refine ⟨hD, tan_dist_le (by positivity) fun z hz => ?_⟩
  rw [rn_eq (W.uc.isBounded.subset subset_closure) W.z0 oV zV (pow_pos (Annul.wordPeriod_pos v) _) hD z hz, hfn z hz, pow_succ r', div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hr.ne']
  exact (b2 z (hU hz)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le hkn) hC.le)

/-- the maps of the slice in the class have a definite modulus -/
theorem Frm.src : ∃ m > 0, ∀ h ∈ ball h₀ ρ₀, Λ x h = 0 → InCls x m h := by
  have W := F.W
  obtain ⟨m, hm, hmod⟩ := W.mod
  refine ⟨m, hm, fun h hh h0 => ?_⟩
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := hmod h (Graph.good' W.gr hh)
  have := (Gr.zero W.gr W.gr_y hh).1 h0
  exact ⟨X, Y, a1, a4, a2, by rw [Cls, a3]; exact this⟩

/-- **the maps of the class converge to the fixed point** -/
theorem Frm.near (hx : (𝕋).comp v x = x) : ∃ (n₀ : ℕ) (C r' : ℝ), 0 < C ∧ 0 < r' ∧ r' < 1 ∧ ∀ n ≥ n₀, ∀ h ∈ ball h₀ ρ₀, Λ x h = 0 → Dop ((𝕋).wordPeriod v ^ n) U h ∧ ‖(Rop ((𝕋).wordPeriod v ^ n) U h : Tan U) - h₀‖ ≤ C * r' ^ n := by
  obtain ⟨m, hm, h1⟩ := F.src
  obtain ⟨r', hr, hr1, H⟩ := F.att hx
  obtain ⟨C, hC, n₀, H⟩ := H m hm
  exact ⟨n₀, C, r', hC, hr, hr1, fun n hn h hh h0 => H n hn U h F.W.uo F.W.z0 (h1 h hh h0)⟩

/-- **the change of the coordinates by `n` periods** -/
lemma Frm.many {X : ℕ → ℂ → ℂ} {χ : ℂ → ℂ} (x1 : DifferentiableOn ℂ χ (ball 0 κ)) (x0 : χ 0 = 0) (x2 : TendstoLocallyUniformlyOn X χ atTop (ball 0 κ)) (hn : ∀ᶠ k in atTop, ∀ t ∈ ball (0 : ℂ) (κ / 8), X k t ∈ ball (0 : ℂ) κ ∧ ψ k (X k t) = ψ (k + 1) t) (n : ℕ) :
    ∀ᶠ t in 𝓝 (0 : ℂ), χ^[n] t ∈ ball (0 : ℂ) κ ∧ ∀ T : ℕ → ℂ, Tendsto T atTop (𝓝 t) → ∃ s : ℕ → ℂ, Tendsto s atTop (𝓝 (χ^[n] t)) ∧ ∀ᶠ k in atTop, ψ (k + n) (T k) = ψ k (s k) := by
  have hκ := F.hκ
  induction n with
  | zero => filter_upwards [ball_mem_nhds 0 hκ] with t ht using ⟨ht, fun T hT => ⟨T, hT, .of_forall fun _ => rfl⟩⟩
  | succ n ih =>
    have hc : Tendsto χ (𝓝 0) (𝓝 0) := by have := (x1.differentiableAt (ball_mem_nhds 0 hκ)).continuousAt.tendsto; rwa [x0] at this
    filter_upwards [ball_mem_nhds 0 (by positivity : 0 < κ / 8), hc.eventually ih] with t ht h1
    rw [iterate_succ_apply]
    have ht' : t ∈ ball (0 : ℂ) κ := ball_subset_ball (by linarith) ht
    refine ⟨h1.1, fun T hT => ?_⟩
    have h2 : TendstoLocallyUniformlyOn (fun k => X (k + n)) χ atTop (ball 0 κ) := fun u hu y hy => by
      obtain ⟨V, hV, h⟩ := x2 u hu y hy
      exact ⟨V, hV, (tendsto_add_atTop_nat n).eventually h⟩
    have h3 : Tendsto T atTop (𝓝[ball 0 κ] t) := tendsto_nhdsWithin_iff.2 ⟨hT, hT.eventually (isOpen_ball.mem_nhds ht')⟩
    obtain ⟨s, s1, s2⟩ := h1.2 _ (h2.tendsto_comp (x1.continuousOn t ht') ht' h3)
    refine ⟨s, s1, ?_⟩
    filter_upwards [s2, (tendsto_add_atTop_nat n).eventually hn, hT.eventually (isOpen_ball.mem_nhds ht)] with k k1 k2 k3
    rw [← k1, (k2 _ k3).2]; rfl

/-- **the operator fixes the center, and it multiplies the tangent of the unstable curve by `μ⁻ⁿ`** -/
theorem Frm.unst {Φ : ℂ → Tan U} (h1 : DifferentiableOn ℂ Φ (ball 0 κ)) (h2 : TendstoLocallyUniformlyOn (fun k t => hR (lp (pseq v hv) (nq v k)) U (ψ k t)) Φ atTop (ball 0 κ)) (h0 : Φ 0 = h₀) {n : ℕ} (hD : Dop ((𝕋).wordPeriod v ^ n) U h₀) :
    Rop ((𝕋).wordPeriod v ^ n) U h₀ = h₀ ∧ fderiv ℂ (Rop ((𝕋).wordPeriod v ^ n) U : Tan U → Tan U) h₀ (deriv Φ 0) = (μ⁻¹) ^ n • deriv Φ 0 := by
  have W := F.W
  have hκ := F.hκ
  have hUb : Bornology.IsBounded U := W.uc.isBounded.subset subset_closure
  set q := (𝕋).wordPeriod v with hq
  have hq0 : 0 < q ^ n := pow_pos (Annul.wordPeriod_pos v) _
  obtain ⟨X, χ, x1, x0, x3, x2, hn⟩ := F.trans
  have dR : ∀ h : Tan U, Dop (q ^ n) U h → DifferentiableAt ℂ (Rop (q ^ n) U : Tan U → Tan U) h := fun h hh => rn_diff W.uo hUb W.z0 W.uo W.z0 hq0 hh
  have e0 : χ^[n] 0 = 0 := iterate_fixed x0 n
  have d1 : HasDerivAt χ^[n] (μ ^ n) 0 := x3.iterate _ x0 n
  have d2 : HasDerivAt Φ (deriv Φ 0) (χ^[n] 0) := by rw [e0]; exact (h1.differentiableAt (ball_mem_nhds 0 hκ)).hasDerivAt
  have d3 : HasDerivAt (fun t => Φ (χ^[n] t)) (μ ^ n • deriv Φ 0) 0 := d2.scomp (0 : ℂ) d1
  have e1 : Φ (χ^[n] 0) = h₀ := by rw [e0, h0]
  have h3 : ∀ᶠ h in 𝓝 (Φ (χ^[n] 0)), Dop (q ^ n) U h := by rw [e1]; exact dn_open W.uo hUb W.z0 hD
  have key : ∀ᶠ t in 𝓝 (0 : ℂ), Rop (q ^ n) U (Φ (χ^[n] t)) = Φ t := by
    filter_upwards [F.many x1 x0 x2 hn n, d3.continuousAt.eventually h3, ball_mem_nhds 0 hκ] with t ⟨t1, t2⟩ t3 t4
    obtain ⟨s, s1, s2⟩ := t2 (fun _ => t) tendsto_const_nhds
    have hs := s1.eventually (isOpen_ball.mem_nhds t1)
    have a1 : Tendsto (fun k => hR (lp (pseq v hv) (nq v k)) U (ψ k (s k))) atTop (𝓝 (Φ (χ^[n] t))) := h2.tendsto_comp (h1.continuousOn _ t1) t1 (tendsto_nhdsWithin_iff.2 ⟨s1, hs⟩)
    have a2 := (dR _ t3).continuousAt.tendsto.comp a1
    refine tendsto_nhds_unique a2 (((h2.tendsto_at t4).comp (tendsto_add_atTop_nat n)).congr' ?_)
    filter_upwards [s2, hs, F.crd, (tendsto_add_atTop_nat n).eventually F.crd, a1.eventually (dn_open W.uo hUb W.z0 t3)] with k k1 k2 k3 k4 k5
    have e : lp (pseq v hv) (nq v (k + n)) = lp (pseq v hv) (nq v k) * q ^ n := by rw [lp_per, lp_per, ← pow_add]; congr 1; ring
    have b1 := ((k3.2.2.1 k2).2 _ le_rfl).1
    have b2 := ((k4.2.2.1 t4).2 _ le_rfl).1
    simp only [comp_apply]
    rw [k1] at b2
    rw [k1, e]
    simp only [e] at b2
    exact (rop_hR hUb W.z0 W.uo hUb W.z0 hq0 (lp_pos _ _) b1 b2 k5).symm
  have hfix : Rop (q ^ n) U h₀ = h₀ := by have := key.self_of_nhds; rwa [e1, h0] at this
  refine ⟨hfix, ?_⟩
  have d4 : HasFDerivAt (Rop (q ^ n) U : Tan U → Tan U) (fderiv ℂ (Rop (q ^ n) U : Tan U → Tan U) h₀) (Φ (χ^[n] 0)) := by rw [e1]; exact (dR _ hD).hasFDerivAt
  have d5 := d4.comp_hasDerivAt (0 : ℂ) d3
  have d6 := d5.unique ((h1.differentiableAt (ball_mem_nhds 0 hκ)).hasDerivAt.congr_of_eventuallyEq key)
  rw [map_smul] at d6
  rw [inv_pow]
  exact (eq_inv_smul_iff₀ (pow_ne_zero _ F.hμ)).2 d6

end

/-! ## 3. The hyperbolic fixed point -/

/-- **A hyperbolic fixed point of renormalization with the unstable eigenvalue `ζ`**, in the Banach slice `Tan U`. `q` is the period of one renormalization and `x` the class of the fixed point `F`. The operator of `n` renormalizations is `Rop (q ^ n) U`. -/
structure Eig (q : ℕ) (x : M) (ζ : ℂ) (U : Set ℂ) (F : Tan U) (ℓ : Tan U →L[ℂ] ℂ) (e : Tan U) (n₀ : ℕ) (C r : ℝ) : Prop where
  pos : 0 < C ∧ 0 < r ∧ r < 1 ∧ 1 < ‖ζ‖
  op : IsOpen U ∧ Bornology.IsBounded U ∧ (0 : ℂ) ∈ U
  cls : ∃ X Y, QL (fn F) X Y ∧ X ⊆ U ∧ Cls x (fn F) X
  /-- `F` is a fixed point of one renormalization, near `0` -/
  fix : ∃ ρ > 0, ball (0 : ℂ) ρ ⊆ U ∧ ar q (fn F) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ, (∀ i < q, (fn F)^[i] (z / ar q (fn F)) ∈ U) ∧ fn F z = ren q (fn F) z
  /-- `n` renormalizations are a differentiable operator near `F`, and `F` is its fixed point -/
  ren : ∀ n ≥ n₀, (∀ᶠ h in 𝓝 F, Dop (q ^ n) U h ∧ DifferentiableAt ℂ (Rop (q ^ n) U : Tan U → Tan U) h) ∧ Rop (q ^ n) U F = F
  tr : ℓ e = 1
  /-- **`ζ ^ n` is an eigenvalue** -/
  eig : ∀ n ≥ n₀, fderiv ℂ (Rop (q ^ n) U : Tan U → Tan U) F e = ζ ^ n • e
  /-- **the hyperplane is invariant and contracted** -/
  st : ∀ n ≥ n₀, ∀ v, ℓ v = 0 → ℓ (fderiv ℂ (Rop (q ^ n) U : Tan U → Tan U) F v) = 0 ∧ ‖fderiv ℂ (Rop (q ^ n) U : Tan U → Tan U) F v‖ ≤ C * r ^ n * ‖v‖

/-- **the spectrum**: `ζ ^ n`, and points that are exponentially small -/
theorem Eig.spec {q : ℕ} {x : M} {ζ : ℂ} {U : Set ℂ} {F : Tan U} {ℓ : Tan U →L[ℂ] ℂ} {e : Tan U} {n₀ : ℕ} {C r : ℝ} (H : Eig q x ζ U F ℓ e n₀ C r) :
    ∃ C' > 0, ∀ n ≥ n₀, ζ ^ n ∈ spectrum ℂ (fderiv ℂ (Rop (q ^ n) U : Tan U → Tan U) F) ∧ spectrum ℂ (fderiv ℂ (Rop (q ^ n) U : Tan U → Tan U) F) ⊆ insert (ζ ^ n) (closedBall 0 (C' * r ^ n)) := by
  obtain ⟨hC, hr, -, -⟩ := H.pos
  have : CompleteSpace (Tan U) := complete H.op.1 H.op.2.2
  refine ⟨C * (1 + ‖ℓ‖ * ‖e‖), by positivity, fun n hn => ?_⟩
  have := spec_split (c := C * r ^ n) (by positivity) H.tr (H.eig n hn) (H.st n hn)
  rwa [show C * r ^ n * (1 + ‖ℓ‖ * ‖e‖) = C * (1 + ‖ℓ‖ * ‖e‖) * r ^ n by ring] at this

section
variable {U : Set ℂ} {v : List (𝕋).P} {hv : v ≠ []} {x : M} {b : ℕ} {B δ θ : ℝ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {S : Unit → ℕ → Co} {d : Unit → ℕ → M} {Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}
  {κ : ℝ} {ψ : ℕ → ℂ → ℂ} {μ : ℂ} {t : ℕ → ℕ → ℂ} {s : ℕ → ℂ} {m : ℕ → Tan U} (F : Frm v hv x b B δ θ r ε B' δ' θ' τ S d Q T h₀ e ρ₀ r₁ Λ r₃ κ ψ μ t s m)
include F

lemma Frm.one_lt : 1 < ‖μ⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 F.hμ)).2 F.hμ1

/-- **the center of the slice is a hyperbolic fixed point with the unstable eigenvalue `μ⁻¹`** -/
theorem Frm.eig (hx : (𝕋).comp v x = x) : ∃ (ℓ : Tan U →L[ℂ] ℂ) (e : Tan U) (n₀ : ℕ) (C r : ℝ), Eig ((𝕋).wordPeriod v) x μ⁻¹ U h₀ ℓ e n₀ C r := by
  have hμ1 := F.one_lt
  have W := F.W
  have hκ := F.hκ
  have hUb : Bornology.IsBounded U := W.uc.isBounded.subset subset_closure
  have hρ₀ := W.gr.hρ
  have hr₁ := W.gr.hr
  have hF := mem_ball_self (x := h₀) hρ₀
  have hL0 : Λ x h₀ = 0 := W.base.2
  obtain ⟨n₀, C, r', hC, hr', hr1, near⟩ := F.near hx
  -- the curve
  obtain ⟨Φ, h1, h2, h3⟩ := F.curve
  have h0κ : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  have h0 : Φ 0 = h₀ := by
    refine tendsto_nhds_unique (h2.tendsto_at h0κ) (W.base.1.congr' (F.crd.mono fun k hk => ?_))
    have : ψ k 0 = x := hk.2.2.2.1
    simp only [this]
  set A := r₁ / ρ₀ + ‖e‖ + ρ₀⁻¹ with hA
  have p1 : 0 < r₁ / ρ₀ := by positivity
  have p2 : 0 < ρ₀⁻¹ := by positivity
  have p3 := norm_nonneg e
  have hA0 : 0 < A := by positivity
  have hAρ : A⁻¹ ≤ ρ₀ := inv_le_of_inv_le₀ hρ₀ (by linarith)
  have hle : ∀ h ∈ ball h₀ ρ₀, ‖Λ x h‖ ≤ A * ‖h - h₀‖ := fun h hh => by
    have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := Λ x) (c := h₀) (R₁ := ρ₀) (R₂ := r₁) (fun h hh => (W.gr_y.1 h hh).differentiableAt.differentiableWithinAt)
      (fun h hh => by rw [hL0, mem_closedBall_zero_iff]; exact (W.gr_y.2 h hh).1.le) hh
    rw [hL0, dist_zero_right, dist_eq_norm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  set ℓ := fderiv ℂ (Λ x) h₀ with hℓ
  have hℓd : HasFDerivAt (Λ x) ℓ h₀ := (W.gr_y.1 h₀ hF).differentiableAt.hasFDerivAt
  have dΦ : HasDerivAt Φ (deriv Φ 0) 0 := (h1.differentiableAt (ball_mem_nhds 0 hκ)).hasDerivAt
  have htr : ℓ (deriv Φ 0) = 1 := by
    have a1 : HasFDerivAt (Λ x) ℓ (Φ 0) := by rw [h0]; exact hℓd
    refine (a1.comp_hasDerivAt (0 : ℂ) dΦ).unique ((hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [ball_mem_nhds 0 hκ] with t ht using (h3 t ht).2
  set q := (𝕋).wordPeriod v with hq
  have hq0 : ∀ n, 0 < q ^ n := fun n => pow_pos (Annul.wordPeriod_pos v) _
  have dom : ∀ n ≥ n₀, Dop (q ^ n) U h₀ := fun n hn => (near n hn h₀ hF hL0).1
  have un := fun n (hn : n ≥ n₀) => F.unst h1 h2 h0 (dom n hn)
  have dR : ∀ n, ∀ h : Tan U, Dop (q ^ n) U h → DifferentiableAt ℂ (Rop (q ^ n) U : Tan U → Tan U) h := fun n h hh => rn_diff W.uo hUb W.z0 W.uo W.z0 (hq0 n) hh
  set C₁ := A * (1 + A * A) * C with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set D : ℕ → Tan U →L[ℂ] Tan U := fun n => fderiv ℂ (Rop (q ^ n) U : Tan U → Tan U) h₀ with hDd
  have st : ∀ n ≥ n₀, ∀ w, ℓ w = 0 → ‖D n w‖ ≤ C₁ * r' ^ n * ‖w‖ := fun n hn w hw => by
    refine (stab_gen W.uo hUb W.z0 W.uo W.z0 (hq0 n) hA0 hAρ (fun h hh => (W.gr_y.1 h hh).differentiableAt) hL0 hℓd hle (by linarith) (fun h hh hh' => W.leaf hh hh') (c := C * r' ^ n) (by positivity) (un n hn).1 (near n hn) hw).trans (le_of_eq ?_)
    rw [hC₁]; ring
  have coc : ∀ n ≥ n₀, ∀ n' ≥ n₀, D (n + n') = (D n').comp (D n) := fun n hn n' hn' => by
    have d1 : HasFDerivAt (Rop (q ^ n') U : Tan U → Tan U) (D n') (Rop (q ^ n) U h₀) := by rw [(un n hn).1]; exact (dR _ _ (dom n' hn')).hasFDerivAt
    refine ((d1.comp h₀ (dR _ _ (dom n hn)).hasFDerivAt).congr_of_eventuallyEq ?_).fderiv
    have e1 : ∀ᶠ h in 𝓝 (Rop (q ^ n) U h₀), Dop (q ^ n') U h := by rw [(un n hn).1]; exact dn_open W.uo hUb W.z0 (dom n' hn')
    have h4 := dom (n + n') (by omega)
    rw [pow_add] at h4
    filter_upwards [dn_open W.uo hUb W.z0 (dom n hn), (dR _ _ (dom n hn)).continuousAt.eventually e1, dn_open W.uo hUb W.z0 h4] with h k1 k2 k3
    rw [pow_add]
    exact (rn_comp W.uo W.uo W.z0 W.z0 W.z0 hUb hUb (hq0 n) (hq0 n') k1 k2 k3).symm
  -- the hyperplane is invariant: another component would grow
  have inv : ∀ n ≥ n₀, ∀ w, ℓ w = 0 → ℓ (D n w) = 0 := fun n hn w hw => by
    set z := D n w with hz
    set a := ℓ z with ha
    set u := z - a • deriv Φ 0 with hu
    have hu0 : ℓ u = 0 := by rw [hu, map_sub, map_smul, htr, smul_eq_mul, mul_one, sub_self]
    set K := C₁ * ‖w‖ + C₁ * ‖u‖ with hK
    have hE : 0 < ‖deriv Φ 0‖ := norm_pos_iff.2 fun h => by rw [h, map_zero] at htr; exact zero_ne_one htr
    have p : ∀ j, r' ^ j ≤ 1 := fun j => pow_le_one₀ hr'.le hr1.le
    have key : ∀ j : ℕ, ‖a‖ * ‖deriv Φ 0‖ ≤ K * ‖μ‖ ^ (j + n₀) := fun j => by
      have s1 := st (n + (j + n₀)) (by omega) w hw
      have s2 := st (j + n₀) (by omega) u hu0
      have e1 : D (n + (j + n₀)) w = (a * (μ⁻¹) ^ (j + n₀)) • deriv Φ 0 + D (j + n₀) u := by
        rw [coc n hn (j + n₀) (by omega), ContinuousLinearMap.comp_apply, ← hz, show z = a • deriv Φ 0 + u by rw [hu]; abel, map_add, map_smul, (un (j + n₀) (by omega)).2, smul_smul]
      have s3 : ‖D (n + (j + n₀)) w‖ ≤ C₁ * ‖w‖ := s1.trans (by
        calc C₁ * r' ^ (n + (j + n₀)) * ‖w‖ ≤ C₁ * 1 * ‖w‖ := by gcongr; exact p _
          _ = _ := by rw [mul_one])
      have s4 : ‖D (j + n₀) u‖ ≤ C₁ * ‖u‖ := s2.trans (by
        calc C₁ * r' ^ (j + n₀) * ‖u‖ ≤ C₁ * 1 * ‖u‖ := by gcongr; exact p _
          _ = _ := by rw [mul_one])
      have s5 : ‖a * (μ⁻¹) ^ (j + n₀)‖ * ‖deriv Φ 0‖ ≤ K := by
        rw [← norm_smul, show (a * (μ⁻¹) ^ (j + n₀)) • deriv Φ 0 = D (n + (j + n₀)) w - D (j + n₀) u by rw [e1]; abel]
        exact (norm_sub_le _ _).trans (add_le_add s3 s4)
      have hμp : 0 < ‖μ‖ ^ (j + n₀) := pow_pos (norm_pos_iff.2 F.hμ) _
      rw [norm_mul, norm_pow, norm_inv, inv_pow] at s5
      calc ‖a‖ * ‖deriv Φ 0‖ = ‖a‖ * (‖μ‖ ^ (j + n₀))⁻¹ * ‖deriv Φ 0‖ * ‖μ‖ ^ (j + n₀) := by field_simp
        _ ≤ K * ‖μ‖ ^ (j + n₀) := by gcongr
    have hlim : Tendsto (fun j : ℕ => K * ‖μ‖ ^ (j + n₀)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg μ) F.hμ1).comp (tendsto_add_atTop_nat n₀)).const_mul K
      rwa [mul_zero] at this
    have h5 := ge_of_tendsto' hlim key
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left h5 hE)
  refine ⟨ℓ, deriv Φ 0, n₀, C₁, r', {
    pos := ⟨hC₁0, hr', hr1, hμ1⟩
    op := ⟨W.uo, hUb, W.z0⟩
    cls := ?_
    fix := ?_
    ren := fun n hn => ⟨(dn_open W.uo hUb W.z0 (dom n hn)).mono fun h hh => ⟨hh, dR n h hh⟩, (un n hn).1⟩
    tr := htr
    eig := fun n hn => (un n hn).2
    st := fun n hn w hw => ⟨inv n hn w hw, st n hn w hw⟩ }⟩
  · exact ⟨_, _, (Graph.good' W.gr hF).ql, fun z hz => (cs_subset _ _ _ hz).1, (Gr.zero W.gr W.gr_y hF).1 hL0⟩
  · obtain ⟨χ, x1, x2, x3, κ₁, hκ₁, hκκ, h4⟩ := F.shift h1 h2
    obtain ⟨κ₂, hκ₂, -, ρ, hρ, hρU, h5⟩ := F.renorm h1 h2 h3 x3.continuousAt x2 hκ₁ hκκ h4
    have := h5 0 (mem_ball_self hκ₂)
    rw [x2, h0] at this
    exact ⟨ρ, hρ, hρU, this.1, this.2⟩

/-- the scaling factor is `μ⁻¹` -/
lemma Frm.scale {w : M} (hw : w ∈ Idx) (hwx : w ≠ x) : Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 μ⁻¹) := by
  refine (tendsto_add_atTop_iff_nat 1).1 (((F.all w hw hwx).inv₀ F.hμ).congr fun k => ?_)
  rw [inv_div]

end

/-- **The scaling factor is the unstable eigenvalue**: for each word `v ≠ []` with the fixed point `x`, one number `ζ` is the limit of the ratios of the distances from `x` in the parameter plane, and `ζ ^ n` is the unstable eigenvalue of `n` renormalizations -/
theorem exists_eig {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧
    (∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 ζ)) ∧
    ∃ (U : Set ℂ) (F : Tan U) (ℓ : Tan U →L[ℂ] ℂ) (e : Tan U) (n₀ : ℕ) (C r : ℝ), Eig ((𝕋).wordPeriod v) x ζ U F ℓ e n₀ C r := by
  obtain ⟨b, B, δ, θ, r, ε, B', δ', θ', τ, S, d, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, κ, ψ, μ, t, s, m, F⟩ := exists_frm hv hx
  exact ⟨μ⁻¹, F.one_lt, fun w hw hwx => F.scale hw hwx, U, h₀, F.eig hx⟩

/-- **Feigenbaum's constant is the unstable eigenvalue of period doubling.** There are real numbers `0 = c 0 > c 1 > c 2 > …` such that `0` is periodic with the exact period `2 ^ k` under `z ↦ z ^ 2 + c k`. The ratios of the successive distances converge to a number `δ > 1`,
and the renormalization operator of period `2` has a hyperbolic fixed point with the unstable eigenvalue `δ`: `δ ^ n` is an eigenvalue of the derivative of `n` renormalizations, `n ≥ n₀`, and the rest of the spectrum is exponentially small (`Eig.spec`). -/
theorem feigenbaum_eig : ∃ (c : ℕ → ℝ) (δ : ℝ), (c 0 = 0 ∧ StrictAnti c ∧ (∀ k, minimalPeriod (fun z : ℂ => z ^ 2 + c k) 0 = 2 ^ k) ∧ 1 < δ ∧
    Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ)) ∧
    ∃ (x : M) (U : Set ℂ) (F : Tan U) (ℓ : Tan U →L[ℂ] ℂ) (e : Tan U) (n₀ : ℕ) (C r : ℝ), Eig 2 x δ U F ℓ e n₀ C r := by
  obtain ⟨i, hi, hr, hu⟩ := doubling
  have hv := List.cons_ne_nil i []
  obtain ⟨x, hx, -⟩ := exists_fix hv
  obtain ⟨ζ, hζ, hl, H⟩ := exists_eig hv hx
  obtain ⟨c, δ, rfl, h⟩ := feig_of hi hr hu hζ (scale_diff hx hζ hl)
  have e : (𝕋).wordPeriod [i] = 2 := by simp [TuningData.wordPeriod, hi]
  rw [e] at H
  exact ⟨c, δ, h, x, H⟩

end MLC.Ar

module

public import MLC.HyD
public import MLC.HyL
public import MLC.HyM

@[expose] public section

/-! # The scaling factor is the eigenvalue of one renormalization

`exists_eig` has `ζ ^ n` as the unstable eigenvalue of `n ≥ n₀` renormalizations, on a slice on which fewer renormalizations are not defined. The slices of `Hy1` are for a single renormalization, but their unstable eigenvalue is not computed. Here the two are compared.

* `Attr`: all quadratic-like maps of the class converge to the fixed point. So for two slices `Tan U`, `Tan U'` with fixed points `F`, `F'` of the same class, the renormalization operator maps a neighborhood of `F'` in `Tan U'` to `Tan U`, and `F'` to `F` (`Attr.cross`);
* **`eig_unique`: the unstable eigenvalues in the two slices agree**, since the derivative of this operator maps the unstable line to the unstable line;
* **`Hy1.scal`: at a periodic sequence the unstable eigenvalue in the slices of `Hy1` is the scaling factor**;
* **`Hy1.eig`: so `Eig` holds there with `n₀ = 1`**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Two slices for one class -/

/-- **all quadratic-like maps of the class `x` converge to `F`** under the renormalizations of period `q`, at a uniform rate for a given modulus -/
def Attr (q : ℕ) (x : M) (U : Set ℂ) (F : Tan U) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m > 0, ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (V : Set ℂ) (h : Tan V), IsOpen V → (0 : ℂ) ∈ V → InCls x m h → Dop (q ^ n) U h ∧ ‖(Rop (q ^ n) U h : Tan U) - F‖ ≤ C * r ^ n

/-- a fixed point of the class `x`, with an eigenvector -/
structure FixP (q : ℕ) (x : M) (U : Set ℂ) (F e : Tan U) (ζ : ℂ) : Prop where
  op : IsOpen U ∧ Bornology.IsBounded U ∧ (0 : ℂ) ∈ U
  cls : ∃ m > 0, InCls x m F
  att : Attr q x U F
  ren : ∀ᶠ n in atTop, Dop (q ^ n) U F ∧ Rop (q ^ n) U F = F ∧ DR (q ^ n) U F e = ζ ^ n • e

variable {q : ℕ} {x : M} {U U' : Set ℂ} {F e : Tan U} {F' e' : Tan U'} {ζ ζ' : ℂ}

/-- the operator from one slice to the other maps the fixed point to the fixed point -/
lemma FixP.cross (hq : 0 < q) (H : FixP q x U F e ζ) (H' : FixP q x U' F' e' ζ') : ∀ᶠ n in atTop, Dop (q ^ n) U F' ∧ Rop (q ^ n) U F' = F := by
  obtain ⟨o, b, z⟩ := H.op
  obtain ⟨o', b', z'⟩ := H'.op
  obtain ⟨m, hm, hF'⟩ := H'.cls
  obtain ⟨r, hr, hr1, A⟩ := H.att
  obtain ⟨C, hC, n₀, A⟩ := A m hm
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hD := (A n hn U' F' o' z' hF').1
  refine ⟨hD, ?_⟩
  have h1 : Tendsto (fun j : ℕ => C * r ^ (j + n)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).comp (tendsto_add_atTop_nat n)).const_mul C
    rwa [mul_zero] at this
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto h1 ?_))
  filter_upwards [H'.ren] with j ⟨j1, j2, _⟩
  have h2 := (A (j + n) (by omega) U' F' o' z' hF').2
  rwa [pow_add, (der_comp o' o' o z' z' z b' b (pow_pos hq _) (pow_pos hq _) j1 j2 hD).1] at h2

/-- **the unstable eigenvalue does not depend on the slice** -/
theorem eig_unique (hq : 0 < q) (H : FixP q x U F e ζ) (H' : FixP q x U' F' e' ζ') (he' : e' ≠ 0) (hζ' : 1 ≤ ‖ζ'‖) {ℓ : Tan U →L[ℂ] ℂ} (h1 : ℓ e = 1) {C r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (st : ∀ᶠ n in atTop, ∀ v, ℓ v = 0 → ℓ (DR (q ^ n) U F v) = 0 ∧ ‖DR (q ^ n) U F v‖ ≤ C * r ^ n * ‖v‖) : ζ = ζ' := by
  obtain ⟨o, b, z⟩ := H.op
  obtain ⟨o', b', z'⟩ := H'.op
  have hζ0 : ζ' ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hζ')
  obtain ⟨m, ⟨a1, a2⟩, ⟨c1, c2⟩, hm⟩ := ((H.cross hq H').and ((H'.cross hq H).and ((tendsto_atTop_mono (fun n : ℕ => Nat.le_add_left n n) tendsto_id).eventually H'.ren))).exists
  -- the image of the eigenvector of the other slice
  set w := DR (q ^ m) U F' e' with hw
  have hw0 : w ≠ 0 := fun h => by
    have h2 := (der_comp o' o o' z' z z' b b' (pow_pos hq _) (pow_pos hq _) a1 a2 c1).2 e'
    have h3 : DR (q ^ (m + m)) U' F' e' = ζ' ^ (m + m) • e' := hm.2.2
    rw [pow_add] at h3
    have h4 : DR (q ^ m) U' F w = ζ' ^ (m + m) • e' := h2.symm.trans h3
    rw [h, map_zero] at h4
    exact smul_ne_zero (pow_ne_zero _ hζ0) he' h4.symm
  have ev : ∀ᶠ n in atTop, DR (q ^ n) U F w = ζ' ^ n • w := by
    filter_upwards [H.ren, H'.ren] with n ⟨n1, n2, n3⟩ ⟨k1, k2, k3⟩
    have h2 := (der_comp o' o o z' z z b b (pow_pos hq _) (pow_pos hq _) a1 a2 n1).2 e'
    have h3 := (der_comp o' o' o z' z' z b' b (pow_pos hq _) (pow_pos hq _) k1 k2 a1).2 e'
    rw [mul_comm] at h3
    have h4 : DR (q ^ n) U F w = DR (q ^ m) U F' (DR (q ^ n) U' F' e') := h2.symm.trans h3
    rw [h4, k3, map_smul]
  -- the splitting
  set a := ℓ w with ha
  set u := w - a • e with hu
  have hu0 : ℓ u = 0 := by rw [hu, map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
  by_cases h0 : a = 0
  · have hlim : Tendsto (fun n : ℕ => C * r ^ n * ‖w‖) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul C).mul_const ‖w‖
      rwa [mul_zero, zero_mul] at this
    refine absurd (norm_le_zero_iff.1 (ge_of_tendsto hlim ?_)) hw0
    filter_upwards [ev, st] with n n1 n2
    have h2 := (n2 w h0).2
    rw [n1, norm_smul, norm_pow] at h2
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hζ')).trans h2
  · have hp : ∀ᶠ n in atTop, ζ ^ n = ζ' ^ n := by
      filter_upwards [ev, st, H.ren] with n n1 n2 ⟨_, _, n3⟩
      have h2 : w = a • e + u := by rw [hu]; abel
      have h3 : ℓ (DR (q ^ n) U F w) = a * ζ ^ n := by rw [h2, map_add, map_add, map_smul, n3, map_smul, map_smul, h1, (n2 u hu0).1, smul_eq_mul, smul_eq_mul, mul_one, add_zero]
      rw [n1, map_smul, smul_eq_mul, mul_comm, ← ha] at h3
      exact (mul_left_cancel₀ h0 h3).symm
    obtain ⟨n, n1, n2⟩ := (hp.and ((tendsto_add_atTop_nat 1).eventually hp)).exists
    rw [pow_succ, pow_succ, n1] at n2
    exact mul_left_cancel₀ (pow_ne_zero _ hζ0) n2

/-! ## 2. The slice of `exists_eig` -/

/-- the fixed point of `exists_eig`, with the scaling factor -/
theorem exists_fixpt {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧
    (∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 ζ)) ∧
    ∃ (U : Set ℂ) (F e : Tan U), e ≠ 0 ∧ FixP ((𝕋).wordPeriod v) x U F e ζ := by
  obtain ⟨b, B, δ, θ, r, ε, B', δ', θ', τ, S, d, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, κ, ψ, μ, t, s, m, F⟩ := exists_frm hv hx
  obtain ⟨ℓ, e, n₀, C, r', H⟩ := F.eig hx
  obtain ⟨m, hm, hs⟩ := F.src
  refine ⟨μ⁻¹, F.one_lt, fun w hw hwx => F.scale hw hwx, U, h₀, e, fun h => ?_, H.op, ⟨m, hm, hs h₀ (mem_ball_self F.W.gr.hρ) F.W.base.2⟩, F.att hx, ?_⟩
  · have := H.tr
    rw [h, map_zero] at this
    exact zero_ne_one this
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    exact ⟨(H.ren n hn).1.self_of_nhds.1, (H.ren n hn).2, H.eig n hn⟩

/-! ## 3. The slices for a single renormalization, at a periodic sequence -/

/-- the two-sided periodic sequence with the word `v` at the places `1, …, |v|` -/
def pz (v : List (𝕋).P) (hv : v ≠ []) (i : ℤ) : (𝕋).P := pseq v hv ((i - 1) % (v.length : ℤ)).toNat

lemma pz_one {v : List (𝕋).P} (hv : v ≠ []) (j : ℕ) : pz v hv (1 + j) = pseq v hv j := by
  rw [pz, add_sub_cancel_left, ← Int.natCast_mod, Int.toNat_natCast, pseq, pseq, Nat.mod_mod]

lemma pz_bd {b : ℕ} {v : List (𝕋).P} (hv : v ≠ []) (hb : ∀ i ∈ v, (𝕋).period i ≤ b) : Bd b (pz v hv) := fun _ => hb _ (pseq_mem hv _)

lemma pz_sft {b : ℕ} {v : List (𝕋).P} (hv : v ≠ []) (h : Bd b (pz v hv)) : Seqz.sft (v.length : ℕ) (⟨pz v hv, h⟩ : Seqz b) = ⟨pz v hv, h⟩ :=
  Subtype.ext (funext fun i => by
    show pz v hv (i + (v.length : ℤ)) = pz v hv i
    rw [pz, pz, show i + (v.length : ℤ) - 1 = i - 1 + v.length by ring, Int.add_emod_right])

section
variable {b L : ℕ} {ω : Seqz b}

lemma per_mul (h : Seqz.sft (L : ℕ) ω = ω) (n : ℕ) : Seqz.sft (L * n : ℕ) ω = ω := by
  induction n with
  | zero => rw [Nat.mul_zero, Nat.cast_zero, Seqz.sft_zero]
  | succ n ih => rw [Nat.mul_succ, Nat.cast_add, ← Seqz.sft_sft, ih, h]

lemma per_bq (h : Seqz.sft (L : ℕ) ω = ω) (n : ℕ) : bq (L * n) ω.1 = bq L ω.1 ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, bq, TuningData.lvlPeriod, Finset.prod_range_zero]
  | succ n ih => rw [Nat.mul_succ, Seqz.bq_sft, per_mul h n, ih, pow_succ]

/-- the period of the word -/
lemma bq_word {v : List (𝕋).P} (hv : v ≠ []) (h : ∀ j : ℕ, ω.1 (1 + j) = pseq v hv j) : bq v.length ω.1 = (𝕋).wordPeriod v := by
  have h1 := lp_per hv 0
  have h2 : nq v 0 + 1 = v.length := by have := len_pos hv; rw [nq]; omega
  rw [lp, h2, zero_add, pow_one] at h1
  rw [← h1, bq]
  exact congrArg (fun l => (𝕋).lvlPeriod l v.length) (funext h)

variable {n₀ : ℕ} {C ε r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : Seqz b → M} {F : ∀ ω, Tan (U ω)} {Λ : ∀ ω : Seqz b, Tan (U ω.1) → ℂ} {ℓ : ∀ ω : Seqz b, Tan (U ω.1) →L[ℂ] ℂ} {e : ∀ ω : Seqz b, Tan (U ω.1)}

/-- the hyperplanes and the lines are invariant under all renormalizations -/
lemma Hy1.inv (H : Hy1 b n₀ C ε r U y F Λ ℓ e) {n : ℕ} (hn : 1 ≤ n) : ∀ ω τ : Seqz b, τ = Seqz.sft n ω →
    (∀ v, ℓ ω v = 0 → ℓ τ (DR (bq n ω.1) (U τ.1) (F ω.1) v) = 0) ∧ ∃ m : ℂ, DR (bq n ω.1) (U τ.1) (F ω.1) (e ω) = m • e τ := by
  induction n, hn using Nat.le_induction with
  | base => exact fun ω τ h => ⟨H.st₁ ω τ h, H.un₁ ω τ h⟩
  | succ n hn ih =>
    intro ω τ h
    have h2 : τ = Seqz.sft (1 : ℕ) (Seqz.sft n ω) := by rw [h, Seqz.sft_sft]; push_cast; rfl
    obtain ⟨i1, m, i2⟩ := ih ω _ rfl
    obtain ⟨m', j2⟩ := H.un₁ _ τ h2
    refine ⟨fun v hv => ?_, m * m', ?_⟩
    · rw [coc_of H.slc H.ren hn le_rfl rfl h2]; exact H.st₁ _ τ h2 _ (i1 v hv)
    · rw [coc_of H.slc H.ren hn le_rfl rfl h2, i2, map_smul, j2, smul_smul]

/-- the statements of `Hy1` at a periodic sequence -/
lemma Hy1.per (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (hL : 1 ≤ L) (h : Seqz.sft (L : ℕ) ω = ω) : ∃ ζ : ℂ, ∀ n : ℕ, 1 ≤ n → Dop (bq L ω.1 ^ n) (U ω.1) (F ω.1) ∧ Rop (bq L ω.1 ^ n) (U ω.1) (F ω.1) = F ω.1 ∧
    DR (bq L ω.1 ^ n) (U ω.1) (F ω.1) (e ω) = ζ ^ n • e ω ∧ (∀ v, ℓ ω v = 0 → ℓ ω (DR (bq L ω.1 ^ n) (U ω.1) (F ω.1) v) = 0) ∧
    (n₀ ≤ n → ∀ v, ℓ ω v = 0 → ‖DR (bq L ω.1 ^ n) (U ω.1) (F ω.1) v‖ ≤ C * r ^ n * ‖v‖) := by
  obtain ⟨-, hC, -, hr, hr1⟩ := H.pos
  obtain ⟨-, ζ, hζ⟩ := H.inv hL ω ω h.symm
  refine ⟨ζ, fun n hn => ?_⟩
  have hLn : n ≤ L * n := Nat.le_mul_of_pos_left n hL
  have p := fun n => (per_mul h n).symm
  rw [← per_bq h n]
  obtain ⟨a1, a2⟩ := H.ren (L * n) (hn.trans hLn) ω ω (p n)
  refine ⟨a1, a2, ?_, (H.inv (hn.trans hLn) ω ω (p n)).1, fun h0 v hv => (H.st (L * n) (h0.trans hLn) ω ω (p n) v hv).trans ?_⟩
  · clear a1 a2 hLn
    induction n, hn using Nat.le_induction with
    | base => rw [Nat.mul_one, pow_one, hζ]
    | succ n hn ih => rw [Nat.mul_succ, coc_of H.slc H.ren (Nat.mul_pos hL hn) hL (p n) h.symm, ih, map_smul, hζ, smul_smul, pow_succ]
  · gcongr ?_ * ‖v‖
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le hLn) hC.le

/-- the convergence to the horseshoe, at a periodic sequence -/
lemma Glob.attr (G : Glob b U F) (hL : 1 ≤ L) (h : Seqz.sft (L : ℕ) ω = ω) {x : M} (hx : (𝕋).Itin x fun j : ℕ => ω.1 (1 + j)) : Attr (bq L ω.1) x (U ω.1) (F ω.1) := by
  obtain ⟨r, hr, hr1, G⟩ := G
  refine ⟨r, hr, hr1, fun m hm => ?_⟩
  obtain ⟨C, hC, n₀, G⟩ := G m hm
  refine ⟨C, hC, n₀, fun n hn V h' oV zV hs => ?_⟩
  have hLn : n ≤ L * n := Nat.le_mul_of_pos_left n hL
  have key : ∀ τ : Seqz b, τ = Seqz.sft (L * n : ℕ) ω → Dop (bq (L * n) ω.1) (U τ.1) h' ∧ ‖(Rop (bq (L * n) ω.1) (U τ.1) h' : Tan (U τ.1)) - F τ.1‖ ≤ C * r ^ (L * n) := by
    rintro _ rfl
    exact G ω (L * n) (hn.trans hLn) V h' x oV zV hs hx
  obtain ⟨a1, a2⟩ := key ω (per_mul h n).symm
  rw [per_bq h n] at a1 a2
  exact ⟨a1, a2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le hLn) hC.le)⟩

/-- **At a periodic sequence the unstable eigenvalue is the scaling factor.** `v` is the word of the sequence `ω`, and `y ω` is the fixed point of the tuning map of `v`. -/
theorem Hy1.scal (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (G : Glob b U F) (hs : ∀ ω : Seqz b, ∃ m > 0, InCls (y ω) m (F ω.1)) {v : List (𝕋).P} (hv : v ≠ []) (hω : ∀ j : ℕ, ω.1 (1 + j) = pseq v hv j) (h : Seqz.sft (v.length : ℕ) ω = ω) :
    ∃ ζ : ℂ, 1 < ‖ζ‖ ∧ (∀ w ∈ Idx, w ≠ y ω → Tendsto (fun k => (((𝕋).comp v)^[k] w - y ω : ℂ) / (((𝕋).comp v)^[k + 1] w - y ω)) atTop (𝓝 ζ)) ∧ ∀ n : ℕ, 1 ≤ n → DR ((𝕋).wordPeriod v ^ n) (U ω.1) (F ω.1) (e ω) = ζ ^ n • e ω := by
  have hL : 1 ≤ v.length := len_pos hv
  obtain ⟨-, hC, -, hr, hr1⟩ := H.pos
  obtain ⟨x, hx, hxi, -⟩ := exists_fix hv
  obtain rfl : x = y ω := itin_eq (H.it ω) (by rw [show (fun j : ℕ => ω.1 (1 + j)) = pseq v hv from funext hω]; exact hxi)
  obtain ⟨ζ, h1, h2, U', F', e', he', H'⟩ := exists_fixpt hv hx
  obtain ⟨ζ₀, h0⟩ := H.per hL h
  rw [bq_word hv hω] at h0
  have hA := G.attr hL h (H.it ω)
  rw [bq_word hv hω] at hA
  have K : FixP ((𝕋).wordPeriod v) (y ω) (U ω.1) (F ω.1) (e ω) ζ₀ := ⟨H.slc.op _ ω.2, hs ω, hA, by
    filter_upwards [eventually_ge_atTop 1] with n hn using ⟨(h0 n hn).1, (h0 n hn).2.1, (h0 n hn).2.2.1⟩⟩
  obtain rfl : ζ₀ = ζ := eig_unique (Annul.wordPeriod_pos v) K H' he' h1.le (H.ang ω).2.2 (C := C) hr.le hr1 (by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop n₀] with n hn hn' w hw using ⟨(h0 n hn).2.2.2.1 w hw, (h0 n hn).2.2.2.2 hn' w hw⟩)
  exact ⟨ζ₀, h1, h2, fun n hn => (h0 n hn).2.2.1⟩

/-- **the fixed point of a repeated word is hyperbolic for a single renormalization, and the unstable eigenvalue is the scaling factor** -/
theorem Hy1.eig (H : Hy1 b n₀ C ε r U y F Λ ℓ e) (G : Glob b U F) (hs : ∀ ω : Seqz b, ∃ m > 0, InCls (y ω) m (F ω.1)) {v : List (𝕋).P} (hv : v ≠ []) (hω : ∀ j : ℕ, ω.1 (1 + j) = pseq v hv j) (h : Seqz.sft (v.length : ℕ) ω = ω) :
    ∃ ζ : ℂ, 1 < ‖ζ‖ ∧ (∀ w ∈ Idx, w ≠ y ω → Tendsto (fun k => (((𝕋).comp v)^[k] w - y ω : ℂ) / (((𝕋).comp v)^[k + 1] w - y ω)) atTop (𝓝 ζ)) ∧ ∃ C' : ℝ, Eig ((𝕋).wordPeriod v) (y ω) ζ (U ω.1) (F ω.1) (ℓ ω) (e ω) 1 C' r := by
  have hL : 1 ≤ v.length := len_pos hv
  obtain ⟨-, hC, hε, hr, hr1⟩ := H.pos
  obtain ⟨ζ, h1, h2, h3⟩ := H.scal G hs hv hω h
  obtain ⟨ζ₀, h0⟩ := H.per hL h
  rw [bq_word hv hω] at h0
  have hq := Annul.wordPeriod_pos (T := 𝕋) v
  set q := (𝕋).wordPeriod v
  obtain ⟨o, bd, z⟩ := H.slc.op _ ω.2
  set D : ℕ → ℝ := fun n => ‖DR (q ^ n) (U ω.1) (F ω.1)‖ with hD
  have hS : 0 ≤ ∑ k ∈ Finset.range n₀, D k := Finset.sum_nonneg fun k _ => norm_nonneg (DR (q ^ k) (U ω.1) (F ω.1))
  have hrn : 0 < r ^ n₀ := pow_pos hr _
  set C' := C + (∑ k ∈ Finset.range n₀, D k) / r ^ n₀ with hC'
  have hdiv : 0 ≤ (∑ k ∈ Finset.range n₀, D k) / r ^ n₀ := div_nonneg hS hrn.le
  refine ⟨ζ, h1, h2, C', {
    pos := ⟨by linarith, hr, hr1, h1⟩
    op := ⟨o, bd, z⟩
    cls := ?_
    fix := ?_
    ren := fun n hn => ⟨?_, (h0 n hn).2.1⟩
    tr := (H.ang ω).2.2
    eig := h3
    st := fun n hn w hw => ⟨(h0 n hn).2.2.2.1 w hw, ?_⟩ }⟩
  · obtain ⟨m, -, X, Y, a1, -, a2, a3⟩ := hs ω
    exact ⟨X, Y, a1, a2, a3⟩
  · obtain ⟨a1, a2, -⟩ := h0 1 le_rfl
    rw [pow_one] at a1 a2
    obtain ⟨ρ, hρ, hU⟩ := Metric.isOpen_iff.1 o 0 z
    have hn := fn_nrm o z (F ω.1)
    have hc : ∀ i < q, (fn (F ω.1))^[i] 0 ∈ U ω.1 := fun i hi => a1.crit z i hi
    rw [← cf_ar o (fn_diff _).1 hn hq hc, ren_nm o (fn_diff _).1 hn hq hc]
    refine ⟨ρ, hρ, hU, a1.1, fun w hw => ⟨fun i hi => a1.2 w (subset_closure (hU hw)) i hi, ?_⟩⟩
    have := rn_eq bd z o z hq a1 w (subset_closure (hU hw))
    rwa [a2] at this
  · have a1 := (h0 n hn).1
    filter_upwards [dn_open o bd z a1] with k hk using ⟨hk, rn_diff o bd z o z (pow_pos hq _) hk⟩
  · rcases le_or_gt n₀ n with h4 | h4
    · exact ((h0 n hn).2.2.2.2 h4 w hw).trans (by gcongr; linarith)
    · refine (ContinuousLinearMap.le_opNorm _ w).trans ?_
      gcongr ?_ * ‖w‖
      calc D n ≤ ∑ k ∈ Finset.range n₀, D k := Finset.single_le_sum (fun k _ => norm_nonneg (DR (q ^ k) (U ω.1) (F ω.1))) (Finset.mem_range.2 h4)
        _ = (∑ k ∈ Finset.range n₀, D k) / r ^ n₀ * r ^ n₀ := (div_mul_cancel₀ _ hrn.ne').symm
        _ ≤ C' * r ^ n := by
          gcongr ?_ * ?_
          · linarith
          · exact pow_le_pow_of_le_one hr.le hr1.le h4.le

end

end MLC.Ar

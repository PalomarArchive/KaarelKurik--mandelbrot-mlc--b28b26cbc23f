module

public import MLC.HyA
public import MLC.MxTC

@[expose] public section

/-! # The renormalization operator on the slices of the horseshoe

`ω` is a two-sided sequence of letters of period `≤ b`, `sh j ω` the sequence shifted back by `j`, and `F ω` the map of `ω` in the horseshoe, a point of the Banach space `Tan (U ω)`.
For `i < j`, `R i j = Rop (qp ω i j) (U (sh i ω))` renormalizes `j - i` times, from the slice of `sh j ω` to the slice of `sh i ω`.

* `Core.near`: the maps of the class of `F (sh j ω)` go to `F (sh i ω)` exponentially;
* `Core.curve_ren`: the operator sends the unstable curve to the unstable curve.

The derivatives and the splitting are in `HyC`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-! ## 1. Shifts and periods -/

/-- the shift back by an integer -/
def sh (j : ℤ) (ω : ℤ → (𝕋).P) : ℤ → (𝕋).P := fun i => ω (i - j)

lemma sh_bd {ω : ℤ → (𝕋).P} (h : Bd b ω) (j : ℤ) : Bd b (sh j ω) := fun _ => h _

/-- the period of `j - i` renormalizations, from the sequence `sh j ω` to `sh i ω` -/
def qp (ω : ℤ → (𝕋).P) (i j : ℤ) : ℕ := (𝕋).lvlPeriod (fun k : ℕ => ω (1 - j + k)) (j - i).toNat

lemma qp_pos (ω : ℤ → (𝕋).P) (i j : ℤ) : 0 < qp ω i j := by
  rw [qp, TuningData.lvlPeriod]
  exact Finset.prod_pos fun _ _ => zero_lt_two.trans_le ((𝕋).two_le_period _)

lemma qp_mul (ω : ℤ → (𝕋).P) {i j k : ℤ} (h : i ≤ j) (h' : j ≤ k) : qp ω j k * qp ω i j = qp ω i k := by
  rw [qp, qp, qp, show (k - i).toNat = (k - j).toNat + (j - i).toNat by omega, Mx.lvl_add]
  congr 2
  funext m; congr 1; push_cast; omega

lemma qp_lp (ω : ℤ → (𝕋).P) {i j : ℤ} (h : i < j) : qp ω i j = lp (fun k : ℕ => ω (1 - j + k)) ((j - i).toNat - 1) := by
  rw [qp, lp]; congr 1; omega

/-- the first return of a quadratic polynomial is a normalized iterate -/
lemma ret_nm {p : ℕ} (hp : 0 < p) (c : ℂ) : Ret p c = nm (f c)^[p] := by
  have h1 : Nrm (f c) := (Asymptotics.isBigO_zero _ _).congr_left fun z => by simp only [f]; ring
  have h2 : DifferentiableOn ℂ (f c) univ := fun z _ => by unfold f; fun_prop
  rw [nm_eq, cf_ar isOpen_univ h2 h1 hp fun _ _ => mem_univ _, Ret, A_eq]

/-- **the operator on the maps of the levels** of a quadratic polynomial -/
theorem rop_hR {U U' : Set ℂ} (o2 : Bornology.IsBounded U) (o3 : (0 : ℂ) ∈ U) (o4 : IsOpen U') (o5 : Bornology.IsBounded U') (o6 : (0 : ℂ) ∈ U') {p q : ℕ} (hq : 0 < q) (hp : 0 < p) {c : ℂ} (a1 : A p c ≠ 0) (a2 : A (p * q) c ≠ 0) (H : Dop q U (hR p U' c)) :
    Rop q U (hR p U' c) = hR (p * q) U c := by
  refine tan_ext fun z hz => ?_
  have b1 : EqOn (fn (hR p U' c)) (Ret p c) U' := fun w hw => fn_hR hp o5 a1 (subset_closure hw)
  have b2 := nm_congr o4 (fn_diff _).1 b1 (H.crit o3) (z := z) (H.2 z hz)
  have hc : cf (f c)^[p] ≠ 0 := by
    have h2 : DifferentiableOn ℂ (f c) univ := fun z _ => by unfold f; fun_prop
    rw [cf_ar isOpen_univ h2 ((Asymptotics.isBigO_zero _ _).congr_left fun z => by simp only [f]; ring) hp fun _ _ => mem_univ _, ← A_eq]; exact a1
  rw [fn_hR (Nat.mul_pos hp hq) o2 a2 hz, rn_eq o2 o3 o4 o6 hq H z hz, ← b2.2, ret_nm hp, nm_iter hc, ret_nm (Nat.mul_pos hp hq), iterate_mul]

/-! ## 2. The operator on the slices of `Core` -/

namespace Core
variable (E : Core b) {ω : ℤ → (𝕋).P}

/-- the domain of the slice -/
abbrev V (ω : ℤ → (𝕋).P) : Set ℂ := (E.D ω).U

/-- the operator -/
abbrev R (ω : ℤ → (𝕋).P) (i j : ℤ) : Tan (E.V (sh j ω)) → Tan (E.V (sh i ω)) := Rop (qp ω i j) (E.V (sh i ω))

lemma op (hω : Bd b ω) : IsOpen (E.V ω) ∧ Bornology.IsBounded (E.V ω) ∧ (0 : ℂ) ∈ E.V ω := by
  obtain ⟨u, n, W⟩ := E.W hω
  exact ⟨W.uo, W.uc.isBounded.subset subset_closure, W.z0⟩

/-- the class of `ω` near the center is the zero set of `Λ` -/
lemma cls_iff (hω : Bd b ω) {h : Tan (E.V ω)} (hh : h ∈ ball (E.F ω) (E.D ω).ρ₀) : ∃ X Y, QL (fn h) X Y ∧ X ⊆ E.V ω ∧ Mx.ModGe X Y E.A⁻¹ ∧ (Cls (E.y ω 0) (fn h) X ↔ (E.D ω).Λ (E.y ω 0) h = 0) := by
  obtain ⟨u, n, W⟩ := E.W hω
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := (E.hG ω hω).mod h hh
  refine ⟨X, Y, a1, a2, a4, ?_⟩
  rw [Gr.zero W.gr W.gr_y hh, Cls, Cls, a3]

/-- **the maps of the class converge to the horseshoe** -/
theorem near : ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ ω, Bd b ω → ∀ i j : ℤ, i + n₀ ≤ j → ∀ h ∈ ball (E.F (sh j ω)) (E.D (sh j ω)).ρ₀, (E.D (sh j ω)).Λ (E.y (sh j ω) 0) h = 0 →
    Dop (qp ω i j) (E.V (sh i ω)) h ∧ ‖E.R ω i j h - E.F (sh i ω)‖ ≤ C * r ^ (j - i).toNat := by
  obtain ⟨r, hr, hr1, H⟩ := tow_rate E.K fun ω hω => ⟨_, _, E.hs ω hω⟩
  obtain ⟨C, hC, n₁, H⟩ := H E.A⁻¹ (inv_pos.2 E.hA)
  refine ⟨n₁ + 1, n₁.succ_pos, C / r, r, by positivity, hr, hr1, fun ω hω i j hij h hh h0 => ?_⟩
  have hi := sh_bd hω i
  have hj := sh_bd hω j
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := E.cls_iff hj hh
  obtain ⟨n, hn, hn'⟩ : ∃ n : ℕ, n₁ ≤ n ∧ (j - i).toNat = n + 1 := ⟨(j - i).toNat - 1, by omega, by omega⟩
  have hit : (𝕋).Itin (E.y (sh j ω) 0) fun k : ℕ => ω (1 - j + k) := by
    have h1 := (E.hs _ hj).it 0
    have h2 : (fun k : ℕ => ω (1 - j + k)) = fun k : ℕ => sh j ω (1 - (0 : ℕ) + k) := funext fun k => by show ω _ = ω _; congr 1; push_cast; ring
    rw [h2]; exact h1
  obtain ⟨b1, b2⟩ := H (fn h) X Y a1 a3 _ _ (a4.2 h0) hit (fun k => hω _) n hn
  have b2 := b2 (sh i ω) hi (fun k => by show ω _ = ω _; congr 1; omega) _ _ (E.hs _ hi)
  have hq : lp (fun k : ℕ => ω (1 - j + k)) n = qp ω i j := by rw [qp_lp ω (by omega), hn']; rfl
  rw [hq] at b1 b2
  have hsub := (E.hG _ hi).at'.2.1
  have hD : Dop (qp ω i j) (E.V (sh i ω)) h := ⟨b1, fun z hz k hk => a2 ((b2 z (hsub hz)).1 k hk)⟩
  obtain ⟨-, o1, o2⟩ := E.op hi
  obtain ⟨o3, -, o4⟩ := E.op hj
  refine ⟨hD, tan_dist_le (by positivity) fun z hz => ?_⟩
  rw [rn_eq o1 o2 o3 o4 (qp_pos _ _ _) hD z hz, (E.hG _ hi).at'.1 z hz, hn', pow_succ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hr.ne']
  exact (b2 z (hsub hz)).2

lemma shb_zero (ω : ℤ → (𝕋).P) : shb 0 ω = ω := funext fun i => by simp [shb]

/-- **the operator on the unstable curve**, by the limit of the levels -/
theorem curve_ren (hω : Bd b ω) {n : ℕ} {t : ℂ} (ht : t ∈ ball (0 : ℂ) E.κ₀) (H : Dop ((𝕋).lvlPeriod (fun k : ℕ => ω (1 - n + k)) n) (E.V ω) (E.Φ (shb n ω) (E.χ ω n t))) :
    Rop ((𝕋).lvlPeriod (fun k : ℕ => ω (1 - n + k)) n) (E.V ω) (E.Φ (shb n ω) (E.χ ω n t)) = E.Φ ω t := by
  set q := (𝕋).lvlPeriod (fun k : ℕ => ω (1 - n + k)) n with hq
  have hq0 : 0 < q := Finset.prod_pos fun _ _ => zero_lt_two.trans_le ((𝕋).two_le_period _)
  obtain ⟨o1, o2, o3⟩ := E.op hω
  obtain ⟨o4, o5, o6⟩ := E.op (shb_bd hω n)
  obtain ⟨l, c, l1, l2, l3⟩ := E.lim ω hω t ht
  have h0 := l3 0
  rw [shb_zero, E.xzero ω hω t ht] at h0
  have h1 := l3 n
  have h2 := (rn_diff o1 o2 o3 o4 o6 hq0 H).continuousAt.tendsto.comp h1
  refine tendsto_nhds_unique h2 (h0.congr' ?_)
  filter_upwards [h1.eventually (dn_open o4 o2 o3 H), l2, eventually_ge_atTop n] with k k1 k2 k3
  have e : lp (l k) k = lp (l k) (k - n) * q := by
    rw [lp, lp, show k + 1 = k - n + 1 + n by omega, Mx.lvl_add, hq]
    congr 2
    funext m; rw [l1]; congr 1; push_cast [Nat.cast_sub k3]; ring
  show hR (lp (l k) (k - 0)) (E.V ω) (c k) = Rop q (E.V ω) (hR (lp (l k) (k - n)) (E.V (shb n ω)) (c k))
  have a2 := k2 k le_rfl
  rw [Nat.sub_zero, e] at *
  exact (rop_hR o2 o3 o4 o5 o6 hq0 (lp_pos _ _) (k2 (k - n) (Nat.sub_le _ _)) a2 k1).symm

/-- the same for two shifts -/
theorem curve (hω : Bd b ω) {i j : ℤ} (hij : i ≤ j) : ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball 0 E.κ₀) ∧ (∀ t ∈ ball (0 : ℂ) E.κ₀, ‖χ t‖ ≤ E.P * E.r ^ (j - i).toNat * ‖t‖ ∧ χ t ∈ ball (0 : ℂ) E.κ) ∧
    ∀ t ∈ ball (0 : ℂ) E.κ₀, Dop (qp ω i j) (E.V (sh i ω)) (E.Φ (sh j ω) (χ t)) → E.R ω i j (E.Φ (sh j ω) (χ t)) = E.Φ (sh i ω) t := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = i + n := ⟨(j - i).toNat, by omega⟩
  have hi := sh_bd hω i
  have e : sh (i + n) ω = shb n (sh i ω) := funext fun k => by show ω _ = ω _; congr 1; ring
  have e1 : (i + n - i).toNat = n := by omega
  have e2 : qp ω i (i + n) = (𝕋).lvlPeriod (fun k : ℕ => sh i ω (1 - n + k)) n := by
    rw [qp, e1]; congr 1; funext k; show ω _ = ω _; congr 1; ring
  unfold Core.R
  rw [e, e1, e2]
  exact ⟨E.χ (sh i ω) n, E.xdif _ hi n, E.xle _ hi n, fun t ht H => E.curve_ren hi ht H⟩

end Core

end MLC.Ar

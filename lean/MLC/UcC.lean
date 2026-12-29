module

public import MLC.UcB

@[expose] public section

/-! # Contraction along hybrid classes at primitive levels, with an absolute rate

`prim_contr`: **there are absolute `r > 1`, `ρ > 0`, `C` such that the renormalizations of two quadratic-like maps of one class differ by at most `C / r ^ j` on `|z| ≤ ρ` after `j` primitive levels of large period, of any type.**

The proof is Schwarz's lemma. Two maps of one class of modulus `≥ ν` are the points `0` and `1` of a holomorphic disk `F_t`, `|t| < r`, of maps of the class (`paths`), with an absolute `r > 1`. By the beau bounds `prim_beau`,
the renormalizations of all `F_t` have modulus `≥ ν` again. So if `σ_j` bounds the distance after `j` levels for all pairs of maps of modulus `≥ ν`, then `σ_(j+1) ≤ σ_j / r`. There are no limits of parameters and no compactness of the set of types. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.Tun
open MLC.LitRen (SameOrb)
open MLC.Ar (cf nm cj cj_img cj_iter Wn)
open MLC.Mx (ModGe)

/-! ## 1. The bounds for a normalized map -/

/-- a map of modulus `≥ ν` with its normalization is defined and bounded on a disk of absolute size -/
theorem base {ν : ℝ} (hν : 0 < ν) : ∃ ρ > 0, ∃ C > 0, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y ν → 0 ∈ Kf g X → cf g ≠ 0 ∧ ∀ z, ‖z‖ ≤ ρ → z / cf g ∈ X ∧ ‖nm g z‖ ≤ C := by
  obtain ⟨B, δ, θ, hδ, hθ, hbox⟩ := Ar.box_of hν
  refine ⟨δ / 8, by positivity, max B 1, by positivity, fun g X Y hQ hM h0 => ?_⟩
  obtain ⟨a, ha, hN⟩ := Ar.exists_nrm hQ
  obtain ⟨m, hm, hm'⟩ := Ar.modGe_pre ha hM
  have hQa := hQ.sc ha
  obtain ⟨s, hs, t1, -, t3, t4⟩ := hbox _ _ _ m hQa hN hm' hm (by rw [Kf_sc ha]; simpa [pre] using h0)
  have hcf : a * cf g = 1 := by rw [← Ar.cf_sc ha]; exact Ar.cf_one (hQa.diff.analyticAt (hQa.isOpen.mem_nhds hQa.zero_mem)) hN
  have hc0 : cf g ≠ 0 := fun h => by rw [h, mul_zero] at hcf; exact zero_ne_one hcf
  have hae : a = (cf g)⁻¹ := eq_inv_of_mul_eq_one_left hcf
  refine ⟨hc0, fun z hz => ?_⟩
  have hU := unif_src hs
  have hz' : z ∈ src s := by
    have h1 := Cusp.quarter hU.diff hU.inj
    rw [hU.zero, (ev_deriv fun n => (hs.1 n).1).deriv] at h1
    rw [← hU.image]
    refine h1 (mem_ball_zero_iff.2 (hz.trans_lt ?_))
    have := hs.2.2.1; linarith
  have e : nm g z = G s z := by rw [t3 hz', nm, sc, hae, inv_inv, div_eq_inv_mul]
  refine ⟨by have := t1 hz'; rw [div_eq_inv_mul, ← hae]; exact this, ?_⟩
  rw [e]
  obtain ⟨t, ht, rfl⟩ := hz'
  rw [G_ev hs ht]
  exact (hs.2.2.2.2.2.2.2 _ (sq_mem_ball ht)).trans (le_max_left _ _)

/-! ## 2. Chains of primitive levels -/

/-- `x` has `j` successive primitive renormalizations of relative periods `≥ P`, with the product `q`, and the last class is `e`. Several levels, of any kind, can be between two successive ones. -/
inductive Chn (P : ℕ) : ℕ → M → ℕ → M → Prop
  | nil (x : M) : Chn P 0 x 1 x
  | cons {j : ℕ} {x d e : M} {n q : ℕ} {t t' : ℝ} {r : ℂ} (h : Po n t t' r) (hp : ¬ SameOrb t t') (hx : (x : ℂ) ∈ Co n t t' r) (hn : P ≤ n) (hd : HRes x n d) (hc : Chn P j d q e) : Chn P (j + 1) x (n * q) e

lemma wn_mul {g : ℂ → ℂ} {X A : Set ℂ} {n q : ℕ} {z : ℂ} (hn : 0 < n) (hA : ∀ w ∈ A, ∀ i < n, g^[i] w ∈ X) (hz : z ∈ Wn g^[n] A q) : z ∈ Wn g X (n * q) := fun i hi => by
  have h1 := hz (i / n) (Nat.div_lt_of_lt_mul hi)
  rw [← iterate_mul] at h1
  have h2 := hA _ h1 (i % n) (Nat.mod_lt _ hn)
  rwa [← iterate_add_apply, Nat.mod_add_div] at h2

/-- the bound of `prim_beau` with its period -/
structure Beau (ν μ : ℝ) (P : ℕ) : Prop where
  ren : ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ x : M, Cls x g X → ∀ (n : ℕ) (t t' : ℝ) (r : ℂ), Po n t t' r → ¬ SameOrb t t' → (x : ℂ) ∈ Co n t t' r → P ≤ n →
    ∀ d : M, HRes x n d → ∃ X' Y', QL g^[n] X' Y' ∧ ModGe X' Y' ν ∧ Cls d g^[n] X' ∧ ∀ z ∈ X', ∀ i < n, g^[i] z ∈ X

lemma Beau.mono {ν μ : ℝ} {P P' : ℕ} (H : Beau ν μ P) (h : P ≤ P') : Beau ν μ P' :=
  ⟨fun g X Y a b x c n t t' r e f i j => H.ren g X Y a b x c n t t' r e f i (h.trans j)⟩

/-- the renormalizations of one map are uniformly bounded -/
theorem reg {ν ρ C : ℝ} {P : ℕ} (hB : Beau ν ν P) (hb : ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y ν → 0 ∈ Kf g X → cf g ≠ 0 ∧ ∀ z, ‖z‖ ≤ ρ → z / cf g ∈ X ∧ ‖nm g z‖ ≤ C) {j : ℕ} {x e : M} {q : ℕ} (hc : Chn P j x q e) :
    ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y ν → Cls x g X → cf g^[q] ≠ 0 ∧ (∀ z, ‖z‖ ≤ ρ → z / cf g^[q] ∈ Wn g X q ∧ ‖nm g^[q] z‖ ≤ C) ∧ ∃ X' Y', QL g^[q] X' Y' ∧ ModGe X' Y' ν ∧ Cls e g^[q] X' := by
  induction hc with
  | nil x =>
    intro g X Y hQ hM hx
    obtain ⟨h1, h2⟩ := hb g X Y hQ hM hx.1
    rw [iterate_one]
    refine ⟨h1, fun z hz => ⟨fun i hi => ?_, (h2 z hz).2⟩, X, Y, hQ, hM, hx⟩
    obtain rfl : i = 0 := by omega
    exact (h2 z hz).1
  | cons h hp hx hn hd hc ih =>
    intro g X Y hQ hM hxg
    obtain ⟨A, B, a1, a2, a3, a4⟩ := hB.ren g X Y hQ hM _ hxg _ _ _ _ h hp hx hn _ hd
    obtain ⟨b1, b2, b3⟩ := ih _ A B a1 a2 a3
    rw [iterate_mul]
    exact ⟨b1, fun z hz => ⟨wn_mul (by have := h.two_le; omega) a4 (b2 z hz).1, (b2 z hz).2⟩, b3⟩

/-! ## 3. The contraction -/

/-- **the contraction for maps of modulus `≥ ν`** -/
theorem contr {ν ν' ρ C r : ℝ} {P : ℕ} (hr : 1 < r) (hB : Beau ν ν P) (hB' : Beau ν ν' P) (hb : ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y ν → 0 ∈ Kf g X → cf g ≠ 0 ∧ ∀ z, ‖z‖ ≤ ρ → z / cf g ∈ X ∧ ‖nm g z‖ ≤ C)
    (hp : ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y ν → QL g' X' Y' → ModGe X' Y' ν → ∀ x : M, Cls x g X → Cls x g' X' →
      ∃ (Q : ℝ) (N A' B' : Set ℂ) (k : ℕ → ℂ → ℂ ≃ₜ ℂ), N ⊆ X ∧ (∀ i, g^[i] 0 ∈ N) ∧ (∀ n, Ar.PthK Q g N (Kf g N) r (k n)) ∧ (∀ n, ∀ t ∈ ball (0 : ℂ) r, ∃ A B, QL (cj (k n t) g) A B ∧ ModGe A B ν' ∧ Cls x (cj (k n t) g) A ∧ A ⊆ k n t '' N) ∧
        A' ⊆ X' ∧ QL g' A' B' ∧ ModGe A' B' ν' ∧ Cls x g' A' ∧
        ∀ q z, cf g'^[q] ≠ 0 → z / cf g'^[q] ∈ Wn g' A' q → Tendsto (fun n => nm (cj (k n 1) g^[q]) z) atTop (𝓝 (nm g'^[q] z)))
    {j : ℕ} {x e : M} {q : ℕ} (hc : Chn P j x q e) :
    ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y ν → QL g' X' Y' → ModGe X' Y' ν → Cls x g X → Cls x g' X' → ∀ z, ‖z‖ ≤ ρ → ‖nm g'^[q] z - nm g^[q] z‖ ≤ 2 * C / r ^ j := by
  induction hc with
  | nil x =>
    intro g g' X Y X' Y' hQ hM hQ' hM' hx hx' z hz
    have h1 := ((hb g X Y hQ hM hx.1).2 z hz).2
    have h2 := ((hb g' X' Y' hQ' hM' hx'.1).2 z hz).2
    rw [iterate_one, iterate_one, pow_zero, div_one]
    exact (norm_sub_le _ _).trans (by linarith)
  | @cons j x d e n q t t' r₀ h hs hx hn hd hc ih =>
    intro g g' X Y X' Y' hQ hM hQ' hM' hxg hxg' z hz
    have n0 : 0 < n := by have := h.two_le; omega
    obtain ⟨Q, N, A', B', k, -, h0N, hP, hk, -, d1, d2, d3, d4⟩ := hp g g' X Y X' Y' hQ hM hQ' hM' x hxg hxg'
    obtain ⟨A₀, B₀, a1, a2, a3, -⟩ := hB.ren g X Y hQ hM x hxg n t t' r₀ h hs hx hn d hd
    -- the end of the path
    obtain ⟨A₁, B₁, b1, b2, b3, b4⟩ := hB'.ren g' A' B' d1 d2 x d3 n t t' r₀ h hs hx hn d hd
    obtain ⟨c1, c2, -⟩ := reg hB hb hc _ A₁ B₁ b1 b2 b3
    rw [← iterate_mul] at c1 c2
    have hlim := d4 (n * q) z c1 (wn_mul n0 b4 (c2 z hz).1)
    refine le_of_tendsto (hlim.sub_const _).norm (.of_forall fun m => ?_)
    -- Schwarz's lemma
    have key := (hP m).schwarz hr (q := n * q) (fun i _ => h0N i) (z := z) (ε := 2 * C / r ^ j) fun s hs' => by
      obtain ⟨A, B, e1, e2, e3, e4⟩ := hk m s hs'
      obtain ⟨A₂, B₂, f1, f2, f3, f4⟩ := hB'.ren _ A B e1 e2 x e3 n t t' r₀ h hs hx hn d hd
      obtain ⟨g1, g2, -⟩ := reg hB hb hc _ A₂ B₂ f1 f2 f3
      have h3 := ih _ _ A₀ B₀ A₂ B₂ a1 a2 f1 f2 a3 f3 z hz
      rw [← iterate_mul] at g1 g2
      rw [← iterate_mul, ← iterate_mul] at h3
      have g3 := wn_mul n0 f4 (g2 z hz).1
      rw [cj_iter] at g1 g3 h3
      refine ⟨g1, fun i hi => ?_, h3⟩
      have h4 := e4 (g3 i hi)
      rw [cj_iter] at h4
      obtain ⟨u, hu, e⟩ := h4
      rw [cj] at e
      rw [← (k m s).injective e]; exact hu
    refine key.trans (le_of_eq ?_)
    rw [pow_succ, div_div]

/-- **Contraction at primitive levels, with an absolute rate.** `r`, `ρ`, `C`, `ν` and `P` are absolute. For each `μ > 0` there is a period `P₁` such that for two quadratic-like maps `g`, `g'` of modulus `≥ μ` and of one class `x`, a primitive level of period `n ≥ P₁`,
and `j` more primitive levels of relative periods `≥ P`, the normalized renormalizations at the last level are defined on `|z| ≤ ρ`, bounded by `C`, and differ by at most `C / r ^ j`. The levels between can be of any type. -/
theorem prim_contr : ∃ r > 1, ∃ ρ > 0, ∃ C > 0, ∃ ν > 0, ∃ P : ℕ, ∀ μ > 0, ∃ P₁ : ℕ, ∀ (x : M) (n : ℕ) (t t' : ℝ) (r₀ : ℂ), Po n t t' r₀ → ¬ SameOrb t t' → (x : ℂ) ∈ Co n t t' r₀ → P₁ ≤ n → ∀ d : M, HRes x n d → ∀ (j q : ℕ) (e : M), Chn P j d q e →
    (∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → Cls x g X → cf g^[n * q] ≠ 0 ∧ (∀ z, ‖z‖ ≤ ρ → (∀ i < n * q, g^[i] (z / cf g^[n * q]) ∈ X) ∧ ‖nm g^[n * q] z‖ ≤ C) ∧ ∃ X' Y', QL g^[n * q] X' Y' ∧ ModGe X' Y' ν ∧ Cls e g^[n * q] X') ∧
    ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y μ → QL g' X' Y' → ModGe X' Y' μ → Cls x g X → Cls x g' X' → ∀ z, ‖z‖ ≤ ρ → ‖nm g'^[n * q] z - nm g^[n * q] z‖ ≤ C / r ^ j := by
  obtain ⟨ν, hν, HB⟩ := prim_beau
  have HB : ∀ μ > 0, ∃ P, Beau ν μ P := fun μ hμ => by
    obtain ⟨P, h⟩ := HB μ hμ
    refine ⟨P, ⟨fun g X Y a b x c n t t' r e f i j d k => ?_⟩⟩
    obtain ⟨X', Y', h1, h2, h3, h4⟩ := h g X Y a b x c n t t' r e f i j d k
    exact ⟨X', Y', h1.ql, h2, h3, h4⟩
  obtain ⟨ρ, hρ, C, hC, hb⟩ := base hν
  obtain ⟨r, hr, ν', hν', hp⟩ := paths hν
  obtain ⟨Pa, ha⟩ := HB ν hν
  obtain ⟨Pb, hb'⟩ := HB ν' hν'
  have hB := ha.mono (le_max_left Pa Pb)
  have hB' := hb'.mono (le_max_right Pa Pb)
  refine ⟨r, hr, ρ, hρ, 2 * C, by positivity, ν, hν, max Pa Pb, fun μ hμ => ?_⟩
  obtain ⟨P₁, hP₁⟩ := HB μ hμ
  refine ⟨P₁, fun x n t t' r₀ h hs hx hn d hd j q e hc => ⟨fun g X Y hQ hM hxg => ?_, fun g g' X Y X' Y' hQ hM hQ' hM' hxg hxg' z hz => ?_⟩⟩
  · obtain ⟨A, B, a1, a2, a3, a4⟩ := hP₁.ren g X Y hQ hM x hxg n t t' r₀ h hs hx hn d hd
    obtain ⟨b1, b2, b3⟩ := reg hB hb hc _ A B a1 a2 a3
    rw [← iterate_mul] at b1 b2 b3
    exact ⟨b1, fun z hz => ⟨wn_mul (by have := h.two_le; omega) a4 (b2 z hz).1, (b2 z hz).2.trans (by linarith)⟩, b3⟩
  · obtain ⟨A, B, a1, a2, a3, -⟩ := hP₁.ren g X Y hQ hM x hxg n t t' r₀ h hs hx hn d hd
    obtain ⟨A', B', b1, b2, b3, -⟩ := hP₁.ren g' X' Y' hQ' hM' x hxg' n t t' r₀ h hs hx hn d hd
    have := contr hr hB hB' hb hp hc _ _ A B A' B' a1 a2 b1 b2 a3 b3 z hz
    rwa [← iterate_mul, ← iterate_mul] at this

end MLC.Ub

module

public import MLC.CpE

@[expose] public section

/-! # Universal scaling: the copies of one repeated word

* `Wi.cv`: the maps of parameters at the levels `n k` converge in the slice if they converge near `0`; `Wi.nz`: their heights have a limit `≠ 0` if the class is not the class of the towers;
* `Wi.vit`: if this is known for the classes of a sequence with heights tending to `0`, then the heights over every class near `y₀` converge (Vitali);
* `Frm`, `exists_frm`: the slice, the coordinates and the limits of the ratios of their derivatives, for one repeated word;
* **`exists_scale`: for each word `v ≠ []` with fixed point `x` there is a number `ζ`, `‖ζ‖ > 1`, such that for all centers and all points `w ≠ x` of `∂M` the ratios `(c_k - x) / (c_{k+1} - x)` converge to `ζ`**, where `c_k` is the point `w` of the copy with the word `v v … v`;
* **`exists_feigenbaum`: also `(c_k - c_{k+1}) / (c_{k+1} - c_{k+2}) → ζ`.** For `v` the letter of period doubling and `w = 0` the `c_k` are the centers of the period doubling cascade and `ζ` is Feigenbaum's constant (`MLC/CpG.lean`; that its value is `4.669…` is not proved). -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

/-! ## 1. Limits in the slice -/

/-- a function near the identity has at most one zero, with a bound -/
lemma near_id {F : ℂ → ℂ} {κ : ℝ} (hκ : 0 < κ) (hF : DifferentiableOn ℂ F (ball 0 κ)) (h : ∀ z ∈ ball (0 : ℂ) κ, ‖F z - z‖ ≤ κ / 16) {a c : ℂ} (ha : a ∈ closedBall (0 : ℂ) (κ / 4)) (hc : c ∈ closedBall (0 : ℂ) (κ / 4)) (h0 : F a = 0) :
    ‖a - c‖ ≤ 2 * ‖F c‖ := by
  have hsub : closedBall (0 : ℂ) (κ / 4) ⊆ ball 0 (κ / 2) := closedBall_subset_ball (by linarith)
  have hsub2 : ball (0 : ℂ) (κ / 2) ⊆ ball 0 κ := ball_subset_ball (by linarith)
  have hH : DifferentiableOn ℂ (fun z => F z - z) (ball 0 κ) := hF.sub differentiableOn_id
  have h1 : ‖(F a - a) - (F c - c)‖ ≤ 1 / 4 * ‖a - c‖ := by
    refine (convex_ball (0 : ℂ) (κ / 2)).norm_image_sub_le_of_norm_deriv_le (f := fun z => F z - z) (fun z hz => hH.differentiableAt (isOpen_ball.mem_nhds (hsub2 hz))) (fun z hz => ?_) (hsub hc) (hsub ha)
    have h2 : closedBall z (κ / 4) ⊆ ball 0 κ := closedBall_subset_ball' (by rw [dist_zero_right]; linarith [mem_ball_zero_iff.1 hz])
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ((hH.mono h2).diffContOnCl_ball subset_rfl) fun w hw => h w (h2 (sphere_subset_closedBall hw))).trans (le_of_eq ?_)
    field_simp; norm_num
  rw [h0] at h1
  have h3 : a - c = -((0 - a) - (F c - c)) - F c := by ring
  have h4 := norm_sub_le (-((0 - a) - (F c - c))) (F c)
  rw [← h3, norm_neg] at h4
  linarith [norm_nonneg (F c)]

section
variable (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

/-- **maps that converge near `0` converge in the slice** -/
theorem Wi.cv {c : ℕ → ℂ} (hc : ∀ᶠ k in atTop, c k ∈ On l S r ε x τ (u k) (n k)) {g : ℂ → ℂ} {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (hl : ∀ z ∈ ball (0 : ℂ) ρ₁, Tendsto (fun k => Ret (lp (l (u k)) (n k)) (c k) z) atTop (𝓝 (g z))) : ∃ m ∈ ball h₀ ρ₀, Tendsto (fun k => hR (lp (l (u k)) (n k)) U (c k)) atTop (𝓝 m) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  have lim : ∀ κ : ℕ → ℕ, Tendsto κ atTop atTop → (∀ j, N ≤ κ j) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m ∈ ball h₀ ρ₀, Tendsto (fun j => hR (lp (l (u (κ (φ j)))) (n (κ (φ j)))) U (c (κ (φ j)))) atTop (𝓝 m) ∧ ∀ z ∈ ball (0 : ℂ) ρ₁ ∩ U, fn m z = g z := fun κ hκ h => by
    obtain ⟨φ, hφ, m, m1, m2⟩ := W.subl hκ (c := fun j => c (κ j)) fun j => hN _ (h j)
    refine ⟨φ, hφ, m, m1, m2, fun z hz => ?_⟩
    refine tendsto_nhds_unique (eval_lim W.uo m2 hz.2 tendsto_const_nhds) (((hl z hz.1).comp (hκ.comp hφ.tendsto_atTop)).congr fun j => ?_)
    exact (W.fnR ((hN _ (h (φ j))).2 _ le_rfl).1 (subset_closure hz.2)).symm
  obtain ⟨-, -, m, m1, -, m3⟩ := lim (fun j => j + N) (tendsto_add_atTop_nat N) fun j => Nat.le_add_left _ _
  refine ⟨m, m1, tendsto_of_subseq_tendsto fun ν hν => ?_⟩
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hν.eventually_ge_atTop N)
  obtain ⟨φ, -, m', -, m2', m3'⟩ := lim (fun j => ν (j + N')) (hν.comp (tendsto_add_atTop_nat N')) fun j => hN' _ (Nat.le_add_left _ _)
  have h1 : EqOn (fn m') (fn m) U := by
    refine ((fn_diff m').1.analyticOnNhd W.uo).eqOn_of_preconnected_of_eventuallyEq ((fn_diff m).1.analyticOnNhd W.uo) W.con W.z0 ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ₁, W.uo.mem_nhds W.z0] with z z1 z2
    rw [m3' z ⟨z1, z2⟩, m3 z ⟨z1, z2⟩]
  have h2 : m' = m := tan_ext (h1.of_subset_closure (fn_diff m').2 (fn_diff m).2 subset_closure subset_rfl)
  exact ⟨fun j => φ j + N', by rw [← h2]; exact m2'⟩

/-- the heights of parameters with another class do not tend to `0` -/
lemma Wi.nz {κ : ℝ} {ψ : ℕ → ℂ → ℂ} (hψ : ∀ᶠ k in atTop, Crd x l S d u n r ε τ Λ κ (ψ k) k) {w : M} (hw : w ∈ Gr Q h₀ e ρ₀ r₁ Λ) (hne : w ≠ y₀) {t : ℕ → ℂ}
    (ht : ∀ᶠ k in atTop, t k ∈ ball (0 : ℂ) κ ∧ Λ w (hR (lp (l (u k)) (n k)) U (ψ k (t k))) = 0) {s : ℂ} (hs : Tendsto t atTop (𝓝 s)) : s ≠ 0 := by
  obtain ⟨a, ha, h1⟩ := W.apart hw hne
  have h2 : a ≤ ‖s‖ := by
    refine ge_of_tendsto hs.norm ?_
    filter_upwards [hψ, h1, ht] with k ⟨_, _, k3, _, k5⟩ k6 ⟨k7, k8⟩
    have := k6 _ (k3 k7) k8
    rwa [k5 _ k7] at this
  exact norm_pos_iff.1 (ha.trans_le h2)

/-- **the heights over a class near `y₀` converge**, if they do for a sequence of classes with limits tending to `0` -/
theorem Wi.vit {κ : ℝ} (hκ : 0 < κ) {ψ : ℕ → ℂ → ℂ} (hψ : ∀ᶠ k in atTop, Crd x l S d u n r ε τ Λ κ (ψ k) k) {t : ℕ → ℕ → ℂ} {s : ℕ → ℂ} {m : ℕ → Tan U}
    (h1 : ∀ j, Tendsto (t j) atTop (𝓝 (s j))) (h2 : ∀ j, m j ∈ ball h₀ ρ₀ ∧ Tendsto (fun k => hR (lp (l (u k)) (n k)) U (ψ k (t j k))) atTop (𝓝 (m j))) (h3 : Tendsto s atTop (𝓝 0)) (h4 : ∀ j, s j ≠ 0)
    {w : M} (hw : w ∈ Gr Q h₀ e ρ₀ r₁ Λ) (hsm : ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), ‖Λ w (hR (lp (l (u k)) (n k)) U c) - Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ < κ / 16)
    {t₀ : ℕ → ℂ} (ht : ∀ᶠ k in atTop, t₀ k ∈ closedBall (0 : ℂ) (κ / 4) ∧ Λ w (hR (lp (l (u k)) (n k)) U (ψ k (t₀ k))) = 0) : ∃ s₀, Tendsto t₀ atTop (𝓝 s₀) := by
  set F : ℕ → ℂ → ℂ := fun k z => Λ w (hR (lp (l (u k)) (n k)) U (ψ k z)) with hF
  have hFd : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball 0 κ) ∧ ∀ z ∈ ball (0 : ℂ) κ, ‖F k z‖ ≤ r₁ := by
    filter_upwards [hψ, W.diff, W.near'] with k ⟨p1, _, p3, _, _⟩ k2 k3
    exact ⟨(k2 w hw).comp p1 p3, fun z hz => ((hw.2 _ (k3 _ (p3 hz))).1).le⟩
  have hFs : ∀ᶠ k in atTop, ∀ z ∈ ball (0 : ℂ) κ, ‖F k z - z‖ ≤ κ / 16 := by
    filter_upwards [hψ, hsm] with k ⟨_, _, p3, _, p5⟩ k2 z hz
    have := k2 _ (p3 hz)
    rw [p5 z hz] at this
    exact this.le
  obtain ⟨Φ, f1, f2⟩ := vitali_ball hκ hFd h1 (L := fun j => Λ w (m j)) (fun j => ((hw.1 _ (h2 j).1).continuousAt.tendsto).comp (h2 j).2) h3 h4
  obtain ⟨N, hN⟩ := eventually_atTop.1 ht
  obtain ⟨s₀, hs₀, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) (κ / 4)).tendsto_subseq (x := fun k => t₀ (k + N)) fun k => (hN _ (Nat.le_add_left _ _)).1
  have hsκ : s₀ ∈ ball (0 : ℂ) κ := closedBall_subset_ball (by linarith) hs₀
  have hφt : Tendsto (fun j => φ j + N) atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hΦ : Φ s₀ = 0 := by
    have h5 : Tendsto (fun j => F (φ j + N) (t₀ (φ j + N))) atTop (𝓝 (Φ s₀)) := by
      have f3 : TendstoLocallyUniformlyOn (fun j => F (φ j + N)) Φ atTop (ball 0 κ) := fun v hv z hz => by
        obtain ⟨t, ht, h⟩ := f2 v hv z hz
        exact ⟨t, ht, hφt.eventually h⟩
      exact f3.tendsto_comp (f1.continuousOn _ hsκ) hsκ (tendsto_nhdsWithin_iff.2 ⟨hl, hl.eventually (isOpen_ball.mem_nhds hsκ)⟩)
    exact tendsto_nhds_unique h5 (tendsto_const_nhds.congr fun j => (hN _ (Nat.le_add_left _ _)).2.symm)
  have h6 : Tendsto (fun k => 2 * ‖F k s₀‖) atTop (𝓝 0) := by
    have := ((f2.tendsto_at hsκ).norm).const_mul 2
    rwa [hΦ, norm_zero, mul_zero] at this
  refine ⟨s₀, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h6)⟩
  filter_upwards [hFd, hFs, ht] with k k1 k2 k3
  exact near_id hκ k1.1 k2 k3.1 hs₀ k3.2

end

/-! ## 2. The letters -/

/-- the letters around the end of the periodic part -/
lemma lets {v : List (𝕋).P} (hv : v ≠ []) (m : ℕ → (𝕋).P) : ∃ ω : ℤ → (𝕋).P, ∀ j : ℤ, ∀ᶠ k : ℕ in atTop, spl (v.length * (k + 1)) (pseq v hv) m (((v.length * (k + 1) - 1 : ℕ) : ℤ) + j).toNat = ω j := by
  have hq := len_pos hv
  refine ⟨fun j => if 1 ≤ j then m (j - 1).toNat else pseq v hv ((j - 1) % (v.length : ℤ)).toNat, fun j => ?_⟩
  filter_upwards [eventually_ge_atTop (-j).toNat] with k hk
  have h1 : k + 1 ≤ v.length * (k + 1) := Nat.le_mul_of_pos_left _ hq
  have h2 : ((v.length * (k + 1) - 1 : ℕ) : ℤ) = (v.length : ℤ) * (k + 1) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h1' : (k : ℤ) + 1 ≤ (v.length : ℤ) * (k + 1) := by exact_mod_cast h1
  rw [spl]
  split_ifs with h3 h4 h4
  · exfalso; omega
  · rw [pseq, pseq]
    congr 1
    have h5 : ((((v.length * (k + 1) - 1 : ℕ) : ℤ) + j).toNat : ℤ) = (j - 1) + (v.length : ℤ) * (k + 1) := by rw [Int.toNat_of_nonneg (by omega), h2]; ring
    have h6 := Int.emod_nonneg (j - 1) (by omega : (v.length : ℤ) ≠ 0)
    have h7 := Int.emod_lt_of_pos (j - 1) (by omega : (0 : ℤ) < v.length)
    rw [Nat.mod_eq_of_lt (a := ((j - 1) % (v.length : ℤ)).toNat) (by omega)]
    zify
    rw [h5, Int.toNat_of_nonneg h6, Int.add_mul_emod_self_left]
  · congr 1; omega
  · exfalso; omega

lemma spl_self {v : List (𝕋).P} (hv : v ≠ []) (k : ℕ) : spl (v.length * k) (pseq v hv) (pseq v hv) = pseq v hv := funext fun j => by
  rw [spl]
  split_ifs with h
  · rfl
  · rw [pseq, pseq, Nat.sub_mul_mod (not_lt.1 h)]

/-! ## 3. The scaling factor -/

/-- the levels at the ends of the periods -/
def nq (v : List (𝕋).P) (k : ℕ) : ℕ := v.length * (k + 1) - 1

/-- **The slice and the coordinates of a repeated word** `v` with the fixed point `x`: one slice (`Wi`) for all levels `nq v k`, univalent coordinates `ψ k` in the parameter plane whose variable is the height of the level map, with derivatives whose ratios converge to `μ`,
and parameters `ψ k (t j k)` with `t j k → s j ≠ 0`, `s j → 0`, whose level maps converge to `m j`. -/
structure Frm (v : List (𝕋).P) (hv : v ≠ []) (x : M) (b : ℕ) (B δ θ : ℝ) (r : ℕ) (ε B' δ' θ' τ : ℝ) (S : Unit → ℕ → Co) (d : Unit → ℕ → M) (Q T : Set ℂ) {U : Set ℂ} (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ)
    (κ : ℝ) (ψ : ℕ → ℂ → ℂ) (μ : ℂ) (t : ℕ → ℕ → ℂ) (s : ℕ → ℂ) (m : ℕ → Tan U) : Prop where
  W : Wi b B δ θ r ε B' δ' θ' τ (fun _ : Unit => x) (fun _ => pseq v hv) S d (fun _ => ()) (nq v) x Q T h₀ e ρ₀ r₁ Λ r₃
  hκ : 0 < κ
  crd : ∀ᶠ k in atTop, Crd (fun _ : Unit => x) (fun _ => pseq v hv) S d (fun _ => ()) (nq v) r ε τ Λ κ (ψ k) k
  dn : ∀ k, d () (nq v k) = x
  hμ : μ ≠ 0
  hμ1 : ‖μ‖ < 1
  der : Tendsto (fun k => deriv (ψ (k + 1)) 0 / deriv (ψ k) 0) atTop (𝓝 μ)
  lim : ∀ j, Tendsto (t j) atTop (𝓝 (s j))
  mem : ∀ j, m j ∈ ball h₀ ρ₀
  val : ∀ j, Tendsto (fun k => hR (lp (pseq v hv) (nq v k)) U (ψ k (t j k))) atTop (𝓝 (m j))
  s0 : Tendsto s atTop (𝓝 0)
  sne : ∀ j, s j ≠ 0
  step : ∀ j, ∀ᶠ k in atTop, t j (k + 1) ∈ ball (0 : ℂ) κ ∧ t (j + 1) k ∈ ball (0 : ℂ) κ ∧ ψ (k + 1) (t j (k + 1)) = ψ k (t (j + 1) k)
  all : ∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k + 2] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 μ)
  /-- the center of the slice is the map of a tower, and the domain is close to its filled set -/
  tk : ∃ (N : ℕ) (ρ : ℝ) (ω : ℤ → (𝕋).P) (σ : ℕ → Co) (y : ℕ → M), Tc b B δ θ N ρ ∧ (∀ ω, Bd b ω → ∃ s y, Tow b B δ θ ω s y) ∧ (∀ j, (𝕋).period (pseq v hv j) ≤ b) ∧ (∀ j : ℤ, ∀ᶠ k in atTop, pseq v hv ((nq v k : ℤ) + j).toNat = ω j) ∧
    Tow b B δ θ ω σ y ∧ closure U ⊆ cthickening ρ (Kf (G (σ 0)) (src (σ 0))) ∧ ∀ z ∈ closure U, fn h₀ z = G (σ 0) z

theorem exists_frm {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ (b : ℕ) (B δ θ : ℝ) (r : ℕ) (ε B' δ' θ' τ : ℝ) (S : Unit → ℕ → Co) (d : Unit → ℕ → M) (U Q T : Set ℂ) (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ)
    (κ : ℝ) (ψ : ℕ → ℂ → ℂ) (μ : ℂ) (t : ℕ → ℕ → ℂ) (s : ℕ → ℂ) (m : ℕ → Tan U), Frm v hv x b B δ θ r ε B' δ' θ' τ S d Q T h₀ e ρ₀ r₁ Λ r₃ κ ψ μ t s m := by
  have hq := len_pos hv
  obtain ⟨w₀, m₀, b₀, hw₀, hm₀, hb₀⟩ := exists_other x
  obtain ⟨b₁, hb₁⟩ : ∃ b, ∀ i ∈ v, (𝕋).period i ≤ b := ⟨(v.map (𝕋).period).sum, fun i hi => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hi)⟩
  set b := max b₁ b₀ with hb
  set l := pseq v hv with hl
  have hlb : ∀ k, (𝕋).period (l k) ≤ b := fun k => (hb₁ _ (pseq_mem hv k)).trans (le_max_left _ _)
  have hxl : (𝕋).Itin x l := itin_fix hv hx
  set A := (𝕋).comp v with hA
  have hAi : Function.Injective A := (𝕋).comp_injective v
  -- the levels
  set n : ℕ → ℕ := nq v with hn
  have hn1 : ∀ k, n k + 1 = v.length * (k + 1) := fun k => Nat.sub_add_cancel (Nat.mul_pos hq (Nat.succ_pos k))
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono (fun k => by have := hn1 k; have := Nat.le_mul_of_pos_left (k + 1) hq; simp only [id]; omega) tendsto_id
  have hcp : ∀ k, (𝕋).comp ((𝕋).pre l (n k + 1)) = A^[k + 1] := fun k => by rw [hn1, hl, pre_pseq]
  have hxi : ∀ k, A^[k] x = x := fun k => iterate_fixed hx k
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tcv b
  obtain ⟨S, d, Tx⟩ := hT x l hxl hlb
  have hdx : ∀ k, d (n k) = x := fun k => (𝕋).comp_injective _ ((Tx.comp (n k)).trans (by rw [hcp, hxi]))
  -- the slice
  obtain ⟨ω, hω⟩ := lets hv l
  have hω : ∀ j : ℤ, ∀ᶠ k in atTop, l (((n k : ℕ) : ℤ) + j).toNat = ω j := fun j => (hω j).mono fun k hk => by rwa [spl_self] at hk
  obtain ⟨s₁, y₁, T₁, hg⟩ := lev_same K (fun _ : ℕ => Tx) hnt (ω := ω) hω
  obtain ⟨r, ε, B', δ', θ', τ, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, hUth, W⟩ := exists_wi_all K.hδ K.hθ (fun _ : Unit => Tx) (fun _ => ()) hnt (y₀ := x) (tendsto_const_nhds.congr fun k => (hdx k).symm) (g := G (s₁ 0)) (K := Kf (G (s₁ 0)) (src (s₁ 0))) (fun κ σ hκ _ hσ => by
    obtain ⟨h1, -, h2⟩ := hg κ σ hκ hσ
    exact ⟨h1, h2.eventuallyEq_of_mem (mem_of_superset (ball_mem_nhds 0 (by linarith [K.hρ] : 0 < 2 * ρ)) ((ball_subset_thickening (T₁.pr 0).c₁.1 _).trans (thickening_subset_cthickening _ _)))⟩) K.hρ
  have hUc : closure U ⊆ cthickening ρ (Kf (G (s₁ 0)) (src (s₁ 0))) := hUth.trans (thickening_subset_cthickening _ _)
  have hfn : ∀ z ∈ closure U, fn h₀ z = G (s₁ 0) z := fun z hz => by
    obtain ⟨σ, hσ, φ, hφ, l1⟩ := (show IsCompact (Box B δ θ) from box_compact K.hδ K.hθ).tendsto_subseq (x := fun k => S (n k)) fun k => Tx.lv.box _
    rw [(W.us φ σ hφ.tendsto_atTop hσ l1).2 z hz]
    exact (hg φ σ hφ.tendsto_atTop l1).2.2 (cthickening_mono (by linarith [K.hρ]) _ (hUc hz))
  obtain ⟨κ, hκ, ψ, hψ⟩ := W.coord
  obtain ⟨C, hC, hu⟩ := univ_two hκ
  set D : ℕ → ℂ := fun k => deriv (ψ k) 0 with hD
  have hψD : ∀ᶠ k in atTop, D k ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) (κ / 2), ‖ψ k t - x - D k * t‖ ≤ C * ‖D k‖ * ‖t‖ ^ 2 := hψ.mono fun k ⟨p1, p2, _, p4, _⟩ => by
    have := hu _ p1 p2
    rw [p4] at this
    exact ⟨Koebe.deriv_ne_zero_of_injOn isOpen_ball p1 p2 (mem_ball_self hκ), this⟩
  set z : ℕ → M → ℂ := fun k w => (A^[k + 1] w : ℂ) - x with hz
  have hzs : ∀ k w, z (k + 1) w = z k (A w) := fun _ _ => rfl
  -- small positions
  have small : ∀ η > 0, ∃ V ∈ 𝓝 x, ∀ w ∈ V, w ∈ Idx → ∀ s, Ps (x : ℂ) ψ z (κ / 2) s w → ‖s‖ ≤ η := fun η hη => by
    obtain ⟨V, hV, h1⟩ := W.pts (η := min η (κ / 4)) (lt_min hη (by positivity)) (by linarith [min_le_right η (κ / 4)]) hψ
    refine ⟨V, hV, fun w hw hwI s ⟨_, t, t1, t2⟩ => le_of_tendsto t1.norm ?_⟩
    filter_upwards [h1, t2, hψ] with k k1 ⟨k2, k3⟩ k4
    obtain ⟨-, t', t3, -, t4⟩ := k1 w hw hwI
    rw [hcp] at t4
    have h5 : t k = t' := k4.2.1 (ball_subset_ball (by linarith) k2) (closedBall_subset_ball (by linarith [min_le_right η (κ / 4)]) t3) (by rw [t4]; exact sub_left_injective k3)
    rw [h5]; exact (mem_closedBall_zero_iff.1 t3).trans (min_le_left _ _)
  -- the parameters near `x`
  obtain ⟨V₁, hV₁, h1⟩ := W.pts (by positivity : 0 < κ / 4) (by linarith) hψ
  obtain ⟨V₂, hV₂, h2⟩ := W.unif (by positivity : 0 < κ / 16)
  have ex : ∀ w ∈ V₁, w ∈ Idx → w ∈ Gr Q h₀ e ρ₀ r₁ Λ ∧ ∃ t : ℕ → ℂ, ∀ᶠ k in atTop, t k ∈ closedBall (0 : ℂ) (κ / 4) ∧ Λ w (hR (lp l (n k)) U (ψ k (t k))) = 0 ∧ ψ k (t k) = A^[k + 1] w := fun w hw hwI => by
    obtain ⟨k, hk⟩ := h1.exists
    refine ⟨(hk w hw hwI).1, ?_⟩
    have h3 : ∀ k, ∃ t : ℂ, (∃ t ∈ closedBall (0 : ℂ) (κ / 4), Λ w (hR (lp l (n k)) U (ψ k t)) = 0 ∧ ψ k t = ((𝕋).comp ((𝕋).pre l (n k + 1)) w : M)) → t ∈ closedBall (0 : ℂ) (κ / 4) ∧ Λ w (hR (lp l (n k)) U (ψ k t)) = 0 ∧ ψ k t = A^[k + 1] w := fun k => by
      by_cases h : ∃ t ∈ closedBall (0 : ℂ) (κ / 4), Λ w (hR (lp l (n k)) U (ψ k t)) = 0 ∧ ψ k t = ((𝕋).comp ((𝕋).pre l (n k + 1)) w : M)
      · obtain ⟨t, t1, t2, t3⟩ := h
        exact ⟨t, fun _ => ⟨t1, t2, by rw [t3, hcp]⟩⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose t ht using h3
    exact ⟨t, h1.mono fun k hk => ht k (hk w hw hwI).2⟩
  have hps : ∀ w ∈ V₁, w ∈ Idx → w ≠ x → ∀ (t : ℕ → ℂ) (s : ℂ), (∀ᶠ k in atTop, t k ∈ closedBall (0 : ℂ) (κ / 4) ∧ Λ w (hR (lp l (n k)) U (ψ k (t k))) = 0 ∧ ψ k (t k) = A^[k + 1] w) → Tendsto t atTop (𝓝 s) → Ps (x : ℂ) ψ z (κ / 2) s w := fun w hw hwI hwx t s ht hs =>
    ⟨W.nz hψ (ex w hw hwI).1 hwx (ht.mono fun k hk => ⟨closedBall_subset_ball (by linarith) hk.1, hk.2.1⟩) hs, t, hs, ht.mono fun k hk => ⟨closedBall_subset_ball (by linarith) hk.1, by rw [hk.2.2]⟩⟩
  -- points of bounded type
  have bt : ∀ w ∈ V₁, w ≠ x → ∀ m, (𝕋).Itin w m → (∀ k, (𝕋).period (m k) ≤ b) → ∃ (t : ℕ → ℂ) (s : ℂ) (h : Tan U), Tendsto t atTop (𝓝 s) ∧ Ps (x : ℂ) ψ z (κ / 2) s w ∧ h ∈ ball h₀ ρ₀ ∧ Tendsto (fun k => hR (lp l (n k)) U (ψ k (t k))) atTop (𝓝 h) ∧
      ∀ᶠ k in atTop, t k ∈ ball (0 : ℂ) κ ∧ ψ k (t k) = A^[k + 1] w := fun w hw hwx m hm hmb => by
    have hwI : w ∈ Idx := .inl (itin_frontier hm)
    obtain ⟨hwG, t, ht⟩ := ex w hw hwI
    have T' : ∀ k, ∃ (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ (A^[k + 1] w) (spl (v.length * (k + 1)) l m) S d := fun k => by
      refine hT _ _ ?_ fun j => ?_
      · have := itin_spl hm (v.length * (k + 1)) l
        rwa [hl, pre_pseq] at this
      · rw [spl]; split_ifs
        exacts [hlb _, hmb _]
    choose S' d' T' using T'
    obtain ⟨ω', hω'⟩ := lets hv m
    obtain ⟨g', hg'⟩ := lev_cv K T' hnt hω'
    have hlp : ∀ k, lp (spl (v.length * (k + 1)) l m) (n k) = lp l (n k) := fun k => lp_congr fun j hj => ite_eq_left (by rw [hn1] at hj; exact hj)
    obtain ⟨h, hh, hh'⟩ := W.cv (c := fun k => ψ k (t k)) (by filter_upwards [hψ, ht] with k k1 k2 using k1.2.2.1 (closedBall_subset_ball (by linarith) k2.1)) (g := g') (ρ₁ := 2 * ρ) (by linarith [K.hρ]) fun y hy => by
      refine (hg' y hy).congr' (ht.mono fun k hk => ?_)
      show Ret (lp (spl (v.length * (k + 1)) l m) (n k)) _ y = Ret (lp l (n k)) (ψ k (t k)) y
      rw [hlp, hk.2.2]
    have h3 := Graph.jc W.gr W.uo W.qu W.tc W.tq W.hd W.gr_d W.gr_y hh' hh
    have h4 : Tendsto t atTop (𝓝 (Λ x h)) := h3.congr' (by filter_upwards [hψ, ht] with k k1 k2 using k1.2.2.2.2 _ (closedBall_subset_ball (by linarith) k2.1))
    exact ⟨t, _, h, h4, hps w hw hwI hwx t _ ht h4, hh, hh', ht.mono fun k hk => ⟨closedBall_subset_ball (by linarith) hk.1, hk.2.2⟩⟩
  -- the orbit of `w₀`
  have hAx : ∀ {w : M}, w ≠ x → ∀ j, A^[j] w ≠ x := fun hw j h => hw ((hAi.iterate j) (h.trans (hxi j).symm))
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ((iter_lim hv hx w₀).eventually hV₁)
  have hor : ∀ j, ∃ (t : ℕ → ℂ) (s : ℂ) (h : Tan U), Tendsto t atTop (𝓝 s) ∧ Ps (x : ℂ) ψ z (κ / 2) s (A^[j] (A^[J] w₀)) ∧ h ∈ ball h₀ ρ₀ ∧ Tendsto (fun k => hR (lp l (n k)) U (ψ k (t k))) atTop (𝓝 h) ∧
      ∀ᶠ k in atTop, t k ∈ ball (0 : ℂ) κ ∧ ψ k (t k) = A^[k + 1] (A^[j] (A^[J] w₀)) := fun j => by
    rw [← iterate_add_apply]
    have h3 := itin_spl hm₀ (v.length * (j + J)) l
    rw [hl, pre_pseq] at h3
    refine bt _ (hJ _ (Nat.le_add_left _ _)) (hAx hw₀ _) _ h3 fun k => ?_
    rw [spl]; split_ifs
    exacts [hlb _, (hb₀ _).trans (le_max_right _ _)]
  choose t s h t1 t2 t3 t4 t5 using hor
  have lim0 : ∀ (w : M) (s : ℕ → ℂ), w ∈ Idx → (∀ᶠ j in atTop, Ps (x : ℂ) ψ z (κ / 2) (s j) (A^[j] w)) → Tendsto s atTop (𝓝 0) := fun w s hw hs => by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨V, hV, h3⟩ := small (η / 2) (by positivity)
    filter_upwards [(iter_lim hv hx w).eventually hV, hs] with j j1 j2
    rw [dist_zero_right]
    linarith [h3 _ j1 (idx_iter v hw j) _ j2]
  have hw₀I : A^[J] w₀ ∈ Idx := idx_iter v (.inl (itin_frontier hm₀)) J
  have hs0 := lim0 _ s hw₀I (.of_forall t2)
  obtain ⟨μ, hμ, hμD⟩ := der_ratio hψD hzs t2 hs0
  -- all points
  have all : ∀ w ∈ Idx, w ≠ x → Tendsto (fun k => z (k + 1) w / z k w) atTop (𝓝 μ) := fun w hw hwx => by
    have h3 : ∀ᶠ j in atTop, ∃ s, Ps (x : ℂ) ψ z (κ / 2) s (A^[j] w) := by
      filter_upwards [(iter_lim hv hx w).eventually hV₁, (iter_lim hv hx w).eventually hV₂] with j j1 j2
      have hjI := idx_iter v hw j
      obtain ⟨hG, t', ht'⟩ := ex _ j1 hjI
      obtain ⟨s₀, hs₀⟩ := W.vit hκ hψ t1 (fun j => ⟨t3 j, t4 j⟩) hs0 (fun j => (t2 j).1) hG (h2.mono fun k hk => (hk _ j2 hjI).2) (ht'.mono fun k hk => ⟨hk.1, hk.2.1⟩)
      exact ⟨s₀, hps _ j1 hjI (hAx hwx j) t' s₀ ht' hs₀⟩
    have h4 : ∀ j, ∃ s, (∃ s, Ps (x : ℂ) ψ z (κ / 2) s (A^[j] w)) → Ps (x : ℂ) ψ z (κ / 2) s (A^[j] w) := fun j => by
      by_cases h : ∃ s, Ps (x : ℂ) ψ z (κ / 2) s (A^[j] w)
      · obtain ⟨s, hs⟩ := h; exact ⟨s, fun _ => hs⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose s' hs' using h4
    have h5 := h3.mono fun j hj => hs' j hj
    obtain ⟨-, -, -, h6⟩ := pos_ratio hψD hzs hμ hμD h5 (lim0 w s' hw h5)
    exact h6
  have hzn : ∀ {w : M}, w ≠ x → ∀ k, z k w ≠ 0 := fun hw k h => hAx hw (k + 1) (Subtype.ext (sub_eq_zero.1 h))
  -- the factor is less than `1`
  have hμ1 : ‖μ‖ < 1 := by
    obtain ⟨C', r', hC', hr0, hr1, h3⟩ := copy_exp b
    have h4 : ‖μ‖ ≤ r' ^ v.length := ratio_exp (hzn hw₀) (all w₀ (.inl (itin_frontier hm₀)) hw₀) (by positivity) (C := C' * r' ^ v.length) fun k => by
      have h5 := h3 ((𝕋).pre l (v.length * (k + 1))) fun i hi => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi; exact hlb j
      rw [TuningData.pre_length] at h5
      have h6 := dist_le_diam_of_mem (copy_bdd ((𝕋).pre l (v.length * (k + 1)))) ⟨w₀, rfl⟩ ⟨x, rfl⟩
      rw [hl, pre_pseq, iterate_fixed hx, Subtype.dist_eq, dist_eq_norm] at h6
      refine h6.trans (h5.trans (le_of_eq ?_))
      rw [Nat.mul_succ, pow_add, pow_mul]; ring
    exact h4.trans_lt (pow_lt_one₀ hr0.le hr1 hq.ne')
  exact ⟨b, B, δ, θ, r, ε, B', δ', θ', τ, fun _ => S, fun _ => d, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, κ, ψ, μ, t, s, h, W, hκ, hψ, hdx, hμ, hμ1, hμD, t1, t3, t4, hs0, fun j => (t2 j).1, fun j => by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (t5 j), t5 (j + 1)] with k k1 k2
    exact ⟨k1.1, k2.1, by rw [k1.2, k2.2]; exact congrArg (fun w : M => (w : ℂ)) (by simp only [← iterate_add_apply]; exact congrArg (fun n => A^[n] w₀) (by omega))⟩, all,
    N, ρ, ω, s₁, y₁, K, fun ω hω => tcv_tow K hT hω, hlb, hω, T₁, hUc, hfn⟩

/-- **universal scaling**: for each word `v ≠ []` with the fixed point `x` there is a number `ζ`, `‖ζ‖ > 1`, such that for all centers and all points `w ≠ x` of `∂M` the distances of the points `w` of the copies with the words `v v … v` from `x` have ratios that converge to `ζ` -/
theorem exists_scale {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧ ∀ w ∈ Idx, w ≠ x →
    Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 ζ) := by
  obtain ⟨b, B, δ, θ, r, ε, B', δ', θ', τ, S, d, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, κ, ψ, μ, t, s, m, F⟩ := exists_frm hv hx
  refine ⟨μ⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 F.hμ)).2 F.hμ1, fun w hw hwx => ?_⟩
  refine (tendsto_add_atTop_iff_nat 1).1 (((F.all w hw hwx).inv₀ F.hμ).congr fun k => ?_)
  rw [inv_div]

/-- from the distances to the fixed point to the distances of successive copies -/
theorem scale_diff {v : List (𝕋).P} {x : M} (hx : (𝕋).comp v x = x) {ζ : ℂ} (hζ : 1 < ‖ζ‖) (h : ∀ w ∈ Idx, w ≠ x → Tendsto (fun k => (((𝕋).comp v)^[k] w - x : ℂ) / (((𝕋).comp v)^[k + 1] w - x)) atTop (𝓝 ζ)) :
    ∀ w ∈ Idx, (𝕋).comp v w ≠ w → Tendsto (fun k => (((𝕋).comp v)^[k] w - ((𝕋).comp v)^[k + 1] w : ℂ) / (((𝕋).comp v)^[k + 1] w - ((𝕋).comp v)^[k + 2] w)) atTop (𝓝 ζ) := by
  intro w hw hne
  have hwx : w ≠ x := fun h => hne (by rw [h, hx])
  have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (one_pos.trans hζ)
  have hζ1 : ζ ≠ 1 := fun h => by rw [h, norm_one] at hζ; exact lt_irrefl _ hζ
  have hd : (1 : ℂ) - ζ⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hζ1 (inv_eq_one.1 h.symm)
  have hz : ∀ k, (((𝕋).comp v)^[k] w - x : ℂ) ≠ 0 := fun k h => hwx (((𝕋).comp_injective v).iterate k ((Subtype.ext (sub_eq_zero.1 h)).trans (iterate_fixed hx k).symm))
  have h1 := h w hw hwx
  have h2 := ((h1.sub_const 1).div (tendsto_const_nhds.sub ((h1.comp (tendsto_add_atTop_nat 1)).inv₀ hζ0)) hd)
  rw [show (ζ - 1) / (1 - ζ⁻¹) = ζ by rw [div_eq_iff hd]; field_simp] at h2
  refine h2.congr fun k => ?_
  simp only [Pi.div_apply, comp_apply, inv_div]
  have e1 := hz k
  have e2 := hz (k + 1)
  rw [Nat.add_assoc, div_sub_one e2, one_sub_div e2, div_div_div_cancel_right₀ e2, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]

/-- **universal scaling, for the distances of successive copies** -/
theorem exists_feigenbaum {v : List (𝕋).P} (hv : v ≠ []) : ∃ ζ : ℂ, 1 < ‖ζ‖ ∧ ∀ w ∈ Idx, (𝕋).comp v w ≠ w →
    Tendsto (fun k => (((𝕋).comp v)^[k] w - ((𝕋).comp v)^[k + 1] w : ℂ) / (((𝕋).comp v)^[k + 1] w - ((𝕋).comp v)^[k + 2] w)) atTop (𝓝 ζ) := by
  obtain ⟨x, hx, -⟩ := exists_fix hv
  obtain ⟨ζ, hζ, h⟩ := exists_scale hv hx
  exact ⟨ζ, hζ, scale_diff hx hζ h⟩

end MLC.Ar

module

public import MLC.DkB
public import MLC.SmE

@[expose] public section

/-! # Disks in hyperbolic components at every small scale, for bounded type

* `disk_unif`: at every level of a nest of type `≤ b` the copy contains the center of a disk in the interior of `M` of radius comparable with the diameter of the copy, with a constant that depends on `b` only;
* **`disk_scale`: [Jaswal, *The Mandelbrot set is locally connected*, Theorem 1.2, last statement]: there is `κ > 0` that depends on `b` only such that for every parameter `c` of type `≤ b` and every `0 < R ≤ 1`, the disk `D(c, R)` contains a disk of radius `κ R` in the interior of `M`.** In the preprint the bound on `R` may depend on `c`, and the proof uses Lyubich's hyperbolicity of renormalization. Here the proof is a compactness argument (`Wi.disk`), and consecutive scales are comparable by `diam_step`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

lemma diam_steps (b : ℕ) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n N, diam ((𝕋).copy ((𝕋).pre l n)) ≤ K ^ N * diam ((𝕋).copy ((𝕋).pre l (n + N))) := by
  obtain ⟨K, hK, H⟩ := diam_step b
  refine ⟨K, hK, fun x l hx hb n N => ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    calc _ ≤ K ^ N * diam ((𝕋).copy ((𝕋).pre l (n + N))) := ih
      _ ≤ K ^ N * (K * diam ((𝕋).copy ((𝕋).pre l (n + N + 1)))) := by gcongr; exact H x l hx hb _
      _ = _ := by rw [pow_succ, mul_assoc]; rfl

/-- **a disk at every level**, of radius comparable with the copy of the level -/
theorem disk_unif (b : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n, ∃ a ∈ (𝕋).copy ((𝕋).pre l n), ∃ t > 0, ball (a : ℂ) t ⊆ interior M ∧ diam ((𝕋).copy ((𝕋).pre l n)) ≤ C * t := by
  by_contra! hcon
  choose x l hx hb n hn using fun k : ℕ => hcon (k + 1) (by linarith [k.cast_nonneg (α := ℝ)])
  have h0 : (f ((⟨0, zero_mem_M⟩ : M) : ℂ))^[1] 0 = 0 := by simp [f]
  rcases top_or_const n with htop | ⟨m, φ, hφ, hφm⟩
  swap
  · -- one level
    obtain ⟨ψ, x₀, ι, hψ, -, -, -, h2⟩ := itin_cpt (fun k => hx (φ k)) fun k => hb (φ k)
    obtain ⟨q, q1, q2⟩ := comp_center ((𝕋).pre ι m) one_pos h0
    obtain ⟨t, t0, ht⟩ := Metric.isOpen_iff.1 isOpen_interior _ (center_off q1 q2)
    obtain ⟨N, hN⟩ := exists_nat_gt (diam ((𝕋).copy ((𝕋).pre ι m)) / t)
    obtain ⟨k, k1, k2⟩ := ((h2 m).and (eventually_ge_atTop N)).exists
    have hjk : k ≤ φ (ψ k) := (hψ.le_apply).trans (hφ.le_apply)
    have e' : (𝕋).pre (l (φ (ψ k))) (n (φ (ψ k))) = (𝕋).pre ι m := by
      rw [hφm]; exact List.map_congr_left fun i hi => k1 i (List.mem_range.1 hi)
    have h3 := hn (φ (ψ k))
    rw [e'] at h3
    have h4 := h3 _ ⟨_, rfl⟩ t t0 ht
    rw [div_lt_iff₀ t0] at hN
    have h5 : (N : ℝ) ≤ φ (ψ k) + 1 := by exact_mod_cast (k2.trans hjk).trans (Nat.le_succ _)
    linarith [mul_le_mul_of_nonneg_right h5 t0.le]
  -- levels that tend to infinity
  obtain ⟨B, δ, θ, hδ, hθ, H⟩ := exists_lv b
  choose S d T using fun k => H (x k) (l k) (hx k) (hb k)
  obtain ⟨φ, r, ε, B', δ', θ', τ, y₀, U, Q, T₁, h₀, e, ρ₀, r₁, Λ, r₃, hφ, W⟩ := exists_wi hδ hθ T id ((tendsto_sub_atTop_nat 1).comp htop)
  have hφt := hφ.tendsto_atTop
  obtain ⟨C, hC, w, V, hV, h1⟩ := W.disk
  obtain ⟨s, hs, hsV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := copy_small b (half_pos hs)
  obtain ⟨K, hK, hKs⟩ := diam_steps b
  obtain ⟨N', hN'⟩ := exists_nat_gt (K ^ N * (2 * C))
  obtain ⟨k, k1, k2, k3, k4⟩ := (h1.and ((W.hd.eventually (ball_mem_nhds y₀ (half_pos hs))).and ((hφt.eventually (htop.eventually_ge_atTop 1)).and (eventually_ge_atTop N')))).exists
  set j := φ k with hj
  have hjk : k ≤ j := hφ.le_apply
  have k3 : 1 ≤ n j := k3
  have en : n j - 1 + 1 = n j := Nat.sub_add_cancel k3
  simp only [id, comp_apply, en] at k1 k2
  obtain ⟨t, t0, t1, -, t2⟩ := k1
  set v : List (𝕋).P := (𝕋).pre (fun i => l j (n j + i)) N with hv
  have hvN : v.length = N := (𝕋).pre_length _ _
  have hvb : ∀ i ∈ v, (𝕋).period i ≤ b := pre_per (l := fun i => l j (n j + i)) (fun _ => hb j _) N
  have epre : (𝕋).pre (l j) (n j + N) = (𝕋).pre (l j) (n j) ++ v := (𝕋).pre_add _ _ _
  -- the copy `N` levels below is near the class of the limit
  have hdv : d j (n j - 1) ∈ (𝕋).copy v := by
    obtain ⟨z, hz⟩ := hx j (n j + N)
    have h3 := (T j).comp (n j - 1)
    rw [en] at h3
    rw [epre, (𝕋).comp_append, comp_apply] at hz
    exact ⟨z, (𝕋).comp_injective _ (hz.trans h3.symm)⟩
  have hcV : ∀ y : M, (𝕋).comp v y ∈ V := fun y => hsV (by
    have h3 := hN v hvb hvN.ge _ ⟨y, rfl⟩ _ hdv
    have h4 := dist_triangle ((𝕋).comp v y) (d j (n j - 1)) y₀
    rw [mem_ball]
    linarith)
  have hfar := copy_far ((𝕋).pre (l j) (n j) ++ v) (a := ((𝕋).comp ((𝕋).pre (l j) (n j)) w : ℂ)) (ρ := C * t) fun y ⟨q, q1, q2⟩ => by
    rw [(𝕋).comp_append, comp_apply, dist_eq_norm]
    exact t2 _ (hcV y) (.inr (comp_center v q1 q2))
  have hd : diam ((𝕋).copy ((𝕋).pre (l j) (n j + N))) ≤ 2 * (C * t) := by
    rw [epre]
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
    have := dist_triangle_right ((𝕋).comp ((𝕋).pre (l j) (n j) ++ v) y : ℂ) ((𝕋).comp ((𝕋).pre (l j) (n j) ++ v) y' : ℂ) ((𝕋).comp ((𝕋).pre (l j) (n j)) w : ℂ)
    rw [Subtype.dist_eq]
    linarith [hfar y, hfar y']
  have h5 := hn j _ ⟨w, rfl⟩ t t0 t1
  have h6 : (N' : ℝ) ≤ j + 1 := by exact_mod_cast (k4.trans hjk).trans (Nat.le_succ _)
  refine absurd h5 (not_lt.2 ?_)
  calc _ ≤ K ^ N * diam ((𝕋).copy ((𝕋).pre (l j) (n j + N))) := hKs _ _ (hx j) (hb j) _ _
    _ ≤ K ^ N * (2 * (C * t)) := by gcongr
    _ = K ^ N * (2 * C) * t := by ring
    _ ≤ (j + 1) * t := by gcongr; linarith

/-- **every small disk around a parameter of type `≤ b` contains a disk of comparable radius in the interior of `M`** -/
theorem disk_scale (b : ℕ) : ∃ κ > 0, ∀ c ∈ M, Ck.Feig c b → ∀ R : ℝ, 0 < R → R ≤ 1 → ∃ a, closedBall a (κ * R) ⊆ closedBall c R ∩ interior M := by
  obtain ⟨C, hC, H⟩ := disk_unif b
  obtain ⟨K, hK, hKs⟩ := diam_step b
  refine ⟨1 / (4 * (K * C)), by positivity, fun c hc hF R hR hR1 => ?_⟩
  obtain ⟨l, hl, hb⟩ := feig_itin hc hF
  set D : ℕ → ℝ := fun n => diam ((𝕋).copy ((𝕋).pre l n)) with hD
  -- the first level inside the disk
  obtain ⟨n, hn, hmin⟩ : ∃ n, 2 * D n ≤ R ∧ R ≤ 2 * K * D n := by
    classical
    have hex : ∃ n, 2 * D n ≤ R := by
      obtain ⟨N, hN⟩ := copy_small b (by positivity : 0 < R / 2)
      refine ⟨N, ?_⟩
      have := diam_le_of_forall_dist_le (by positivity) fun y hy y' hy' => (hN _ (pre_per hb N) ((𝕋).pre_length _ _).ge y hy y' hy').le
      linarith
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases h : Nat.find hex with _ | m
    · have h1 : (-1 : ℂ) ∈ M := Lg.per_mem (n := 2) two_pos (by simp [f])
      have h2 : dist (⟨0, zero_mem_M⟩ : M) ⟨-1, h1⟩ ≤ D 0 := dist_le_diam_of_mem (copy_bdd _) ⟨_, rfl⟩ ⟨_, rfl⟩
      have h3 : dist (⟨0, zero_mem_M⟩ : M) ⟨-1, h1⟩ = 1 := by rw [Subtype.dist_eq]; simp
      rw [h3] at h2
      have h4 : 1 * 1 ≤ K * D 0 := mul_le_mul hK h2 zero_le_one (by linarith)
      linarith
    · have h1 := Nat.find_min hex (by omega : m < Nat.find hex)
      have h2 := hKs _ l hl hb m
      have h3 : D m ≤ K * D (m + 1) := h2
      linarith
  obtain ⟨a, ha, t, t0, h1, h2⟩ := H _ l hl hb n
  have h2 : D n ≤ C * t := h2
  have hac : dist (a : ℂ) c ≤ D n := dist_le_diam_of_mem (copy_bdd _) ha (hl n)
  have htD : t ≤ D n := by
    refine le_trans ?_ hac
    by_contra! h3
    exact (itin_frontier hl).2 (h1 (by rw [mem_ball, dist_comm]; exact h3))
  have hκ : 1 / (4 * (K * C)) * R ≤ t / 2 := by
    have h4 : 2 * K * D n ≤ 2 * K * (C * t) := by gcongr
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨a, fun z hz => ⟨?_, h1 (closedBall_subset_ball (by linarith) hz)⟩⟩
  rw [mem_closedBall] at hz ⊢
  linarith [dist_triangle z a c]

end MLC.Ar

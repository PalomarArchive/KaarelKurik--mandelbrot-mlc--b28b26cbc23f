module

public import MLC.HyR
public import MLC.UvD

@[expose] public section

/-! # Universality in the dynamical plane

A word `v` of renormalization types, with the period `q` and the fixed point `x` of its tuning map. The renormalizations of period `q ^ n` of **every** quadratic-like map of the class `x` converge to one map `F`, after scaling by the coefficients `cf g^[q ^ n]`.

* `CvF q x F U α`: `F` is a solution of the **Cvitanović-Feigenbaum equation** `F z = α F^q (z / α)` in the class `x`;
* `CvF.lt`: then `|α| > 1`;
* **`exists_dyn`: the scaling factors of every quadratic-like map of the class converge to `α`**, at an exponential rate; and so does the whole critical orbit, after scaling, to that of `F`;
* `exists_dyn_orb`: in particular `g^(j q ^ n)(0) / g^(q ^ (n + 1))(0) → α F^j(0) / F(0)` for each `j`;
* `exists_dyn_tail`: the same for maps whose types are eventually `v v v …`. -/

open Set Filter Topology Metric Complex Function Asymptotics

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. The equation -/

/-- **a solution of the Cvitanović-Feigenbaum equation** of period `q`, in the class `x` -/
structure CvF (q : ℕ) (x : M) (F : ℂ → ℂ) (U : Set ℂ) (α : ℂ) : Prop where
  op : IsOpen U ∧ Bornology.IsBounded U ∧ (0 : ℂ) ∈ U
  dif : DifferentiableOn ℂ F U ∧ ContinuousOn F (closure U)
  src : ∃ X Y, QL F X Y ∧ X ⊆ U ∧ Cls x F X
  /-- `F z = F 0 + z ^ 2 + O(z ^ 3)` -/
  nrm : Nrm F
  ne : α ≠ 0
  eq : ∀ z ∈ closure U, (∀ i < q, F^[i] (z / α) ∈ U) ∧ F z = α * F^[q] (z / α)

/-- a nonzero point and the second point with the same image, in the filled set -/
lemma ql_twin {g : ℂ → ℂ} {X Y : Set ℂ} (h : QL g X Y) {w : ℂ} (hw : w ∈ Kf g X) (h0 : w ≠ 0) : ∃ w' ∈ Kf g X, w' ≠ w ∧ g w' = g w := by
  obtain ⟨⟨ψ, φ, u1, u2, u3⟩, -, -⟩ := id h
  have hwX : w ∈ X := hw 0
  rw [← u1.image] at hwX
  obtain ⟨t, ht, rfl⟩ := hwX
  have ht' : -t ∈ ball (0 : ℂ) 1 := by simpa using ht
  have e : g (ψ (-t)) = g (ψ t) := by rw [u3 _ ht', u3 _ ht, neg_sq]
  refine ⟨ψ (-t), fun n => ?_, fun h' => h0 ?_, e⟩
  · cases n with
    | zero => exact u1.image ▸ mem_image_of_mem ψ ht'
    | succ n => rw [iterate_succ_apply, e, ← iterate_succ_apply]; exact hw _
  · rw [neg_eq_self.1 (u1.inj ht' ht h'), u1.zero]

/-- the critical point is not periodic -/
lemma itin_orb {x : M} {l : ℕ → (𝕋).P} (hx : (𝕋).Itin x l) {n : ℕ} (hn : 0 < n) : (f (x : ℂ))^[n] 0 ≠ 0 := fun h =>
  (itin_frontier hx).2 (center_off hn h)

section
variable {q : ℕ} {x : M} {F : ℂ → ℂ} {U : Set ℂ} {α : ℂ}

lemma CvF.crit (H : CvF q x F U α) {l : ℕ → (𝕋).P} (hx : (𝕋).Itin x l) {n : ℕ} (hn : 0 < n) : F^[n] 0 ≠ 0 := by
  obtain ⟨X, Y, h1, -, h3⟩ := H.src
  exact fun h => itin_orb hx hn ((Lg.cls_per h1 h3 n).1 h)

end

/-- **the scaling factor is `> 1` in absolute value**: `F z = α F^q (z / α)` on the filled set -/
theorem cv_lt {q : ℕ} {F : ℂ → ℂ} {X Y : Set ℂ} {α : ℂ} (h : QL F X Y) (hq : 2 ≤ q) (h0 : (0 : ℂ) ∈ Kf F X) (hc : F 0 ≠ 0) (hα : α ≠ 0) (H : ∀ z ∈ Kf F X, (∀ i < q, F^[i] (z / α) ∈ X) ∧ F z = α * F^[q] (z / α)) : 1 < ‖α‖ := by
  have hK := h.isCompact_Kf
  have h1 : ∀ v ∈ Kf F X, F^[q] (v / α) = F v / α := fun v hv => by rw [(H v hv).2, mul_div_cancel_left₀ _ hα]
  have h2 : ∀ w ∈ Kf F X, ∀ k, F^[q * k] (w / α) = F^[k] w / α := fun w hw k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, h1 _ (Lg.kf_iter hw k), iterate_succ_apply']
  have nest : ∀ w ∈ Kf F X, w / α ∈ Kf F X := fun w hw n => by
    rw [← Nat.mod_add_div n q, iterate_add_apply, h2 w hw]
    exact (H _ (Lg.kf_iter hw _)).1 _ (Nat.mod_lt _ (by omega))
  have nest' : ∀ n : ℕ, ∀ w ∈ Kf F X, w / α ^ n ∈ Kf F X := fun n => by
    induction n with
    | zero => intro w hw; rwa [pow_zero, div_one]
    | succ n ih => intro w hw; rw [pow_succ, ← div_div]; exact nest _ (ih w hw)
  have hα0 : 0 < ‖α‖ := norm_pos_iff.2 hα
  have hw : F 0 ∈ Kf F X := Lg.kf_iter h0 1
  obtain ⟨B, hB⟩ := hK.isBounded.exists_norm_le
  have hge : 1 ≤ ‖α‖ := by
    by_contra! hlt
    have h3 : Tendsto (fun n : ℕ => ‖α‖ ^ n * B) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hlt).mul_const B
    refine hc (norm_le_zero_iff.1 (ge_of_tendsto' h3 fun n => ?_))
    have h4 := hB _ (nest' n _ hw)
    rwa [norm_div, norm_pow, div_le_iff₀ (by positivity), mul_comm] at h4
  refine lt_of_le_of_ne hge fun he => ?_
  -- an isometry of a compact set into itself is onto
  have back : ∀ w ∈ Kf F X, α * w ∈ Kf F X := fun w hw => by
    obtain ⟨a, ha, φ, hφ, hl⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq (x := fun n : ℕ => α⁻¹ ^ n) fun n => by rw [mem_sphere_zero_iff_norm, norm_pow, norm_inv, ← he, inv_one, one_pow]
    have ha0 : a ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 ha]; exact one_pos)
    have h5 : Tendsto (fun n => α * w * ((α⁻¹ ^ φ (n + 1)) / α⁻¹ ^ φ n)) atTop (𝓝 (α * w)) := by
      have := ((hl.comp (tendsto_add_atTop_nat 1)).div hl ha0).const_mul (α * w)
      rwa [div_self ha0, mul_one] at this
    refine hK.isClosed.mem_of_tendsto h5 (.of_forall fun n => ?_)
    have h6 : φ n < φ (n + 1) := hφ n.lt_succ_self
    obtain ⟨m, hm⟩ : ∃ m, φ (n + 1) = φ n + 1 + m := ⟨φ (n + 1) - (φ n + 1), by omega⟩
    have h7 : α * w * ((α⁻¹ ^ φ (n + 1)) / α⁻¹ ^ φ n) = w / α ^ m := by
      rw [hm, inv_pow, inv_pow, pow_add, pow_succ]; field_simp
    rw [h7]
    exact nest' m w hw
  -- a second point with the image of `0` under `F ^ q`
  obtain ⟨w', w1, w2, w3⟩ := ql_twin h hw hc
  obtain ⟨z, z1, z2⟩ := ql_surj h w1
  have hz : z ≠ 0 := fun h' => w2 (by rw [← z2, h'])
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 2 := ⟨q - 2, by omega⟩
  have e1 : F^[p + 2] z = F^[p + 2] 0 := by
    rw [iterate_succ_apply, iterate_succ_apply, z2, w3, iterate_succ_apply, iterate_succ_apply]
  have e2 : F (α * z) = F 0 := by
    have h8 := h1 _ (back z z1)
    have h9 := h1 _ h0
    rw [mul_div_cancel_left₀ _ hα, e1] at h8
    rw [zero_div, h8] at h9
    exact (div_left_inj' hα).1 h9
  exact mul_ne_zero hα hz (Primitive.ql_crit h _ (back z z1 0) e2)

/-! ## 2. The coefficients of the renormalizations -/

lemma cf_nm {h : ℂ → ℂ} (hc : cf h ≠ 0) (q : ℕ) : cf (nm h)^[q] = cf h^[q] / cf h := by
  have e : (nm h)^[q] = sc (cf h)⁻¹ h^[q] := funext fun z => by rw [nm_eq, sc_iterate (inv_ne_zero hc)]; rfl
  rw [e, cf_sc (inv_ne_zero hc), div_eq_inv_mul]

lemma nm_it {h : ℂ → ℂ} (hc : cf h ≠ 0) (j : ℕ) (z : ℂ) : (nm h)^[j] z = cf h * h^[j] (z / cf h) := by
  rw [nm_eq, sc_iterate (inv_ne_zero hc), inv_inv, div_eq_inv_mul]

/-- the derivative of an iterate at the critical point -/
lemma it_crit {g : ℂ → ℂ} {X : Set ℂ} (hX : IsOpen X) (hg : DifferentiableOn ℂ g X) (hd : deriv g 0 = 0) {q : ℕ} (hq : 0 < q) (h : ∀ i < q, g^[i] 0 ∈ X) : deriv g^[q] 0 = 0 := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have a0 : HasDerivAt g 0 0 := by
    have := (hg.differentiableAt (hX.mem_nhds (h 0 hq))).hasDerivAt
    rwa [iterate_zero_apply, hd] at this
  have a1 : AnalyticAt ℂ g^[q] (g 0) := an_iter hX hg q fun k hk => by rw [← iterate_succ_apply]; exact h _ (by omega)
  rw [iterate_succ]
  simpa using (a1.differentiableAt.hasDerivAt.comp (0 : ℂ) a0).deriv

section
variable {q : ℕ} {U : Set ℂ} {F : Tan U}

/-- **near a map, the coefficients and the orbits of an iterate are Lipschitz functions of the map** -/
lemma near_lip (hU : IsOpen U) (h : ∀ i, (fn F)^[i] 0 ∈ U) (q j : ℕ) : ∃ L > 0, ∃ η > 0, ∀ (R : ℂ → ℂ) (k : Tan U), (∀ z ∈ closure U, fn k z = R z) → ‖k - F‖ ≤ η →
    ‖cf R^[q] - cf (fn F)^[q]‖ ≤ L * ‖k - F‖ ∧ ‖R^[j] 0 - (fn F)^[j] 0‖ ≤ L * ‖k - F‖ := by
  have orb : ∀ i, AnalyticAt ℂ (fun k : Tan U => (fn k)^[i] 0) F := fun i =>
    (iter_an hU F i fun i _ => h i).comp (f := fun k : Tan U => (k, (0 : ℂ))) (analyticAt_id.prod analyticAt_const)
  obtain ⟨c₁, hc₁⟩ := (cf_an hU F (q := q) fun i _ => h i).differentiableAt.isBigO_sub.bound
  obtain ⟨c₂, hc₂⟩ := (orb j).differentiableAt.isBigO_sub.bound
  have h3 : ∀ᶠ k in 𝓝 F, ∀ i ∈ Finset.range (max q j), (fn k)^[i] 0 ∈ U := (Finset.eventually_all _).2 fun i _ => (orb i).continuousAt.eventually_mem (hU.mem_nhds (h i))
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff_ball.1 (hc₁.and (hc₂.and h3))
  refine ⟨|c₁| + |c₂| + 1, by positivity, η / 2, by positivity, fun R k hk hd => ?_⟩
  obtain ⟨k1, k2, k3⟩ := H k (mem_ball_iff_norm.2 (by linarith))
  have he : EqOn (fn k) R U := fun z hz => hk z (subset_closure hz)
  have o1 : ∀ i < max q j, (fn k)^[i] 0 ∈ U := fun i hi => k3 i (Finset.mem_range.2 hi)
  have e1 : cf R^[q] = cf (fn k)^[q] := cf_congr (by
    filter_upwards [(wn_open hU (fn_diff k).1 q).mem_nhds (show (0 : ℂ) ∈ Wn (fn k) U q from fun i hi => o1 i (lt_max_of_lt_left hi))] with w hw using iter_eqOn he q fun j hj => hw j hj)
  have e2 : R^[j] 0 = (fn k)^[j] 0 := iter_eqOn he j fun i hi => o1 i (lt_max_of_lt_right hi)
  rw [e1, e2]
  exact ⟨k1.trans (by gcongr; linarith [le_abs_self c₁, abs_nonneg c₂]), k2.trans (by gcongr; linarith [le_abs_self c₂, abs_nonneg c₁])⟩

end

/-! ## 3. The convergence -/

/-- the period of a word is at least `2` -/
lemma two_le_word {v : List (𝕋).P} (hv : v ≠ []) : 2 ≤ (𝕋).wordPeriod v := by
  obtain ⟨i, w, rfl⟩ := List.exists_cons_of_ne_nil hv
  have h1 := (𝕋).two_le_period i
  have h2 := Annul.wordPeriod_pos (T := 𝕋) w
  rw [show (𝕋).wordPeriod (i :: w) = (𝕋).period i * (𝕋).wordPeriod w from rfl]
  nlinarith

/-- **Universality in the dynamical plane.** For each word `v ≠ []`, with the period `q` and the fixed point `x` of its tuning map, there are a solution `F` of the Cvitanović-Feigenbaum equation in the class `x`, with the factor `α`, `|α| > 1`, and a rate `r < 1`, such that for **every** quadratic-like map `g` of the class `x`, with the coefficients `a n = cf g^[q ^ n]`:
the maps `z ↦ a n * g^[q ^ n] (z / a n)` converge to `F` on `closure U`, the ratios `a (n + 1) / a n` converge to `α`, and the scaled critical orbits converge to that of `F`; all with errors `C * r ^ n`. The constants depend on `g` through a bound of the modulus only. -/
theorem exists_dyn {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ (F : ℂ → ℂ) (U : Set ℂ) (α : ℂ) (r : ℝ), CvF ((𝕋).wordPeriod v) x F U α ∧ 1 < ‖α‖ ∧ 0 < r ∧ r < 1 ∧
    ∀ m > 0, ∀ j : ℕ, ∃ C > 0, ∃ n₀ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → Mx.ModGe X Y m → Cls x g X → ∀ n ≥ n₀, cf g^[(𝕋).wordPeriod v ^ n] ≠ 0 ∧
      (∀ z ∈ closure U, (∀ i < (𝕋).wordPeriod v ^ n, g^[i] (z / cf g^[(𝕋).wordPeriod v ^ n]) ∈ X) ∧ ‖cf g^[(𝕋).wordPeriod v ^ n] * g^[(𝕋).wordPeriod v ^ n] (z / cf g^[(𝕋).wordPeriod v ^ n]) - F z‖ ≤ C * r ^ n) ∧
      ‖cf g^[(𝕋).wordPeriod v ^ (n + 1)] / cf g^[(𝕋).wordPeriod v ^ n] - α‖ ≤ C * r ^ n ∧
      ‖cf g^[(𝕋).wordPeriod v ^ n] * g^[(𝕋).wordPeriod v ^ n * j] 0 - F^[j] 0‖ ≤ C * r ^ n := by
  set q := (𝕋).wordPeriod v with hq
  have hq0 : 0 < q := Annul.wordPeriod_pos v
  have hL : 1 ≤ v.length := len_pos hv
  -- the periodic point of the horseshoe
  set b := (v.map (𝕋).period).sum with hb
  have hbd : ∀ i ∈ v, (𝕋).period i ≤ b := fun i hi => List.single_le_sum (by simp) _ (List.mem_map_of_mem hi)
  obtain ⟨n₀, C₀, ε, r₀, κ, P, r', U, y, F, Λ, ℓ, e, ψ, H, -, G, -, m₀, hm₀, hs⟩ := exists_hy1 b
  set ω : Seqz b := ⟨pz v hv, pz_bd hv hbd⟩ with hω
  have hωj : ∀ j : ℕ, ω.1 (1 + j) = pseq v hv j := pz_one hv
  have hp : Seqz.sft (v.length : ℕ) ω = ω := pz_sft hv _
  have hbq : ∀ n, bq (v.length * n) ω.1 = q ^ n := fun n => by rw [per_bq hp, bq_word hv hωj]
  have hit : (𝕋).Itin x fun j : ℕ => ω.1 (1 + j) := by simp only [hωj]; exact itin_fix hv hx
  have hyx : y ω = x := itin_eq hit (H.it ω)
  obtain ⟨-, hUb, hU0⟩ := H.slc.op _ ω.2
  have hU := (H.slc.op _ ω.2).1
  obtain ⟨ζ, hζ⟩ := H.per hL hp
  have hq1 : bq v.length ω.1 = q := bq_word hv hωj
  rw [hq1] at hζ
  obtain ⟨X₀, Y₀, x1, x2, x3, x4⟩ := hs ω
  rw [hyx] at x4
  set F₀ : Tan (U ω.1) := F ω.1 with hF₀
  have h0K : (0 : ℂ) ∈ Kf (fn F₀) X₀ := x4.1
  have horb : ∀ i, (fn F₀)^[i] 0 ∈ U ω.1 := fun i => x3 (h0K i)
  set α := cf (fn F₀)^[q] with hα
  -- the equation for all levels
  have eqn : ∀ n : ℕ, 1 ≤ n → cf (fn F₀)^[q ^ n] ≠ 0 ∧ ∀ z ∈ closure (U ω.1), (∀ i < q ^ n, (fn F₀)^[i] (z / cf (fn F₀)^[q ^ n]) ∈ U ω.1) ∧ nm (fn F₀)^[q ^ n] z = fn F₀ z := fun n hn => by
    obtain ⟨a1, a2, -⟩ := hζ n hn
    refine ⟨a1.1, fun z hz => ⟨a1.2 z hz, ?_⟩⟩
    rw [← rn_eq hUb hU0 hU hU0 (pow_pos hq0 n) a1 z hz, a2]
  have eq1 := eqn 1 le_rfl
  rw [pow_one] at eq1
  have hαn : ∀ n : ℕ, cf (fn F₀)^[q ^ (n + 1)] = α ^ (n + 1) := fun n => by
    induction n with
    | zero => rw [zero_add, pow_one, pow_one]
    | succ n ih =>
      obtain ⟨b1, b2⟩ := eqn (n + 1) (by omega)
      obtain ⟨L, -, η, hη, h1⟩ := near_lip hU horb q 0
      have h2 := (h1 (nm (fn F₀)^[q ^ (n + 1)]) F₀ (fun z hz => (b2 z hz).2.symm) (by rw [sub_self, norm_zero]; exact hη.le)).1
      rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero, cf_nm b1, ← iterate_mul, ← pow_succ, div_eq_iff b1, ih] at h2
      rw [h2, pow_succ α (n + 1), mul_comm]
  have hCv : CvF q x (fn F₀) (U ω.1) α := ⟨⟨hU, hUb, hU0⟩, fn_diff F₀, ⟨X₀, Y₀, x1, x3, x4⟩, fn_nrm hU hU0 F₀, eq1.1, fun z hz => ⟨(eq1.2 z hz).1, (eq1.2 z hz).2.symm⟩⟩
  obtain ⟨r, hr, hr1, G⟩ := G
  -- the convergence, along the period
  have cv : ∀ m > 0, ∃ C > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → Mx.ModGe X Y m → Cls x g X → ∀ n ≥ n₁, cf g^[q ^ n] ≠ 0 ∧ ∀ z ∈ closure (U ω.1), (∀ i < q ^ n, g^[i] (z / cf g^[q ^ n]) ∈ X) ∧ ‖nm g^[q ^ n] z - fn F₀ z‖ ≤ C * r ^ n := fun m hm => by
    obtain ⟨C, hC, n₁, G⟩ := G m hm
    refine ⟨C, hC, n₁, fun g X Y g1 g2 g3 n hn => ?_⟩
    have hLn : n ≤ v.length * n := Nat.le_mul_of_pos_left n hL
    have key : ∀ τ : Seqz b, τ = Seqz.sft (v.length * n : ℕ) ω → cf g^[bq (v.length * n) ω.1] ≠ 0 ∧ ∀ z ∈ closure (U τ.1), (∀ i < bq (v.length * n) ω.1, g^[i] (z / cf g^[bq (v.length * n) ω.1]) ∈ X) ∧ ‖nm g^[bq (v.length * n) ω.1] z - fn (F τ.1) z‖ ≤ C * r ^ (v.length * n) := by
      rintro _ rfl
      exact G ω (v.length * n) (hn.trans hLn) g X Y x g1 g2 g3 hit
    have h1 := key ω (per_mul hp n).symm
    rw [hbq] at h1
    refine ⟨h1.1, fun z hz => ⟨(h1.2 z hz).1, (h1.2 z hz).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le hLn) hC.le
  have hq2 : 2 ≤ q := two_le_word hv
  have hlt : 1 < ‖α‖ := by
    obtain ⟨C, -, n₁, h1⟩ := cv m₀ hm₀
    obtain ⟨b1, b2⟩ := h1 (fn F₀) X₀ Y₀ x1 x2 x4 (n₁ + 1) (by omega)
    have h3 := (eqn (n₁ + 1) (by omega)).2
    rw [hαn] at b1 b2 h3
    have h2 : 1 < ‖α ^ (n₁ + 1)‖ := cv_lt x1 (hq2.trans (Nat.le_self_pow (Nat.succ_ne_zero _) q)) h0K (hCv.crit hit one_pos) b1 fun z hz => by
      have hz' : z ∈ closure (U ω.1) := subset_closure (x3 (hz 0))
      have h4 := (h3 z hz').2
      rw [nm, hαn] at h4
      exact ⟨(b2 z hz').1, h4.symm⟩
    rw [norm_pow] at h2
    exact lt_of_not_ge fun h => not_lt.2 (pow_le_one₀ (norm_nonneg _) h) h2
  refine ⟨fn F₀, U ω.1, α, r, hCv, hlt, hr, hr1, fun m hm j => ?_⟩
  obtain ⟨C, hC, n₁, cv⟩ := cv m hm
  obtain ⟨L, hL0, η, hη, lip⟩ := near_lip hU horb q j
  have hl : Tendsto (fun n : ℕ => C * r ^ n) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).const_mul C
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hl.eventually_le_const hη)
  refine ⟨C + L * C, by positivity, max n₁ n₂, fun g X Y g1 g2 g3 n hn => ?_⟩
  obtain ⟨c1, c2⟩ := cv g X Y g1 g2 g3 n (le_of_max_le_left hn)
  have hX : IsOpen X := g1.isOpen
  have hN : 0 < q ^ n := pow_pos hq0 n
  have h0c : (0 : ℂ) ∈ closure (U ω.1) := subset_closure hU0
  have an : ∀ z ∈ closure (U ω.1), AnalyticAt ℂ (nm g^[q ^ n]) z := fun z hz =>
    analyticAt_const.mul ((an_iter hX g1.diff _ (c2 z hz).1).comp (f := fun z : ℂ => z / cf g^[q ^ n]) analyticAt_id.div_const)
  have o0 : ∀ i < q ^ n, g^[i] 0 ∈ X := fun i _ => g3.1 i
  have hN' : Nrm (nm g^[q ^ n]) := nm_nrm (an_iter hX g1.diff _ o0) (it_crit hX g1.diff (TnE.deriv_ql g1) hN o0) c1
  have hk := res_eq hUb an hN'
  have hd : ‖res (U ω.1) (nm g^[q ^ n]) - F₀‖ ≤ C * r ^ n := tan_dist_le (by positivity) fun z hz => by rw [hk z hz]; exact (c2 z hz).2
  obtain ⟨l1, l2⟩ := lip _ _ hk (hd.trans (hn₂ n (le_of_max_le_right hn)))
  have hle : L * ‖res (U ω.1) (nm g^[q ^ n]) - F₀‖ ≤ (C + L * C) * r ^ n := by
    calc _ ≤ L * (C * r ^ n) := by gcongr
      _ ≤ (C + L * C) * r ^ n := by rw [add_mul, ← mul_assoc]; exact le_add_of_nonneg_left (by positivity)
  rw [cf_nm c1, ← iterate_mul, ← pow_succ] at l1
  rw [nm_it c1, zero_div, ← iterate_mul] at l2
  refine ⟨c1, fun z hz => ⟨(c2 z hz).1, (c2 z hz).2.trans ?_⟩, l1.trans hle, l2.trans hle⟩
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-! ## 4. The critical orbit -/

/-- quotients of sequences that converge at an exponential rate -/
lemma div_rate {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {u w : ℕ → ℂ} {a c : ℂ} (hu : (fun n => u n - a) =O[atTop] fun n => r ^ n) (hw : (fun n => w n - c) =O[atTop] fun n => r ^ n) (hc : c ≠ 0) : (fun n => u n / w n - a / c) =O[atTop] fun n => r ^ n := by
  have hl : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1
  have hw' : Tendsto w atTop (𝓝 c) := by simpa using (hw.trans_tendsto hl).add_const c
  have h1 : (fun n => (w n * c)⁻¹) =O[atTop] fun _ => (1 : ℝ) := ((hw'.mul_const c).inv₀ (mul_ne_zero hc hc)).isBigO_one ℝ
  have h2 : (fun n => ((u n - a) * c - a * (w n - c))) =O[atTop] fun n => r ^ n := by
    refine IsBigO.sub ?_ (hw.const_mul_left a)
    simpa only [mul_comm _ c] using hu.const_mul_left c
  have h3 := h1.mul h2
  simp only [one_mul] at h3
  refine h3.congr' ?_ .rfl
  filter_upwards [hw'.eventually_ne hc] with n hn
  field_simp
  ring

lemma tend_of_rate {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {u : ℕ → ℂ} {a : ℂ} (hu : (fun n => u n - a) =O[atTop] fun n => r ^ n) : Tendsto u atTop (𝓝 a) := by
  simpa using (hu.trans_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1)).add_const a

/-- a sequence whose ratios converge to `1` at an exponential rate has a limit `≠ 0` -/
lemma prod_rate {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {t : ℕ → ℂ} (h0 : ∀ n, t n ≠ 0) (h : (fun n => t (n + 1) / t n - 1) =O[atTop] fun n => r ^ n) : ∃ A : ℂ, A ≠ 0 ∧ Tendsto t atTop (𝓝 A) := by
  have h1 : Summable fun n => t (n + 1) / t n - 1 := summable_of_isBigO_nat (summable_geometric_of_lt_one hr.le hr1) h
  have h2 := (Complex.summable_log_one_add_of_summable h1).hasSum.tendsto_sum_nat
  have h3 := ((Complex.continuous_exp.tendsto _).comp h2).const_mul (t 0)
  refine ⟨_, mul_ne_zero (h0 0) (Complex.exp_ne_zero _), h3.congr fun n => ?_⟩
  simp only [comp_apply, add_sub_cancel]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Complex.exp_add, Complex.exp_log (div_ne_zero (h0 _) (h0 _)), ← mul_assoc, ih, mul_div_cancel₀ _ (h0 n)]

/-- the types of the image of `x` under `w` are `w v v v …` -/
lemma tail_seq {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) (w : List (𝕋).P) : ∃ l : ℕ → (𝕋).P, (∀ k, (𝕋).pre l (w.length + k) = w ++ (𝕋).pre (pseq v hv) k) ∧ (𝕋).Itin ((𝕋).comp w x) l ∧ ∀ k, l k ∈ w ∨ l k ∈ v := by
  have h0 : (𝕋).pre (fun j => w.getD j (v.head hv)) w.length = w := List.ext_getElem (by simp) fun j j1 j2 => by
    simp [TuningData.pre, List.getElem?_eq_getElem j2]
  refine ⟨spl w.length (fun j => w.getD j (v.head hv)) (pseq v hv), fun k => by rw [pre_spl, h0], ?_, fun k => ?_⟩
  · have := itin_spl (itin_fix hv hx) w.length fun j => w.getD j (v.head hv)
    rwa [h0] at this
  · rw [spl]
    split_ifs with h
    · exact .inl (by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    · exact .inr (pseq_mem hv _)

/-- the period of `v v … v` -/
lemma word_pseq {v : List (𝕋).P} (hv : v ≠ []) (k : ℕ) : (𝕋).wordPeriod ((𝕋).pre (pseq v hv) (v.length * k)) = (𝕋).wordPeriod v ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : (𝕋).pre (pseq v hv) v.length = v := List.ext_getElem (by simp) fun j h1 h2 => by
      simp [TuningData.pre, pseq, Nat.mod_eq_of_lt h2, List.getElem?_eq_getElem h2]
    have h2 : (fun j => pseq v hv (v.length + j)) = pseq v hv := funext fun j => by rw [pseq, pseq, Nat.add_mod_left]
    rw [Nat.mul_succ, Nat.add_comm, (𝕋).pre_add, h1, h2, NoSize.wp_append, ih, pow_succ']

/-- **a level of the class `x` in a map with the types `w v v v …`** -/
lemma tail_ren {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) {g : ℂ → ℂ} {X Y : Set ℂ} {w : List (𝕋).P} (hg : QL g X Y) (hc : Cls ((𝕋).comp w x : M) g X) :
    ∃ (k : ℕ) (X' Y' : Set ℂ), QL g^[(𝕋).wordPeriod w * (𝕋).wordPeriod v ^ k] X' Y' ∧ Cls x g^[(𝕋).wordPeriod w * (𝕋).wordPeriod v ^ k] X' := by
  obtain ⟨m, hm, X₁, Y₁, a1, a2, -, a4⟩ := exists_mod hg hc
  obtain ⟨l, h1, hit, hl⟩ := tail_seq hv hx w
  set b := (w.map (𝕋).period).sum + (v.map (𝕋).period).sum with hb
  have hbd : ∀ k, (𝕋).period (l k) ≤ b := fun k => by
    rcases hl k with h | h
    · exact (List.single_le_sum (by simp) _ (List.mem_map_of_mem h)).trans (Nat.le_add_right _ _)
    · exact (List.single_le_sum (by simp) _ (List.mem_map_of_mem h)).trans (Nat.le_add_left _ _)
  obtain ⟨ν, -, B⟩ := beau b
  obtain ⟨n₁, B⟩ := B m hm
  have hL := len_pos hv
  obtain ⟨n, hn⟩ : ∃ n, w.length + v.length * (n₁ + 1) = n + 1 := ⟨w.length + v.length * (n₁ + 1) - 1, by have := Nat.le_mul_of_pos_left (n₁ + 1) hL; omega⟩
  obtain ⟨X', Y', d, c1, -, -, c2, c3⟩ := B g X₁ Y₁ a1 a2 _ l a4 hit hbd n (by have := Nat.le_mul_of_pos_left (n₁ + 1) hL; omega)
  have hp : lp l n = (𝕋).wordPeriod w * (𝕋).wordPeriod v ^ (n₁ + 1) := by
    rw [lp, Lit.lvl_eq, ← hn, h1, NoSize.wp_append, word_pseq]
  have hd : d = x := by
    rw [← hn, h1, (𝕋).comp_append, comp_apply, pre_pseq] at c3
    refine ((𝕋).comp_injective v).iterate (n₁ + 1) (((𝕋).comp_injective w c3).trans (iterate_fixed hx _).symm)
  rw [hp] at c1 c2
  exact ⟨n₁ + 1, X', Y', c1.ql, hd ▸ c2⟩

/-- **the scaling factor in the critical orbit**: for a word `v` with the period `q` and the fixed point `x`, and every quadratic-like map `g` of a class with the types `w v v v …`, `w` with the period `p`: `g^(p q ^ n j)(0) / g^(p q ^ (n + 1))(0)` converges to `α F^j(0) / F(0)`, at an exponential rate; for `j = 1` the limit is `α` -/
theorem exists_dyn_orb {v : List (𝕋).P} (hv : v ≠ []) {x : M} (hx : (𝕋).comp v x = x) : ∃ (F : ℂ → ℂ) (U : Set ℂ) (α : ℂ) (r : ℝ), CvF ((𝕋).wordPeriod v) x F U α ∧ 1 < ‖α‖ ∧ 0 < r ∧ r < 1 ∧
    ∀ (g : ℂ → ℂ) (X Y : Set ℂ) (w : List (𝕋).P), QL g X Y → Cls ((𝕋).comp w x : M) g X → ∃ A : ℂ, A ≠ 0 ∧ Tendsto (fun n => α ^ n * g^[(𝕋).wordPeriod w * (𝕋).wordPeriod v ^ n] 0) atTop (𝓝 A) ∧
      ∀ j : ℕ, (fun n => g^[(𝕋).wordPeriod w * (𝕋).wordPeriod v ^ n * j] 0 / g^[(𝕋).wordPeriod w * (𝕋).wordPeriod v ^ (n + 1)] 0 - α * F^[j] 0 / F 0) =O[atTop] fun n => r ^ n := by
  obtain ⟨F, U, α, r, H, hα, hr, hr1, D⟩ := exists_dyn hv hx
  refine ⟨F, U, α, r, H, hα, hr, hr1, fun g X Y w hg hc => ?_⟩
  set p := (𝕋).wordPeriod w with hp
  set q := (𝕋).wordPeriod v with hq
  have hp0 : 0 < p := Annul.wordPeriod_pos w
  have hq0 : 0 < q := Annul.wordPeriod_pos v
  have hα0 : α ≠ 0 := H.ne
  have hF0 : F 0 ≠ 0 := H.crit (itin_fix hv hx) one_pos
  have hr0 : ∀ k : ℕ, r ^ k ≠ 0 := fun k => pow_ne_zero k hr.ne'
  obtain ⟨k, X', Y', h1, h2⟩ := tail_ren hv hx hg hc
  rw [← hp, ← hq] at h1 h2
  obtain ⟨m, hm, X₁, Y₁, a1, a2, -, a4⟩ := exists_mod h1 h2
  have main : ∀ j : ℕ, (fun n => g^[p * q ^ n * j] 0 / g^[p * q ^ (n + 1)] 0 - α * F^[j] 0 / F 0) =O[atTop] fun n => r ^ n := fun j => by
    set h := g^[p * q ^ k] with hh
    set a : ℕ → ℂ := fun n => cf h^[q ^ n] with ha
    obtain ⟨C, hC, n₀, D₁⟩ := D m hm j
    obtain ⟨C', hC', n₀', D₂⟩ := D m hm 1
    have b1 : (fun n => a n * h^[q ^ n * j] 0 - F^[j] 0) =O[atTop] fun n => r ^ n := IsBigO.of_bound C (by
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      exact (D₁ h X₁ Y₁ a1 a2 a4 n hn).2.2.2)
    have b2 : (fun n => a (n + 1) / a n - α) =O[atTop] fun n => r ^ n := IsBigO.of_bound C (by
      filter_upwards [eventually_ge_atTop n₀] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      exact (D₁ h X₁ Y₁ a1 a2 a4 n hn).2.2.1)
    have b3 : (fun n => a (n + 1) * h^[q ^ (n + 1)] 0 - F 0) =O[atTop] fun n => r ^ n := IsBigO.of_bound C' (by
      filter_upwards [eventually_ge_atTop n₀'] with n hn
      rw [Real.norm_of_nonneg (by positivity)]
      have := (D₂ h X₁ Y₁ a1 a2 a4 (n + 1) (by omega)).2.2.2
      rw [mul_one, iterate_one] at this
      exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1.le n.le_succ) hC'.le))
    have b4 := div_rate hr hr1 b1 (div_rate hr hr1 b3 b2 hα0) (div_ne_zero hF0 hα0)
    have e1 : F^[j] 0 / (F 0 / α) = α * F^[j] 0 / F 0 := by field_simp
    rw [e1] at b4
    have b5 : (fun n => h^[q ^ n * j] 0 / h^[q ^ (n + 1)] 0 - α * F^[j] 0 / F 0) =O[atTop] fun n => r ^ n := by
      refine b4.congr' ?_ .rfl
      filter_upwards [eventually_ge_atTop n₀] with n hn
      have c1 : a n ≠ 0 := (D₁ h X₁ Y₁ a1 a2 a4 n hn).1
      have c2 : a (n + 1) ≠ 0 := (D₁ h X₁ Y₁ a1 a2 a4 (n + 1) (by omega)).1
      congr 1
      by_cases c3 : h^[q ^ (n + 1)] 0 = 0
      · rw [c3]; simp
      · field_simp
    -- the shift of the levels
    have b6 := b5.comp_tendsto (tendsto_sub_atTop_nat k)
    have b7 : (fun n : ℕ => r ^ (n - k)) =O[atTop] fun n => r ^ n := IsBigO.of_bound (r ^ k)⁻¹ (by
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Nat.add_sub_cancel_left, pow_add, inv_mul_cancel_left₀ (hr0 k)])
    refine (b6.trans b7).congr' ?_ .rfl
    filter_upwards [eventually_ge_atTop k] with n hn
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [comp_apply, Nat.add_sub_cancel_left, hh, ← iterate_mul]
    rw [show p * q ^ k * (q ^ i * j) = p * q ^ (k + i) * j by ring, show p * q ^ k * q ^ (i + 1) = p * q ^ (k + i + 1) by ring]
  have hne : ∀ n, g^[p * q ^ n] 0 ≠ 0 := fun n h => by
    obtain ⟨l, -, hl, -⟩ := tail_seq hv hx w
    exact itin_orb hl (Nat.mul_pos hp0 (pow_pos hq0 n)) ((Lg.cls_per hg hc _).1 h)
  have m1 := main 1
  simp only [mul_one, iterate_one, mul_div_assoc, div_self hF0] at m1
  obtain ⟨A, hA, hl⟩ := prod_rate hr hr1 (t := fun n => α ^ n * g^[p * q ^ n] 0) (fun n => mul_ne_zero (pow_ne_zero _ hα0) (hne n)) (by
    have m2 := div_rate hr hr1 (u := fun _ => α) (a := α) (by simpa using isBigO_zero _ _) m1 hα0
    rw [div_self hα0] at m2
    refine m2.congr_left fun n => ?_
    have c1 := hne n
    have c2 := hne (n + 1)
    have c3 := pow_ne_zero n hα0
    rw [div_div_eq_mul_div, pow_succ α n, mul_assoc (α ^ n), mul_div_mul_left _ _ c3])
  exact ⟨A, hA, hl, main⟩

end MLC.Ar

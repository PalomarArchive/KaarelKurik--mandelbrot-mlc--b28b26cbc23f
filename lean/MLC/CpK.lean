module

public import MLC.CpJ

@[expose] public section

/-! # Curves of level maps for two-sided sequences

* `copy_geo`: `j` more letters make a copy smaller by a factor `≤ C r ^ j`;
* `Dat.At.pt`: the coordinate of a point of bounded type converges along each sequence of levels that converges to `ω`;
* `Dat.At.vit`: there are such points whose limits are `≠ 0` and converge to `0`; so Vitali's theorem applies;
* **`Dat.At.curve`: the maps of the levels with the coordinate `t` converge to a holomorphic curve `Φ t` in the slice**, with the height `t` over the class of `ω`, and `Φ 0` is the center of the slice;
* `Dat.At.low`, `Dat.At.up`: `‖Φ t - Φ 0‖` is comparable to `|t|`;
* **`Dat.At.step`: the change of the coordinates from a level to a level above it converges**, with the bound `16 a |t|` if the derivatives of the coordinates have the ratio `≤ a`;
* `ren_lim`: the limits of two levels in a row are related by the renormalization. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ ρ : ℝ} {b N : ℕ}

/-! ## 1. Words -/

/-- **the copies shrink geometrically**, uniformly in the word before -/
theorem copy_geo (b : ℕ) : ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ w v : List (𝕋).P, (∀ i ∈ w, (𝕋).period i ≤ b) → (∀ i ∈ v, (𝕋).period i ≤ b) → diam ((𝕋).copy (w ++ v)) ≤ C * r ^ v.length * diam ((𝕋).copy w) := by
  obtain ⟨m₀, hm₀⟩ := copy_half b
  set m := m₀ + 1 with hm
  set r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / m) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hmR : (0 : ℝ) < m := by positivity
  have hrm : r ^ m = 1 / 2 := by rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hmR.ne', Real.rpow_one]
  refine ⟨2, r, two_pos, hr0, hr1, ?_⟩
  have key : ∀ N, ∀ w v : List (𝕋).P, v.length = N → (∀ i ∈ w, (𝕋).period i ≤ b) → (∀ i ∈ v, (𝕋).period i ≤ b) → diam ((𝕋).copy (w ++ v)) ≤ 2 * r ^ v.length * diam ((𝕋).copy w) := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro w v hN hw hv
      have hD : 0 < diam ((𝕋).copy w) := copy_pos w
      rcases lt_or_ge v.length m with h | h
      · refine (diam_mono ((𝕋).copy_append_subset w v) (copy_bdd _)).trans ?_
        have h1 : r ^ m ≤ r ^ v.length := pow_le_pow_of_le_one hr0.le hr1.le h.le
        rw [hrm] at h1
        nlinarith
      · have e := List.take_append_drop (v.length - m) v
        have hv1 : ∀ i ∈ v.take (v.length - m), (𝕋).period i ≤ b := fun i hi => hv i (List.mem_of_mem_take hi)
        have h3 : (v.take (v.length - m)).length = v.length - m := by rw [List.length_take]; omega
        have h1 := ih (v.take (v.length - m)).length (by rw [h3]; omega) w _ rfl hw hv1
        have h2 := hm₀ (w ++ v.take (v.length - m)) (v.drop (v.length - m)) (fun i hi => (List.mem_append.1 hi).elim (hw i) (hv1 i)) (fun i hi => hv i (List.mem_of_mem_drop hi)) (by rw [List.length_drop]; omega)
        rw [List.append_assoc, e] at h2
        rw [h3] at h1
        have h4 : r ^ v.length = r ^ (v.length - m) * (1 / 2) := by rw [← hrm, ← pow_add, Nat.sub_add_cancel h]
        rw [h4]; linarith
  exact fun w v hw hv => key _ w v rfl hw hv

/-- points other than `x` with letters of a bounded period that does not depend on `x` -/
lemma exists_two : ∃ b₀, ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b₀ := by
  obtain ⟨i, j, hij⟩ := two_letters
  obtain ⟨w, hw, -⟩ := Mx.exists_feig (fun _ => i) fun _ => le_rfl
  obtain ⟨w', hw', -⟩ := Mx.exists_feig (fun _ => j) fun _ => le_rfl
  refine ⟨max ((𝕋).period i) ((𝕋).period j), fun x => ?_⟩
  by_cases h : w = x
  · exact ⟨w', _, fun h' => hij (congrFun (itin_uniq (h ▸ hw) (h' ▸ hw')) 0), hw', fun _ => le_max_right _ _⟩
  · exact ⟨w, _, h, hw, fun _ => le_max_left _ _⟩

/-- the existence of the towers -/
def HT (b : ℕ) (B δ θ : ℝ) : Prop := ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∃ (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d

lemma HT.tr (hT : HT b B δ θ) {x : M} {l : ℕ → (𝕋).P} (h1 : (𝕋).Itin x l) (h2 : ∀ k, (𝕋).period (l k) ≤ b) : ∃ j : Tr b B δ θ, j.x = x ∧ j.l = l := by
  obtain ⟨S, d, h⟩ := hT x l h1 h2
  exact ⟨⟨x, l, S, d, h⟩, rfl, rfl⟩

lemma spl_bd {N : ℕ} {l m : ℕ → (𝕋).P} (h1 : ∀ k, (𝕋).period (l k) ≤ b) (h2 : ∀ k, (𝕋).period (m k) ≤ b) (k : ℕ) : (𝕋).period (spl N l m k) ≤ b := by
  rw [spl]; split_ifs
  exacts [h1 _, h2 _]

/-! ## 2. Points of bounded type in the coordinates -/

section
variable {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} {D : Dat} {ω : ℤ → (𝕋).P} {h₁ : Tan D.U} {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ} {κ : ℝ} {ψ : ℕ → ℂ → ℂ}

/-- the coordinate is the height of the level map -/
lemma Dat.At.ht (H : D.At b B δ θ ρ s y ω h₁) (hu : Cvg ω u n) (hψ : ∀ᶠ k in atTop, D.Crd κ (ψ k) (u k) (n k)) {t : ℕ → ℂ} (ht : ∀ᶠ k in atTop, t k ∈ ball (0 : ℂ) κ) {m : Tan D.U} (hm : m ∈ ball h₁ D.ρ₀) (h : Tendsto (fun k => hR (lp (u k).l (n k)) D.U (ψ k (t k))) atTop (𝓝 m)) :
    Tendsto t atTop (𝓝 (D.Λ (y ω 0) m)) := by
  have W := H.2.2 u n hu
  refine (Graph.jc W.gr W.uo W.qu W.tc W.tq W.hd W.gr_d W.gr_y h hm).congr' ?_
  filter_upwards [hψ, ht] with k k1 k2 using k1.2.2.2.2 _ k2

/-- **the coordinate of a point of bounded type converges** -/
theorem Dat.At.pt (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) (H : D.At b B δ θ ρ s y ω h₁) (hu : Cvg ω u n) (hψ : ∀ᶠ k in atTop, D.Crd κ (ψ k) (u k) (n k)) {w : M} {m : ℕ → (𝕋).P} (hw : (𝕋).Itin w m) (hm : ∀ k, (𝕋).period (m k) ≤ b)
    {t : ℕ → ℂ} (ht : ∀ᶠ k in atTop, t k ∈ ball (0 : ℂ) κ ∧ ψ k (t k) = ((𝕋).comp ((𝕋).pre (u k).l (n k + 1)) w : M)) :
    ∃ g ∈ ball h₁ D.ρ₀, Tendsto (fun k => hR (lp (u k).l (n k)) D.U (ψ k (t k))) atTop (𝓝 g) ∧ Tendsto t atTop (𝓝 (D.Λ (y ω 0) g)) := by
  have W := H.2.2 u n hu
  choose v hv1 hv2 using fun k => hT.tr (itin_spl hw (n k + 1) (u k).l) (spl_bd (u k).tw.bd hm)
  obtain ⟨g, hg⟩ := lev_cv K (fun k => (v k).tw) hu.top (ω := fun i => if i ≤ 0 then ω i else m (i - 1).toNat) fun i => by
    filter_upwards [hu.let i, hu.top.eventually_ge_atTop i.natAbs] with k k1 k2
    rw [hv2, spl]
    split_ifs with h1 h2 h2
    · exact k1
    · omega
    · omega
    · congr 1; omega
  have hlp : ∀ k, lp (v k).l (n k) = lp (u k).l (n k) := fun k => lp_congr fun j hj => by rw [hv2, spl, ite_eq_left hj]
  obtain ⟨g', h1, h2⟩ := W.cv (c := fun k => ψ k (t k)) (by filter_upwards [hψ, ht] with k k1 k2 using k1.2.2.1 k2.1) (by have := K.hρ; positivity : 0 < 2 * ρ) fun z hz => (hg z hz).congr' (by
    filter_upwards [ht] with k k1
    rw [hlp, hv1, k1.2])
  exact ⟨g', h1, h2, H.ht hu hψ (ht.mono fun k hk => hk.1) h1 h2⟩

/-- points of bounded type that converge to the class of the tower -/
lemma near_pts (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) {y₀ : M} {l : ℕ → (𝕋).P} (h1 : (𝕋).Itin y₀ l) (h2 : ∀ k, (𝕋).period (l k) ≤ b) :
    ∃ w : ℕ → M, Tendsto w atTop (𝓝 y₀) ∧ ∀ i, w i ≠ y₀ ∧ ∃ m, (𝕋).Itin (w i) m ∧ ∀ k, (𝕋).period (m k) ≤ b := by
  choose y' hy' using h1
  choose w m a1 a2 a3 using fun i => hb (y' i)
  refine ⟨fun i => (𝕋).comp ((𝕋).pre l i) (w i), Metric.tendsto_atTop.2 fun η hη => ?_, fun i => ⟨fun h => a1 i ((𝕋).comp_injective _ (h.trans (hy' i).symm)), _, itin_spl (a2 i) i l, spl_bd h2 (a3 i)⟩⟩
  obtain ⟨N, hN⟩ := copy_small b hη
  exact ⟨N, fun i hi => hN _ (fun j hj => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hj; exact h2 _) (by rw [TuningData.pre_length]; exact hi) _ ⟨_, rfl⟩ _ ⟨_, hy' i⟩⟩

/-- **points for Vitali's theorem** -/
theorem Dat.At.vit (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) (hs : Tow b B δ θ ω (s ω) (y ω)) (hω : Bd b ω)
    (H : D.At b B δ θ ρ s y ω h₁) (hu : Cvg ω u n) (hκ : 0 < κ) (hψ : ∀ᶠ k in atTop, D.Crd κ (ψ k) (u k) (n k)) :
    ∃ (w : ℕ → M) (t : ℕ → ℕ → ℂ) (σ : ℕ → ℂ), (∀ i, ∃ m, (𝕋).Itin (w i) m ∧ ∀ k, (𝕋).period (m k) ≤ b) ∧ (∀ i, ∀ᶠ k in atTop, t i k ∈ ball (0 : ℂ) κ ∧ ψ k (t i k) = ((𝕋).comp ((𝕋).pre (u k).l (n k + 1)) (w i) : M)) ∧
      (∀ i, Tendsto (t i) atTop (𝓝 (σ i))) ∧ Tendsto σ atTop (𝓝 0) ∧ ∀ i, σ i ≠ 0 := by
  have W := H.2.2 u n hu
  obtain ⟨w, w1, w2⟩ := near_pts hb (hs.it 0) fun k => hω _
  have wI : ∀ i, w i ∈ Idx := fun i => by obtain ⟨-, m, h, -⟩ := w2 i; exact .inl (itin_frontier h)
  obtain ⟨V, hV, h1⟩ := W.pts (by positivity : 0 < κ / 2) (by linarith) (ψ := ψ) hψ
  obtain ⟨I, hI⟩ := eventually_atTop.1 (w1.eventually hV)
  have h2 : ∀ i k, ∃ t : ℂ, (∃ t ∈ closedBall (0 : ℂ) (κ / 2), D.Λ (w (i + I)) (hR (lp (u k).l (n k)) D.U (ψ k t)) = 0 ∧ ψ k t = ((𝕋).comp ((𝕋).pre (u k).l (n k + 1)) (w (i + I)) : M)) →
      t ∈ closedBall (0 : ℂ) (κ / 2) ∧ D.Λ (w (i + I)) (hR (lp (u k).l (n k)) D.U (ψ k t)) = 0 ∧ ψ k t = ((𝕋).comp ((𝕋).pre (u k).l (n k + 1)) (w (i + I)) : M) := fun i k => by
    by_cases h : ∃ t ∈ closedBall (0 : ℂ) (κ / 2), D.Λ (w (i + I)) (hR (lp (u k).l (n k)) D.U (ψ k t)) = 0 ∧ ψ k t = ((𝕋).comp ((𝕋).pre (u k).l (n k + 1)) (w (i + I)) : M)
    · obtain ⟨t, ht⟩ := h; exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose t ht using h2
  have h3 : ∀ i, ∀ᶠ k in atTop, w (i + I) ∈ Gr D.Q h₁ D.e D.ρ₀ D.r₁ D.Λ ∧ t i k ∈ ball (0 : ℂ) κ ∧ D.Λ (w (i + I)) (hR (lp (u k).l (n k)) D.U (ψ k (t i k))) = 0 ∧ ψ k (t i k) = ((𝕋).comp ((𝕋).pre (u k).l (n k + 1)) (w (i + I)) : M) := fun i => h1.mono fun k hk => by
    obtain ⟨a1, a2⟩ := hk _ (hI (i + I) (Nat.le_add_left _ _)) (wI _)
    obtain ⟨b1, b2, b3⟩ := ht i k a2
    exact ⟨a1, closedBall_subset_ball (by linarith) b1, b2, b3⟩
  have h4 : ∀ i, ∃ σ, Tendsto (t i) atTop (𝓝 σ) := fun i => by
    obtain ⟨-, m, a1, a2⟩ := w2 (i + I)
    obtain ⟨g, -, -, h⟩ := H.pt K hT hu hψ a1 a2 ((h3 i).mono fun k hk => ⟨hk.2.1, hk.2.2.2⟩)
    exact ⟨_, h⟩
  choose σ hσ using h4
  refine ⟨fun i => w (i + I), t, σ, fun i => (w2 _).2, fun i => (h3 i).mono fun k hk => ⟨hk.2.1, hk.2.2.2⟩, hσ, ?_, fun i => ?_⟩
  · refine Metric.tendsto_atTop.2 fun η hη => ?_
    set η' := min (η / 2) (κ / 2) with hη'
    have hη0 : 0 < η' := by positivity
    obtain ⟨V', hV', h5⟩ := W.pts hη0 ((min_le_right _ _).trans_lt (by linarith)) (ψ := ψ) hψ
    obtain ⟨I', hI'⟩ := eventually_atTop.1 (w1.eventually hV')
    refine ⟨I', fun i hi => ?_⟩
    have h6 : ‖σ i‖ ≤ η' := le_of_tendsto (hσ i).norm (by
      filter_upwards [h5, h3 i, hψ] with k k1 k2 k3
      obtain ⟨-, t', t1, -, t2⟩ := k1 _ (hI' (i + I) (by omega)) (wI _)
      have := k3.2.1 (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith)) t1) k2.2.1 (t2.trans k2.2.2.2.symm)
      rw [← this]; exact mem_closedBall_zero_iff.1 t1)
    rw [dist_zero_right]
    exact h6.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  · obtain ⟨k, hk⟩ := (h3 i).exists
    exact W.nz (ψ := ψ) hψ hk.1 (w2 _).1 ((h3 i).mono fun k hk => ⟨hk.2.1, hk.2.2.1⟩) (hσ i)

/-! ## 3. The curve -/

/-- **the curve of the limits of the level maps** -/
theorem Dat.At.curve (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) (hs : Tow b B δ θ ω (s ω) (y ω)) (hω : Bd b ω)
    (H : D.At b B δ θ ρ s y ω h₁) (hu : Cvg ω u n) (hκ : 0 < κ) (hψ : ∀ᶠ k in atTop, D.Crd κ (ψ k) (u k) (n k)) :
    ∃ Φ : ℂ → Tan D.U, DifferentiableOn ℂ Φ (ball 0 κ) ∧ TendstoLocallyUniformlyOn (fun k t => hR (lp (u k).l (n k)) D.U (ψ k t)) Φ atTop (ball 0 κ) ∧ (∀ t ∈ ball (0 : ℂ) κ, Φ t ∈ ball h₁ D.ρ₀ ∧ D.Λ (y ω 0) (Φ t) = t) ∧ Φ 0 = h₁ := by
  have W := H.2.2 u n hu
  obtain ⟨w, t, σ, v1, v2, v3, v4, v5⟩ := H.vit K hT hb hs hω hu hκ hψ
  have hc : CompleteSpace (Tan D.U) := complete W.uo W.z0
  set F : ℕ → ℂ → Tan D.U := fun k t => hR (lp (u k).l (n k)) D.U (ψ k t) with hF
  have b1 : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball 0 κ) ∧ ∀ t ∈ ball (0 : ℂ) κ, F k t ∈ ball h₁ D.ρ₀ := by
    filter_upwards [hψ, W.near'] with k ⟨p1, _, p3, _, _⟩ k2
    exact ⟨fun t ht => ((hR_diff _ D.U ((p3 ht).2 _ le_rfl).1).comp t (p1.differentiableAt (isOpen_ball.mem_nhds ht))).differentiableWithinAt, fun t ht => k2 _ (p3 ht)⟩
  have b2 : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball 0 κ) ∧ ∀ t ∈ ball (0 : ℂ) κ, ‖F k t‖ ≤ ‖h₁‖ + D.ρ₀ := b1.mono fun k hk => ⟨hk.1, fun t ht => by
    have h1 := mem_ball_iff_norm.1 (hk.2 t ht)
    linarith [norm_le_norm_add_norm_sub' (F k t) h₁]⟩
  have h1 : ∀ i, ∃ g, Tendsto (fun k => F k (t i k)) atTop (𝓝 g) := fun i => by
    obtain ⟨m, a1, a2⟩ := v1 i
    obtain ⟨g, -, h, -⟩ := H.pt K hT hu hψ a1 a2 (v2 i)
    exact ⟨g, h⟩
  choose g hg using h1
  have hvit : ∀ z ∈ D.U, ∃ G : ℂ → ℂ, ∀ t ∈ ball (0 : ℂ) κ, Tendsto (fun k => fn (F k t) z) atTop (𝓝 (G t)) := fun z hz => by
    have hzc := subset_closure hz
    obtain ⟨G, -, h2⟩ := vitali_ball (C := ‖fn h₁ z‖ + D.ρ₀) hκ (F := fun k t => fn (F k t) z) (b1.mono fun k hk => ⟨fn_curve hk.1 hzc, fun t ht => by
      have h1 := fn_sub_le (F k t) h₁ hzc
      have h2 := mem_ball_iff_norm.1 (hk.2 t ht)
      linarith [norm_le_norm_add_norm_sub' (fn (F k t) z) (fn h₁ z)]⟩) v3 (L := fun i => fn (g i) z) (fun i => eval_lim W.uo (hg i) hz tendsto_const_nhds) v4 v5
    exact ⟨G, fun t ht => h2.tendsto_at ht⟩
  obtain ⟨ρ₁, hρ₁, hU⟩ := Metric.isOpen_iff.1 W.uo 0 W.z0
  have hlim : ∀ t ∈ ball (0 : ℂ) κ, ∃ m ∈ ball h₁ D.ρ₀, Tendsto (fun k => F k t) atTop (𝓝 m) := fun t ht => by
    choose! G hG using hvit
    refine W.cv (c := fun k => ψ k t) (hψ.mono fun k hk => hk.2.2.1 ht) (g := fun z => G z t) hρ₁ fun z hz => ?_
    refine (hG z (hU hz) t ht).congr' (hψ.mono fun k hk => ?_)
    exact W.fnR ((hk.2.2.1 ht).2 _ le_rfl).1 (subset_closure (hU hz))
  choose! Φ hΦ hl using hlim
  obtain ⟨h2, h3⟩ := unif_banach b2 hl
  refine ⟨Φ, h3, h2, fun t ht => ⟨hΦ t ht, (tendsto_nhds_unique (H.ht hu hψ (.of_forall fun _ => ht) (hΦ t ht) (hl t ht)) tendsto_const_nhds)⟩, ?_⟩
  refine tendsto_nhds_unique (hl 0 (mem_ball_self hκ)) (W.base.1.congr' (hψ.mono fun k hk => ?_))
  have : ψ k 0 = (u k).x := hk.2.2.2.1
  simp only [hF, this]

section
variable {Φ : ℂ → Tan D.U} (hΦ : ∀ t ∈ ball (0 : ℂ) κ, Φ t ∈ ball h₁ D.ρ₀ ∧ D.Λ (y ω 0) (Φ t) = t)
include hΦ

/-- the map on the curve is quadratic-like, and it has the class of `ω` only for `t = 0` -/
lemma Dat.At.cls (H : D.At b B δ θ ρ s y ω h₁) (hu : Cvg ω u n) {t : ℂ} (ht : t ∈ ball (0 : ℂ) κ) :
    QL (fn (Φ t)) (cs (fn (Φ t)) D.U D.Q) D.Q ∧ cs (fn (Φ t)) D.U D.Q ⊆ D.U ∧ (Cls (y ω 0) (fn (Φ t)) (cs (fn (Φ t)) D.U D.Q) ↔ t = 0) := by
  have W := H.2.2 u n hu
  refine ⟨(Graph.good' W.gr (hΦ t ht).1).ql, fun z hz => (connectedComponentIn_subset _ _ hz).1, ?_⟩
  rw [← Gr.zero W.gr W.gr_y (hΦ t ht).1, (hΦ t ht).2]

/-- **the curve does not move too fast** -/
lemma Dat.At.up (h0 : Φ 0 = h₁) (hd : DifferentiableOn ℂ Φ (ball 0 κ)) {t : ℂ} (ht : t ∈ ball (0 : ℂ) κ) : ‖Φ t - h₁‖ ≤ D.ρ₀ / κ * ‖t‖ := by
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (R₂ := D.ρ₀) (fun t ht => by rw [h0]; exact ball_subset_closedBall (hΦ t ht).1) ht
  rwa [h0, dist_eq_norm, dist_zero_right] at this

/-- **the curve does not move too slowly** -/
lemma Dat.At.low (H : D.At b B δ θ ρ s y ω h₁) (hu : Cvg ω u n) {t : ℂ} (ht : t ∈ ball (0 : ℂ) κ) : ‖t‖ ≤ D.r₁ / D.ρ₀ * ‖Φ t - h₁‖ := by
  have W := H.2.2 u n hu
  have h1 : D.Λ (y ω 0) h₁ = 0 := W.base.2
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := D.Λ (y ω 0)) (c := h₁) (R₁ := D.ρ₀) (R₂ := D.r₁) (fun h hh => (W.gr_y.1 h hh).differentiableAt.differentiableWithinAt)
    (fun h hh => by rw [h1, mem_closedBall_zero_iff]; exact (W.gr_y.2 h hh).1.le) (hΦ t ht).1
  rwa [h1, (hΦ t ht).2, dist_zero_right, dist_eq_norm] at this

end

/-! ## 4. The change of the level -/

/-- the inverse of one univalent map after another: definite size, by Koebe's theorem -/
lemma univ_step {κ a : ℝ} (hκ : 0 < κ) {ψ ψ' : ℂ → ℂ} (h1 : DifferentiableOn ℂ ψ (ball 0 κ)) (h2 : InjOn ψ (ball 0 κ)) (h1' : DifferentiableOn ℂ ψ' (ball 0 κ)) (h2' : InjOn ψ' (ball 0 κ)) (h0 : ψ 0 = ψ' 0) (hd : ‖deriv ψ 0‖ ≤ a * ‖deriv ψ' 0‖)
    {t : ℂ} (ht : ‖t‖ ≤ κ / 2) (hta : 16 * a * ‖t‖ < κ) : ∃ t' ∈ ball (0 : ℂ) κ, ψ' t' = ψ t ∧ ‖t'‖ ≤ 16 * a * ‖t‖ := by
  have hd0 : 0 < ‖deriv ψ' 0‖ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball h1' h2' (mem_ball_self hκ))
  have h3 := univ_up hκ h1 h2 ht
  have h4 : ‖ψ t - ψ' 0‖ ≤ 4 * a * ‖deriv ψ' 0‖ * ‖t‖ := by
    rw [← h0]
    refine h3.trans ?_
    have := mul_le_mul_of_nonneg_right hd (norm_nonneg t)
    linarith
  obtain ⟨t', t1, t2⟩ := (Two.koebe_disk hκ h1' h2').1 (show ψ t ∈ _ by
    rw [mem_ball, dist_eq_norm]
    refine h4.trans_lt ?_
    have := mul_lt_mul_of_pos_right hta hd0
    linarith)
  refine ⟨t', t1, t2, ?_⟩
  have h5 := univ_low h1' h2' t1
  rw [t2] at h5
  have h6 : ‖t'‖ * ‖deriv ψ' 0‖ ≤ 16 * a * ‖t‖ * ‖deriv ψ' 0‖ := by linarith
  exact le_of_mul_le_mul_right h6 hd0

/-- **the change of the coordinates converges** -/
theorem Dat.At.step (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) (hs : Tow b B δ θ ω (s ω) (y ω)) (hω : Bd b ω)
    (H : D.At b B δ θ ρ s y ω h₁) (hu : Cvg ω u n) (hκ : 0 < κ) (hψ : ∀ᶠ k in atTop, D.Crd κ (ψ k) (u k) (n k))
    {D' : Dat} {ω' : ℤ → (𝕋).P} {h₁' : Tan D'.U} {n' : ℕ → ℕ} {ψ' : ℕ → ℂ → ℂ} (H' : D'.At b B δ θ ρ s y ω' h₁') (hu' : Cvg ω' u n') (hψ' : ∀ᶠ k in atTop, D'.Crd κ (ψ' k) (u k) (n' k))
    {v : List (𝕋).P} (hvb : ∀ i ∈ v, (𝕋).period i ≤ b) (hv : ∀ᶠ k in atTop, (𝕋).pre (u k).l (n k + 1) = (𝕋).pre (u k).l (n' k + 1) ++ v) {a κ₀ : ℝ} (ha : 0 < a) (hd : ∀ᶠ k in atTop, ‖deriv (ψ k) 0‖ ≤ a * ‖deriv (ψ' k) 0‖)
    (hκ₀ : 0 < κ₀) (hκ1 : κ₀ ≤ κ / 2) (hκ2 : 16 * a * κ₀ ≤ κ) {Φ' : ℂ → Tan D'.U} (hc : ContinuousOn Φ' (ball 0 κ)) (hΦ' : TendstoLocallyUniformlyOn (fun k t => hR (lp (u k).l (n' k)) D'.U (ψ' k t)) Φ' atTop (ball 0 κ)) :
    ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball 0 κ₀) ∧ ∀ t ∈ ball (0 : ℂ) κ₀, ‖χ t‖ ≤ 16 * a * ‖t‖ ∧ χ t ∈ ball (0 : ℂ) κ ∧ Tendsto (fun k => hR (lp (u k).l (n' k)) D'.U (ψ k t)) atTop (𝓝 (Φ' (χ t))) := by
  have W' := H'.2.2 u n' hu'
  obtain ⟨w, t, σ, v1, v2, v3, v4, v5⟩ := H.vit K hT hb hs hω hu hκ hψ
  set X : ℕ → ℂ → ℂ := fun k t => D'.Λ ((u k).d (n' k)) (hR (lp (u k).l (n' k)) D'.U (ψ k t)) with hX
  have hsm : ∀ t ∈ ball (0 : ℂ) κ₀, ‖t‖ ≤ κ / 2 ∧ 16 * a * ‖t‖ < κ := fun t ht => by
    have ht := mem_ball_zero_iff.1 ht
    refine ⟨by linarith, lt_of_lt_of_le ?_ hκ2⟩
    gcongr
  have hsub : ball (0 : ℂ) κ₀ ⊆ ball 0 κ := ball_subset_ball (by linarith)
  have key : ∀ᶠ k in atTop, ∀ t ∈ ball (0 : ℂ) κ₀, X k t ∈ ball (0 : ℂ) κ ∧ ψ' k (X k t) = ψ k t ∧ ‖X k t‖ ≤ 16 * a * ‖t‖ := by
    filter_upwards [hψ, hψ', hd] with k ⟨p1, p2, _, p4, _⟩ ⟨q1, q2, _, q4, q5⟩ k3 t ht
    obtain ⟨t', t1, t2, t3⟩ := univ_step hκ p1 p2 q1 q2 (p4.trans q4.symm) k3 (hsm t ht).1 (hsm t ht).2
    have : X k t = t' := by simp only [hX]; rw [← t2]; exact q5 t' t1
    rw [this]; exact ⟨t1, t2, t3⟩
  have b1 : ∀ᶠ k in atTop, DifferentiableOn ℂ (X k) (ball 0 κ₀) ∧ ∀ t ∈ ball (0 : ℂ) κ₀, ‖X k t‖ ≤ κ := by
    filter_upwards [key, hψ, hψ', W'.diff, W'.gr_d] with k k1 k2 k3 k4 k5
    exact ⟨(k4 _ k5).comp (k2.1.mono hsub) fun t ht => by rw [← (k1 t ht).2.1]; exact k3.2.2.1 (k1 t ht).1, fun t ht => (mem_ball_zero_iff.1 (k1 t ht).1).le⟩
  obtain ⟨I, hI⟩ := eventually_atTop.1 (v4.eventually (ball_mem_nhds 0 hκ₀))
  have h1 : ∀ i, ∃ L, Tendsto (fun k => X k (t (i + I) k)) atTop (𝓝 L) := fun i => by
    obtain ⟨m, m1, m2⟩ := v1 (i + I)
    have hvv : v ≠ [] ∨ v = [] := (em _).symm
    have hw : ∃ m', (𝕋).Itin ((𝕋).comp v (w (i + I))) m' ∧ ∀ k, (𝕋).period (m' k) ≤ b := by
      rcases hvv with h | rfl
      · obtain ⟨l, l1, l2⟩ := ext_word h hvb
        have := itin_spl m1 v.length l
        rw [l2] at this
        exact ⟨_, this, spl_bd l1 m2⟩
      · exact ⟨m, m1, m2⟩
    obtain ⟨m', m1', m2'⟩ := hw
    obtain ⟨g, -, -, h⟩ := H'.pt K hT hu' hψ' (t := fun k => X k (t (i + I) k)) m1' m2' (by
      filter_upwards [key, v2 (i + I), hv, (v3 (i + I)).eventually (isOpen_ball.mem_nhds (hI (i + I) (Nat.le_add_left _ _)))] with k k1 k2 k3 k4
      refine ⟨(k1 _ k4).1, (k1 _ k4).2.1.trans (k2.2.trans ?_)⟩
      rw [k3, (𝕋).comp_append, comp_apply])
    exact ⟨_, h⟩
  choose L hL using h1
  obtain ⟨χ, x1, x2⟩ := vitali_ball hκ₀ b1 (t := fun i => t (i + I)) (fun i => v3 (i + I)) hL (v4.comp (tendsto_add_atTop_nat I)) fun i => v5 _
  refine ⟨χ, x1, fun t ht => ?_⟩
  have h2 : ‖χ t‖ ≤ 16 * a * ‖t‖ := le_of_tendsto (x2.tendsto_at ht).norm (key.mono fun k hk => (hk t ht).2.2)
  have h3 : χ t ∈ ball (0 : ℂ) κ := mem_ball_zero_iff.2 (h2.trans_lt (hsm t ht).2)
  refine ⟨h2, h3, ?_⟩
  have h5 : Tendsto (fun k => X k t) atTop (𝓝[ball 0 κ] (χ t)) := tendsto_nhdsWithin_iff.2 ⟨x2.tendsto_at ht, key.mono fun k hk => (hk t ht).1⟩
  exact (hΦ'.tendsto_comp (hc _ h3) h3 h5).congr' (key.mono fun k hk => by simp only []; rw [(hk t ht).2.1])

/-! ## 5. Two levels in a row -/

/-- **the limits of two levels in a row are related by the renormalization** -/
theorem ren_lim {U U' : Set ℂ} (hU : IsOpen U) (hU' : IsOpen U') (hB : Bornology.IsBounded U) (hB' : Bornology.IsBounded U') {l : ℕ → ℕ → (𝕋).P} {n : ℕ → ℕ} {c : ℕ → ℂ} {q : ℕ} (hq : 1 ≤ q) (hl : ∀ᶠ k in atTop, (𝕋).period (l k (n k + 1)) = q)
    (hA : ∀ᶠ k in atTop, A (lp (l k) (n k)) (c k) ≠ 0 ∧ A (lp (l k) (n k + 1)) (c k) ≠ 0) {G : Tan U} {G' : Tan U'} (h1 : Tendsto (fun k => hR (lp (l k) (n k)) U' (c k)) atTop (𝓝 G')) (h2 : Tendsto (fun k => hR (lp (l k) (n k + 1)) U (c k)) atTop (𝓝 G))
    {η : ℝ} (hη : 0 < η) (ha : ar q (fn G') ≠ 0) (ho : ∀ z ∈ ball (0 : ℂ) η, ∀ i < q, (fn G')^[i] (z / ar q (fn G')) ∈ U') {z : ℂ} (hz : z ∈ ball (0 : ℂ) η) (hzU : z ∈ U) : fn G z = ren q (fn G') z := by
  have C : Cv (fun k => Ret (lp (l k) (n k)) (c k)) (fn G') U' := tan_cv hU' h1 (hA.mono fun k hk w hw => (fn_hR (lp_pos _ _) hB' hk.1 (subset_closure hw)).symm)
  have C' := C.ren hq (fun j hj => by have := ho 0 (mem_ball_self hη) j hj; rwa [zero_div] at this) ha isOpen_ball ho
  refine tendsto_nhds_unique (eval_lim hU h2 hzU tendsto_const_nhds) ((C'.at (tendsto_const_nhds (x := z)) hz).congr' ?_)
  filter_upwards [hA, hl] with k k1 k2
  have h3 := (ret_ren k1.1 k1.2).2
  rw [k2] at h3
  refine Eq.trans ?_ (fn_hR (lp_pos _ _) hB k1.2 (subset_closure hzU)).symm
  rw [h3]

end

end MLC.Ar

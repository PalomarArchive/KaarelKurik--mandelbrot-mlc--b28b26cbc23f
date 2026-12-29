module

public import MLC.CpI

@[expose] public section

/-! # Constants that depend on `b` only

* `cover`: finitely many windows cover the sequences with letters of period `≤ b`;
* `Wi.base`: the maps of the base points converge to the center of the slice, which has the class `y₀`;
* `univ_up`, `univ_low`: Koebe's theorem as bounds for the distance of two values;
* `dsc M j n`: the diameter of the copy `M` levels below the level `n` around the parameter `j`; `chart_up`, `chart_low`: the derivative of the coordinate of the level is comparable to it;
* `ren_near`, `ren_dom`: the renormalization is defined on a neighborhood of a definite size;
* **`exists_atlas`: for each sequence there is a slice with coordinates, sizes and domains of the renormalization controlled by constants that depend on `b` only** (`Dat.Good`). The slice depends on the letters in a window `w` only. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ ρ : ℝ} {b N : ℕ}

/-! ## 1. A finite cover -/

theorem cover (m : {ω // Bd b ω} → ℕ) : ∃ Ω : Finset {ω // Bd b ω}, ∀ ω, Bd b ω → ∃ ω₀ ∈ Ω, Ws ω₀.1 (m ω₀) ω := by
  letI : TopologicalSpace (𝕋).P := ⊥
  haveI : DiscreteTopology (𝕋).P := ⟨rfl⟩
  have h1 : IsCompact {ω : ℤ → (𝕋).P | Bd b ω} := by
    have := isCompact_univ_pi fun _ : ℤ => (fin_letters b).isCompact
    refine (iff_of_eq (congrArg IsCompact ?_)).1 this
    ext ω; simp [Bd]
  haveI : CompactSpace {ω // Bd b ω} := isCompact_iff_compactSpace.1 h1
  have h2 : ∀ ω₀ : {ω // Bd b ω}, {ω : {ω // Bd b ω} | Ws ω₀.1 (m ω₀) ω.1} ∈ 𝓝 ω₀ := fun ω₀ => by
    have h3 : IsOpen (⋂ i ∈ Finset.Icc (-(m ω₀ : ℤ)) (m ω₀), (fun ω : {ω // Bd b ω} => ω.1 i) ⁻¹' {ω₀.1 i}) := isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage ((continuous_apply i).comp continuous_subtype_val)
    refine mem_of_superset (h3.mem_nhds (by simp)) fun ω hω i hi => ?_
    exact mem_iInter₂.1 hω i (Finset.mem_Icc.2 (abs_le.1 hi))
  obtain ⟨Ω, h4⟩ := CompactSpace.elim_nhds_subcover _ h2
  refine ⟨Ω, fun ω hω => ?_⟩
  obtain ⟨ω₀, h5, h6⟩ := mem_iUnion₂.1 (h4.ge (mem_univ ⟨ω, hω⟩))
  exact ⟨ω₀, h5, h6⟩

lemma fin_low {ι : Type*} (Ω : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 < f i) : ∃ c > 0, ∀ i ∈ Ω, c ≤ f i := by
  classical
  induction Ω using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a Ω _ ih =>
    obtain ⟨c, hc, h1⟩ := ih
    exact ⟨min (f a) c, lt_min (h a) hc, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ min_le_left _ _) fun hi => (min_le_right _ _).trans (h1 i hi)⟩

lemma fin_up {ι : Type*} (Ω : Finset ι) (f : ι → ℝ) : ∃ c > 0, ∀ i ∈ Ω, f i ≤ c := by
  classical
  induction Ω using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a Ω _ ih =>
    obtain ⟨c, hc, h1⟩ := ih
    exact ⟨max (f a) c, lt_max_of_lt_right hc, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ le_max_left _ _) fun hi => (h1 i hi).trans (le_max_right _ _)⟩

/-! ## 2. Distances under a univalent map -/

lemma univ_up {κ : ℝ} (hκ : 0 < κ) {ψ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ψ (ball 0 κ)) (h2 : InjOn ψ (ball 0 κ)) {t : ℂ} (ht : ‖t‖ ≤ κ / 2) : ‖ψ t - ψ 0‖ ≤ 4 * ‖deriv ψ 0‖ * ‖t‖ := by
  have hs : ‖t‖ / κ ≤ 1 / 2 := by rw [div_le_iff₀ hκ]; linarith
  have hs0 : 0 ≤ ‖t‖ / κ := by positivity
  refine ((Two.koebe_disk hκ h1 h2).2 (‖t‖ / κ) (by linarith) t (by rw [sub_zero, div_mul_cancel₀ _ hκ.ne'])).trans ?_
  have h5 : 1 / 4 ≤ (1 - ‖t‖ / κ) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith), show κ * ‖deriv ψ 0‖ * (‖t‖ / κ) = ‖deriv ψ 0‖ * ‖t‖ by field_simp]
  nlinarith [mul_nonneg (norm_nonneg (deriv ψ 0)) (norm_nonneg t)]

lemma univ_low {κ : ℝ} {ψ : ℂ → ℂ} (h1 : DifferentiableOn ℂ ψ (ball 0 κ)) (h2 : InjOn ψ (ball 0 κ)) {t : ℂ} (ht : t ∈ ball (0 : ℂ) κ) : ‖t‖ * ‖deriv ψ 0‖ / 4 ≤ ‖ψ t - ψ 0‖ := by
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  have hsub : ball (0 : ℂ) ‖t‖ ⊆ ball 0 κ := ball_subset_ball (mem_ball_zero_iff.1 ht).le
  have h5 := (Two.koebe_disk (norm_pos_iff.2 h0) (h1.mono hsub) (h2.mono hsub)).1
  by_contra! h
  obtain ⟨t', h7, h8⟩ := h5 (show ψ t ∈ _ by rw [mem_ball, dist_eq_norm]; exact h)
  rw [h2 (hsub h7) ht h8, mem_ball_zero_iff] at h7
  exact lt_irrefl _ h7

/-! ## 3. The base points -/

section
variable {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

/-- the maps of the base points converge to the center, and this has the class `y₀` -/
theorem Wi.base (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃) : Tendsto (fun k => hR (lp (l (u k)) (n k)) U (x (u k))) atTop (𝓝 h₀) ∧ Λ y₀ h₀ = 0 := by
  have hxO : ∀ k, (x (u k) : ℂ) ∈ On l S r ε x τ (u k) (n k) := fun k => om_self (W.K.tw (u k)) W.K.cn.pos W.K.hτ
  have h1 : Tendsto (fun k => hR (lp (l (u k)) (n k)) U (x (u k))) atTop (𝓝 h₀) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [W.sub, W.unc (half_pos hη)] with k k1 k2
    rw [dist_eq_norm]
    refine (tan_dist_le (half_pos hη).le fun z hz => ?_).trans_lt (half_lt_self hη)
    rw [W.fnR ((hxO k).2 _ le_rfl).1 hz]
    show ‖Ret ((𝕋).lvlPeriod (l (u k)) (n k + 1)) (x (u k)) z - fn h₀ z‖ ≤ η / 2
    rw [← (W.K.tw (u k)).lv.eq (n k) (show z ∈ _ from k1 hz 0 (Nat.zero_le _))]
    exact (k2 z hz).le
  refine ⟨h1, tendsto_nhds_unique (Graph.jc W.gr W.uo W.qu W.tc W.tq W.hd W.gr_d W.gr_y h1 (mem_ball_self W.gr.hρ)) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [W.zero, W.gr_d] with k k1 k2
  exact ((k1 _ (hxO k) _ k2).2 (W.cls_self _ _)).symm

end

/-! ## 4. The renormalization near a map -/

/-- the renormalization is defined near a map whose critical orbit stays in `U` and is not periodic -/
theorem ren_ball {U : Set ℂ} (hU : IsOpen U) {G₀ : Tan U} {q : ℕ} (hq : 0 < q) (h0 : ∀ i, (fn G₀)^[i] 0 ∈ U) (ha : ar q (fn G₀) ≠ 0) : ∃ η > 0, ∀ h : Tan U, ‖h - G₀‖ < η → ar q (fn h) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) η, ∀ i < q, (fn h)^[i] (z / ar q (fn h)) ∈ U := by
  have hev : ∀ᶠ p : Tan U × ℂ in 𝓝 G₀ ×ˢ 𝓝 0, ar q (fn p.1) ≠ 0 ∧ ∀ i < q, (fn p.1)^[i] (p.2 / ar q (fn p.1)) ∈ U := by
    rw [Filter.eventually_iff_seq_eventually]
    intro p hp
    have C : Cv (fun k => fn (p k).1) (fn G₀) U := tan_cv hU (tendsto_fst.comp hp) (.of_forall fun k _ _ => rfl)
    have h7 := C.ar (fun j _ => h0 j) hq
    have h8 : Tendsto (fun k => (p k).2 / ar q (fn (p k).1)) atTop (𝓝 0) := by have := (tendsto_snd.comp hp).div h7 ha; rwa [zero_div] at this
    have h9 : ∀ᶠ k in atTop, ∀ i ∈ Finset.range q, (fn (p k).1)^[i] ((p k).2 / ar q (fn (p k).1)) ∈ U := (Filter.eventually_all_finset _).2 fun i _ => (C.orb h8 i fun j _ => h0 j).eventually (hU.mem_nhds (h0 i))
    filter_upwards [h7.eventually_ne ha, h9] with k k1 k2 using ⟨k1, fun i hi => k2 i (Finset.mem_range.2 hi)⟩
  rw [← nhds_prod_eq] at hev
  obtain ⟨η, hη, h1⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h2 : ∀ h : Tan U, ‖h - G₀‖ < η → ∀ z ∈ ball (0 : ℂ) η, ar q (fn h) ≠ 0 ∧ ∀ i < q, (fn h)^[i] (z / ar q (fn h)) ∈ U := fun h hh z hz => h1 (h, z) (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨by rw [dist_eq_norm]; exact hh, hz⟩)
  exact ⟨η, hη, fun h hh => ⟨(h2 h hh 0 (mem_ball_self hη)).1, fun z hz => (h2 h hh z hz).2⟩⟩

/-- the critical orbit of a map whose class is in `∂M` -/
lemma ar_ne {g : ℂ → ℂ} {V' V : Set ℂ} {y : M} (hQ : QL g V' V) (hc : Cls y g V') (hy : (y : ℂ) ∈ frontier M) (q : ℕ) : ar q g ≠ 0 := by
  have h5 := deriv_iter_on hQ.isOpen hQ.diff (z := g 0) (q - 1) fun k _ => by rw [← iterate_succ_apply]; exact hc.1 _
  rw [ar, h5.deriv]
  refine Finset.prod_ne_zero_iff.2 fun k _ hk => ?_
  rw [← iterate_succ_apply] at hk
  exact hy.2 (center_off k.succ_pos ((Lg.cls_per hQ hc (k + 1)).1 (ql_crit hQ (hc.1 _) hk)))

/-! ## 5. Constants for one slice -/

/-- `ψ` is a coordinate of radius `κ` for the parameter `j` at the level `n` -/
def Dat.Crd (D : Dat) (κ : ℝ) (ψ : ℂ → ℂ) (j : Tr b B δ θ) (n : ℕ) : Prop := Ar.Crd (Tr.x : Tr b B δ θ → M) Tr.l Tr.S Tr.d (fun _ => j) (fun _ => n) D.r D.ε D.τ D.Λ κ ψ 0

lemma Dat.Crd.mono {D : Dat} {κ κ' : ℝ} {ψ : ℂ → ℂ} {j : Tr b B δ θ} {n : ℕ} (h : D.Crd κ ψ j n) (hκ : κ' ≤ κ) : D.Crd κ' ψ j n := by
  have hs : ball (0 : ℂ) κ' ⊆ ball 0 κ := ball_subset_ball hκ
  exact ⟨h.1.mono hs, h.2.1.mono hs, h.2.2.1.mono_left hs, h.2.2.2.1, fun t ht => h.2.2.2.2 t (hs ht)⟩

/-- the size of the copy `M` levels below the level `n` -/
def dsc (m : ℕ) (j : Tr b B δ θ) (n : ℕ) : ℝ := diam ((𝕋).copy ((𝕋).pre j.l (n + 1 + m)))

lemma dsc_anti {m m' : ℕ} (h : m ≤ m') (j : Tr b B δ θ) (n : ℕ) : dsc m' j n ≤ dsc m j n := diam_mono (pre_le (by omega)) (copy_bdd _)

lemma tr_mem (j : Tr b B δ θ) (n : ℕ) : j.x ∈ (𝕋).copy ((𝕋).pre j.l n) := j.tw.it n

section
variable {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} {D : Dat} {ω : ℤ → (𝕋).P}

/-- the slice serves the sequence `ω`, with the center `h₁` -/
def Dat.At (D : Dat) (b : ℕ) (B δ θ ρ : ℝ) (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M) (ω : ℤ → (𝕋).P) (h₁ : Tan D.U) : Prop :=
  (∀ z ∈ closure D.U, fn h₁ z = G (s ω 0) z) ∧ closure D.U ⊆ cthickening ρ (Kf (G (s ω 0)) (src (s ω 0))) ∧ ∀ (u : ℕ → Tr b B δ θ) (n : ℕ → ℕ), Cvg ω u n → D.W u n (y ω 0) h₁

/-- coordinates of a definite size -/
theorem chart_ex {h₁ : Tan D.U} (H : D.At b B δ θ ρ s y ω h₁) : ∃ κ > 0, ∃ m, ∀ (j : Tr b B δ θ) n, Win ω m j n → ∃ ψ, D.Crd κ ψ j n := by
  obtain ⟨m, hm⟩ := win_ev (ω := ω) (P := fun m (j : Tr b B δ θ) n => ∃ ψ, D.Crd (1 / ((m : ℝ) + 1)) ψ j n) fun u n h => by
    obtain ⟨κ, hκ, ψ, hψ⟩ := (H.2.2 u n h).coord
    obtain ⟨k, k1, k2⟩ := (hψ.and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hκ)).exists
    exact ⟨k, ψ k, Dat.Crd.mono (D := D) (κ := κ) k1 k2⟩
  exact ⟨_, by positivity, m, hm⟩

/-- **the deep copies are small in the coordinates** -/
theorem chart_up {h₁ : Tan D.U} (H : D.At b B δ θ ρ s y ω h₁) {κ : ℝ} (hκ : 0 < κ) : ∃ m, ∀ (j : Tr b B δ θ) n, Win ω m j n → ∀ ψ, D.Crd κ ψ j n → dsc m j n ≤ ‖deriv ψ 0‖ := by
  refine win_ev fun u n h => ?_
  by_contra! hcon
  choose ψ h1 h2 using hcon
  have W := H.2.2 u n h
  set η := min (κ / 2) (1 / 8) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ κ / 2 := min_le_left _ _
  have hη8 : η ≤ 1 / 8 := min_le_right _ _
  obtain ⟨V, hV, h3⟩ := W.pts hη0 (by linarith) (ψ := ψ) (.of_forall h1)
  obtain ⟨η', hη', hVs⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := copy_small b (half_pos hη')
  obtain ⟨k, k1, k2, k3⟩ := (h3.and ((W.hd.eventually (ball_mem_nhds _ (half_pos hη'))).and (eventually_ge_atTop N))).exists
  refine absurd (h2 k) (not_lt.2 ?_)
  set j := u k with hj
  set v := (𝕋).pre (fun i => j.l (n k + 1 + i)) k with hv
  have hvb : ∀ i ∈ v, (𝕋).period i ≤ b := fun i hi => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi; exact j.tw.bd _
  have hdv : j.d (n k) ∈ (𝕋).copy v := by
    have := j.tw.lv.itin (n k) k
    refine (iff_of_eq ?_).1 this
    rw [hv]; congr 3; funext i; congr 1; omega
  have hvV : ∀ z, (𝕋).comp v z ∈ V := fun z => hVs (by
    have h4 := hN v hvb (by rw [hv, TuningData.pre_length]; exact k3) _ ⟨z, rfl⟩ _ hdv
    rw [mem_ball]
    linarith [dist_triangle ((𝕋).comp v z) (j.d (n k)) (y ω 0), mem_ball.1 k2])
  obtain ⟨p1, p2, -, p4, -⟩ := h1 k
  have e : (𝕋).pre j.l (n k + 1 + k) = (𝕋).pre j.l (n k + 1) ++ v := (𝕋).pre_add _ _ _
  have h4 := copy_far ((𝕋).pre j.l (n k + 1) ++ v) (a := j.x) (ρ := ‖deriv (ψ k) 0‖ / 2) fun y ⟨q, hq, hq0⟩ => by
    rw [(𝕋).comp_append]
    obtain ⟨-, t, t1, -, t2⟩ := k1 _ (hvV y) (.inr (comp_center v hq hq0))
    have h5 := univ_up hκ p1 p2 ((mem_closedBall_zero_iff.1 t1).trans hη2)
    rw [p4, t2] at h5
    rw [dist_eq_norm]
    refine h5.trans ?_
    have := mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 t1).trans hη8) (norm_nonneg (deriv (ψ k) 0))
    linarith
  rw [dsc, e]
  refine diam_le_of_forall_dist_le (norm_nonneg _) ?_
  rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
  have := dist_triangle_right ((𝕋).comp ((𝕋).pre j.l (n k + 1) ++ v) y : ℂ) ((𝕋).comp ((𝕋).pre j.l (n k + 1) ++ v) y') j.x
  rw [Subtype.dist_eq]
  linarith [h4 y, h4 y']

/-- **the deep copies are not too small in the coordinates** -/
theorem chart_low (hs : ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω)) (hω : Bd b ω) {h₁ : Tan D.U} (H : D.At b B δ θ ρ s y ω h₁) {κ : ℝ} (hκ : 0 < κ) (M₀ : ℕ) : ∃ m, ∀ (j : Tr b B δ θ) n, Win ω m j n → ∀ ψ, D.Crd κ ψ j n → ‖deriv ψ 0‖ ≤ (m + 1) * dsc M₀ j n := by
  refine win_ev fun u n h => ?_
  by_contra! hcon
  choose ψ h1 h2 using hcon
  have W := H.2.2 u n h
  obtain ⟨V, hV, h3⟩ := W.pts (by positivity : 0 < κ / 2) (by linarith) (ψ := ψ) (.of_forall h1)
  obtain ⟨η', hη', hVs⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := copy_small b hη'
  -- a point of a deep copy
  set L := max N M₀ with hL
  set v := (𝕋).pre (fun i => ω (1 + i)) L with hv
  have hvb : ∀ i ∈ v, (𝕋).period i ≤ b := fun i hi => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi; exact hω _
  have hit : (𝕋).Itin (y ω 0) fun i => ω (1 + i) := by
    have := (hs ω hω).it 0
    refine (iff_of_eq ?_).1 this
    congr 1
  obtain ⟨y', hy'⟩ := hit L
  obtain ⟨w₀, m₀, b₀, hw₀, hm₀, -⟩ := exists_other y'
  set w := (𝕋).comp v w₀ with hw
  have hwy : w ≠ y ω 0 := fun h => hw₀ ((𝕋).comp_injective v (h.trans hy'.symm))
  have hwI : w ∈ Idx := idx_comp v (.inl (itin_frontier hm₀))
  have hwV : w ∈ V := hVs (hN v hvb (by rw [hv, TuningData.pre_length]; exact le_max_left _ _) _ ⟨w₀, rfl⟩ _ ⟨y', hy'⟩)
  obtain ⟨k₀, hk₀⟩ := h3.exists
  obtain ⟨a, ha, h4⟩ := W.apart (hk₀ w hwV hwI).1 hwy
  obtain ⟨k, k1, k2, k3, k4⟩ := (h3.and (h4.and ((h L).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity : 0 < a / 4))))).exists
  obtain ⟨-, t, t1, t2, t3⟩ := k1 w hwV hwI
  obtain ⟨p1, p2, p3, p4, p5⟩ := h1 k
  have htκ : t ∈ ball (0 : ℂ) κ := closedBall_subset_ball (by linarith) t1
  have h5 := k2 _ (p3 htκ) t2
  have h6 : Tr.x (u k) ∈ (𝕋).copy ((𝕋).pre (u k).l (n k + 1 + M₀)) := tr_mem _ _
  have h7 : (𝕋).comp ((𝕋).pre (u k).l (n k + 1)) w ∈ (𝕋).copy ((𝕋).pre (u k).l (n k + 1 + M₀)) := by
    refine pre_le (n := n k + 1 + L) (by omega) ⟨w₀, ?_⟩
    have e : (𝕋).pre (u k).l (n k + 1 + L) = (𝕋).pre (u k).l (n k + 1) ++ v := by
      rw [(𝕋).pre_add]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.1 hi
      have := k3.2 (1 + i) (by rw [abs_of_nonneg (by positivity)]; omega)
      rw [← this]; congr 1; omega
    rw [e, (𝕋).comp_append, comp_apply]
  have h8 := dist_le_diam_of_mem (copy_bdd _) h7 h6
  have h9 := univ_low p1 p2 htκ
  rw [p5 t htκ] at h5
  rw [t3, p4, ← dist_eq_norm] at h9
  have h10 : a / 4 * ‖deriv (ψ k) 0‖ ≤ dsc M₀ (u k) (n k) := by
    refine le_trans ?_ (h9.trans h8)
    have := mul_le_mul_of_nonneg_right h5 (norm_nonneg (deriv (ψ k) 0))
    linarith
  have h11 := h2 k
  have hd0 : 0 ≤ dsc M₀ (u k) (n k) := diam_nonneg
  have h12 : 0 < ‖deriv (ψ k) 0‖ := lt_of_le_of_lt (by positivity) h11
  rw [div_lt_iff₀ (by positivity)] at k4
  have h13 := mul_le_mul_of_nonneg_right h10 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  nlinarith

/-- the critical orbit of the center -/
lemma ctr_crit {h₁ : Tan D.U} {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ} (W : D.W u n (y ω 0) h₁) : (∀ i, (fn h₁)^[i] 0 ∈ D.U) ∧ ∀ q, ar q (fn h₁) ≠ 0 := by
  have hh := mem_ball_self (x := h₁) W.gr.hρ
  have h1 := W.gr.good _ hh 0 (by rw [norm_zero]; exact W.gr.hr.le)
  have h2 := (Gr.zero W.gr W.gr_y hh).1 W.base.2
  rw [zero_smul, add_zero] at h1
  exact ⟨fun i => (connectedComponentIn_subset _ _ (h2.1 i)).1, ar_ne h1.ql h2 W.fr⟩

/-- **the renormalization is defined near the centers, on a neighborhood of a definite size** -/
theorem ren_dom (K : Tc b B δ θ N ρ) (hs : ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω)) (hω : Bd b ω) {h₁ : Tan D.U} (H : D.At b B δ θ ρ s y ω h₁) {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ} (hu : Cvg ω u n) :
    ∃ η > 0, ∃ m, ∀ ω', Bd b ω' → Ws ω m ω' → ∀ h₂, D.At b B δ θ ρ s y ω' h₂ → ∀ h : Tan D.U, ‖h - h₂‖ < η → ar ((𝕋).period (ω' 1)) (fn h) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) η, ∀ i < (𝕋).period (ω' 1), (fn h)^[i] (z / ar ((𝕋).period (ω' 1)) (fn h)) ∈ D.U := by
  have W := H.2.2 u n hu
  obtain ⟨c1, c2⟩ := ctr_crit W
  obtain ⟨η, hη, h1⟩ := ren_ball W.uo (zero_lt_two.trans_le ((𝕋).two_le_period (ω 1))) c1 (c2 _)
  obtain ⟨m, hm⟩ := ws_ev hω (P := fun _ ω' => Nh ρ (η / 2) (s ω 0) (s ω' 0)) fun ω' a1 a2 => (tow_cv K (fun k => hs _ (a1 k)) (hs ω hω) a2 (half_pos hη)).exists
  refine ⟨η / 2, half_pos hη, max m 1, fun ω' hb hw h₂ H₂ h hh => ?_⟩
  rw [hw 1 (by simp)]
  have h3 : ‖h₂ - h₁‖ ≤ η / 2 := tan_dist_le (half_pos hη).le fun z hz => by
    rw [H.1 z hz, H₂.1 z hz]; exact (hm ω' hb (hw.mono (le_max_left _ _))).2.2 z (cthickening_mono (by linarith [K.hρ]) _ (H.2.1 hz))
  have h4 := h1 h (by
    have e : h - h₁ = (h - h₂) + (h₂ - h₁) := by abel
    rw [e]; linarith [norm_add_le (h - h₂) (h₂ - h₁)])
  exact ⟨h4.1, fun z hz => h4.2 z (ball_subset_ball (by linarith) hz)⟩

end

/-! ## 6. The atlas -/

/-- a slice for `ω` with constants: `κ` the radius of the coordinates, `A` a bound for the radii of the slice, `η` the size of the domain of the renormalization, `M₀` the depth of the copies whose size is compared with the coordinates, `m` the window -/
structure Dat.Pre (D : Dat) (b : ℕ) (B δ θ ρ : ℝ) (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M) (ω : ℤ → (𝕋).P) (h₁ : Tan D.U) (κ A η : ℝ) (M₀ m : ℕ) : Prop where
  at' : D.At b B δ θ ρ s y ω h₁
  chart : ∀ (j : Tr b B δ θ) n, Win ω m j n → ∃ ψ, D.Crd κ ψ j n ∧ dsc M₀ j n ≤ ‖deriv ψ 0‖
  dom : ∀ h : Tan D.U, ‖h - h₁‖ < η → ar ((𝕋).period (ω 1)) (fn h) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) η, ∀ i < (𝕋).period (ω 1), (fn h)^[i] (z / ar ((𝕋).period (ω 1)) (fn h)) ∈ D.U
  sub : ball (0 : ℂ) η ⊆ D.U
  hρ : D.ρ₀ ≤ A
  hr : D.r₁ ≤ A * D.ρ₀
  hρ' : 1 ≤ A * D.ρ₀
  he : ‖D.e‖ ≤ A
  /-- the maps of the slice have a definite modulus -/
  mod : ∀ h ∈ ball h₁ D.ρ₀, ∃ X Y, QL (fn h) X Y ∧ X ⊆ D.U ∧ Kf (fn h) X = Kf (fn h) (cs (fn h) D.U D.Q) ∧ Mx.ModGe X Y A⁻¹

/-- moreover the derivatives of the coordinates are at most `A` times the size of the copies -/
structure Dat.Good (D : Dat) (b : ℕ) (B δ θ ρ : ℝ) (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M) (ω : ℤ → (𝕋).P) (h₁ : Tan D.U) (κ A η : ℝ) (M₀ m : ℕ) : Prop extends D.Pre b B δ θ ρ s y ω h₁ κ A η M₀ m where
  low : ∀ (j : Tr b B δ θ) n, Win ω m j n → ∀ ψ, D.Crd κ ψ j n → ‖deriv ψ 0‖ ≤ A * dsc M₀ j n

lemma Dat.Pre.mono {D : Dat} {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} {ω : ℤ → (𝕋).P} {h₁ : Tan D.U} {κ A η κ' A' η' : ℝ} {M₀ m M₀' m' : ℕ} (H : D.Pre b B δ θ ρ s y ω h₁ κ A η M₀ m) (h0 : 0 < D.ρ₀) (h1 : κ' ≤ κ) (h2 : A ≤ A') (h3 : η' ≤ η) (h4 : M₀ ≤ M₀') (h5 : m ≤ m') :
    D.Pre b B δ θ ρ s y ω h₁ κ' A' η' M₀' m' where
  at' := H.at'
  chart j n hj := by
    obtain ⟨ψ, a1, a2⟩ := H.chart j n (hj.mono h5)
    exact ⟨ψ, a1.mono h1, (dsc_anti h4 j n).trans a2⟩
  dom h hh := (H.dom h (hh.trans_le h3)).imp_right fun a z hz => a z (ball_subset_ball h3 hz)
  sub := (ball_subset_ball h3).trans H.sub
  hρ := H.hρ.trans h2
  hr := H.hr.trans (mul_le_mul_of_nonneg_right h2 h0.le)
  hρ' := H.hρ'.trans (mul_le_mul_of_nonneg_right h2 h0.le)
  he := H.he.trans h2
  mod h hh := by
    obtain ⟨X, Y, a1, a2, a3, a4⟩ := H.mod h hh
    have hA : 0 < A := pos_of_mul_pos_left (one_pos.trans_le H.hρ') h0.le
    exact ⟨X, Y, a1, a2, a3, a4.mono (inv_anti₀ hA h2)⟩

/-- **a modulus for all maps of a slice** -/
lemma Wi.mod {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}
    (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃) : ∃ μ > 0, ∀ h : Tan U, Good U Q T h → ∃ X Y, QL (fn h) X Y ∧ X ⊆ U ∧ Kf (fn h) X = Kf (fn h) (cs (fn h) U Q) ∧ Mx.ModGe X Y μ := by
  have hQb : Bornology.IsBounded Q := W.uc.isBounded.subset (W.qu.trans subset_closure)
  have h1 := (Graph.good' W.gr (mem_ball_self W.gr.hρ)).ql
  obtain ⟨⟨ψ, φ, -, h2, -⟩, -⟩ := h1
  obtain ⟨μ, hμ, h3⟩ := modGE_disk h2 hQb W.tc W.tq
  refine ⟨μ / 2, half_pos hμ, fun h G => ?_⟩
  obtain ⟨X, Y, a1, a2, a3, a4⟩ := Mx.jql_mod G.ql hQb hμ (h3.anti G.sub)
  exact ⟨X, Y, a1.ql, a1.ql.subset.trans (a4.trans W.qu), a2, a3⟩

/-- for each sequence there are parameters whose levels converge to it -/
lemma exists_can (hT : ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∃ (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d) {ω : ℤ → (𝕋).P} (hω : Bd b ω) :
    ∃ u : ℕ → Tr b B δ θ, ∀ k i, (u k).l i = ω (i - k) := by
  choose x hx _ using fun k : ℕ => Mx.exists_feig (fun j : ℕ => ω (j - k)) fun j => hω _
  choose S d T using fun k => hT (x k) _ (hx k) fun j => hω _
  exact ⟨fun k => ⟨x k, _, S k, d k, T k⟩, fun k i => rfl⟩

lemma can_cvg {ω : ℤ → (𝕋).P} {u : ℕ → Tr b B δ θ} (h : ∀ k i, (u k).l i = ω (i - k)) : Cvg ω u fun k => k := fun m => by
  filter_upwards [eventually_ge_atTop m] with k hk
  refine ⟨hk, fun i hi => ?_⟩
  rw [h]; congr 1
  have := (abs_le.1 hi).1
  omega

/-- **a choice in a finite cover that sees finitely many letters only** -/
lemma cover_loc (m : {ω // Bd b ω} → ℕ) : ∃ (Ω : Finset {ω // Bd b ω}) (g : (ℤ → (𝕋).P) → Option {ω // Bd b ω}), (∀ ω ω', Ws ω (Ω.sup m) ω' → g ω' = g ω) ∧ ∀ ω, Bd b ω → ∃ ω₀ ∈ Ω, g ω = some ω₀ ∧ Ws ω₀.1 (m ω₀) ω := by
  classical
  obtain ⟨Ω, hΩ⟩ := cover m
  set c : Finset {ω // Bd b ω} → Option {ω // Bd b ω} := fun S => if h : S.Nonempty then some h.choose else none with hc
  refine ⟨Ω, fun ω => c (Ω.filter fun ω₀ => Ws ω₀.1 (m ω₀) ω), fun ω ω' h => ?_, fun ω hω => ?_⟩
  · refine congrArg c (Finset.filter_congr fun ω₀ h₀ => ?_)
    have h1 : Ws ω (m ω₀) ω' := h.mono (Finset.le_sup h₀)
    exact ⟨fun h2 i hi => (h1 i hi).symm.trans (h2 i hi), fun h2 i hi => (h1 i hi).trans (h2 i hi)⟩
  · obtain ⟨ω₀, h1, h2⟩ := hΩ ω hω
    have hne : (Ω.filter fun ω₀ => Ws ω₀.1 (m ω₀) ω).Nonempty := ⟨ω₀, Finset.mem_filter.2 ⟨h1, h2⟩⟩
    have h3 := Finset.mem_filter.1 hne.choose_spec
    exact ⟨_, h3.1, dite_eq_left hne, h3.2⟩

theorem exists_atlas (K : Tc b B δ θ N ρ) (hT : ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∃ (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d)
    {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} (hs : ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω)) :
    ∃ (κ A η : ℝ) (M₀ m w : ℕ) (D : (ℤ → (𝕋).P) → Dat), 0 < κ ∧ 0 < A ∧ 0 < η ∧ (∀ ω ω', Ws ω w ω' → D ω' = D ω) ∧ ∀ ω, Bd b ω → ∃ h₁ : Tan (D ω).U, (D ω).Good b B δ θ ρ s y ω h₁ κ A η M₀ m := by
  -- the first cover: slices, coordinates, domains
  have step1 : ∀ ω : {ω // Bd b ω}, ∃ (D : Dat) (κ A η : ℝ) (m : ℕ), 0 < κ ∧ 0 < η ∧ 0 < D.ρ₀ ∧ ∀ ω', Bd b ω' → Ws ω.1 m ω' → ∃ h₁, D.Pre b B δ θ ρ s y ω' h₁ κ A η m m := fun ⟨ω, hω⟩ => by
    obtain ⟨D, hD⟩ := exists_dat K hs hω
    obtain ⟨h₀, H⟩ := hD ω hω (ws_self _ _)
    obtain ⟨u, hu⟩ := exists_can hT hω
    have W := H.2.2 u _ (can_cvg hu)
    obtain ⟨κ, hκ, m₁, h1⟩ := chart_ex H
    obtain ⟨m₂, h2⟩ := chart_up H hκ
    obtain ⟨η, hη, m₃, h3⟩ := ren_dom K hs hω H (can_cvg hu)
    obtain ⟨η', hη', h4⟩ := Metric.isOpen_iff.1 W.uo 0 W.z0
    have hρ₀ : 0 < D.ρ₀ := W.gr.hρ
    have hr₁ : 0 < D.r₁ := W.gr.hr
    obtain ⟨μ, hμ, hmod⟩ := W.mod
    have q : D.m ≤ D.m + m₁ + m₂ + m₃ ∧ m₁ ≤ D.m + m₁ + m₂ + m₃ ∧ m₂ ≤ D.m + m₁ + m₂ + m₃ ∧ m₃ ≤ D.m + m₁ + m₂ + m₃ := by omega
    set A := D.ρ₀ + D.r₁ / D.ρ₀ + 1 / D.ρ₀ + ‖D.e‖ + μ⁻¹ with hA
    have hμ' : 0 < μ⁻¹ := inv_pos.2 hμ
    have p1 : 0 < D.r₁ / D.ρ₀ := by positivity
    have p2 : 0 < 1 / D.ρ₀ := by positivity
    have p3 := norm_nonneg D.e
    refine ⟨D, κ, A, min η η', D.m + m₁ + m₂ + m₃, hκ, lt_min hη hη', hρ₀, fun ω' hb hw => ?_⟩
    obtain ⟨h₁, H₁⟩ := hD ω' hb (hw.mono q.1)
    refine ⟨h₁, H₁, fun j n hj => ?_, fun h hh => ?_, (ball_subset_ball (min_le_right _ _)).trans h4, by linarith, ?_, ?_, by linarith, fun h hh => ?_⟩
    · have hj' := hj.trans hw
      obtain ⟨ψ, hψ⟩ := h1 j n (hj'.mono q.2.1)
      exact ⟨ψ, hψ, (dsc_anti q.2.2.1 j n).trans (h2 j n (hj'.mono q.2.2.1) ψ hψ)⟩
    · obtain ⟨a1, a2⟩ := h3 ω' hb (hw.mono q.2.2.2) h₁ H₁ h (hh.trans_le (min_le_left _ _))
      exact ⟨a1, fun z hz => a2 z (ball_subset_ball (min_le_left _ _) hz)⟩
    · rw [← div_le_iff₀ hρ₀]; linarith
    · rw [← div_le_iff₀ hρ₀]; linarith
    · obtain ⟨u', hu'⟩ := exists_can hT hb
      obtain ⟨X, Y, c1, c2, c3, c4⟩ := hmod h (Graph.good' (H₁.2.2 u' _ (can_cvg hu')).gr hh)
      exact ⟨X, Y, c1, c2, c3, c4.mono (inv_le_of_inv_le₀ hμ (by linarith))⟩
  choose D κ A η m a1 a2 a3 a4 using step1
  obtain ⟨Ω, hΩ⟩ := cover m
  obtain ⟨κ₀, hκ₀, b1⟩ := fin_low Ω κ a1
  obtain ⟨η₀, hη₀, b2⟩ := fin_low Ω η a2
  obtain ⟨A₀, hA₀, b3⟩ := fin_up Ω A
  set m₀ := Ω.sup m with hm₀
  have b4 : ∀ i ∈ Ω, m i ≤ m₀ := fun i hi => Finset.le_sup hi
  -- the second cover: the lower bound for the sizes
  have step2 : ∀ ω : {ω // Bd b ω}, ∃ (D : Dat) (m : ℕ), 0 < D.ρ₀ ∧ m₀ ≤ m ∧ ∀ ω', Bd b ω' → Ws ω.1 m ω' → ∃ h₁, D.Pre b B δ θ ρ s y ω' h₁ κ₀ A₀ η₀ m₀ m₀ ∧ ∀ (j : Tr b B δ θ) n, Win ω' m j n → ∀ ψ, D.Crd κ₀ ψ j n → ‖deriv ψ 0‖ ≤ (m + 1) * dsc m₀ j n := fun ⟨ω, hω⟩ => by
    obtain ⟨i, hi, hw⟩ := hΩ ω hω
    obtain ⟨h₁, H₁⟩ := a4 i ω hω hw
    obtain ⟨m₁, h1⟩ := chart_low hs hω H₁.at' hκ₀ m₀
    refine ⟨D i, max m₀ m₁, a3 i, le_max_left _ _, fun ω' hb hw' => ?_⟩
    obtain ⟨h₂, H₂⟩ := a4 i ω' hb fun k hk => (hw'.mono ((b4 i hi).trans (le_max_left _ _)) k hk).trans (hw k hk)
    refine ⟨h₂, H₂.mono (a3 i) (b1 i hi) (b3 i hi) (b2 i hi) (b4 i hi) (b4 i hi), fun j n hj ψ hψ => ?_⟩
    refine (h1 j n ((hj.trans hw').mono (le_max_right _ _)) ψ hψ).trans (mul_le_mul_of_nonneg_right ?_ diam_nonneg)
    have : (m₁ : ℝ) ≤ (max m₀ m₁ : ℕ) := by exact_mod_cast le_max_right _ _
    linarith
  choose D' m' c1 c2 c3 using step2
  obtain ⟨Ω', g, hg, hΩ'⟩ := cover_loc m'
  set m₁ := Ω'.sup m' with hm₁
  refine ⟨κ₀, max A₀ (m₁ + 1), η₀, m₀, max m₀ m₁, m₁, fun ω => (g ω).elim ⟨0, 0, 0, 0, 0, 0, ∅, ∅, ∅, 0, 0, 0, fun _ _ => 0, 0, 0⟩ D', hκ₀, lt_max_of_lt_left hA₀, hη₀, fun ω ω' h => by simp only [hg ω ω' h], fun ω hω => ?_⟩
  obtain ⟨i, hi, hgi, hw⟩ := hΩ' ω hω
  suffices key : ∀ D₁, D₁ = D' i → ∃ h₁ : Tan D₁.U, D₁.Good b B δ θ ρ s y ω h₁ κ₀ (max A₀ (m₁ + 1)) η₀ m₀ (max m₀ m₁) from key _ (by simp only [hgi, Option.elim_some])
  rintro _ rfl
  have hmi : m' i ≤ m₁ := Finset.le_sup hi
  obtain ⟨h₁, H₁, H₂⟩ := c3 i ω hω hw
  refine ⟨h₁, H₁.mono (c1 i) le_rfl (le_max_left _ _) le_rfl le_rfl (le_max_left _ _), fun j n hj ψ hψ => ?_⟩
  refine (H₂ j n (hj.mono (hmi.trans (le_max_right _ _))) ψ hψ).trans (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) diam_nonneg)
  have : (m' i : ℝ) ≤ (m₁ : ℕ) := by exact_mod_cast hmi
  linarith

end MLC.Ar

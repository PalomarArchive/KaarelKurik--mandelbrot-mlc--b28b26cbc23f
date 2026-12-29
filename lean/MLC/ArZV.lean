module

public import MLC.ArZU
public import MLC.ArZL

@[expose] public section

/-! # The height of a level as a coordinate of the parameter plane

* `om_param`: the class of the level `n` determines the parameter in `Om n`;
* `Wi.zero`: the zeros of the height over a class are the parameters with this class;
* `Wi.proper`: small height forces closeness at all levels;
* **`Wi.section`: one `κ` such that for all large `k` the height of the level `n k` has a univalent inverse on `ball 0 κ`, with values in `Om (n k)`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u u' : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

/-- **the class of the level `n` determines the parameter** -/
theorem om_param (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) {j : J} (n : ℕ) {c : ℂ} (hc : c ∈ On l S r ε x τ j n) : ∀ {w : M}, Cls w (Ret (lp (l j) n) c) (Stay (G (S j n)) (src (S j n)) r) → c = ((𝕋).comp ((𝕋).pre (l j) (n + 1)) w : M) := by
  induction n with
  | zero =>
    intro w hw
    have hB := (K.tw j).bs
    rw [lp_zero] at hw
    have h1 := (K.base _ _ _ _ hB c (ball_subset_closedBall hc.1)).2 w hw
    have h2 : (𝕋).pre (l j) (0 + 1) = [l j 0] := by simp [TuningData.pre]
    rw [h2]; exact h1
  | succ n ih =>
    intro w hw
    have hA := (hc.2 n (Nat.le_succ _)).1
    have hA' := (hc.2 (n + 1) le_rfl).1
    have h1 : Rn b B δ θ r ε (l j (n + 1)) (S j n) (S j (n + 1)) (d j n) (d j (n + 1)) (Ret (lp (l j) n) c) (Ret (lp (l j) (n + 1)) c) :=
      ⟨⟨_, (K.tw j).pr n⟩, Om.nr hc (Nat.le_succ _), Om.nr hc le_rfl, Om.nrm hc (Nat.le_succ _), Om.nrm hc le_rfl, fun z _ => congrFun (ret_ren hA hA').2 z⟩
    have h2 := ih (om_mono (Nat.le_succ _) hc) (h1.dyn K.hθ K.cn hw)
    have h3 : (𝕋).pre (l j) (n + 1 + 1) = (𝕋).pre (l j) (n + 1) ++ [l j (n + 1)] := by simp [TuningData.pre, List.range_succ]
    rw [h3, (𝕋).comp_append]
    exact h2

lemma Gr.inj {w w' : M} (Γ : Graph y₀ Q T h₀ e ρ₀ r₁ Λ) (hw : w ∈ Gr Q h₀ e ρ₀ r₁ Λ) (hw' : w' ∈ Gr Q h₀ e ρ₀ r₁ Λ) {h : Tan U} (hh : h ∈ ball h₀ ρ₀) (he : Λ w h = Λ w' h) : w = w' :=
  Ly.cls_inj (Γ.good h hh _ (hw.2 h hh).1.le).ql (((hw.2 h hh).2 _ (hw.2 h hh).1.le).2 rfl) (((hw'.2 h hh).2 (Λ w h) (hw.2 h hh).1.le).2 he)

lemma Gr.zero {w : M} (Γ : Graph y₀ Q T h₀ e ρ₀ r₁ Λ) (hw : w ∈ Gr Q h₀ e ρ₀ r₁ Λ) {h : Tan U} (hh : h ∈ ball h₀ ρ₀) : Λ w h = 0 ↔ Cls w (fn h) (cs (fn h) U Q) := by
  have := (hw.2 h hh).2 0 (by simpa using Γ.hr.le)
  rw [zero_smul, add_zero] at this; rw [this, eq_comm]

lemma Graph.good' (Γ : Graph y₀ Q T h₀ e ρ₀ r₁ Λ) {h : Tan U} (hh : h ∈ ball h₀ ρ₀) : Good U Q T h := by
  simpa using Γ.good h hh 0 (by simpa using Γ.hr.le)

section
variable (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

lemma Wi.gr_y : y₀ ∈ Gr Q h₀ e ρ₀ r₁ Λ := W.gr.graph.self_of_nhdsWithin (.inl W.fr)

lemma Wi.d_fr (j : J) (L : ℕ) : (d j L : ℂ) ∈ frontier M := itin_frontier ((W.K.tw _).lv.itin L)

lemma Wi.gr_d : ∀ᶠ k in atTop, d (u k) (n k) ∈ Gr Q h₀ e ρ₀ r₁ Λ :=
  (tendsto_nhdsWithin_iff.2 ⟨W.hd, .of_forall fun k => .inl (W.d_fr _ _)⟩ : Tendsto (fun k => d (u k) (n k)) atTop (𝓝[Idx] y₀)).eventually W.gr.graph

/-- the graph property is inherited by the classes of `Idx` near a class -/
lemma Wi.gr_nhds : ∀ᶠ k in atTop, ∀ᶠ w in 𝓝[Idx] (d (u k) (n k)), w ∈ Gr Q h₀ e ρ₀ r₁ Λ := by
  obtain ⟨V, h1, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 W.gr.graph
  obtain ⟨V', h3, h4, h5⟩ := _root_.mem_nhds_iff.1 h1
  filter_upwards [W.hd.eventually (h4.mem_nhds h5)] with k hk
  filter_upwards [mem_nhdsWithin_of_mem_nhds (h4.mem_nhds hk), self_mem_nhdsWithin] with w k1 k2 using h2 ⟨h3 k1, k2⟩

lemma Wi.near' : ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), hR (lp (l (u k)) (n k)) U c ∈ ball h₀ ρ₀ :=
  W.near.mono fun _ hk c hc => closedBall_subset_ball (by have := W.gr.hρ; linarith) (hk c hc)

/-- **the zeros of the heights** -/
theorem Wi.zero : ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), ∀ w ∈ Gr Q h₀ e ρ₀ r₁ Λ, Λ w (hR (lp (l (u k)) (n k)) U c) = 0 ↔ Cls w (Ret (lp (l (u k)) (n k)) c) (Stay (G (S (u k) (n k))) (src (S (u k) (n k))) r) := by
  filter_upwards [W.near', W.sub, W.hte] with k k1 k2 k3 c hc w hw
  rw [Gr.zero W.gr hw (k1 c hc)]
  exact cls_slice W.uo (fun z hz => W.fnR (hc.2 _ le_rfl).1 hz) W.tq (Graph.good' W.gr (k1 c hc)) k2 ((W.dp _ ((W.K.tw _).lv.box _) _ ((W.K.tw _).lv.cls _) _ (Om.nr hc le_rfl) (Om.nrm hc le_rfl)).trans k3) W.qu w

lemma Wi.diff : ∀ᶠ k in atTop, ∀ w ∈ Gr Q h₀ e ρ₀ r₁ Λ, DifferentiableOn ℂ (fun c => Λ w (hR (lp (l (u k)) (n k)) U c)) (On l S r ε x τ (u k) (n k)) := by
  filter_upwards [W.near'] with k hk w hw c hc
  exact ((hw.1 _ (hk c hc)).differentiableAt.comp c (hR_diff _ U (hc.2 _ le_rfl).1)).differentiableWithinAt

/-- **small height forces closeness at all levels** -/
theorem Wi.proper : ∃ κ > 0, ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), ‖Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ ≤ κ → ∀ L ≤ n k, Nr r (ε / 2) (S (u k) L) (Ret (lp (l (u k)) L) c) := by
  have K := W.K
  by_contra! hcon
  have h1 : ∀ j : ℕ, ∃ k ≥ j, ∃ c ∈ On l S r ε x τ (u k) (n k), ‖Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)‖ ≤ 1 / ((j : ℝ) + 1) ∧ ¬ ∀ L ≤ n k, Nr r (ε / 2) (S (u k) L) (Ret (lp (l (u k)) L) c) := fun j => by
    have := hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨k, k1, c, c1, c2, L, c3, c4⟩ := (frequently_atTop.1 this) j
    exact ⟨k, k1, c, c1, c2, fun h => c4 (h L c3)⟩
  choose κ hκ c hc hs hne using h1
  have hκt : Tendsto κ atTop atTop := tendsto_atTop_mono hκ tendsto_id
  have ht : ∀ (φ : ℕ → ℕ) σ' y ι ρ, StrictMono φ → Ld B δ θ r ε l S d (fun j => u (κ (φ j))) (fun j => n (κ (φ j))) (fun j => c (φ j)) σ' y ι ρ → Cls y ρ (Stay (G σ') (src σ') r) := fun φ σ' y ι ρ hφ H => by
    have hφt := hκt.comp hφ.tendsto_atTop
    obtain ⟨rfl, hus, m, m1, m2, m3⟩ := W.lims hφt (fun j => hc (φ j)) H
    have hmb : m ∈ ball h₀ ρ₀ := closedBall_subset_ball (by have := W.gr.hρ; linarith) m1
    have h2 := Graph.jc W.gr W.uo W.qu W.tc W.tq (W.hd.comp hφt) (hφt.eventually W.gr_d) W.gr_y m3 hmb
    have h3 : Tendsto (fun j => Λ (d (u (κ (φ j))) (n (κ (φ j)))) (hR (lp (l (u (κ (φ j)))) (n (κ (φ j)))) U (c (φ j)))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => hs (φ j)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    have h4 := (Gr.zero W.gr W.gr_y hmb).1 (tendsto_nhds_unique h2 h3)
    exact (cls_slice W.uo m2 W.tq (Graph.good' W.gr hmb) hus ((W.dp _ H.mem _ H.cls _ H.nr H.nrm).trans (W.stay_lim hφt H.mem H.hS)) W.qu _).1 h4
  obtain ⟨j, hj⟩ := (om_half K (n := fun j => n (κ j)) (c := c) (W.top.comp hκt) hc ht (half_pos K.cn.pos)).exists
  exact hne j hj

/-- the parameters in `Om (n k)` are near `x` -/
lemma Wi.close {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, On l S r ε x τ (u k) (n k) ⊆ ball (x (u k) : ℂ) η := by
  by_contra hcon
  obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose c hc hcη using fun k => not_subset.1 (hne k)
  have h1 := (om_lim W.K (u := fun k => u (φ k)) (n := fun k => n (φ k)) (W.top.comp hφ.tendsto_atTop) hc).norm
  rw [norm_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually (gt_mem_nhds hη)).exists
  exact hcη k (by rwa [mem_ball, dist_eq_norm])

/-- the parameters that are `ε / 2`-near at all levels, near `x`: limits are in `Om` -/
lemma Wi.closed {j : J} {k : ℕ} {c : ℕ → ℂ} {c₀ : ℂ} (hl : Tendsto c atTop (𝓝 c₀)) (h0 : c₀ ∈ ball (x j : ℂ) τ) (hc : ∀ i, ∀ L ≤ k, Nr r (ε / 2) (S j L) (Ret (lp (l j) L) (c i))) : c₀ ∈ On l S r ε x τ j k := by
  have K := W.K
  have hnr : ∀ L ≤ k, A (lp (l j) L) c₀ ≠ 0 → Nr r (ε / 2) (S j L) (Ret (lp (l j) L) c₀) := fun L hL hA => ⟨(Ret_diff _ _).differentiableOn, fun z hz => by
    have h2 : Tendsto (fun i => Ret (lp (l j) L) (c i) z - G (S j L) z) atTop (𝓝 (Ret (lp (l j) L) c₀ z - G (S j L) z)) := (ret_lim hA hl z).sub_const _
    exact le_of_tendsto h2.norm (.of_forall fun i => (hc i L hL).near z hz)⟩
  have hε := K.cn.pos
  have hA : ∀ L ≤ k, A (lp (l j) L) c₀ ≠ 0 := fun L => by
    induction L with
    | zero => exact fun _ => by rw [lp_zero]; exact (K.base _ _ _ _ (K.tw j).bs c₀ (ball_subset_closedBall h0)).1
    | succ L ih =>
      intro hL
      have h1 := ih (by omega)
      rw [lp_succ, A_mul (lp_pos (l j) L) (one_le_two.trans ((𝕋).two_le_period _)) h1]
      exact mul_ne_zero h1 (K.cn.near _ _ _ _ _ _ ((K.tw j).pr L) _ ((hnr L (by omega) h1).le le_rfl (by linarith))).1
  exact ⟨h0, fun L hL => ⟨hA L hL, ε / 2, by linarith, hnr L hL (hA L hL)⟩⟩

/-- the class of the tower itself -/
lemma Wi.cls_self (j : J) (L : ℕ) : Cls (d j L) (Ret (lp (l j) L) (x j)) (Stay (G (S j L)) (src (S j L)) r) := by
  have K := W.K
  have hq := ql_G K.hθ ((K.tw j).lv.box L)
  have e1 : EqOn (G (S j L)) (Ret (lp (l j) L) (x j)) (src (S j L)) := (K.tw j).lv.eq L
  have e2 : EqOn (G (S j L)) (Ret (lp (l j) L) (x j)) (Stay (G (S j L)) (src (S j L)) r) := fun z hz => e1 (hz 0 (Nat.zero_le _))
  refine ((K.tw j).lv.cls L).transfer ?_ hq.isOpen Kf_subset e1
  rw [← Kf_congr e2, kf_stay_eq]

/-- the zero of the height is simple -/
lemma Wi.simple : ∀ᶠ k in atTop, deriv (fun c => Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)) (x (u k)) ≠ 0 := by
  have K := W.K
  filter_upwards [W.near', W.zero, W.diff, W.gr_d, W.gr_nhds] with k k1 k2 k3 k4 k5
  have hxO : (x (u k) : ℂ) ∈ On l S r ε x τ (u k) (n k) := om_self (K.tw (u k)) K.cn.pos K.hτ
  have hO : IsOpen (On l S r ε x τ (u k) (n k)) := om_open K.hθ (K.tw _).lv.box
  obtain ⟨t, ht, hts⟩ := Metric.isOpen_iff.1 hO _ hxO
  have hsh : ∀ s ∈ ball (0 : ℂ) t, (x (u k) : ℂ) + s ∈ On l S r ε x τ (u k) (n k) := fun s hs => hts (by simpa [mem_ball, dist_eq_norm] using hs)
  have hdf : ∀ w ∈ Gr Q h₀ e ρ₀ r₁ Λ, DifferentiableOn ℂ (fun s => Λ w (hR (lp (l (u k)) (n k)) U (x (u k) + s))) (ball 0 t) := fun w hw =>
    (k3 w hw).comp (by fun_prop) hsh
  have hcx := W.cls_self (u k) (n k)
  have hz0 : Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U (x (u k) + 0)) = 0 := by rw [add_zero]; exact (k2 _ hxO _ k4).2 hcx
  have hinj : ∀ w ∈ Gr Q h₀ e ρ₀ r₁ Λ, ∀ s ∈ ball (0 : ℂ) t, ∀ s' ∈ ball (0 : ℂ) t, Λ w (hR (lp (l (u k)) (n k)) U (x (u k) + s)) = 0 → Λ w (hR (lp (l (u k)) (n k)) U (x (u k) + s')) = 0 → s = s' := fun w hw s hs s' hs' h1 h2 =>
    add_left_cancel ((om_param K _ (hsh s hs) ((k2 _ (hsh s hs) w hw).1 h1)).trans (om_param K _ (hsh s' hs') ((k2 _ (hsh s' hs') w hw).1 h2)).symm)
  obtain ⟨w, w1, w2⟩ := exists_idx (W.d_fr (u k) (n k))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (w1.eventually k5)
  have w3 : Tendsto (fun j => w (j + N)) atTop (𝓝 (d (u k) (n k))) := (tendsto_nhds_of_tendsto_nhdsWithin w1).comp (tendsto_add_atTop_nat N)
  have hwG : ∀ j, w (j + N) ∈ Gr Q h₀ e ρ₀ r₁ Λ := fun j => hN _ (Nat.le_add_left _ _)
  have hlu : TendstoLocallyUniformlyOn (fun j s => Λ (w (j + N)) (hR (lp (l (u k)) (n k)) U (x (u k) + s))) (fun s => Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U (x (u k) + s))) atTop (ball 0 t) :=
    unif_of_pt (C := r₁) (.of_forall fun j => ⟨hdf _ (hwG j), fun s hs => ((hwG j).2 _ (k1 _ (hsh s hs))).1.le⟩) (hdf _ k4) fun s hs => Graph.jc W.gr W.uo W.qu W.tc W.tq w3 (.of_forall hwG) k4 tendsto_const_nhds (k1 _ (hsh s hs))
  have h1 := simple_of_disj ht (fun j => hdf _ (hwG j)) (hdf _ k4) hlu hz0 (fun s hs h => hinj _ k4 s hs 0 (mem_ball_self ht) h hz0) (fun j => hinj _ (hwG j)) fun j s hs h => w2 (j + N) (Gr.inj W.gr (hwG j) k4 (k1 _ (hsh s hs)) h)
  rw [deriv_comp_const_add (f := fun c => Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U c)), add_zero] at h1
  exact h1

/-- **a univalent coordinate**, on one disk for all large `k` -/
theorem Wi.section : ∃ κ > 0, ∀ᶠ k in atTop, ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 κ) ∧ InjOn ψ (ball 0 κ) ∧ MapsTo ψ (ball 0 κ) (On l S r ε x τ (u k) (n k)) ∧ ψ 0 = x (u k) ∧
    ∀ t ∈ ball (0 : ℂ) κ, Λ (d (u k) (n k)) (hR (lp (l (u k)) (n k)) U (ψ t)) = t := by
  have K := W.K
  obtain ⟨κ, hκ, h1⟩ := W.proper
  refine ⟨κ, hκ, ?_⟩
  filter_upwards [h1, W.zero, W.diff, W.gr_d, W.simple, W.close (half_pos K.hτ)] with k k1 k2 k3 k4 k5 k6
  have hxO : (x (u k) : ℂ) ∈ On l S r ε x τ (u k) (n k) := om_self (K.tw (u k)) K.cn.pos K.hτ
  have hO : IsOpen (On l S r ε x τ (u k) (n k)) := om_open K.hθ (K.tw _).lv.box
  have hcx := W.cls_self (u k) (n k)
  refine exists_section hκ hO (k3 _ k4) (fun t ht => ?_) hxO ((k2 _ hxO _ k4).2 hcx) k5 fun c hc h0 => (om_param K _ hc ((k2 _ hc _ k4).1 h0)).trans (om_param K _ hxO hcx).symm
  refine Metric.isCompact_of_isClosed_isBounded (IsSeqClosed.isClosed fun c c₀ hc hl => ?_) (isBounded_ball.subset (inter_subset_left.trans k6))
  have h2 : c₀ ∈ On l S r ε x τ (u k) (n k) := W.closed hl
    (closedBall_subset_ball (half_lt_self K.hτ) (isClosed_closedBall.mem_of_tendsto hl (.of_forall fun j => ball_subset_closedBall (k6 (hc j).1)))) fun j => k1 _ (hc j).1 ((hc j).2.trans ht.le)
  have h3 := ((k3 _ k4).continuousOn.continuousAt (hO.mem_nhds h2)).tendsto.comp hl
  exact ⟨h2, le_of_tendsto h3.norm (.of_forall fun j => (hc j).2)⟩

end

end MLC.Ar

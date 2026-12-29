module

public import MLC.ArZQ
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic

@[expose] public section

/-! # Limits of near maps; the parameter region

* `nrm_cv`: limits of normalized maps are normalized; `nr_mont`: Montel's theorem for near maps; `diag`: diagonal sequences;
* `lp l L`: the period of the level `L`; `Om`: the parameters `c'` near `c` such that the maps of the levels `≤ n` are `ε`-near the maps of `c`; `om_open`, `om_self`, `om_ren`;
* `base_near`: the class of level 0 determines the parameter. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ}

/-! ## 1. Limits -/

lemma nrm_cv {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {W : Set ℂ} (C : Cv F g W) (h0 : 0 ∈ W) (hn : ∀ᶠ k in atTop, Nrm (F k)) : Nrm g := by
  obtain ⟨r, hr, hrW, hd⟩ := C.ev 0 h0
  have hr2 : 0 < r / 2 := by positivity
  have hcb : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hun := C.unif (isCompact_closedBall (0 : ℂ) (r / 2)) (hcb.trans hrW)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_bound_of_continuousOn (C.hol.continuousOn.mono (hcb.trans hrW))
  set M' : ℝ := 2 * (M + 1) + (r / 2) ^ 2 with hM'
  have key : ∀ᶠ k in atTop, ∀ z ∈ ball (0 : ℂ) (r / 2), ‖F k z - F k 0 - z ^ 2‖ ≤ M' * (‖z‖ / (r / 2)) ^ 3 := by
    filter_upwards [hd, hn, Metric.tendstoUniformlyOn_iff.1 hun 1 one_pos] with k k1 k2 k3 z hz
    have hb : ∀ w ∈ closedBall (0 : ℂ) (r / 2), ‖F k w‖ ≤ M + 1 := fun w hw => by
      have h1 := k3 w hw
      rw [dist_comm, dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (F k w) (g w)
      linarith [hM w hw]
    set h : ℂ → ℂ := fun w => F k w - F k 0 - w ^ 2 with hh
    have e0 : h 0 = 0 := by simp [hh]
    have h1 : DifferentiableOn ℂ h (ball 0 (r / 2)) := ((k1.mono (ball_subset_ball (by linarith))).sub_const _).sub (by fun_prop)
    have h2 : MapsTo h (ball 0 (r / 2)) (closedBall (h 0) M') := fun w hw => by
      rw [e0, mem_closedBall_zero_iff]
      have h3 : ‖w ^ 2‖ ≤ (r / 2) ^ 2 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le 2
      calc ‖h w‖ ≤ ‖F k w‖ + ‖F k 0‖ + ‖w ^ 2‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ M' := by linarith [hb w (ball_subset_closedBall hw), hb 0 (mem_closedBall_self hr2.le)]
    have h3 : (h · - h 0) =o[𝓝 0] fun w : ℂ => ‖w - 0‖ ^ 2 := by
      simp only [e0, sub_zero]
      refine Asymptotics.IsBigO.trans_isLittleO k2 ?_
      have h4 : (fun w : ℂ => w ^ 3) =o[𝓝 0] fun w : ℂ => w ^ 2 := Asymptotics.isLittleO_pow_pow (by norm_num)
      exact (h4.norm_right).congr_right fun w => norm_pow _ _
    have h4 := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO h1 h2 h3 hz
    rw [e0, dist_zero_right, dist_zero_right] at h4
    exact h4
  have h5 : ∀ z ∈ ball (0 : ℂ) (r / 2), ‖g z - g 0 - z ^ 2‖ ≤ M' * (‖z‖ / (r / 2)) ^ 3 := fun z hz => by
    have hzW : z ∈ W := hrW (hcb (ball_subset_closedBall hz))
    have h6 : Tendsto (fun k => ‖F k z - F k 0 - z ^ 2‖) atTop (𝓝 ‖g z - g 0 - z ^ 2‖) := (((C.at tendsto_const_nhds hzW).sub (C.at tendsto_const_nhds h0)).sub_const _).norm
    exact le_of_tendsto h6 (key.mono fun k hk => hk z hz)
  refine Asymptotics.IsBigO.of_bound (M' / (r / 2) ^ 3) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hr2] with z hz
  refine (h5 z hz).trans_eq ?_
  rw [norm_pow]; field_simp

lemma Cv.congr {F F' : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {W : Set ℂ} (C : Cv F g W) (h : ∀ᶠ k in atTop, F' k = F k) : Cv F' g W :=
  ⟨C.op, C.hol, fun w hw => by obtain ⟨r, h1, h2, h3⟩ := C.ev w hw; exact ⟨r, h1, h2, by filter_upwards [h3, h] with k k1 k2; rwa [k2]⟩, fun w hw => by
    refine (C.lim w hw).congr' ?_
    filter_upwards [tendsto_fst.eventually h] with u hu
    rw [hu]⟩

/-- limits are unique -/
lemma Cv.uniq {F : ℕ → ℂ → ℂ} {g g' : ℂ → ℂ} {W W' : Set ℂ} (C : Cv F g W) (C' : Cv F g' W') {z : ℂ} (h : z ∈ W) (h' : z ∈ W') : g z = g' z :=
  tendsto_nhds_unique (C.at tendsto_const_nhds h) (C'.at tendsto_const_nhds h')

/-- **Montel's theorem for near maps** -/
theorem nr_mont (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} {S : ℕ → Co} {s : Co} (hS : ∀ k, S k ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (h0 : 0 ∈ Kf (G s) (src s))
    {R : ℕ → ℂ → ℂ} (hR : ∀ k, Differentiable ℂ (R k)) (hN : ∀ k, Nr r ε (S k) (R k)) (hn : ∀ k, Nrm (R k)) :
    ∃ (φ : ℕ → ℕ) (ρ : ℂ → ℂ), StrictMono φ ∧ Cv (fun k => R (φ k)) ρ (Stay (G s) (src s) r) ∧ Nr r ε s ρ ∧ Nrm ρ := by
  have ho := (stay_dom (ql_G hθ hs) h0 r).1
  have hB : ∀ s' ∈ Box B δ θ, ∀ z ∈ Stay (G s') (src s') r, ‖G s' z‖ ≤ B := fun s' hs' z hz => src_bdd hθ hs' (by simpa using hz 1 hr)
  obtain ⟨φ, ρ, hφ, h1, h2⟩ := TauCeti.montel (F := R) ho (fun k => (hR k).differentiableOn) (TauCeti.isLocallyBoundedOn_def.2 fun K hK hKc => by
    have h3 : ∀ᶠ k in atTop, K ⊆ Stay (G (S k)) (src (S k)) r := by
      obtain ⟨O, -, o2, o3⟩ := joint_cpt hKc fun z hz => stay_joint hδ hS hs hl r (hK hz)
      exact o3.mono fun k hk z hz => hk z (o2 hz)
    obtain ⟨N, hN'⟩ := eventually_atTop.1 h3
    choose C hC using fun k => hKc.exists_bound_of_continuousOn (hR k).continuous.continuousOn
    refine ⟨max (B + ε) (∑ k ∈ Finset.range N, |C k|), fun k z hz => ?_⟩
    rcases lt_or_ge k N with h | h
    · refine ((hC k z hz).trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun k => |C k|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 h)).trans (le_max_right _ _))
    · have h4 := hN' k h hz
      have h5 := norm_sub_norm_le (R k z) (G (S k) z)
      exact (by linarith [(hN k).near z h4, hB _ (hS k) z h4] : ‖R k z‖ ≤ B + ε).trans (le_max_left _ _))
  have C : Cv (fun k => R (φ k)) ρ (Stay (G s) (src s) r) := by
    refine ⟨ho, h1, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨t, t1, t2⟩ := Metric.isOpen_iff.1 ho w hw
      exact ⟨t, t1, t2, .of_forall fun k => (hR _).differentiableOn⟩
    · have h3 := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h2) w hw
      rw [ho.nhdsWithin_eq hw] at h3
      have h4 : Tendsto (fun u : ℕ × ℂ => ρ u.2) (atTop ×ˢ 𝓝 w) (𝓝 (ρ w)) := ((h1.continuousOn.continuousAt (ho.mem_nhds hw)).tendsto).comp tendsto_snd
      exact h4.congr_uniformity h3
  refine ⟨φ, ρ, hφ, C, ⟨h1, fun z hz => ?_⟩, nrm_cv C (kf_stay r h0) (.of_forall fun k => hn _)⟩
  have h3 := (C.at tendsto_const_nhds hz).sub ((box_cv hδ (fun k => hS (φ k)) hs (hl.comp hφ.tendsto_atTop)).at tendsto_const_nhds (hz 0 (Nat.zero_le _)))
  refine le_of_tendsto h3.norm ?_
  have h4 : ∀ᶠ k in atTop, z ∈ Stay (G (S (φ k))) (src (S (φ k))) r := (tendsto_id.prodMk (tendsto_const_nhds (x := z))).eventually (stay_joint hδ (fun k => hS (φ k)) hs (hl.comp hφ.tendsto_atTop) r hz)
  exact h4.mono fun k hk => (hN _).near z hk

/-- **diagonal sequences** -/
theorem diag {Q : ℕ → (ℕ → ℕ) → Prop} (h1 : ∀ m ν, StrictMono ν → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Q m (ν ∘ ψ)) (h2 : ∀ m ν μ, Q m ν → (∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∀ᶠ k in atTop, μ k = ν (ψ k)) → Q m μ) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ m, Q m ν := by
  choose! ψ hψ hQ using h1
  let ν : ℕ → (ℕ → ℕ) := fun j => Nat.rec id (fun m μ => μ ∘ ψ m μ) j
  have e : ∀ j, ν (j + 1) = ν j ∘ ψ j (ν j) := fun j => rfl
  have hν : ∀ j, StrictMono (ν j) := fun j => by
    induction j with
    | zero => exact strictMono_id
    | succ j ih => rw [e]; exact ih.comp (hψ j _ ih)
  have hρ : ∀ i j, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ν (i + j) = ν i ∘ ρ := fun i j => by
    induction j with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ j ih =>
      obtain ⟨ρ, h3, h4⟩ := ih
      exact ⟨ρ ∘ ψ (i + j) (ν (i + j)), h3.comp (hψ _ _ (hν _)), by rw [← Nat.add_assoc, e, h4]; rfl⟩
  refine ⟨fun k => ν k k, strictMono_nat_of_lt_succ fun k => ?_, fun m => h2 m (ν (m + 1)) _ (by rw [e]; exact hQ m _ (hν m)) ?_⟩
  · rw [e]
    exact hν k ((Nat.lt_succ_self k).trans_le ((hψ k _ (hν k)).le_apply))
  · choose ρ h3 h4 using fun j => hρ (m + 1) j
    refine ⟨fun k => ρ (k - (m + 1)) k, tendsto_atTop_mono (fun k => (h3 _).le_apply) tendsto_id, ?_⟩
    filter_upwards [eventually_ge_atTop (m + 1)] with k hk
    have := congrFun (h4 (k - (m + 1))) k
    rw [Nat.add_sub_cancel' hk] at this
    exact this

/-! ## 2. The parameter region -/

/-- the period of the level `L` -/
def lp (l : ℕ → (𝕋).P) (L : ℕ) : ℕ := (𝕋).lvlPeriod l (L + 1)

lemma lp_pos (l : ℕ → (𝕋).P) (L : ℕ) : 1 ≤ lp l L := by
  rw [lp, TuningData.lvlPeriod]
  exact Nat.succ_le_of_lt (Finset.prod_pos fun k _ => two_pos.trans_le ((𝕋).two_le_period (l k)))

lemma lp_congr {l l' : ℕ → (𝕋).P} {m : ℕ} (h : ∀ j < m + 1, l j = l' j) : lp l m = lp l' m := by
  rw [lp, lp, TuningData.lvlPeriod, TuningData.lvlPeriod]
  exact Finset.prod_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

lemma lp_succ (l : ℕ → (𝕋).P) (L : ℕ) : lp l (L + 1) = lp l L * (𝕋).period (l (L + 1)) := (𝕋).lvlPeriod_succ l (L + 1)

lemma lp_zero (l : ℕ → (𝕋).P) : lp l 0 = (𝕋).period (l 0) := by rw [lp, TuningData.lvlPeriod, Finset.prod_range_one]

/-- the parameters in `closedBall x τ` whose maps of the levels `≤ n` are near the maps of the tower `S` -/
def Om (l : ℕ → (𝕋).P) (S : ℕ → Co) (r : ℕ) (ε : ℝ) (x : ℂ) (τ : ℝ) (n : ℕ) : Set ℂ :=
  {c | c ∈ ball x τ ∧ ∀ L ≤ n, A (lp l L) c ≠ 0 ∧ ∃ ε' < ε, Nr r ε' (S L) (Ret (lp l L) c)}

section
variable {l : ℕ → (𝕋).P} {S : ℕ → Co} {r : ℕ} {ε τ : ℝ} {x c : ℂ} {n : ℕ}

lemma Om.nr (h : c ∈ Om l S r ε x τ n) {L : ℕ} (hL : L ≤ n) : Nr r ε (S L) (Ret (lp l L) c) := by
  obtain ⟨-, ε', h1, h2⟩ := h.2 L hL; exact h2.le le_rfl h1.le

lemma Om.nrm (h : c ∈ Om l S r ε x τ n) {L : ℕ} (hL : L ≤ n) : Nrm (Ret (lp l L) c) := nrm_Ret (lp_pos l L) (h.2 L hL).1

lemma om_mono {m : ℕ} (hm : m ≤ n) : Om l S r ε x τ n ⊆ Om l S r ε x τ m := fun _ h => ⟨h.1, fun L hL => h.2 L (hL.trans hm)⟩

/-- the map of a level is the renormalization of the map of the level before -/
lemma ret_ren {L : ℕ} (h : A (lp l L) c ≠ 0) (h' : A (lp l (L + 1)) c ≠ 0) : ar ((𝕋).period (l (L + 1))) (Ret (lp l L) c) ≠ 0 ∧ Ret (lp l (L + 1)) c = ren ((𝕋).period (l (L + 1))) (Ret (lp l L) c) := by
  have hq : 1 ≤ (𝕋).period (l (L + 1)) := one_le_two.trans ((𝕋).two_le_period _)
  have h1 := A_mul (lp_pos l L) hq h
  rw [lp_succ] at h' ⊢
  rw [h1] at h'
  have h2 := right_ne_zero_of_mul h'
  exact ⟨h2, Ret_mul (lp_pos l L) hq h h2⟩

/-- nearby parameters have nearby maps, uniformly on bounded sets -/
lemma ret_near {p : ℕ} {c₀ : ℂ} (hA : A p c₀ ≠ 0) {E : Set ℂ} (hE : Bornology.IsBounded E) {η : ℝ} (hη : 0 < η) : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ E, ‖Ret p c z - Ret p c₀ z‖ < η := by
  have h1 : ∀ z ∈ closure E, ∀ᶠ u : ℂ × ℂ in 𝓝 c₀ ×ˢ 𝓝 z, ‖Ret p u.1 u.2 - Ret p c₀ u.2‖ < η := fun z _ => by
    have h2 := (cont_Ret hA z).tendsto
    have h3 : Tendsto (fun u : ℂ × ℂ => Ret p c₀ u.2) (𝓝 (c₀, z)) (𝓝 (Ret p c₀ z)) := (((Ret_diff p c₀).continuous.tendsto z)).comp (continuous_snd.tendsto (c₀, z))
    have h4 := (h2.sub h3).norm
    rw [sub_self, norm_zero, nhds_prod_eq] at h4
    exact h4.eventually (gt_mem_nhds hη)
  have h2 := hE.isCompact_closure.mem_prod_nhdsSet_of_forall h1
  obtain ⟨P, hP, Q, hQ, h3⟩ := eventually_prod_iff.1 h2
  exact hP.mono fun c hc z hz => h3 hc (hQ.self_of_nhdsSet z (subset_closure hz))

/-- **the region is open** -/
theorem om_open (hθ : θ < 1) (hS : ∀ L, S L ∈ Box B δ θ) : IsOpen (Om l S r ε x τ n) := by
  rw [isOpen_iff_mem_nhds]
  intro c hc
  have h1 : ∀ L ∈ Finset.range (n + 1), ∀ᶠ c' in 𝓝 c, A (lp l L) c' ≠ 0 ∧ ∃ ε' < ε, Nr r ε' (S L) (Ret (lp l L) c') := fun L hL => by
    obtain ⟨h2, ε', h3, h4⟩ := hc.2 L (by have := Finset.mem_range.1 hL; omega)
    have hb : Bornology.IsBounded (Stay (G (S L)) (src (S L)) r) := (ql_G hθ (hS L)).2.1.isBounded.subset fun z hz => subset_closure (hz 0 (Nat.zero_le _))
    filter_upwards [(continuous_A _).continuousAt.eventually_ne h2, ret_near h2 hb (half_pos (sub_pos.2 h3))] with c' k1 k2
    refine ⟨k1, ε' + (ε - ε') / 2, by linarith, (Ret_diff _ _).differentiableOn, fun z hz => ?_⟩
    calc ‖Ret (lp l L) c' z - G (S L) z‖ ≤ ‖Ret (lp l L) c' z - Ret (lp l L) c z‖ + ‖Ret (lp l L) c z - G (S L) z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε' + (ε - ε') / 2 := by linarith [k2 z hz, h4.near z hz]
  filter_upwards [isOpen_ball.mem_nhds hc.1, (Finset.eventually_all _).2 h1] with c' k1 k2
  exact ⟨k1, fun L hL => k2 L (Finset.mem_range.2 (by omega))⟩

/-- the parameter of the tower is in the region -/
lemma om_self {x : M} {d : ℕ → M} (T : Tw b B δ θ x l S d) (hε : 0 < ε) (hτ : 0 < τ) : (x : ℂ) ∈ Om l S r ε x τ n :=
  ⟨mem_ball_self hτ, fun L _ => ⟨T.ne L, 0, hε, (Ret_diff _ _).differentiableOn, fun z hz => by
    have : G (S L) z = Ret (lp l L) x z := T.lv.eq L (hz 0 (Nat.zero_le _))
    rw [this, sub_self, norm_zero]⟩⟩

end

/-- scaling, jointly -/
lemma mul_joint {a : ℕ → ℂ} {α : ℂ} (ha : Tendsto a atTop (𝓝 α)) {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (h : ∀ z ∈ K, α * z ∈ O) : ∃ O', IsOpen O' ∧ K ⊆ O' ∧ ∀ᶠ k in atTop, ∀ z ∈ O', a k * z ∈ O :=
  joint_cpt (p := fun u => a u.1 * u.2 ∈ O) hK fun z hz => by
    have h3 : Tendsto (fun u : ℕ × ℂ => a u.1 * u.2) (atTop ×ˢ 𝓝 z) (𝓝 (α * z)) := (ha.comp tendsto_fst).mul tendsto_snd
    exact h3.eventually (hO.mem_nhds (h z hz))

lemma div_joint {a : ℕ → ℂ} {α : ℂ} (ha : Tendsto a atTop (𝓝 α)) (hα : α ≠ 0) {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (h : ∀ z ∈ K, z / α ∈ O) : ∃ O', IsOpen O' ∧ K ⊆ O' ∧ ∀ᶠ k in atTop, ∀ z ∈ O', z / a k ∈ O :=
  joint_cpt (p := fun u => u.2 / a u.1 ∈ O) hK fun z hz => by
    have h3 : Tendsto (fun u : ℕ × ℂ => u.2 / a u.1) (atTop ×ˢ 𝓝 z) (𝓝 (z / α)) := tendsto_snd.div (ha.comp tendsto_fst) hα
    exact h3.eventually (hO.mem_nhds (h z hz))

/-- **itineraries with bounded periods**: limits exist for a subsequence, and the letters are eventually constant -/
theorem itin_cpt {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} (hl : ∀ k, (𝕋).Itin (x k) (l k)) (hb : ∀ k j, (𝕋).period (l k j) ≤ b) :
    ∃ (φ : ℕ → ℕ) (x₀ : M) (ι : ℕ → (𝕋).P), StrictMono φ ∧ (𝕋).Itin x₀ ι ∧ (∀ j, (𝕋).period (ι j) ≤ b) ∧ Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) ∧ ∀ m, ∀ᶠ k in atTop, ∀ j < m, l (φ k) j = ι j := by
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨x₀, ι⟩, -, φ, hφ, hlim⟩ := (isCompact_univ (X := M × (ℕ → {i : (𝕋).P // (𝕋).period i ≤ b}))).tendsto_subseq (x := fun k => (x k, fun j => ⟨l k j, hb k j⟩)) fun _ => mem_univ _
  have l1 : Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) := (continuous_fst.tendsto _).comp hlim
  have l2 := (continuous_snd.tendsto _).comp hlim
  have h1 : ∀ m, ∀ᶠ k in atTop, ∀ j < m, l (φ k) j = (ι j).1 := fun m => by
    have h2 : ∀ᶠ k in atTop, ∀ j ∈ Finset.range m, l (φ k) j = (ι j).1 := (Finset.eventually_all _).2 fun j _ =>
      ((tendsto_pi_nhds.1 l2 j).eventually (isOpen_discrete {ι j} |>.mem_nhds rfl)).mono fun k hk => congrArg Subtype.val hk
    exact h2.mono fun k hk j hj => hk j (Finset.mem_range.2 hj)
  refine ⟨φ, x₀, fun j => (ι j).1, hφ, fun m => ?_, fun j => (ι j).2, l1, h1⟩
  have hcl : IsClosed ((𝕋).copy ((𝕋).pre (fun j => (ι j).1) m)) := (isCompact_range ((𝕋).continuous_comp _)).isClosed
  refine hcl.mem_of_tendsto l1 ((h1 m).mono fun k hk => ?_)
  have e : (𝕋).pre (fun j => (ι j).1) m = (𝕋).pre (l (φ k)) m := List.map_congr_left fun j hj => (hk j (List.mem_range.1 hj)).symm
  rw [e]; exact hl _ m

/-- the data of the coarsest level: a map `G s` of class `y`, the normalized return map of the parameter `x = τ_i y` -/
structure Bs (b : ℕ) (B δ θ : ℝ) (i : (𝕋).P) (s : Co) (y x : M) : Prop where
  box : s ∈ Box B δ θ
  cls : Cls y (G s) (src s)
  eq : EqOn (G s) (Ret ((𝕋).period i) x) (src s)
  ne : A ((𝕋).period i) x ≠ 0
  pt : x = (𝕋).τ i y
  per : (𝕋).period i ≤ b
  bty : Bty b y

lemma Tw.bs {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d) : Bs b B δ θ (l 0) (S 0) (d 0) x := by
  have e : (𝕋).lvlPeriod l (0 + 1) = (𝕋).period (l 0) := lp_zero l
  have h1 := T.comp 0
  have h2 : (𝕋).pre l (0 + 1) = [l 0] := by simp [TuningData.pre]
  rw [h2] at h1
  exact ⟨T.lv.box 0, T.lv.cls 0, by rw [← e]; exact T.lv.eq 0, by rw [← e]; exact T.ne 0, h1.symm, T.bd 0, ⟨_, T.lv.itin 0, fun k => T.lv.per _⟩⟩

lemma ret_lim {p : ℕ} {c₀ : ℂ} (hA : A p c₀ ≠ 0) {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 c₀)) (z : ℂ) : Tendsto (fun k => Ret p (c k) z) atTop (𝓝 (Ret p c₀ z)) := by
  have h1 : Tendsto (fun q : ℂ × ℂ => Ret p q.1 q.2) (𝓝 (c₀, z)) (𝓝 (Ret p c₀ z)) := by
    have h := cont_Ret hA z
    rw [ContinuousAt] at h
    exact h
  have h2 : Tendsto (fun k => (c k, z)) atTop (𝓝 (c₀, z)) := hc.prodMk_nhds tendsto_const_nhds
  have h3 := h1.comp h2
  simpa only [Function.comp_def] using h3

lemma bty_ne {i : (𝕋).P} (hi : (𝕋).period i ≤ b) {y : M} (hy : Bty b y) : A ((𝕋).period i) ((𝕋).τ i y : M) ≠ 0 := by
  obtain ⟨l, h1, h2⟩ := hy
  obtain ⟨B₁, δ₁, θ₁, -, -, h3⟩ := exists_lv b
  have h4 : ∀ k, (𝕋).period (Wd.pro i l k) ≤ b := fun k => by
    cases k with
    | zero => exact hi
    | succ k => exact h2 k
  obtain ⟨S, d, T⟩ := h3 _ (Wd.pro i l) (Wd.itin_cons h1 i) h4
  exact T.bs.ne

/-- **the data of the coarsest level are closed under limits** -/
theorem bs_lim (hδ : 0 < δ) (hθ : θ < 1) {i : (𝕋).P} {s : ℕ → Co} {y x : ℕ → M} (H : ∀ k, Bs b B δ θ i (s k) (y k) (x k)) {s' : Co} {y' : M} (hs : Tendsto s atTop (𝓝 s')) (hy : Tendsto y atTop (𝓝 y')) :
    ∃ x' : M, Bs b B δ θ i s' y' x' ∧ Tendsto x atTop (𝓝 x') := by
  have hb : s' ∈ Box B δ θ := (box_compact hδ hθ).isClosed.mem_of_tendsto hs (.of_forall fun k => (H k).box)
  have hx : Tendsto x atTop (𝓝 ((𝕋).τ i y')) := (((𝕋).cont i).tendsto y').comp hy |>.congr fun k => (H k).pt.symm
  have hbt : Bty b y' := bty_lim (fun k => (H k).bty) hy
  have hA : A ((𝕋).period i) ((𝕋).τ i y' : M) ≠ 0 := bty_ne (H 0).per hbt
  have hcl : Cls y' (G s') (src s') := limclass TnE.lyu413 hδ hθ (fun k => (H k).box) hb hs hy fun k => (H k).cls
  refine ⟨(𝕋).τ i y', ⟨hb, hcl, fun z hz => ?_, hA, rfl, (H 0).per, hbt⟩, hx⟩
  have h1 := (box_cv hδ (fun k => (H k).box) hb hs).at (tendsto_const_nhds (x := z)) hz
  have h2 : ∀ᶠ k in atTop, z ∈ src (s k) := ((tendsto_id.prodMk (tendsto_const_nhds (x := z))).eventually (stay_joint hδ (fun k => (H k).box) hb hs 0 fun k hk => by obtain rfl := Nat.le_zero.1 hk; exact hz)).mono fun k hk => hk 0 le_rfl
  have h3 : Tendsto (fun k => ((x k : M) : ℂ)) atTop (𝓝 (((𝕋).τ i y' : M) : ℂ)) := (continuous_subtype_val.tendsto _).comp hx
  have h4 : Tendsto (fun k => G (s k) z) atTop (𝓝 (Ret ((𝕋).period i) ((𝕋).τ i y' : M) z)) :=
    (ret_lim hA h3 z).congr' (h2.mono fun k hk => ((H k).eq hk).symm)
  exact tendsto_nhds_unique h1 h4

/-- the sequence form of `base_near` -/
lemma base_seq (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} {i : (𝕋).P} {S : ℕ → Co} {s : Co} {y₀ x : M} (H₀ : Bs b B δ θ i s y₀ x) {c : ℕ → ℂ} (hcx : Tendsto c atTop (𝓝 x)) (c2 : ∀ k, A ((𝕋).period i) (c k) ≠ 0)
    (H : Sq B δ θ r S s y₀ (fun k => Ret ((𝕋).period i) (c k))) : ∀ᶠ k in atTop, ∀ w : M, Cls w (Ret ((𝕋).period i) (c k)) (Stay (G (S k)) (src (S k)) r) → c k = ((𝕋).τ i w : M) := by
  have hA := H₀.ne
  have he := H₀.eq
  have hp1 : 1 ≤ (𝕋).period i := one_le_two.trans ((𝕋).two_le_period i)
  have hpp : per 𝕋 [] i = (𝕋).period i := per_nil i
  generalize (𝕋).period i = p at *
  have hx : (x : ℂ) = pt 𝕋 [] i y₀ := congrArg Subtype.val H₀.pt
  have hq4 : y₀ ≠ Tun.q4 := by obtain ⟨l, h1, -⟩ := H₀.bty; exact Wd.itin_ne h1
  have hs := H₀.box
  have hQ := ql_G hθ hs
  have hcl := H.cls
  have hKn : Tun.Kn x p = pre (A p x) (Kf (G s) (src s)) := by
    ext z
    have := kn_box hθ hs hp1 hA he H₀.cls (A p x * z)
    rw [mul_div_cancel_left₀ _ hA] at this
    exact this.symm
  have ha : Tendsto (fun k => A p (c k)) atTop (𝓝 (A p x)) := ((continuous_A p).tendsto _).comp hcx
  obtain ⟨r₃, -, h2⟩ := H.ql hδ hθ le_rfl
  have hKc := hQ.isCompact_Kf
  have hKc' : IsCompact (pre (A p x) (Kf (G s) (src s))) := by rw [← Kf_sc hA]; exact (hQ.sc hA).isCompact_Kf
  obtain ⟨O₀, o1, o2, o3⟩ := joint_cpt (p := fun u => A p (c u.1) * u.2 ∈ Stay (G (S u.1)) (src (S u.1)) r₃) hKc' fun z hz => by
    have h3 : Tendsto (fun u : ℕ × ℂ => A p (c u.1) * u.2) (atTop ×ˢ 𝓝 z) (𝓝 (A p x * z)) := (ha.comp tendsto_fst).mul tendsto_snd
    exact (tendsto_fst.prodMk h3).eventually (stay_joint hδ H.box H.mem H.lim r₃ (kf_stay r₃ hz))
  obtain ⟨O, p1, p2, p3⟩ := pt_near [] i hq4 o1 (by rw [← hx, hpp, hKn]; exact o2)
  rw [← hx] at p2 p3
  rw [hpp, hKn] at p2
  obtain ⟨O₄, e1, e2, e3⟩ := div_joint ha hA hKc p1 fun z hz => p2 (by
    show A p x * (z / A p x) ∈ Kf (G s) (src s)
    rwa [mul_div_cancel₀ _ hA])
  filter_upwards [h2, o3, hcx.eventually p3, e3, H.small hδ hθ e1 e2] with k ⟨U, V, a1, a2, a3, a4, a5⟩ k2 k3 k4 k5 w hw
  have hsc : sc (A p (c k)) (Ret p (c k)) = (f (c k))^[per 𝕋 [] i] := by rw [hpp]; exact sc_Ret (c2 k)
  have hK : Kf (f (c k))^[per 𝕋 [] i] (pre (A p (c k)) U) = pre (A p (c k)) (Kf (Ret p (c k)) (Stay (G (S k)) (src (S k)) r)) := by rw [← hsc, Kf_sc (c2 k), a5]
  refine k3 (pre (A p (c k)) U) (pre (A p (c k)) V) (by rw [← hsc]; exact a1.sc (c2 k)) (fun z hz => a2 (k2 z hz)) ?_ w ?_
  · rw [hK]
    intro z hz
    have : A p (c k) * z / A p (c k) ∈ O := k4 _ (k5 hz)
    rwa [mul_div_cancel_left₀ _ (c2 k)] at this
  · rw [← hsc]
    exact Cls.sc (c2 k) (hw.transfer a5 a1.isOpen (by rw [← a5]; exact Kf_subset) fun _ _ => rfl)

/-- **the class of level 0 determines the parameter**, near `x`: one radius for all towers -/
theorem base_near (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} (hr : 1 ≤ r) :
    ∃ τ > 0, ∀ i s (y x : M), Bs b B δ θ i s y x → ∀ c ∈ closedBall (x : ℂ) τ, A ((𝕋).period i) c ≠ 0 ∧ ∀ w : M, Cls w (Ret ((𝕋).period i) c) (Stay (G s) (src s) r) → c = ((𝕋).τ i w : M) := by
  by_contra! hcon
  choose i s y x H c hc hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨σ, y₀, ι⟩, -, φ, hφ, hl⟩ := ((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M × {i : (𝕋).P // (𝕋).period i ≤ b}))).tendsto_subseq (x := fun k => (s k, (y k, ⟨i k, (H k).per⟩)))
    fun k => ⟨(H k).box, mem_univ _⟩
  have l1 : Tendsto (fun k => s (φ k)) atTop (𝓝 σ) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := ((continuous_fst.comp continuous_snd).tendsto _).comp hl
  have l3 := ((continuous_snd.comp continuous_snd).tendsto _).comp hl
  rw [nhds_discrete, tendsto_pure] at l3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (l3.mono fun k hk => (congrArg Subtype.val hk : i (φ k) = ι))
  set χ : ℕ → ℕ := fun k => φ (k + N) with hχ
  have hsh := tendsto_add_atTop_nat N
  have hχt : Tendsto χ atTop atTop := hφ.tendsto_atTop.comp hsh
  have hi : ∀ k, i (χ k) = ι := fun k => hN _ (Nat.le_add_left _ _)
  set p := (𝕋).period (ι : (𝕋).P) with hp
  have H1 : ∀ k, Bs b B δ θ ι (s (χ k)) (y (χ k)) (x (χ k)) := fun k => by have := H (χ k); rwa [hi] at this
  obtain ⟨x₀, H₀, hx⟩ := bs_lim hδ hθ H1 (l1.comp hsh) (l2.comp hsh)
  have hx : Tendsto (fun k => ((x (χ k) : M) : ℂ)) atTop (𝓝 x₀) := (continuous_subtype_val.tendsto _).comp hx
  have hcx : Tendsto (fun k => c (χ k)) atTop (𝓝 (x₀ : ℂ)) := by
    refine hx.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hχt))
    rw [dist_comm]; exact hc (χ k)
  have hA := H₀.ne
  have hnr : ∀ j : ℕ, ∀ᶠ k in atTop, A p (c (χ k)) ≠ 0 ∧ Nr r (1 / ((j : ℝ) + 1)) (s (χ k)) (Ret p (c (χ k))) := fun j => by
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have h1 := ret_near hA (isBounded_closedBall (x := (0 : ℂ)) (r := B)) (half_pos hj)
    filter_upwards [hcx.eventually h1, hx.eventually h1, hcx.eventually ((continuous_A p).continuousAt.eventually_ne hA)] with k k1 k2 k3
    refine ⟨k3, (Ret_diff _ _).differentiableOn, fun z hz => ?_⟩
    have h2 : z ∈ src (s (χ k)) := hz 0 (Nat.zero_le _)
    have h3 : z ∈ closedBall (0 : ℂ) B := mem_closedBall_zero_iff.2 (src_bdd hθ (H1 k).box h2)
    have h4 := k1 z h3
    have h5 := k2 z h3
    rw [(H1 k).eq h2]
    rw [norm_sub_rev] at h5
    linarith [norm_sub_le_norm_sub_add_norm_sub (Ret p (c (χ k)) z) (Ret p x₀ z) (Ret p (x (χ k)) z)]
  obtain ⟨ψ, hψ, h1⟩ := extraction_forall_of_eventually hnr
  have hψt := hψ.tendsto_atTop
  have Hq : Sq B δ θ r (fun k => s (χ (ψ k))) σ y₀ (fun k => Ret p (c (χ (ψ k)))) := ⟨fun k => (H1 _).box, H₀.box, (l1.comp hsh).comp hψt, H₀.cls, ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun k => (h1 k).2⟩,
    fun k => nrm_Ret (one_le_two.trans ((𝕋).two_le_period _)) (h1 k).1, hr⟩
  obtain ⟨k, hk⟩ := (base_seq hδ hθ H₀ (hcx.comp hψt) (fun k => (h1 k).1) Hq).exists
  have h2 := hne (χ (ψ k))
  rw [hi] at h2
  obtain ⟨w, h3, h4⟩ := h2 (h1 k).1
  exact h4 (hk w h3)

end MLC.Ar

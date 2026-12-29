module

public import MLC.HyH

@[expose] public section

/-! # Domains for a single renormalization: the gain of one step -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

namespace Core
variable (E : Core b)

/-- the scaling factor of one renormalization -/
def lam (ω : ℤ → (𝕋).P) : ℂ := cf (E.g ω)^[(𝕋).period (ω 1)]

section
variable (ω : Seqz b)

lemma lam_ar : E.lam ω.1 = ar ((𝕋).period (ω.1 1)) (G (E.s ω.1 0)) ∧ E.lam ω.1 ≠ 0 := by
  have hω := ω.2
  have hp : 0 < (𝕋).period (ω.1 1) := zero_lt_two.trans_le ((𝕋).two_le_period _)
  obtain ⟨o1, -, o3⟩ := E.op hω
  have h0 := E.k_iter hω (E.k_zero hω)
  have hb₁ := ((E.hs _ hω).pr 0).b₁
  have e1 : E.lam ω.1 = ar ((𝕋).period (ω.1 1)) (E.g ω.1) := cf_ar o1 (fn_diff _).1 (fn_nrm o1 o3 _) hp fun i _ => E.k_sub hω (h0 i).1
  have e2 : cf (G (E.s ω.1 0))^[(𝕋).period (ω.1 1)] = ar ((𝕋).period (ω.1 1)) (G (E.s ω.1 0)) := cf_ar (isOpen_unif (unif_src hb₁)) (G_diff hb₁) (nrm_G E.K.hδ hb₁) hp fun i _ => by
    rw [← (h0 i).2]; exact E.v_src hω (subset_closure (E.k_sub hω (h0 i).1))
  have he : EqOn (E.g ω.1) (G (E.s ω.1 0)) (E.V ω.1) := fun z hz => E.g_eq hω z (subset_closure hz)
  have e3 := (nm_congr o1 (fn_diff _).1 he (q := (𝕋).period (ω.1 1)) (z := 0) (fun i _ => E.k_sub hω (h0 i).1) (by rw [zero_div]; exact fun i _ => E.k_sub hω (h0 i).1)).1
  refine ⟨by rw [lam, ← e3, e2], ?_⟩
  rw [e1]
  exact ((E.hG _ hω).dom (E.F ω.1) (by rw [sub_self, norm_zero]; exact E.hη)).1

/-- **the filled set of the shifted sequence, scaled, has its orbit in the filled set** -/
lemma k_ren {z : ℂ} (hz : z ∈ E.Kω (Seqz.sft 1 ω).1) : (∀ i, (E.g ω.1)^[i] (z / E.lam ω.1) ∈ E.Kω ω.1) ∧ ∀ᶠ u in 𝓝 z, E.g (Seqz.sft 1 ω).1 u = E.lam ω.1 * (E.g ω.1)^[(𝕋).period (ω.1 1)] (u / E.lam ω.1) := by
  have hω := ω.2
  have hS := (Seqz.sft 1 ω).2
  have hp : 0 < (𝕋).period (ω.1 1) := zero_lt_two.trans_le ((𝕋).two_le_period _)
  obtain ⟨hl, hl0⟩ := E.lam_ar ω
  set p := (𝕋).period (ω.1 1) with hpd
  set l := E.lam ω.1 with hld
  have T := fun u hu => tow_ren E.K (E.hs _ hω) (E.hs (fun j => ω.1 (j + 1)) hS) u hu
  rw [← hpd, ← hl] at T
  have ren_eq : ∀ u, ren p (G (E.s ω.1 0)) u = l * (G (E.s ω.1 0))^[p] (u / l) := fun u => by rw [ren, sc, ← hl, inv_inv, ← div_eq_inv_mul]
  have T1 : ∀ u ∈ E.Kω (Seqz.sft 1 ω).1, (∀ i < p, (G (E.s ω.1 0))^[i] (u / l) ∈ src (E.s ω.1 0)) ∧ G (E.s (Seqz.sft 1 ω).1 0) u = l * (G (E.s ω.1 0))^[p] (u / l) := fun u hu => by
    have := (T u hu).self_of_nhds
    rw [ren_eq] at this
    exact this
  -- the blocks of the orbit
  have T2 : ∀ k : ℕ, ∀ u ∈ E.Kω (Seqz.sft 1 ω).1, (G (E.s ω.1 0))^[p * k] (u / l) = (G (E.s (Seqz.sft 1 ω).1 0))^[k] u / l := fun k u hu => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, iterate_succ_apply', (T1 _ (kf_iter hu k)).2, mul_div_cancel_left₀ _ hl0]
  have T3 : ∀ u ∈ E.Kω (Seqz.sft 1 ω).1, u / l ∈ E.Kω ω.1 := fun u hu t => by
    rw [← Nat.mod_add_div t p, iterate_add_apply, T2 _ u hu]
    exact (T1 _ (kf_iter hu _)).1 _ (Nat.mod_lt _ hp)
  have h1 : ∀ i, (E.g ω.1)^[i] (z / l) ∈ E.Kω ω.1 := fun i => (E.k_iter hω (T3 z hz) i).1
  refine ⟨h1, ?_⟩
  obtain ⟨o1, -, -⟩ := E.op hω
  obtain ⟨o1', -, -⟩ := E.op hS
  have h2 : ∀ᶠ u in 𝓝 z, ∀ i ∈ Finset.range p, (E.g ω.1)^[i] (u / l) ∈ E.V ω.1 := (Finset.eventually_all _).2 fun i _ => by
    have a1 : ContinuousAt (E.g ω.1)^[i] (z / l) := (an_iter o1 (fn_diff _).1 i fun k _ => E.k_sub hω (h1 k)).continuousAt
    have a2 : ContinuousAt (fun u => (E.g ω.1)^[i] (u / l)) z := ContinuousAt.comp (f := fun u => u / l) a1 (by fun_prop)
    exact a2.eventually (o1.mem_nhds (E.k_sub hω (h1 i)))
  filter_upwards [T z hz, h2, o1'.mem_nhds (E.k_sub hS hz)] with u u1 u2 u3
  have he : EqOn (E.g ω.1) (G (E.s ω.1 0)) (E.V ω.1) := fun z hz => E.g_eq hω z (subset_closure hz)
  have e1 := u1.2
  rw [ren_eq] at e1
  rw [← iter_eqOn he p fun j hj => u2 j (Finset.mem_range.2 hj), E.g_eq hS u (subset_closure u3)]
  exact e1

end

/-- the scaling factor is continuous -/
lemma lam_lim {w : ℕ → Seqz b} {ω : Seqz b} (hw : Tendsto w atTop (𝓝 ω)) : Tendsto (fun k => E.lam (w k).1) atTop (𝓝 (E.lam ω.1)) := by
  obtain ⟨o1, -, -⟩ := E.op ω.2
  have h1 : Tendsto (fun k => jn b E.F (w k) (slot E.V ω)) atTop (𝓝 (E.F ω.1)) := by
    have := ((continuous_apply (slot E.V ω)).comp E.rsy.cont).tendsto ω
    rw [comp_apply, jn_same] at this
    exact this.comp hw
  have h2 := (cf_an o1 (E.F ω.1) (q := (𝕋).period (ω.1 1)) fun i _ => E.k_sub ω.2 (E.k_iter ω.2 (E.k_zero ω.2) i).1).continuousAt.tendsto.comp h1
  refine h2.congr' ?_
  filter_upwards [E.D_ev hw, hw.eventually (ω.win 1)] with k k1 k2
  have key : ∀ i : Sl b E.V, i = slot E.V (w k) → fn (jn b E.F (w k) i) = E.g (w k).1 := by
    rintro _ rfl; rw [jn_same]; rfl
  have k3 : (𝕋).period ((w k).1 1) = (𝕋).period (ω.1 1) := by rw [k2 1 (by simp)]
  show cf (fn (jn b E.F (w k) (slot E.V ω)))^[(𝕋).period (ω.1 1)] = cf (E.g (w k).1)^[(𝕋).period ((w k).1 1)]
  rw [k3, ← key (slot E.V ω) (Subtype.ext (congrArg Dat.U k1.symm))]

/-- **one renormalization on neighborhoods of a definite size** -/
lemma one_thick : ∃ ε > 0, ∀ ω : Seqz b, ∀ z ∈ cthickening ε (E.Kω (Seqz.sft 1 ω).1), ∀ i < (𝕋).period (ω.1 1), (E.g ω.1)^[i] (z / E.lam ω.1) ∈ E.V ω.1 := by
  by_contra! hcon
  choose w z hz i hi hz' using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have h1 : ∀ k, ∃ u ∈ E.Kω (Seqz.sft 1 (w k)).1, dist (z k) u ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have := hz k
    rw [(E.k_cpt (Seqz.sft 1 (w k)).2).cthickening_eq_biUnion_closedBall (by positivity)] at this
    simpa only [mem_iUnion, mem_closedBall, exists_prop] using this
  choose u hu hzu using h1
  obtain ⟨φ, ω, u₀, hφ, l1, l2⟩ := Seqz.sub w (z := u) (B := E.B) fun k => E.v_bdd _ (subset_closure (E.k_sub (Seqz.sft 1 (w k)).2 (hu k)))
  have l1' : Tendsto (fun k => Seqz.sft 1 (w (φ k))) atTop (𝓝 (Seqz.sft 1 ω)) := ((Seqz.sft 1).continuous.tendsto ω).comp l1
  have h0 : u₀ ∈ E.Kω (Seqz.sft 1 ω).1 := E.k_char (Seqz.sft 1 ω).2 fun j => E.stay_lim l1' l2 (.of_forall fun k i _ => subset_closure (E.k_sub (Seqz.sft 1 (w _)).2 (E.k_iter (Seqz.sft 1 (w _)).2 (hu _) i).1))
  have l3 : Tendsto (fun k => z (φ k)) atTop (𝓝 u₀) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_triangle _ (u (φ k)) _).trans (add_le_add (hzu _) le_rfl)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.1 l2)
  have l4 := l3.div (E.lam_lim l1) (E.lam_ar ω).2
  obtain ⟨k, k1, k2⟩ := ((E.stay_open l1 l4 (j := (𝕋).period (ω.1 1)) fun i _ => E.k_sub ω.2 ((E.k_ren ω h0).1 i)).and (l1.eventually (ω.win 1))).exists
  refine hz' _ (k1 _ ?_)
  have := hi (φ k)
  rw [k2 1 (by simp)] at this
  exact this.le

/-- **the renormalization formula on neighborhoods of a definite size** -/
lemma one_eq : ∃ ε > 0, ∀ ω : Seqz b, ∀ z ∈ thickening ε (E.Kω (Seqz.sft 1 ω).1), (∀ i < (𝕋).period (ω.1 1), (E.g ω.1)^[i] (z / E.lam ω.1) ∈ E.V ω.1) ∧
    E.g (Seqz.sft 1 ω).1 z = E.lam ω.1 * (E.g ω.1)^[(𝕋).period (ω.1 1)] (z / E.lam ω.1) := by
  obtain ⟨ε₁, h1, H1⟩ := E.one_thick
  obtain ⟨ε₂, h2, H2⟩ := E.thick_stay 0
  refine ⟨min ε₁ ε₂, lt_min h1 h2, fun ω => ?_⟩
  have hS := (Seqz.sft 1 ω).2
  set K := E.Kω (Seqz.sft 1 ω).1 with hK
  have a1 : ∀ z ∈ thickening (min ε₁ ε₂) K, ∀ i < (𝕋).period (ω.1 1), (E.g ω.1)^[i] (z / E.lam ω.1) ∈ E.V ω.1 := fun z hz => H1 ω z (cthickening_mono (min_le_left _ _) _ (thickening_subset_cthickening _ _ hz))
  have a2 : thickening (min ε₁ ε₂) K ⊆ E.V (Seqz.sft 1 ω).1 := fun z hz => H2 _ (cthickening_mono (min_le_right _ _) _ (thickening_subset_cthickening _ _ hz)) 0 le_rfl
  have a3 : DifferentiableOn ℂ (fun z => E.lam ω.1 * (E.g ω.1)^[(𝕋).period (ω.1 1)] (z / E.lam ω.1)) (thickening (min ε₁ ε₂) K) := fun z hz => by
    have := (an_iter (E.op ω.2).1 (fn_diff _).1 _ (a1 z hz)).differentiableAt
    exact ((this.comp (f := fun z => z / E.lam ω.1) z (by fun_prop)).const_mul _).differentiableWithinAt
  have key := (((fn_diff (E.F (Seqz.sft 1 ω).1)).1.mono a2).analyticOnNhd isOpen_thickening).eqOn_of_preconnected_of_eventuallyEq (a3.analyticOnNhd isOpen_thickening) (thick_conn (E.k_conn hS).isPreconnected _)
    (self_subset_thickening (lt_min h1 h2) _ (E.k_zero hS)) (E.k_ren ω (E.k_zero hS)).2
  exact fun z hz => ⟨a1 z hz, key hz⟩

/-- long orbits of the shifted sequence give longer orbits -/
lemma long {ε : ℝ} {ω : Seqz b} (H : ∀ z ∈ thickening ε (E.Kω (Seqz.sft 1 ω).1), (∀ i < (𝕋).period (ω.1 1), (E.g ω.1)^[i] (z / E.lam ω.1) ∈ E.V ω.1) ∧
    E.g (Seqz.sft 1 ω).1 z = E.lam ω.1 * (E.g ω.1)^[(𝕋).period (ω.1 1)] (z / E.lam ω.1)) {z : ℂ} {n : ℕ} (hz : z ∈ Stay (E.g (Seqz.sft 1 ω).1) (thickening ε (E.Kω (Seqz.sft 1 ω).1)) n) :
    ∀ t < (𝕋).period (ω.1 1) * (n + 1), (E.g ω.1)^[t] (z / E.lam ω.1) ∈ E.V ω.1 := by
  have hp : 0 < (𝕋).period (ω.1 1) := zero_lt_two.trans_le ((𝕋).two_le_period _)
  have T2 : ∀ k ≤ n, (E.g ω.1)^[(𝕋).period (ω.1 1) * k] (z / E.lam ω.1) = (E.g (Seqz.sft 1 ω).1)^[k] z / E.lam ω.1 := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih (by omega), iterate_succ_apply', (H _ (hz k (by omega))).2, mul_div_cancel_left₀ _ (E.lam_ar ω).2]
  intro t ht
  have hk : t / (𝕋).period (ω.1 1) ≤ n := Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul ht)
  rw [← Nat.mod_add_div t ((𝕋).period (ω.1 1)), iterate_add_apply, T2 _ hk]
  exact (H _ (hz _ hk)).1 _ (Nat.mod_lt _ hp)

lemma stay_opn (ω : Seqz b) (j : ℕ) : IsOpen (Stay (E.g ω.1) (E.V ω.1) j) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  obtain ⟨o1, -, -⟩ := E.op ω.2
  have : ∀ᶠ u in 𝓝 z, ∀ i ∈ Finset.range (j + 1), (E.g ω.1)^[i] u ∈ E.V ω.1 := (Finset.eventually_all _).2 fun i hi => by
    have hi := Finset.mem_range.1 hi
    exact (an_iter o1 (fn_diff _).1 i fun k hk => hz k (by omega)).continuousAt.eventually (o1.mem_nhds (hz i (by omega)))
  exact this.mono fun u hu i hi => hu i (Finset.mem_range.2 (by omega))

lemma stay_cl (ω : Seqz b) (j : ℕ) : closure (Stay (E.g ω.1) (E.V ω.1) j) ⊆ Stay (E.g ω.1) (closure (E.V ω.1)) j := fun z hz => by
  obtain ⟨u, h1, h2⟩ := mem_closure_iff_seq_limit.1 hz
  exact E.stay_lim (w := fun _ => ω) tendsto_const_nhds h2 (.of_forall fun k i hi => subset_closure (h1 k i hi))

/-- **domains for a single renormalization**: open sets `U ω` between neighborhoods of the filled sets of a definite size and the domains of the slices, that depend on the letters in a window only, such that the scaled points of the closure of `U (σ ω)` stay in `U ω` for the period of the first letter -/
theorem exists_dom : ∃ (U : (ℤ → (𝕋).P) → Set ℂ) (w : ℕ) (ε : ℝ), 0 < ε ∧ (∀ ω ω', Ws ω w ω' → U ω' = U ω) ∧ ∀ ω : Seqz b, IsOpen (U ω.1) ∧ closure (U ω.1) ⊆ E.V ω.1 ∧ cthickening ε (E.Kω ω.1) ⊆ U ω.1 ∧
    (∀ z ∈ closure (U (Seqz.sft 1 ω).1), ∀ i < (𝕋).period (ω.1 1), (E.g ω.1)^[i] (z / E.lam ω.1) ∈ U ω.1) ∧ ∀ z ∈ closure (U (Seqz.sft 1 ω).1), E.g (Seqz.sft 1 ω).1 z = E.lam ω.1 * (E.g ω.1)^[(𝕋).period (ω.1 1)] (z / E.lam ω.1) := by
  obtain ⟨ε₁, h1, H1⟩ := E.one_eq
  obtain ⟨ε₂, h2, H2⟩ := E.thick_stay 0
  obtain ⟨a₀, ha₀⟩ := E.stay_thick (lt_min h1 h2)
  set a := a₀ + 1 with had
  have ha : ∀ ω : Seqz b, Stay (E.g ω.1) (closure (E.V ω.1)) a ⊆ thickening (min ε₁ ε₂) (E.Kω ω.1) := fun ω => (stay_mono (by omega)).trans (ha₀ ω)
  have haV : ∀ ω : Seqz b, Stay (E.g ω.1) (closure (E.V ω.1)) a ⊆ E.V ω.1 := fun ω z hz =>
    H2 ω (cthickening_mono (min_le_right _ _) _ (thickening_subset_cthickening _ _ (ha ω hz))) 0 le_rfl
  obtain ⟨m₁, hm₁⟩ := E.stay_ws haV (4 * a)
  obtain ⟨m₂, hm₂⟩ := E.stay_ws haV (5 * a)
  obtain ⟨ε, h3, H3⟩ := E.thick_stay (6 * a)
  obtain ⟨Ω, c, hc, hΩ⟩ := cover_loc (b := b) fun _ => max m₁ m₂
  set U : (ℤ → (𝕋).P) → Set ℂ := fun ω => (c ω).elim ∅ fun c => Stay (E.g c.1) (E.V c.1) (5 * a) with hU
  have hUc : ∀ ω : Seqz b, ∃ c : Seqz b, Ws c.1 (max m₁ m₂) ω.1 ∧ U ω.1 = Stay (E.g c.1) (E.V c.1) (5 * a) := fun ω => by
    obtain ⟨c, -, h, h'⟩ := hΩ ω.1 ω.2
    exact ⟨⟨c.1, c.2⟩, h', by simp only [hU, h, Option.elim_some]⟩
  have u1 : ∀ ω : Seqz b, closure (U ω.1) ⊆ Stay (E.g ω.1) (E.V ω.1) (4 * a) := fun ω => by
    obtain ⟨c, h, e⟩ := hUc ω
    rw [e]
    refine (E.stay_cl c _).trans ?_
    have := hm₁ c ω (h.mono (le_max_left _ _))
    rwa [show 4 * a + a = 5 * a by ring] at this
  have u2 : ∀ ω : Seqz b, Stay (E.g ω.1) (E.V ω.1) (6 * a) ⊆ U ω.1 := fun ω => by
    obtain ⟨c, h, e⟩ := hUc ω
    rw [e]
    have := hm₂ ω c (h.mono (le_max_right _ _)).symm
    rw [show 5 * a + a = 6 * a by ring] at this
    exact fun z hz => this fun i hi => subset_closure (hz i hi)
  refine ⟨U, Ω.sup fun _ => max m₁ m₂, ε, h3, fun ω ω' h => by simp only [hU, hc ω ω' h], fun ω => ⟨?_, fun z hz => u1 ω hz 0 (Nat.zero_le _), (H3 ω).trans (u2 ω), fun z hz i hi => u2 ω fun j hj => ?_, fun z hz => (H1 ω z (thickening_mono (min_le_left _ _) _ (ha _ fun l hl => subset_closure (u1 _ hz _ (by omega))))).2⟩⟩
  · obtain ⟨c, -, e⟩ := hUc ω
    rw [e]; exact E.stay_opn c _
  · have h4 : z ∈ Stay (E.g (Seqz.sft 1 ω).1) (thickening ε₁ (E.Kω (Seqz.sft 1 ω).1)) (3 * a) := fun k hk => by
      refine thickening_mono (min_le_left _ _) _ (ha _ fun l hl => ?_)
      rw [← iterate_add_apply]
      exact subset_closure (u1 _ hz _ (by omega))
    rw [← iterate_add_apply]
    refine E.long (H1 ω) h4 _ ?_
    have hp := (𝕋).two_le_period (ω.1 1)
    have : 2 * (3 * a) ≤ (𝕋).period (ω.1 1) * (3 * a) := Nat.mul_le_mul_right _ hp
    rw [Nat.mul_succ]; omega

end Core

end MLC.Ar

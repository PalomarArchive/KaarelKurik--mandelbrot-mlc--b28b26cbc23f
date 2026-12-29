module

public import MLC.HyF

@[expose] public section

/-! # Domains for a single renormalization

The slices of `Core` serve blocks of `n ≥ n₀` renormalizations. Here are domains `U ω` for which one renormalization gains room: the points whose first `m` iterates stay in the domain `V ω` of the slice. The renormalized map makes one step while the map makes at least two, so for large `m` this is a gain (`Core.exists_dom`). All constants come from the compactness of the space of sequences. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-! ## 1. Convergence of sequences of letters -/

lemma Seqz.tend {w : ℕ → Seqz b} {ω : Seqz b} : Tendsto w atTop (𝓝 ω) ↔ ∀ i, ∀ᶠ k in atTop, (w k).1 i = ω.1 i := by
  let _ : TopologicalSpace (𝕋).P := ⊥
  have : DiscreteTopology (𝕋).P := ⟨rfl⟩
  have hi : IsInducing (Subtype.val : Seqz b → ℤ → (𝕋).P) := ⟨rfl⟩
  refine hi.tendsto_nhds_iff.trans (tendsto_pi_nhds.trans (forall_congr' fun i => ?_))
  rw [nhds_discrete, tendsto_pure]; rfl

/-- pairs of a sequence and a point of a bounded set have a convergent subsequence -/
lemma Seqz.sub (w : ℕ → Seqz b) {z : ℕ → ℂ} {B : ℝ} (hz : ∀ k, ‖z k‖ ≤ B) : ∃ (φ : ℕ → ℕ) (ω : Seqz b) (z₀ : ℂ), StrictMono φ ∧ Tendsto (fun k => w (φ k)) atTop (𝓝 ω) ∧ Tendsto (fun k => z (φ k)) atTop (𝓝 z₀) := by
  obtain ⟨φ, ω₀, h1, h2, h3⟩ := seq_cpt fun k j => (w k).2 j
  obtain ⟨z₀, -, ψ, hψ, hl⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq (x := fun k => z (φ k)) fun k => mem_closedBall_zero_iff.2 (hz _)
  exact ⟨fun k => φ (ψ k), ⟨ω₀, h2⟩, z₀, h1.comp hψ, Seqz.tend.2 fun i => hψ.tendsto_atTop.eventually (h3 i), hl⟩

lemma Ws.symm {ω ω' : ℤ → (𝕋).P} {m : ℕ} (h : Ws ω m ω') : Ws ω' m ω := fun i hi => (h i hi).symm

namespace Core
variable (E : Core b)

/-! ## 2. The filled sets -/

/-- the filled set of the map of `ω` -/
def Kω (ω : ℤ → (𝕋).P) : Set ℂ := Kf (G (E.s ω 0)) (src (E.s ω 0))

/-- the map of `ω`, on the domain of the slice -/
abbrev g (ω : ℤ → (𝕋).P) : ℂ → ℂ := fn (E.F ω)

section
variable {ω : ℤ → (𝕋).P} (hω : Bd b ω)
include hω

lemma g_eq : ∀ z ∈ closure (E.V ω), E.g ω z = G (E.s ω 0) z := (E.hG _ hω).at'.1

lemma v_thick : closure (E.V ω) ⊆ cthickening E.ρ (E.Kω ω) := (E.hG _ hω).at'.2.1

lemma v_src : closure (E.V ω) ⊆ src (E.s ω 0) := fun z hz =>
  E.K.th _ ((E.hs ω hω).pr 0).b₁ _ ((E.hs ω hω).pr 0).c₁ (cthickening_mono (by linarith [E.K.hρ]) _ (E.v_thick hω hz)) 0 (Nat.zero_le _)

lemma k_cpt : IsCompact (E.Kω ω) := (ql_G E.K.hθ ((E.hs ω hω).pr 0).b₁).isCompact_Kf

lemma k_conn : IsConnected (E.Kω ω) := ((E.hs ω hω).pr 0).c₁.2.1

lemma k_zero : (0 : ℂ) ∈ E.Kω ω := ((E.hs ω hω).pr 0).c₁.1

lemma k_sub : E.Kω ω ⊆ E.V ω := by
  obtain ⟨X, Y, h1, h2, -, -⟩ := E.cls_iff hω (mem_ball_self (E.rho_pos hω))
  have hq : QL (G (E.s ω 0)) X Y := h1.congr fun z hz => E.g_eq hω z (subset_closure (h2 hz))
  have := McM.mcm511 _ _ _ _ _ (ql_G E.K.hθ ((E.hs ω hω).pr 0).b₁) hq fun z hz => E.v_src hω (subset_closure (h2 hz))
  rw [Kω, ← this]
  exact Kf_subset.trans h2

lemma k_iter {z : ℂ} (hz : z ∈ E.Kω ω) (i : ℕ) : (E.g ω)^[i] z ∈ E.Kω ω ∧ (E.g ω)^[i] z = (G (E.s ω 0))^[i] z := by
  induction i with
  | zero => exact ⟨hz, rfl⟩
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih.2, ← E.g_eq hω _ (subset_closure (E.k_sub hω ih.1))]
    refine ⟨?_, rfl⟩
    rw [E.g_eq hω _ (subset_closure (E.k_sub hω ih.1))]
    exact Kf_maps ih.1

/-- the points that stay in the closed domain are in the filled set -/
lemma k_char {z : ℂ} (hz : ∀ j, z ∈ Stay (E.g ω) (closure (E.V ω)) j) : z ∈ E.Kω ω := fun i => by
  have h : ∀ i, (G (E.s ω 0))^[i] z = (E.g ω)^[i] z := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ih, E.g_eq hω _ (hz i i le_rfl)]
  rw [h]
  exact E.v_src hω (hz i i le_rfl)

end

/-! ## 3. Continuity in the sequence -/

lemma D_ev {w : ℕ → Seqz b} {ω : Seqz b} (h : Tendsto w atTop (𝓝 ω)) : ∀ᶠ k in atTop, E.D (w k).1 = E.D ω.1 := (h.eventually (ω.win E.w)).mono fun _ hk => E.loc _ _ hk

lemma g_near (ω : Seqz b) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ω' in 𝓝 ω, ∀ z ∈ closure (E.V ω.1), ‖E.g ω'.1 z - E.g ω.1 z‖ ≤ ε := by
  obtain ⟨m, hm⟩ := ws_ev ω.2 (P := fun _ ω' => Nh E.ρ ε (E.s ω.1 0) (E.s ω' 0)) fun ω' a1 a2 => (tow_cv E.K (fun k => E.hs _ (a1 k)) (E.hs _ ω.2) a2 hε).exists
  filter_upwards [ω.win m, ω.win E.w] with ω' h1 h2 z hz
  have hz' : z ∈ closure (E.V ω'.1) := by rw [V, E.loc _ _ h2]; exact hz
  rw [E.g_eq ω'.2 z hz', E.g_eq ω.2 z hz]
  exact (hm _ ω'.2 h1).2.2 z (cthickening_mono (by linarith [E.K.hρ]) _ (E.v_thick ω.2 hz))

section
variable {w : ℕ → Seqz b} {ω : Seqz b} (hw : Tendsto w atTop (𝓝 ω)) {z : ℕ → ℂ} {z₀ : ℂ} (hz : Tendsto z atTop (𝓝 z₀))
include hw hz

lemma g_lim (h : ∀ᶠ k in atTop, z k ∈ closure (E.V (w k).1)) : z₀ ∈ closure (E.V ω.1) ∧ Tendsto (fun k => E.g (w k).1 (z k)) atTop (𝓝 (E.g ω.1 z₀)) := by
  have h' : ∀ᶠ k in atTop, z k ∈ closure (E.V ω.1) := by
    filter_upwards [h, E.D_ev hw] with k h1 h2
    rwa [V, h2] at h1
  have h0 : z₀ ∈ closure (E.V ω.1) := isClosed_closure.mem_of_tendsto hz h'
  refine ⟨h0, ?_⟩
  have h1 : Tendsto (fun k => E.g ω.1 (z k)) atTop (𝓝 (E.g ω.1 z₀)) := ((fn_diff _).2 z₀ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz, h'⟩)
  have h2 : Tendsto (fun k => E.g (w k).1 (z k) - E.g ω.1 (z k)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hw.eventually (E.g_near ω (half_pos hε)), h'] with k k1 k2
    rw [dist_zero_right]
    exact (k1 _ k2).trans_lt (half_lt_self hε)
  simpa using h2.add h1

/-- limits of points that stay `j` steps in the closed domains stay `j` steps -/
lemma stay_lim {j : ℕ} (h : ∀ᶠ k in atTop, z k ∈ Stay (E.g (w k).1) (closure (E.V (w k).1)) j) : z₀ ∈ Stay (E.g ω.1) (closure (E.V ω.1)) j := by
  have key : ∀ i ≤ j, Tendsto (fun k => (E.g (w k).1)^[i] (z k)) atTop (𝓝 ((E.g ω.1)^[i] z₀)) ∧ (E.g ω.1)^[i] z₀ ∈ closure (E.V ω.1) := fun i => by
    induction i with
    | zero => exact fun _ => ⟨hz, (E.g_lim hw hz (h.mono fun k hk => hk 0 (Nat.zero_le _))).1⟩
    | succ i ih =>
      intro hi
      have h1 := (E.g_lim hw (ih (by omega)).1 (h.mono fun k hk => hk i (by omega))).2
      have h2 : Tendsto (fun k => (E.g (w k).1)^[i + 1] (z k)) atTop (𝓝 ((E.g ω.1)^[i + 1] z₀)) := by simpa only [iterate_succ_apply'] using h1
      exact ⟨h2, (E.g_lim hw h2 (h.mono fun k hk => hk (i + 1) hi)).1⟩
  exact fun i hi => (key i hi).2

/-- **to stay in the open domains for `j` steps is an open condition** -/
lemma stay_open {j : ℕ} (h : z₀ ∈ Stay (E.g ω.1) (E.V ω.1) j) : ∀ᶠ k in atTop, z k ∈ Stay (E.g (w k).1) (E.V (w k).1) j := by
  have ho := (E.op ω.2).1
  have key : ∀ i ≤ j, Tendsto (fun k => (E.g (w k).1)^[i] (z k)) atTop (𝓝 ((E.g ω.1)^[i] z₀)) ∧ ∀ᶠ k in atTop, (E.g (w k).1)^[i] (z k) ∈ E.V (w k).1 := fun i => by
    have ev : ∀ {u : ℕ → ℂ} {u₀ : ℂ}, Tendsto u atTop (𝓝 u₀) → u₀ ∈ E.V ω.1 → ∀ᶠ k in atTop, u k ∈ E.V (w k).1 := fun hu h0 => by
      filter_upwards [hu.eventually (ho.mem_nhds h0), E.D_ev hw] with k h1 h2
      rw [V, h2]; exact h1
    induction i with
    | zero => exact fun _ => ⟨hz, ev hz (h 0 (Nat.zero_le _))⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := (E.g_lim hw h1 (h2.mono fun k hk => subset_closure hk)).2
      have h4 : Tendsto (fun k => (E.g (w k).1)^[i + 1] (z k)) atTop (𝓝 ((E.g ω.1)^[i + 1] z₀)) := by simpa only [iterate_succ_apply'] using h3
      exact ⟨h4, ev h4 (h _ hi)⟩
  have : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (j + 1), (E.g (w k).1)^[i] (z k) ∈ E.V (w k).1 := (Finset.eventually_all _).2 fun i hi => (key i (by have := Finset.mem_range.1 hi; omega)).2
  exact this.mono fun k hk i hi => hk i (Finset.mem_range.2 (by omega))

omit hz in
/-- each point of the filled set is a limit of points of the filled sets -/
lemma k_lsc {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, E.Kω ω.1 ⊆ thickening ε (E.Kω (w k).1) :=
  (tow_kf E.K (fun k => E.hs _ (w k).2) (E.hs _ ω.2) (Seqz.tend.1 hw) hε).mono fun _ h => h.1

end

/-- a bound for the domains -/
lemma v_bdd (ω : Seqz b) {z : ℂ} (hz : z ∈ closure (E.V ω.1)) : ‖z‖ ≤ E.B := src_bdd E.K.hθ ((E.hs _ ω.2).pr 0).b₁ (E.v_src ω.2 hz)

/-- **the points that stay long are near the filled set** -/
lemma stay_thick {ε : ℝ} (hε : 0 < ε) : ∃ a, ∀ ω : Seqz b, Stay (E.g ω.1) (closure (E.V ω.1)) a ⊆ thickening ε (E.Kω ω.1) := by
  by_contra! hcon
  choose w hw using hcon
  choose z hz hz' using fun k => not_subset.1 (hw k)
  obtain ⟨φ, ω, z₀, hφ, l1, l2⟩ := Seqz.sub w (z := z) (B := E.B) fun k => E.v_bdd _ (hz k 0 (Nat.zero_le _))
  have h0 : z₀ ∈ E.Kω ω.1 := E.k_char ω.2 fun j => E.stay_lim l1 l2 (by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop j] with k hk using stay_mono hk (hz _))
  obtain ⟨k, k1, k2⟩ := ((E.k_lsc l1 (half_pos hε)).and (l2.eventually (ball_mem_nhds _ (half_pos hε)))).exists
  refine hz' _ (thickening_mono (add_halves ε).le _ (thickening_thickening_subset (ε / 2) (ε / 2) _ (mem_thickening_iff.2 ⟨z₀, k1 h0, k2⟩)))

/-- **neighborhoods of the filled sets of a definite size**, in the points that stay `j` steps -/
lemma thick_stay (j : ℕ) : ∃ ε > 0, ∀ ω : Seqz b, cthickening ε (E.Kω ω.1) ⊆ Stay (E.g ω.1) (E.V ω.1) j := by
  by_contra! hcon
  choose w hw using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  choose z hz hz' using fun k => not_subset.1 (hw k)
  have h1 : ∀ k, ∃ u ∈ E.Kω (w k).1, dist (z k) u ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have := hz k
    rw [(E.k_cpt (w k).2).cthickening_eq_biUnion_closedBall (by positivity)] at this
    simpa only [mem_iUnion, mem_closedBall, exists_prop] using this
  choose u hu hzu using h1
  obtain ⟨φ, ω, u₀, hφ, l1, l2⟩ := Seqz.sub w (z := u) (B := E.B) fun k => E.v_bdd _ (subset_closure (E.k_sub (w k).2 (hu k)))
  have h0 : u₀ ∈ E.Kω ω.1 := E.k_char ω.2 fun j => E.stay_lim l1 l2 (.of_forall fun k i _ => subset_closure (E.k_sub (w _).2 (E.k_iter (w _).2 (hu _) i).1))
  have l3 : Tendsto (fun k => z (φ k)) atTop (𝓝 u₀) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_triangle _ (u (φ k)) _).trans (add_le_add (hzu _) le_rfl)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.1 l2)
  obtain ⟨k, hk⟩ := (E.stay_open l1 l3 (j := j) fun i _ => E.k_sub ω.2 (E.k_iter ω.2 h0 i).1).exists
  exact hz' _ hk

/-- **comparison of near sequences** -/
lemma stay_ws {a : ℕ} (ha : ∀ ω : Seqz b, Stay (E.g ω.1) (closure (E.V ω.1)) a ⊆ E.V ω.1) (j : ℕ) : ∃ m, ∀ ω c : Seqz b, Ws ω.1 m c.1 → Stay (E.g ω.1) (closure (E.V ω.1)) (j + a) ⊆ Stay (E.g c.1) (E.V c.1) j := by
  by_contra! hcon
  choose w c h1 h2 using hcon
  choose z hz hz' using fun k => not_subset.1 (h2 k)
  obtain ⟨φ, ω, z₀, hφ, l1, l2⟩ := Seqz.sub w (z := z) (B := E.B) fun k => E.v_bdd _ (hz k 0 (Nat.zero_le _))
  have l3 : Tendsto (fun k => c (φ k)) atTop (𝓝 ω) := Seqz.tend.2 fun i => by
    filter_upwards [Seqz.tend.1 l1 i, hφ.tendsto_atTop.eventually_ge_atTop i.natAbs] with k k1 k2
    rw [← k1]
    exact h1 _ i (by rw [Int.abs_eq_natAbs]; exact_mod_cast k2)
  have h0 := E.stay_lim l1 l2 (.of_forall fun k => hz (φ k))
  obtain ⟨k, hk⟩ := (E.stay_open l3 l2 (j := j) fun i hi => ha ω fun l hl => by
    rw [← iterate_add_apply]; exact h0 _ (by omega)).exists
  exact hz' _ hk

end Core

end MLC.Ar

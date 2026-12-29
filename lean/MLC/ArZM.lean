module

public import MLC.ArZK
public import MLC.LgD
public import MLC.MxTB

@[expose] public section

/-! # Maps near a level are quadratic-like, with one bound

* `Nr r ε s R`: `R` is holomorphic on the points that stay `r` steps under `G s`, and `ε`-near `G s` there;
* **`near_ql`: one `ε` and one bound for all levels: such a map `R`, normalized, has a quadratic-like restriction, of definite modulus.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Funnel

variable {B δ θ : ℝ}

/-! ## 1. Moduli -/

/-- a compact set in a disk is surrounded by a ring of positive modulus -/
theorem modGE_disk {φ : ℂ → ℂ} {X T : Set ℂ} {a : ℂ} (h : Unif φ X a) (hX : Bornology.IsBounded X) (hT : IsCompact T) (hTX : T ⊆ X) : ∃ μ > 0, ModGE X T μ := by
  have hXo : IsOpen X := by rw [← h.image]; exact Pt.inj_open h.diff h.inj isOpen_ball
  -- a smaller disk
  obtain ⟨ρ, hρ, hρ1, hTρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ T ⊆ φ '' closedBall 0 ρ := by
    have h1 : IsCompact (invFunOn φ (ball 0 1) '' T) := by
      refine hT.image_of_continuousOn ((Pt.inv_holo h.diff h.inj isOpen_ball).continuousOn.mono ?_)
      rw [h.image]; exact hTX
    have h2 : invFunOn φ (ball 0 1) '' T ⊆ ball 0 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact invFunOn_mem (by have := hTX hz; rwa [← h.image] at this)
    obtain ⟨ρ, r1, r2⟩ : ∃ ρ < 1, ∀ w ∈ invFunOn φ (ball 0 1) '' T, ‖w‖ ≤ ρ := by
      rcases T.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, by simp⟩
      obtain ⟨w, hw, hmax⟩ := h1.exists_isMaxOn (hne.image _) continuous_norm.continuousOn
      exact ⟨‖w‖, mem_ball_zero_iff.1 (h2 hw), fun v hv => hmax hv⟩
    refine ⟨max ρ (1 / 2), by positivity, max_lt r1 (by norm_num), fun z hz => ⟨invFunOn φ (ball 0 1) z, mem_closedBall_zero_iff.2 ((r2 _ (mem_image_of_mem _ hz)).trans (le_max_left _ _)), ?_⟩⟩
    exact invFunOn_eq (by have := hTX hz; rwa [← h.image] at this)
  set m : ℝ := Real.log (1 / ρ) / (2 * Real.pi) with hm
  have m0 : 0 < m := div_pos (Real.log_pos (one_lt_one_div hρ hρ1)) (by positivity)
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have nE : ∀ z, ‖(ρ : ℂ) * Funnel.ex z‖ = ρ * Real.exp (2 * Real.pi * z.im) := fun z => by rw [norm_mul, norm_ex, norm_real, Real.norm_of_nonneg hρ.le]
  have hb : ∀ z : ℂ, z ∈ S m ↔ ρ < ‖(ρ : ℂ) * Funnel.ex z‖ ∧ ‖(ρ : ℂ) * Funnel.ex z‖ < 1 := fun z => by
    rw [nE]
    have h1 : ρ < ρ * Real.exp (2 * Real.pi * z.im) ↔ 0 < z.im := by
      rw [lt_mul_iff_one_lt_right hρ, Real.one_lt_exp_iff]; exact mul_pos_iff_of_pos_left (by positivity)
    have h2 : ρ * Real.exp (2 * Real.pi * z.im) < 1 ↔ z.im < m := by
      rw [← lt_div_iff₀' hρ, ← Real.lt_log_iff_exp_lt (by positivity), hm, lt_div_iff₀ (by positivity), mul_comm]
    rw [h1, h2]; rfl
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hM : IsMod (X \ φ '' closedBall 0 ρ) m := by
    have mE : MapsTo (fun z => (ρ : ℂ) * Funnel.ex z) (S m) (ball 0 1) := fun z hz => mem_ball_zero_iff.2 ((hb z).1 hz).2
    refine ⟨m0, fun z => φ (ρ * Funnel.ex z), ⟨h.diff.comp (by unfold Funnel.ex; fun_prop) mE, fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [(collar_ex (z.im + 1)).period z ⟨hz.1, by linarith⟩]
    · exact Funnel.ex_inj (mul_left_cancel₀ hρc (h.inj (mE hz) (mE hw) e))
    · rw [← h.image]; exact mem_image_of_mem φ (mE hz)
    · rintro ⟨v, hv, e⟩
      have := h.inj (hsub hv) (mE hz) e
      rw [this, mem_closedBall_zero_iff] at hv
      exact absurd ((hb z).1 hz).1 (not_lt.2 hv)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨by rw [← h.image]; exact mem_image_of_mem φ (mE hz), ?_⟩
        rintro ⟨v, hv, e⟩
        have := h.inj (hsub hv) (mE hz) e
        rw [this, mem_closedBall_zero_iff] at hv
        exact absurd ((hb z).1 hz).1 (not_lt.2 hv)
      · rintro u ⟨hu, hn⟩
        rw [← h.image] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        have v1 : ρ < ‖v‖ := by by_contra! h; exact hn (mem_image_of_mem φ (mem_closedBall_zero_iff.2 h))
        have v0 : v ≠ 0 := norm_pos_iff.1 (hρ.trans v1)
        obtain ⟨z, hz⟩ := Funnel.ex_surj (div_ne_zero v0 hρc)
        have e : (ρ : ℂ) * Funnel.ex z = v := by rw [hz, mul_div_cancel₀ _ hρc]
        exact ⟨z, (hb z).2 (by rw [e]; exact ⟨v1, mem_ball_zero_iff.1 hv⟩), by simp only [e]⟩
  have hc := h.diff.continuousOn.mono hsub
  have hKX : φ '' closedBall 0 ρ ⊆ X := by rw [← h.image]; exact image_mono hsub
  exact ⟨m, m0, (modGE_of_isMod hXo hX hKX ((isCompact_closedBall _ _).image_of_continuousOn hc) (((convex_closedBall (0 : ℂ) ρ).isConnected ⟨0, by simp [hρ.le]⟩).image _ hc) hM).anti hTρ⟩

/-! ## 2. Near maps -/

/-- `R` is holomorphic on the points that stay `r` steps, and `ε`-near `G s` there -/
structure Nr (r : ℕ) (ε : ℝ) (s : Co) (R : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ R (Stay (G s) (src s) r)
  near : ∀ z ∈ Stay (G s) (src s) r, ‖R z - G s z‖ ≤ ε

/-- what `near_ql` says about one map -/
def Rs (r r₃ : ℕ) (μ : ℝ) (s : Co) (R : ℂ → ℂ) : Prop :=
  ∃ U V, QL R U V ∧ Stay (G s) (src s) r₃ ⊆ U ∧ U ⊆ Stay (G s) (src s) r ∧ V ⊆ Stay (G s) (src s) r ∧ ∃ X Y, Ck.JQL R X Y ∧ Kf R X = Kf R U ∧ Mx.ModGe X Y μ ∧ Y ⊆ V

section
variable {S : ℕ → Co} {s : Co} {R : ℕ → ℂ → ℂ} {ε : ℕ → ℝ} {r : ℕ}

/-- near maps with errors tending to `0` converge -/
lemma nr_unif (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (hR : ∀ k, Nr r (ε k) (S k) (R k)) (hε : Tendsto ε atTop (𝓝 0)) {C : Set ℂ} (hC : IsCompact C) (hCs : C ⊆ src s)
    (hC' : ∀ᶠ k in atTop, C ⊆ Stay (G (S k)) (src (S k)) r) : TendstoUniformlyOn R (G s) atTop C := by
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (box_cpt hδ hS hs hl C hCs hC).2 (η / 2) (by positivity), hC', hε.eventually (gt_mem_nhds (by positivity : 0 < η / 2))] with k h1 h2 h3 z hz
  have h4 := (hR k).near z (h2 hz)
  rw [← dist_eq_norm, dist_comm] at h4
  linarith [dist_triangle (G s z) (G (S k) z) (R k z), h1 z hz]

theorem near_seq (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {y : M} (hc : Cls y (G s) (src s)) (hR : ∀ k, Nr r (ε k) (S k) (R k)) (hε : Tendsto ε atTop (𝓝 0)) (hn : ∀ k, Nrm (R k)) :
    ∃ r₃ μ, 0 < μ ∧ ∀ᶠ k in atTop, Rs r r₃ μ (S k) (R k) := by
  have hQ := ql_G hθ hs
  have h0 := hc.1
  obtain ⟨O, o1, o2, o3⟩ := sub_stay hδ hθ hS hs hl h0 r
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_open_between_and_isCompact_closure hQ.isCompact_Kf (o1.inter (stay_dom hQ h0 r).1) (subset_inter o2 (kf_stay r))
  have hEs : closure E ⊆ src s := fun z hz => (e3 hz).2 0 (Nat.zero_le _)
  have hEev : ∀ᶠ k in atTop, closure E ⊆ Stay (G (S k)) (src (S k)) r := o3.mono fun k hk z hz => hk (e3 hz).1
  have hun := nr_unif hδ hS hs hl hR hε e4 hEs hEev
  obtain ⟨U, Q, h₀, ψ, φ, ρ, Sl, -, b1, b2, b3⟩ := exists_slice hQ (nrm_G hδ hs) hc e1 e2
  have hUE : closure U ⊆ E := b1.trans inter_subset_left
  obtain ⟨T, t1, t2, t3⟩ := good_near Sl
  obtain ⟨η, hη, t4⟩ := Metric.eventually_nhds_iff_ball.1 t3
  have hmate := mate_eq (L := atTop) (G := R) hQ (Subset.refl E) (subset_closure.trans hEs) (hun.mono subset_closure) (hEev.mono fun k hk => ⟨(hR k).diff.mono (subset_closure.trans hk), hn k⟩) Sl e1 hUE (fun z hz => b3 z (subset_closure hz)) hη
  -- the filled set is in the source
  have hcs : ∀ h : Tan U, cs (fn h) U Q ⊆ U := fun h z hz => (cs_subset _ _ _ hz).1
  have hq0 : QL (G s) (cs (fn h₀) U Q) Q := Sl.ql.congr fun z hz => b3 z (subset_closure (hcs _ hz))
  have hKcs : Kf (G s) (src s) ⊆ cs (fn h₀) U Q := by
    have := McM.mcm511 _ _ _ _ _ hQ hq0 fun z hz => (b1 (subset_closure (hcs _ hz))).2
    rw [← this]; exact Kf_subset
  obtain ⟨O₂, c1, c2, c3, c4⟩ := exists_open_between_and_isCompact_closure hQ.isCompact_Kf hq0.isOpen hKcs
  have hO₂T : closure O₂ ⊆ T := c3.trans (subset_closure.trans (t4 h₀ (mem_ball_self hη)).sub)
  have hO₂U : closure O₂ ⊆ closure U := c3.trans ((hcs _).trans subset_closure)
  have hQo : IsOpen Q := by
    obtain ⟨⟨ψ', φ', -, u, -⟩, -⟩ := Sl.ql
    exact HC.isOpen_unif u
  have himg : IsCompact (G s '' closure O₂) := c4.image_of_continuousOn ((G_diff hs).continuousOn.mono (hO₂U.trans fun z hz => (b1 hz).2))
  obtain ⟨η₂, g1, g2⟩ := himg.exists_thickening_subset_open hQo (by rintro _ ⟨z, hz, rfl⟩; exact hq0.mapsTo (c3 hz))
  have hmap : ∀ᶠ k in atTop, ∀ z ∈ closure O₂, R k z ∈ Q := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hun.mono ((hO₂U.trans hUE).trans subset_closure)) η₂ g1] with k hk z hz
    exact g2 (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, by rw [dist_comm]; exact hk z hz⟩)
  obtain ⟨r₃, hr₃⟩ := stay_sub hδ hθ hS hs hl c1 c2
  -- the modulus
  obtain ⟨φQ, aQ, uQ⟩ : ∃ φ a, Unif φ Q a := by
    obtain ⟨⟨ψ', φ', -, u, -⟩, -⟩ := Sl.ql
    exact ⟨_, _, u⟩
  have hQE : Q ⊆ E := (subset_closure.trans Sl.subQ).trans (subset_closure.trans hUE)
  have hQb : Bornology.IsBounded Q := e4.isBounded.subset (hQE.trans subset_closure)
  obtain ⟨μ, hμ, hmod⟩ := modGE_disk uQ hQb t1 t2
  refine ⟨r₃, μ / 2, by positivity, ?_⟩
  filter_upwards [hmate, hmap, hr₃, hEev] with k hk h2 h3 h4
  obtain ⟨m, m1, m2, -⟩ := hk
  have hgood := t4 m m1
  have e : EqOn (fn m) (R k) (cs (fn m) U Q) := fun z hz => m2 z (subset_closure (hcs _ hz))
  have hql := hgood.ql.congr e
  obtain ⟨X, Y, j1, j2, j3, j4⟩ := Mx.jql_mod hql hQb hμ (hmod.anti hgood.sub)
  refine ⟨_, Q, hql, fun z hz => ?_, fun z hz => h4 (subset_closure (hUE (subset_closure (hcs _ hz)))), fun z hz => h4 (subset_closure (hQE hz)), X, Y, j1, j2, j3, j4⟩
  have hz2 := subset_closure (h3 hz)
  exact hgood.full z (hO₂T hz2) (by rw [m2 z (hO₂U hz2)]; exact h2 z hz2)

end

/-- one `ε` and one modulus for all levels -/
theorem near_rs (hδ : 0 < δ) (hθ : θ < 1) (r : ℕ) : ∃ ε > 0, ∃ (r₃ : ℕ) (μ : ℝ), 0 < μ ∧ ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → ∀ R, Nr r ε s R → Nrm R → Rs r r₃ μ s R := by
  by_contra! hcon
  choose S hS y hc R hR hn hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity) k (1 / ((k : ℝ) + 1)) (by positivity)
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨s, y₀⟩, hp, φ, hφ, hl⟩ := ((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).tendsto_subseq (x := fun k => (S k, y k)) fun k => ⟨hS k, mem_univ _⟩
  have l1 : Tendsto (fun k => S (φ k)) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hl
  have hε : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨r₃, μ, hμ, hev⟩ := near_seq hδ hθ (fun k => hS _) hp.1 l1 (limclass TnE.lyu413 hδ hθ (fun k => hS _) hp.1 l1 l2 fun k => hc _) (fun k => hR (φ k)) hε fun k => hn _
  obtain ⟨k, ⟨U, V, h1, h2, h3, h4, X, Y, h5, h6, h7, h8⟩, h9, h10⟩ := (hev.and ((hφ.tendsto_atTop.eventually_ge_atTop r₃).and (hε.eventually (gt_mem_nhds hμ)))).exists
  exact hne _ ⟨U, V, h1, (stay_mono h9).trans h2, h3, h4, X, Y, h5, h6, h7.mono h10.le, h8⟩

/-- **one `ε` and one bound for all levels** -/
theorem near_ql (hδ : 0 < δ) (hθ : θ < 1) (r : ℕ) : ∃ ε > 0, ∃ (r₃ : ℕ) (B' δ' θ' : ℝ), 0 < δ' ∧ θ' < 1 ∧ ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → ∀ R, Nr r ε s R → Nrm R →
    ∃ U V, QL R U V ∧ Stay (G s) (src s) r₃ ⊆ U ∧ U ⊆ Stay (G s) (src s) r ∧ V ⊆ Stay (G s) (src s) r ∧ (0 ∈ Kf R U → ∃ s' ∈ Box B' δ' θ', src s' ⊆ V ∧ tgt s' ⊆ V ∧ EqOn (G s') R (src s') ∧ Kf (G s') (src s') = Kf R U) := by
  obtain ⟨ε, hε, r₃, μ, hμ, H⟩ := near_rs hδ hθ (B := B) r
  obtain ⟨B', δ', θ', hδ', hθ', H'⟩ := box_of hμ
  refine ⟨ε, hε, r₃, B', δ', θ', hδ', hθ', fun s hs y hc R hR hn => ?_⟩
  obtain ⟨U, V, h1, h2, h3, h4, X, Y, h5, h6, ⟨m, h7, h7'⟩, h8⟩ := H s hs y hc R hR hn
  refine ⟨U, V, h1, h2, h3, h4, fun h0 => ?_⟩
  obtain ⟨s', k1, k2, k3, k4, k5⟩ := H' R X Y m h5.ql hn h7' h7 (by rw [h6]; exact h0)
  exact ⟨s', k1, (k2.trans (subset_closure.trans h5.ql.2.2)).trans h8, k3.trans h8, k4, k5.trans h6⟩

end MLC.Ar

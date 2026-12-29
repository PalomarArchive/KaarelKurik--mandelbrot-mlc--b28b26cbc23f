module

public import MLC.LgC
public import MLC.LyB2
public import MLC.PbEA
public import MLC.RdA
public import MLC.SlodE
public import MLC.BdG

@[expose] public section

/-! # Area of the boundary of `M`, V: null sets and holomorphic motions

General theory for the transport of null sets by holonomy maps.
* `motion_null`: the time maps of a holomorphic motion take null sets to null sets (Slodkowski, Bers-Royden);
* `simple_of_disj`: **transversality is free.** Graphs `m n → m₀`, disjoint from the graph of `m₀`, each with at most one zero: then the zero of `m₀` is simple;
* `curve_fam`: for a family of disjoint graphs `m x` near a graph `m₀` with a simple zero at `0`: a holomorphic motion from the heights `m x 0` to the zeros;
* `fam_null`: so the set of the heights `m x 0` is null if and only if the set of the zeros is null. -/

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.Ly

/-! ## 1. Time maps of motions -/

section
open scoped unitInterval

/-- a time map of a motion is quasiconformal in the geometric sense -/
lemma motion_geo {H : ℂ → ℂ ≃ₜ ℂ} {a b : ℂ} {R : ℝ} (hR : 0 < R) (hb : ‖b - a‖ ≤ R / 2) (h0 : H a = Homeomorph.refl ℂ) (hc : ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (ball a R ×ˢ univ))
    (hq : Centers.Qc 3 (H b)) : ∃ K, NoWanderingDomains.IsQCGeometric (H b) K := by
  have E : BaseFacts := Fbr.base
  obtain ⟨S, -, hS⟩ := RingD.wq E.unif (extRiemann E.riemann) (κ := 3) (by norm_num)
  have h1 := Str.of_wq (H b).continuous (H b).injective (hS _ hq)
  have hin : ∀ s : I, a + (s : ℝ) * (b - a) ∈ ball a R := fun s => by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    have := mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg (b - a)); linarith
  have hF : ContinuousOn (fun q : I × ℂ => H (a + ((q.1 : ℝ) : ℂ) * (b - a)) q.2) (univ ×ˢ univ) := by
    have h3 : Continuous fun q : I × ℂ => (a + ((q.1 : ℝ) : ℂ) * (b - a), q.2) := by fun_prop
    exact hc.comp h3.continuousOn fun q _ => ⟨hin q.1, trivial⟩
  have hi : ∀ s : I, InjOn (H (a + ((s : ℝ) : ℂ) * (b - a))) univ := fun s => (H _).injective.injOn
  have hw : PlanarPairs.WindAt (H (a + (((0 : I) : ℝ) : ℂ) * (b - a))) 0 1 := by
    have e : a + (((0 : I) : ℝ) : ℂ) * (b - a) = a := by simp
    rw [e, h0]; exact Rd.wind_of_geo Rd.qc_refl 0 one_pos
  have h2 := PlanarPairs.orient_family (A := univ) (H := fun (s : I) z => H (a + ((s : ℝ) : ℂ) * (b - a)) z) isOpen_univ isPreconnected_univ hF hi (s₀ := 0) (z₀ := 0) (r₀ := 1) one_pos (subset_univ _) hw 1
  have e1 : a + (((1 : I) : ℝ) : ℂ) * (b - a) = b := by simp
  obtain ⟨r, hr, -, h4⟩ := h2 0 trivial
  refine Pb.geo_of (H b) (E := ∅) finite_empty (by simpa using h1) (z₀ := 0) hr ?_
  rw [e1] at h4
  exact h4

end

/-- **time maps of motions take null sets to null sets** -/
theorem motion_null {X : Type*} {S : Set X} {ψ : X → ℂ → ℂ} {a b : ℂ} {R : ℝ} (hR : 0 < R) (hb : ‖b - a‖ ≤ R / 2) (hd : ∀ x ∈ S, DifferentiableOn ℂ (ψ x) (ball a R))
    (hi : ∀ u ∈ ball a R, InjOn (fun x => ψ x u) S) (h0 : volume ((fun x => ψ x a) '' S) = 0) : volume ((fun x => ψ x b) '' S) = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · simp
  have : Nonempty X := ⟨x₀⟩
  set A := (fun x => ψ x a) '' S
  set e := Function.invFunOn (fun x => ψ x a) S
  have e1 : ∀ z ∈ A, e z ∈ S ∧ ψ (e z) a = z := fun z hz => ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hSch : Near.Schottky := Fbr.base.schottky
  obtain ⟨H, k1, k2, k3, -, k5⟩ := Slod.motionExt hSch (BersR.motionQc hSch) A a R (fun u z => ψ (e z) u) hR (fun z hz => hd _ (e1 z hz).1)
    (fun u hu z hz z' hz' h => by rw [← (e1 z hz).2, ← (e1 z' hz').2, hi u hu (e1 z hz).1 (e1 z' hz').1 h]) fun z hz => (e1 z hz).2
  obtain ⟨K, hK⟩ := motion_geo hR hb k2 k3 (k5 b hb)
  have h2 : volume (H b '' A) = 0 := by
    have := TnE.ae_symm hK (measure_eq_zero_iff_ae_notMem.1 h0)
    refine measure_mono_null ?_ (ae_iff.1 this)
    rintro _ ⟨z, hz, rfl⟩; simpa using hz
  have hbm : b ∈ ball a R := mem_ball_iff_norm.2 (by linarith)
  refine measure_mono_null ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  have hz : ψ x a ∈ A := mem_image_of_mem _ hx
  refine ⟨ψ x a, hz, ?_⟩
  rw [k1 _ hz b hbm, hi a (mem_ball_self hR) (e1 _ hz).1 hx (e1 _ hz).2]

/-! ## 2. Transversality is free -/

/-- a holomorphic function divided by a power of `s - c`, at a zero of at least that order -/
lemma factor {B : Set ℂ} (hB : IsOpen B) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F B) {c : ℂ} (hc : c ∈ B) {k : ℕ} (hk : analyticOrderNatAt F c = k) (hk0 : k ≠ 0) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U B ∧ U c ≠ 0 ∧ ∀ s, s ∈ B → F s = (s - c) ^ k * U s := by
  classical
  have ha : AnalyticAt ℂ F c := hF.analyticAt (hB.mem_nhds hc)
  have hfin : analyticOrderAt F c ≠ ⊤ := fun h => hk0 (by rw [← hk, analyticOrderNatAt, h]; rfl)
  obtain ⟨g, g1, g2, g3⟩ := (ha.analyticOrderNatAt_eq_iff hfin).1 hk
  have key : ∀ᶠ s in 𝓝 c, (if s = c then g c else F s / (s - c) ^ k) = g s := by
    filter_upwards [g3] with s hs
    split_ifs with h
    · rw [h]
    · rw [hs, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.2 h))]
  refine ⟨fun s => if s = c then g c else F s / (s - c) ^ k, fun s hs => ?_, by simpa using g2, fun s hs => ?_⟩
  · rcases eq_or_ne s c with rfl | h
    · exact (g1.differentiableAt.congr_of_eventuallyEq key).differentiableWithinAt
    · have h1 : DifferentiableAt ℂ (fun s => F s / (s - c) ^ k) s := (hF.differentiableAt (hB.mem_nhds hs)).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 h))
      refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds h] with w hw using ite_eq_right hw
  · by_cases h : s = c
    · have h1 := g3.self_of_nhds
      rw [h, h1, sub_self, zero_pow hk0, zero_smul, zero_mul]
    · simp only [ite_eq_right h]
      rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 h))]

/-- a root of `(w - 1) ^ k = w ^ k` -/
lemma exists_root {k : ℕ} (hk : 2 ≤ k) : ∃ w : ℂ, (w - 1) ^ k = w ^ k := by
  obtain ⟨ω, h1⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω k := ⟨_, Complex.isPrimitiveRoot_exp k (by omega)⟩
  have h2 : 1 - ω ≠ 0 := sub_ne_zero.2 (h1.ne_one (by omega)).symm
  refine ⟨1 / (1 - ω), ?_⟩
  rw [show 1 / (1 - ω) - 1 = ω * (1 / (1 - ω)) by field_simp; ring, mul_pow, h1.pow_eq_one, one_mul]

/-- the count of the zeros in a disk that contains one zero -/
lemma count_one {F : ℂ → ℂ} {B : Set ℂ} (hF : ∀ z ∈ B, AnalyticAt ℂ F z) {s : ℂ} (hs : s ∈ B) (h : ∀ z ∈ B, F z = 0 → z = s) : ∑ᶠ z ∈ B, analyticOrderNatAt F z = analyticOrderNatAt F s := by
  rw [finsum_eq_single _ s fun z hz => ?_]
  · simp [hs]
  · by_cases hzB : z ∈ B
    · have h1 : analyticOrderNatAt F z = 0 := by
        rw [analyticOrderNatAt, (hF z hzB).analyticOrderAt_eq_zero.2 fun h2 => hz (h z hzB h2)]; rfl
      simp [h1]
    · simp [hzB]

/-- **Transversality is free**: if graphs that are disjoint from the graph of `m₀` converge to it, and each has at most one zero, then the zero of `m₀` is simple. -/
theorem simple_of_disj {δ : ℝ} (hδ : 0 < δ) {m : ℕ → ℂ → ℂ} {m₀ : ℂ → ℂ} (hm : ∀ n, DifferentiableOn ℂ (m n) (ball 0 δ)) (hm₀ : DifferentiableOn ℂ m₀ (ball 0 δ))
    (hl : TendstoLocallyUniformlyOn m m₀ atTop (ball 0 δ)) (h0 : m₀ 0 = 0) (hz₀ : ∀ s ∈ ball (0 : ℂ) δ, m₀ s = 0 → s = 0)
    (hzn : ∀ n, ∀ s ∈ ball (0 : ℂ) δ, ∀ s' ∈ ball (0 : ℂ) δ, m n s = 0 → m n s' = 0 → s = s') (hd : ∀ n, ∀ s ∈ ball (0 : ℂ) δ, m n s ≠ m₀ s) : deriv m₀ 0 ≠ 0 := by
  intro hder
  have hBo : IsOpen (ball (0 : ℂ) δ) := isOpen_ball
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  have ha₀ : AnalyticAt ℂ m₀ 0 := hm₀.analyticAt (hBo.mem_nhds h0m)
  -- the order at `0`
  have hfin : analyticOrderAt m₀ 0 ≠ ⊤ := fun h => by
    rw [analyticOrderAt_eq_top] at h
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hBo.mem_nhds h0m))
    have h2 : ((ε / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ε := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have h3 := hz₀ _ (h1 _ h2).2 (h1 _ h2).1
    rw [Complex.ofReal_eq_zero] at h3; linarith
  set k := analyticOrderNatAt m₀ 0 with hk
  have hk2 : 2 ≤ k := by
    have h1 : k ≠ 0 := fun h => by
      have := (ha₀.analyticOrderNatAt_eq_iff hfin (n := 0)).1 (hk ▸ h)
      obtain ⟨g, -, g2, g3⟩ := this
      have := g3.self_of_nhds
      rw [h0, pow_zero, one_smul] at this; exact g2 this.symm
    have h2 : k ≠ 1 := fun h => by
      obtain ⟨g, g1, g2, g3⟩ := (ha₀.analyticOrderNatAt_eq_iff hfin (n := 1)).1 (hk ▸ h)
      have h3 : HasDerivAt (fun s => (s - 0) ^ 1 • g s) (g 0) 0 := by
        have h4 := (((hasDerivAt_id' (0 : ℂ)).sub_const 0).pow 1).mul g1.differentiableAt.hasDerivAt
        exact h4.congr_deriv (by simp)
      exact g2 ((h3.congr_of_eventuallyEq g3).deriv.symm.trans hder)
    omega
  have hk0 : k ≠ 0 := by omega
  obtain ⟨U₀, u1, u2, u3⟩ := factor hBo hm₀ h0m hk.symm hk0
  -- zeros of the graphs near `0`
  have hcnt : ∀ r, 0 < r → r < δ → ∀ᶠ n in atTop, ∃ s ∈ ball (0 : ℂ) r, m n s = 0 ∧ analyticOrderNatAt (m n) s = k := fun r hr hrδ => by
    have hs : closedBall (0 : ℂ) r ⊆ ball 0 δ := closedBall_subset_ball hrδ
    have h1 := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq ((hm₀.analyticOnNhd hBo).mono hs) (Eventually.of_forall fun n => ((hm n).analyticOnNhd hBo).mono hs)
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hBo).1 hl _ (sphere_subset_closedBall.trans hs) (isCompact_sphere _ _)) (fun z hz h => by
        rw [hz₀ z (hs (sphere_subset_closedBall hz)) h, mem_sphere, dist_self] at hz; exact hr.ne hz)
    have h2 := count_one (fun z hz => hm₀.analyticAt (hBo.mem_nhds (hs (ball_subset_closedBall hz)))) (mem_ball_self hr) fun z hz h => hz₀ z (hs (ball_subset_closedBall hz)) h
    filter_upwards [h1] with n hn
    rw [h2, ← hk] at hn
    obtain ⟨s, hsb, h3⟩ := exists_ne_zero_of_finsum_mem_ne_zero (hn.trans_ne hk0)
    have h4 : m n s = 0 := by
      by_contra h5
      refine h3 ?_
      rw [analyticOrderNatAt, ((hm n).analyticAt (hBo.mem_nhds (hs (ball_subset_closedBall hsb)))).analyticOrderAt_eq_zero.2 h5]; rfl
    refine ⟨s, hsb, h4, ?_⟩
    rw [← hn, count_one (fun z hz => (hm n).analyticAt (hBo.mem_nhds (hs (ball_subset_closedBall hz)))) hsb fun z hz h => hzn n z (hs (ball_subset_closedBall hz)) s (hs (ball_subset_closedBall hsb)) h h4]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hcnt (δ / 2) (half_pos hδ) (half_lt_self hδ))
  choose! s hs1 hs2 hs3 using hN
  have hsδ : ∀ n ≥ N, s n ∈ ball (0 : ℂ) δ := fun n hn => ball_subset_ball (by linarith) (hs1 n hn)
  have hs0 : ∀ n ≥ N, s n ≠ 0 := fun n hn h => hd n 0 h0m (by have h1 := hs2 n hn; rw [h] at h1; rw [h1, h0])
  have hslim : Tendsto s atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcnt (min ε (δ / 2)) (by positivity) ((min_le_right _ _).trans_lt (half_lt_self hδ)), eventually_ge_atTop N] with n ⟨t, t1, t2, _⟩ hn
    have h1 := mem_ball.1 t1
    rw [hzn n t (ball_subset_ball ((min_le_right _ _).trans (by linarith)) t1) (s n) (hsδ n hn) t2 (hs2 n hn)] at h1
    exact h1.trans_le (min_le_left _ _)
  have hfac : ∀ n, ∃ U : ℂ → ℂ, N ≤ n → DifferentiableOn ℂ U (ball 0 δ) ∧ ∀ z ∈ ball (0 : ℂ) δ, m n z = (z - s n) ^ k * U z := fun n => by
    by_cases hn : N ≤ n
    · obtain ⟨U, a1, -, a3⟩ := factor hBo (hm n) (hsδ n hn) (hs3 n hn) hk0
      exact ⟨U, fun _ => ⟨a1, a3⟩⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose U hU using hfac
  -- the quotients converge uniformly near `0`
  have hr : closedBall (0 : ℂ) (δ / 2) ⊆ ball 0 δ := closedBall_subset_ball (half_lt_self hδ)
  have hsph : TendstoUniformlyOn U U₀ atTop (sphere 0 (δ / 2)) := by
    refine jt_unif (isCompact_sphere _ _) (u1.continuousOn.mono (sphere_subset_closedBall.trans hr)) fun z hz => ?_
    have hzδ := hr (sphere_subset_closedBall hz)
    have hz0 : z ≠ 0 := fun h => by rw [h, mem_sphere, dist_self] at hz; linarith
    have b1 : Tendsto (fun u : ℕ × ℂ => m u.1 u.2) (atTop ×ˢ 𝓝 z) (𝓝 (m₀ z)) := by
      have := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hl) z hzδ
      rw [hBo.nhdsWithin_eq hzδ] at this
      have h3 : Tendsto (fun u : ℕ × ℂ => m₀ u.2) (atTop ×ˢ 𝓝 z) (𝓝 (m₀ z)) := (hm₀.differentiableAt (hBo.mem_nhds hzδ)).continuousAt.tendsto.comp tendsto_snd
      exact h3.congr_uniformity this
    have b2 : Tendsto (fun u : ℕ × ℂ => (u.2 - s u.1) ^ k) (atTop ×ˢ 𝓝 z) (𝓝 ((z - 0) ^ k)) := ((tendsto_snd.sub (hslim.comp tendsto_fst)).pow k)
    have b3 : (z - 0) ^ k ≠ 0 := pow_ne_zero _ (by rwa [sub_zero])
    have b4 := b1.div b2 b3
    have b5 : m₀ z / (z - 0) ^ k = U₀ z := by rw [u3 z hzδ, mul_div_cancel_left₀ _ b3]
    rw [b5] at b4
    refine b4.congr' ?_
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop N), tendsto_snd.eventually (hBo.mem_nhds hzδ), b2.eventually_ne b3] with u c1 c2 c3
    rw [Pi.div_apply, (hU u.1 c1).2 _ c2, mul_div_cancel_left₀ _ c3]
  have hUl : Tendsto (fun u : ℕ × ℂ => U u.1 u.2) (atTop ×ˢ 𝓝 0) (𝓝 (U₀ 0)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have c0 : Tendsto U₀ (𝓝 0) (𝓝 (U₀ 0)) := (u1.differentiableAt (hBo.mem_nhds h0m)).continuousAt
    filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformlyOn_iff.1 hsph (ε / 2) (half_pos hε)), tendsto_fst.eventually (eventually_ge_atTop N), tendsto_snd.eventually (ball_mem_nhds (0 : ℂ) (half_pos hδ)),
      tendsto_snd.eventually (Metric.tendsto_nhds.1 c0 (ε / 2) (half_pos hε))] with u c1 c2 c3 c4
    have c5 := norm_le_of_forall_mem_frontier_norm_le (f := fun z => U u.1 z - U₀ z) (U := ball (0 : ℂ) (δ / 2)) (C := ε / 2) isBounded_ball ((((hU u.1 c2).1.sub u1).mono hr).diffContOnCl_ball subset_rfl)
      (fun z hz => by
        rw [frontier_ball _ (half_pos hδ).ne'] at hz
        have := c1 z hz
        rw [dist_comm, dist_eq_norm] at this; exact this.le) (subset_closure c3)
    rw [dist_eq_norm] at c4 ⊢
    calc ‖U u.1 u.2 - U₀ 0‖ = ‖(U u.1 u.2 - U₀ u.2) + (U₀ u.2 - U₀ 0)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
  -- the difference, at the scale of the zero
  set e : ℕ → ℂ → ℂ := fun n w => (w - 1) ^ k * U n (s n * w) - w ^ k * U₀ (s n * w)
  set P : ℂ → ℂ := fun w => (w - 1) ^ k * U₀ 0 - w ^ k * U₀ 0
  have hsw : ∀ w : ℂ, Tendsto (fun u : ℕ × ℂ => s u.1 * u.2) (atTop ×ˢ 𝓝 w) (𝓝 0) := fun w => by simpa using (hslim.comp tendsto_fst).mul (tendsto_snd (f := atTop (α := ℕ)) (g := 𝓝 w))
  have hPd : Differentiable ℂ P := by fun_prop
  have he : TendstoLocallyUniformlyOn e P atTop univ := by
    refine jt_loc hPd.continuous.continuousOn fun w _ => ?_
    have c1 : Tendsto (fun u : ℕ × ℂ => U u.1 (s u.1 * u.2)) (atTop ×ˢ 𝓝 w) (𝓝 (U₀ 0)) := hUl.comp (tendsto_fst.prodMk (hsw w))
    have c2 : Tendsto (fun u : ℕ × ℂ => U₀ (s u.1 * u.2)) (atTop ×ˢ 𝓝 w) (𝓝 (U₀ 0)) := (u1.differentiableAt (hBo.mem_nhds h0m)).continuousAt.tendsto.comp (hsw w)
    exact (((tendsto_snd.sub_const 1).pow k).mul c1).sub ((tendsto_snd.pow k).mul c2)
  have hloc : ∀ w ∈ (univ : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop, DifferentiableOn ℂ (e n) (ball w r) ∧ ∀ w' ∈ ball w r, e n w' ≠ 0 := fun w _ => by
    have h1 : ∀ᶠ n in atTop, ∀ w' ∈ ball w 1, s n * w' ∈ ball (0 : ℂ) δ := by
      have h2 : Tendsto (fun n => ‖s n‖ * (‖w‖ + 1)) atTop (𝓝 0) := by simpa using hslim.norm.mul_const (‖w‖ + 1)
      filter_upwards [h2.eventually_lt_const hδ] with n hn w' hw'
      rw [mem_ball_zero_iff, norm_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hn
      have := norm_add_le (w' - w) w
      rw [sub_add_cancel] at this
      have := mem_ball_iff_norm.1 hw'; linarith
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [h1, eventually_ge_atTop N] with n hn hnN
    refine ⟨fun w' hw' => ?_, fun w' hw' h3 => ?_⟩
    · have d1 : DifferentiableAt ℂ (fun w => U n (s n * w)) w' := (((hU n hnN).1.differentiableAt (hBo.mem_nhds (hn w' hw'))).comp w' (by fun_prop : DifferentiableAt ℂ (fun w => s n * w) w'))
      have d2 : DifferentiableAt ℂ (fun w => U₀ (s n * w)) w' := ((u1.differentiableAt (hBo.mem_nhds (hn w' hw'))).comp w' (by fun_prop : DifferentiableAt ℂ (fun w => s n * w) w'))
      exact (((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => (w - 1) ^ k) w').mul d1).sub ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w ^ k) w').mul d2)).differentiableWithinAt
    · refine hd n _ (hn w' hw') ?_
      rw [(hU n hnN).2 _ (hn w' hw'), u3 _ (hn w' hw'), show s n * w' - s n = s n * (w' - 1) by ring, sub_zero, mul_pow, mul_pow]
      linear_combination (s n) ^ k * h3
  rcases Ident.hurwitz isOpen_univ isPreconnected_univ he hPd.differentiableOn hloc with h | h
  · obtain ⟨w, hw⟩ := exists_root hk2
    exact h w trivial (by simp only [P, hw, sub_self])
  · have h1 := h 0 trivial
    simp only [P, zero_pow hk0, zero_mul, sub_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) u2 h1

/-! ## 3. Pointwise limits of bounded holomorphic functions -/

/-- a bounded pointwise limit of holomorphic functions, along any filter, is locally uniform -/
theorem unif_of_pt {ι : Type*} {l : Filter ι} {δ C : ℝ} {m : ι → ℂ → ℂ} {m₀ : ℂ → ℂ} (hm : ∀ᶠ i in l, DifferentiableOn ℂ (m i) (ball 0 δ) ∧ ∀ s ∈ ball (0 : ℂ) δ, ‖m i s‖ ≤ C)
    (hm₀ : DifferentiableOn ℂ m₀ (ball 0 δ)) (hl : ∀ s ∈ ball (0 : ℂ) δ, Tendsto (fun i => m i s) l (𝓝 (m₀ s))) : TendstoLocallyUniformlyOn m m₀ l (ball 0 δ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
  set L := |C| / (r / 2)
  have hL : 0 ≤ L := by positivity
  have h0 := Metric.tendsto_nhds.1 (hm₀.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt (ε / 3) (by positivity)
  refine ⟨{w | dist (m₀ w) (m₀ z) < ε / 3} ∩ ball z (min (r / 2) (ε / 3 / (L + 1))), inter_mem (mem_nhdsWithin_of_mem_nhds h0) (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))), ?_⟩
  filter_upwards [hm, Metric.tendsto_nhds.1 (hl z hz) (ε / 3) (by positivity)] with i ⟨h1, h2⟩ h3 w ⟨h4, h5⟩
  have h6 : ‖m i w - m i z‖ ≤ L * ‖w - z‖ := by
    refine (convex_ball z (r / 2)).norm_image_sub_le_of_norm_deriv_le (fun u hu => h1.differentiableAt (isOpen_ball.mem_nhds (hrs (ball_subset_ball (by linarith) hu)))) (fun u hu => ?_) (mem_ball_self (by positivity)) (ball_subset_ball (min_le_left _ _) h5)
    have hsub : closedBall u (r / 2) ⊆ ball 0 δ := fun v hv => hrs (by
      rw [mem_ball] at hu ⊢; rw [mem_closedBall] at hv; linarith [dist_triangle v u z])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ((h1.mono hsub).diffContOnCl_ball subset_rfl) fun v hv => (h2 v (hsub (sphere_subset_closedBall hv))).trans (le_abs_self C)
  have h7 : L * ‖w - z‖ ≤ ε / 3 := by
    have h8 := (mem_ball_iff_norm.1 h5).le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h8
    nlinarith [norm_nonneg (w - z)]
  rw [← dist_eq_norm] at h6
  have h9 := dist_triangle4 (m₀ w) (m₀ z) (m i z) (m i w)
  rw [dist_comm (m₀ z), dist_comm (m i z) (m i w)] at h9
  change dist (m₀ w) (m₀ z) < ε / 3 at h4
  linarith

/-! ## 4. A curve against a vertical line -/

/-- one zero of a small perturbation of a multiple of the identity -/
lemma one_zero {G : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) (hL : ∀ w ∈ closedBall (0 : ℂ) ε, ∀ w' ∈ closedBall (0 : ℂ) ε, ‖G w - G w' - a * (w - w')‖ ≤ ‖a‖ / 2 * ‖w - w'‖) (h0 : ‖G 0‖ ≤ ‖a‖ * ε / 4) :
    ∃ w ∈ ball (0 : ℂ) ε, G w = 0 ∧ ∀ w' ∈ closedBall (0 : ℂ) ε, G w' = 0 → w' = w := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hz : (0 : ℂ) ∈ closedBall (0 : ℂ) ε := mem_closedBall_self hε.le
  have hT : ∀ w ∈ closedBall (0 : ℂ) ε, ∀ w' ∈ closedBall (0 : ℂ) ε, ‖(w - G w / a) - (w' - G w' / a)‖ ≤ 1 / 2 * ‖w - w'‖ := fun w hw w' hw' => by
    rw [show (w - G w / a) - (w' - G w' / a) = -(G w - G w' - a * (w - w')) / a by field_simp; ring, norm_div, norm_neg, div_le_iff₀ ha']
    exact (hL w hw w' hw').trans_eq (by ring)
  have hG0 : ‖G 0 / a‖ ≤ ε / 4 := by rw [norm_div, div_le_iff₀ ha']; linarith
  have hb : ∀ w ∈ closedBall (0 : ℂ) ε, ‖w - G w / a‖ ≤ 3 / 4 * ε := fun w hw => by
    have h1 := hT w hw 0 hz
    rw [zero_sub, sub_neg_eq_add, sub_zero] at h1
    have h2 := norm_sub_norm_le (w - G w / a) (-(G 0 / a))
    rw [sub_neg_eq_add, norm_neg] at h2
    have h3 := mem_closedBall_zero_iff.1 hw
    linarith
  have hm : MapsTo (fun w => w - G w / a) (closedBall 0 ε) (closedBall 0 ε) := fun w hw => mem_closedBall_zero_iff.2 ((hb w hw).trans (by linarith))
  have hc : ContractingWith (1 / 2) (hm.restrict _ _ _) := ⟨by rw [div_lt_iff₀ two_pos]; norm_num, LipschitzWith.of_dist_le_mul fun w w' => by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using hT w w.2 w' w'.2⟩
  obtain ⟨w, hw, hf, -⟩ := hc.exists_fixedPoint' isClosed_closedBall.isComplete hm hz (edist_ne_top _ _)
  have hG : ∀ v, v - G v / a = v ↔ G v = 0 := fun v => by rw [sub_eq_self, div_eq_zero_iff, or_iff_left ha]
  refine ⟨w, mem_ball_zero_iff.2 ?_, (hG w).1 hf, fun w' hw' h => ?_⟩
  · have h1 := hb w hw
    rw [show w - G w / a = w from hf] at h1; linarith
  · have h1 := hT w' hw' w hw
    rw [(hG w').2 h, show w - G w / a = w from hf] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [norm_nonneg (w' - w)]))

lemma null_mul {A : Set ℂ} {c : ℂ} (h : volume A = 0) : volume ((fun z => c * z) '' A) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (by fun_prop) h

/-- **From a vertical line to a curve.** The graphs `m x` converge to `m₀`, which has a simple zero at `0`; graphs of different points are disjoint. The zeros `W x u` of `m x (u w) + (1 - u) m₀'(0) w` are a holomorphic motion, from the heights of the graphs over `0` (`u = 0`, up to a factor) to the zeros of the graphs (`u = 1`). -/
theorem curve_fam {X : Type*} {l : Filter X} {δ C : ℝ} (hδ : 0 < δ) {m : X → ℂ → ℂ} {m₀ : ℂ → ℂ} (hm : ∀ᶠ x in l, DifferentiableOn ℂ (m x) (ball 0 δ) ∧ ∀ s ∈ ball (0 : ℂ) δ, ‖m x s‖ ≤ C)
    (hm₀ : DifferentiableOn ℂ m₀ (ball 0 δ)) (hl : ∀ s ∈ ball (0 : ℂ) δ, Tendsto (fun x => m x s) l (𝓝 (m₀ s))) (h0 : m₀ 0 = 0) (ha : deriv m₀ 0 ≠ 0)
    {S : Set X} (hS : S ∈ l) (hi : ∀ s ∈ ball (0 : ℂ) δ, InjOn (fun x => m x s) S) :
    ∃ V ∈ l, V ⊆ S ∧ ∃ ε > 0, ε ≤ δ ∧ ∃ W : X → ℂ → ℂ, (∀ x ∈ V, DifferentiableOn ℂ (W x) (ball 0 3)) ∧ (∀ u ∈ ball (0 : ℂ) 3, InjOn (fun x => W x u) V) ∧ (∀ x ∈ V, m x 0 = -deriv m₀ 0 * W x 0) ∧
      ∀ x ∈ V, W x 1 ∈ ball (0 : ℂ) ε ∧ m x (W x 1) = 0 ∧ ∀ s ∈ ball (0 : ℂ) ε, m x s = 0 → s = W x 1 := by
  set a := deriv m₀ 0
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hBo : IsOpen (ball (0 : ℂ) δ) := isOpen_ball
  have hu := unif_of_pt hm hm₀ hl
  have hud := hu.deriv (hm.mono fun x h => h.1) hBo
  -- the derivatives near `0`
  obtain ⟨η, hη, h1⟩ : ∃ η > 0, closedBall (0 : ℂ) η ⊆ ball 0 δ ∩ {s | dist (deriv m₀ s) a < ‖a‖ / 16} := by
    have hc : ContinuousAt (deriv m₀) 0 := ((hm₀.analyticAt (hBo.mem_nhds (mem_ball_self hδ))).deriv).continuousAt
    exact Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hBo.mem_nhds (mem_ball_self hδ)) (Metric.tendsto_nhds.1 hc _ (by positivity)))
  have hηδ : closedBall (0 : ℂ) η ⊆ ball 0 δ := h1.trans inter_subset_left
  have h2 := Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact hBo).1 hud _ hηδ (isCompact_closedBall _ _)) (‖a‖ / 16) (by positivity)
  set ε := η / 3 with hε
  have hε0 : 0 < ε := by positivity
  have h3 := (hl 0 (mem_ball_self hδ)).norm
  rw [h0, norm_zero] at h3
  set V := {x | x ∈ S ∧ DifferentiableOn ℂ (m x) (ball 0 δ) ∧ (∀ s ∈ closedBall (0 : ℂ) η, dist (deriv m₀ s) (deriv (m x) s) < ‖a‖ / 16) ∧ ‖m x 0‖ < ‖a‖ * ε / 4} with hVdef
  have hV : V ∈ l := by filter_upwards [hS, hm, h2, h3.eventually_lt_const (by positivity : (0 : ℝ) < ‖a‖ * ε / 4)] with x k1 k2 k3 k4 using ⟨k1, k2.1, k3, k4⟩
  have hder : ∀ x ∈ V, ∀ s ∈ closedBall (0 : ℂ) η, ‖deriv (m x) s - a‖ ≤ ‖a‖ / 8 := fun x hx s hs => by
    have k1 := hx.2.2.1 s hs
    have k2 : dist (deriv m₀ s) a < ‖a‖ / 16 := (h1 hs).2
    rw [← dist_eq_norm]
    linarith [dist_triangle_left (deriv (m x) s) a (deriv m₀ s)]
  -- the family of curves
  set G : X → ℂ → ℂ → ℂ := fun x u w => m x (u * w) + (1 - u) * a * w with hG
  have hmem : ∀ u ∈ ball (0 : ℂ) 3, ∀ w ∈ closedBall (0 : ℂ) ε, u * w ∈ closedBall (0 : ℂ) η := fun u hu w hw => by
    rw [mem_closedBall_zero_iff, norm_mul]
    have k1 := mem_ball_zero_iff.1 hu
    have k2 := mem_closedBall_zero_iff.1 hw
    calc ‖u‖ * ‖w‖ ≤ 3 * ε := by gcongr
      _ = η := by rw [hε]; ring
  have hlip : ∀ x ∈ V, ∀ u ∈ ball (0 : ℂ) 3, ∀ w ∈ closedBall (0 : ℂ) ε, ∀ w' ∈ closedBall (0 : ℂ) ε, ‖G x u w - G x u w' - a * (w - w')‖ ≤ ‖a‖ / 2 * ‖w - w'‖ := fun x hx u hu w hw w' hw' => by
    have k1 : ‖(m x (u * w) - a * (u * w)) - (m x (u * w') - a * (u * w'))‖ ≤ ‖a‖ / 8 * ‖u * w - u * w'‖ := by
      refine (convex_closedBall (0 : ℂ) η).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => m x s - a * s) (f' := fun s => deriv (m x) s - a) (fun s hs => ?_) (hder x hx) (hmem u hu w' hw') (hmem u hu w hw)
      have := (hx.2.1.differentiableAt (hBo.mem_nhds (hηδ hs))).hasDerivAt.sub ((hasDerivAt_id' s).const_mul a)
      rw [mul_one] at this; exact this.hasDerivWithinAt
    rw [show G x u w - G x u w' - a * (w - w') = (m x (u * w) - a * (u * w)) - (m x (u * w') - a * (u * w')) by simp only [hG]; ring]
    refine k1.trans ?_
    rw [← mul_sub, norm_mul]
    have k2 := mem_ball_zero_iff.1 hu
    calc ‖a‖ / 8 * (‖u‖ * ‖w - w'‖) ≤ ‖a‖ / 8 * (4 * ‖w - w'‖) := by gcongr; linarith
      _ = _ := by ring
  have hzero : ∀ x ∈ V, ∀ u ∈ ball (0 : ℂ) 3, ∃ w ∈ ball (0 : ℂ) ε, G x u w = 0 ∧ ∀ w' ∈ closedBall (0 : ℂ) ε, G x u w' = 0 → w' = w := fun x hx u hu =>
    one_zero ha hε0 (hlip x hx u hu) (by simp only [hG, mul_zero, add_zero]; exact hx.2.2.2.le)
  choose! W W1 W2 W3 using hzero
  -- the zeros move holomorphically
  have hWd : ∀ x ∈ V, DifferentiableOn ℂ (W x) (ball 0 3) := fun x hx u hu => by
    have hw := W1 x hx u hu
    have hw' := ball_subset_closedBall hw
    have hin := hηδ (hmem u hu _ hw')
    have hmd : AnalyticAt ℂ (m x) (u * W x u) := hx.2.1.analyticAt (hBo.mem_nhds hin)
    have hGa : AnalyticAt ℂ (fun p : ℂ × ℂ => G x p.1 p.2) (u, W x u) := by
      have k1 : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 * p.2) (u, W x u) := analyticAt_fst.mul analyticAt_snd
      exact (AnalyticAt.comp (g := m x) (f := fun p : ℂ × ℂ => p.1 * p.2) hmd k1).add (((analyticAt_const.sub analyticAt_fst).mul analyticAt_const).mul analyticAt_snd)
    have hd1 : HasDerivAt (fun w => G x u w) (deriv (m x) (u * W x u) * u + (1 - u) * a) (W x u) := by
      have k1 : HasDerivAt (fun w => u * w) u (W x u) := by simpa using (hasDerivAt_id' (W x u)).const_mul u
      have k2 : HasDerivAt (fun w => (1 - u) * a * w) ((1 - u) * a) (W x u) := by simpa using (hasDerivAt_id' (W x u)).const_mul ((1 - u) * a)
      exact (hmd.differentiableAt.hasDerivAt.comp (W x u) k1).add k2
    have hd2 : HasDerivAt (fun w => G x u w) (fderiv ℂ (fun p : ℂ × ℂ => G x p.1 p.2) (u, W x u) (0, 1)) (W x u) :=
      HasFDerivAt.comp_hasDerivAt (W x u) (l := fun p : ℂ × ℂ => G x p.1 p.2) (f := fun w => (u, w)) hGa.differentiableAt.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
    have hne : fderiv ℂ (fun p : ℂ × ℂ => G x p.1 p.2) (u, W x u) (0, 1) ≠ 0 := by
      rw [hd2.unique hd1]
      intro h
      have k1 := hder x hx _ (hmem u hu _ hw')
      have k2 : a = -((deriv (m x) (u * W x u) - a) * u) := by linear_combination h
      have k3 : ‖a‖ = ‖deriv (m x) (u * W x u) - a‖ * ‖u‖ := by rw [← norm_mul, ← norm_neg ((deriv (m x) (u * W x u) - a) * u)]; exact congrArg norm k2
      have k4 := mem_ball_zero_iff.1 hu
      have k5 : ‖deriv (m x) (u * W x u) - a‖ * ‖u‖ ≤ ‖a‖ / 8 * 3 := by gcongr
      linarith
    obtain ⟨ξ, x1, x2, x3⟩ := Lg.impl hGa (W2 x hx u hu) hne
    have k1 : Tendsto (fun v => (v, ξ v)) (𝓝 u) (𝓝 (u, W x u)) := by
      have := ((continuousAt_id (x := u)).prodMk x1.continuousAt).tendsto; simp only [id, x2] at this; exact this
    refine (x1.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    have k2 : ∀ᶠ v in 𝓝 u, ξ v ∈ ball (0 : ℂ) ε := x1.continuousAt.eventually_mem (isOpen_ball.mem_nhds (by rwa [x2]))
    filter_upwards [k1.eventually x3, k2, isOpen_ball.mem_nhds hu] with v v1 v2 v3
    exact (W3 x hx v v3 _ (ball_subset_closedBall v2) (v1.2 rfl)).symm
  have hWi : ∀ u ∈ ball (0 : ℂ) 3, InjOn (fun x => W x u) V := fun u hu x hx x' hx' h => by
    simp only at h
    have hin := hηδ (hmem u hu _ (ball_subset_closedBall (W1 x hx u hu)))
    refine hi _ hin hx.1 hx'.1 ?_
    have k1 := W2 x hx u hu
    have k2 := W2 x' hx' u hu
    rw [← h] at k2
    simp only [hG] at k1 k2 ⊢
    linear_combination k1 - k2
  have hεδ : ball (0 : ℂ) ε ⊆ closedBall 0 η := (ball_subset_ball (by rw [hε]; linarith)).trans ball_subset_closedBall
  have h1m : (1 : ℂ) ∈ ball (0 : ℂ) 3 := by simp
  have h0m : (0 : ℂ) ∈ ball (0 : ℂ) 3 := by simp
  have hG1 : ∀ x w, G x 1 w = m x w := fun x w => by simp only [hG]; ring_nf
  refine ⟨V, hV, fun x hx => hx.1, ε, hε0, ?_, W, hWd, hWi, fun x hx => ?_, fun x hx => ⟨W1 x hx 1 h1m, by rw [← hG1]; exact W2 x hx 1 h1m, fun s hs h => W3 x hx 1 h1m s (ball_subset_closedBall hs) (by rw [hG1]; exact h)⟩⟩
  · have h4 : ((ε : ℝ) : ℂ) ∈ closedBall (0 : ℂ) η := by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hε0.le, hε]; linarith
    have := mem_ball_zero_iff.1 (hηδ h4)
    rw [Complex.norm_real, Real.norm_of_nonneg hε0.le] at this; exact this.le
  · have := W2 x hx 0 h0m
    simp only [hG, zero_mul, sub_zero, one_mul] at this
    linear_combination this

/-- **null sets of heights and null sets of zeros** correspond under such a motion -/
theorem fam_null {X : Type*} {V : Set X} {W : X → ℂ → ℂ} {a : ℂ} {t : X → ℂ} (ha : a ≠ 0) (hWd : ∀ x ∈ V, DifferentiableOn ℂ (W x) (ball 0 3)) (hWi : ∀ u ∈ ball (0 : ℂ) 3, InjOn (fun x => W x u) V) (e0 : ∀ x ∈ V, t x = -a * W x 0)
    {E : Set X} (hE : E ⊆ V) : volume (t '' E) = 0 ↔ volume ((fun x => W x 1) '' E) = 0 := by
  have hb0 : ball (0 : ℂ) 2 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hb1 : ball (1 : ℂ) 2 ⊆ ball 0 3 := fun z hz => by
    rw [mem_ball_iff_norm] at hz; rw [mem_ball_zero_iff]
    have := norm_add_le (z - 1) 1; rw [sub_add_cancel, norm_one] at this; linarith
  have him : t '' E = (fun z => -a * z) '' ((fun x => W x 0) '' E) := by
    rw [image_image]; exact image_congr fun x hx => e0 x (hE hx)
  have him' : (fun x => W x 0) '' E = (fun z => (-a)⁻¹ * z) '' (t '' E) := by
    rw [image_image]; exact image_congr fun x hx => by rw [e0 x (hE hx), inv_mul_cancel_left₀ (neg_ne_zero.2 ha)]
  constructor <;> intro h
  · refine motion_null (a := 0) (b := 1) (R := 2) two_pos (by norm_num) (fun x hx => (hWd x (hE hx)).mono hb0) (fun u hu => (hWi u (hb0 hu)).mono hE) ?_
    rw [him']; exact null_mul h
  · rw [him]
    exact null_mul (motion_null (a := 1) (b := 0) (R := 2) two_pos (by norm_num) (fun x hx => (hWd x (hE hx)).mono hb1) (fun u hu => (hWi u (hb1 hu)).mono hE) h)

end MLC.Ar

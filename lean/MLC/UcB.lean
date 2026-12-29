module

public import MLC.UcA
public import MLC.QbJ

@[expose] public section

/-! # Holomorphic paths between two maps of one class

* `coef`: the coefficient of a conjugacy, everywhere bounded, invariant, and zero on the filled Julia set;
* `trunc_seq`: a quasiconformal homeomorphism is the limit of multiples of principal solutions of the truncated coefficients;
* `lim_nm`: normalized conjugates converge;
* `paths`: **two maps of one class and of modulus `≥ ν` are the points `0` and `1` of holomorphic disks of an absolute radius `r > 1` in the class, of maps of modulus `≥ ν'`** (the second one as a limit). -/

open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real ComplexConjugate

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.Str NoWanderingDomains MLC.Dh
open MLC.Ly (Jt)
open MLC.Ar (cf nm cj cj_img cj_iter cj_hol ae_hol ph Wn wn_open PthK Dm nm_sc exists_pthK push_jql push_cls)
open MLC.Ck (JQL)
open MLC.Mx (ModGe)

/-! ## 1. The coefficient of a conjugacy -/

/-- the coefficient of a conjugacy between two maps that are holomorphic -/
theorem coef {E : ℂ ≃ₜ ℂ} {K : ℝ} (hE : IsQCGeometric E K) {g g' : ℂ → ℂ} {N A : Set ℂ} (hN : IsOpen N) (hg : DifferentiableOn ℂ g N) (hd : ∀ z ∈ N, z ≠ 0 → deriv g z ≠ 0)
    (hg' : ∀ z ∈ N, DifferentiableAt ℂ g' (E z)) (hdy : ∀ z ∈ N, E (g z) = g' (E z)) (hA : IsCompact A) (hh : ∀ᵐ z, z ∈ A → DifferentiableAt ℂ E z) :
    ∃ b : BeltramiCoeff, IsQCAnalytic E b ∧ (∀ z, ‖b.μ z‖ ≤ (K - 1) / (K + 1)) ∧ (∀ᵐ z, z ∈ N → b.μ (g z) * conj (deriv g z) = b.μ z * deriv g z) ∧ ∀ z ∈ A, b.μ z = 0 := by
  obtain ⟨b', hk, hE⟩ := isQCAnalytic_of_isQCGeometric hE.1 hE
  have K1 : 1 ≤ K := ‹IsQCGeometric E K›.1
  set k := (K - 1) / (K + 1) with hkd
  have hk0 : 0 ≤ k := b'.normInf_nonneg.trans hk
  have hk1 : k < 1 := by rw [hkd, div_lt_one (by linarith)]; linarith
  set T : Set ℂ := {z | ‖b'.μ z‖ ≤ k} ∩ Aᶜ with hT
  have hTm : MeasurableSet T := (measurableSet_le b'.measurable.norm measurable_const).inter hA.isClosed.measurableSet.compl
  have hbd : ∀ z, ‖T.indicator b'.μ z‖ ≤ k := fun z => by
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]; exact hz.1
    · rw [indicator_of_notMem hz, norm_zero]; exact hk0
  obtain ⟨b, hb, -⟩ := exists_beltrami (b'.measurable.indicator hTm) hk0 hk1 (.of_forall hbd)
  have hEb : IsQCAnalytic E b := by
    refine ⟨hE.1, hE.2.1, ?_⟩
    filter_upwards [hE.2.2, bel_of hE hk, hE.1.2, hh] with z a1 a2 a3 a4
    rw [hb]
    by_cases hz : z ∈ T
    · rw [indicator_of_mem hz]; exact a1
    rw [indicator_of_notMem hz, zero_mul]
    have h1 : ‖b'.μ z‖ ≤ k := by
      rw [Bel, a1, norm_mul] at a2
      exact le_of_mul_le_mul_right a2 (norm_pos_iff.2 (Mr.dz_ne_zero a3))
    have h2 : z ∈ A := by by_contra h; exact hz ⟨h1, h⟩
    exact dz_hol (a4 h2)
  refine ⟨b, hEb, fun z => by rw [hb]; exact hbd z, ?_, fun z hz => by rw [hb]; exact indicator_of_notMem (fun h : z ∈ T => h.2 hz) _⟩
  have hD := IsQCAnalytic.ae_differentiableAt hEb
  filter_upwards [hEb.2.2, hD, ae_hol hN hg hd hEb.2.2, ae_hol hN hg hd hD, ae_hol hN hg hd hEb.1.2] with z a1 a2 a3 a4 a5 hz
  have hgz : HasDerivAt g (deriv g z) z := (hg.differentiableAt (hN.mem_nhds hz)).hasDerivAt
  obtain ⟨e1, e2⟩ := wir_conj hgz (hg' z hz).hasDerivAt a2 (a4 hz) (by filter_upwards [hN.mem_nhds hz] with u hu using hdy u hu)
  rw [a3 hz, a1] at e2
  refine mul_right_cancel₀ (Mr.dz_ne_zero (a5 hz)) ?_
  linear_combination e2 - b.μ z * e1

/-! ## 2. Truncation -/

/-- **a quasiconformal homeomorphism is a limit of multiples of principal solutions of the truncated coefficients**, together with the inverses -/
theorem trunc_seq {E : ℂ ≃ₜ ℂ} {b : BeltramiCoeff} (hE : IsQCAnalytic E b) (h0 : E 0 = 0) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ < 1) (hb : ∀ z, ‖b.μ z‖ ≤ κ) :
    ∃ (φ : ℕ → ℕ) (bs : ℕ → BeltramiCoeff) (Fs : ℕ → ℂ → ℂ) (a : ℕ → ℂ) (Gs : ℕ → ℂ ≃ₜ ℂ), StrictMono φ ∧ (∀ n, (bs n).μ = (closedBall (0 : ℂ) (φ n)).indicator b.μ) ∧ (∀ n, IsPrincipalSolution (bs n) (Fs n)) ∧ (∀ n, a n ≠ 0) ∧
      (∀ n z, Gs n z = a n * (Fs n z - Fs n 0)) ∧ (∀ z, Jt (fun n => Gs n) E z) ∧ ∀ z, Jt (fun n => (Gs n).symm) E.symm z := by
  have E1 : E 1 ≠ 0 := fun h => one_ne_zero (E.injective (h.trans h0.symm))
  have hbd : ∀ (n : ℕ) z, ‖(closedBall (0 : ℂ) n).indicator b.μ z‖ ≤ κ := fun n z => (norm_indicator_le_norm_self _ _).trans (hb z)
  choose bs hbs hbn using fun n : ℕ => exists_beltrami (μ := (closedBall (0 : ℂ) n).indicator b.μ) (b.measurable.indicator measurableSet_closedBall) hκ hκ1 (.of_forall (hbd n))
  have hs : ∀ (n : ℕ) z, (n : ℝ) < ‖z‖ → (bs n).μ z = 0 := fun n z hz => by rw [hbs]; exact indicator_of_notMem (fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz)) _
  choose Fs hF using fun n => exists_isPrincipalSolution (bs n) (hs n)
  have hd : ∀ n, Fs n 1 - Fs n 0 ≠ 0 := fun n => sub_ne_zero.2 fun h => one_ne_zero ((ph (hF n)).injective h)
  set a : ℕ → ℂ := fun n => E 1 / (Fs n 1 - Fs n 0) with ha
  have ha0 : ∀ n, a n ≠ 0 := fun n => div_ne_zero E1 (hd n)
  set Gs : ℕ → ℂ ≃ₜ ℂ := fun n => ((ph (hF n)).trans (Homeomorph.subRight (Fs n 0))).trans (Homeomorph.mulLeft₀ (a n) (ha0 n)) with hGs
  have hG : ∀ n z, Gs n z = a n * (Fs n z - Fs n 0) := fun n z => rfl
  have g0 : ∀ n, Gs n 0 = 0 := fun n => by rw [hG, sub_self, mul_zero]
  have g1 : ∀ n, Gs n 1 = E 1 := fun n => by rw [hG]; exact div_mul_cancel₀ _ (hd n)
  have hq : ∀ n, IsQCGeometric (Gs n) ((1 + κ) / (1 - κ)) := fun n => by
    have h1 := isQCGeometric_affine_comp (d := -(a n * Fs n 0)) (TnE.geo_le (hF n).isQCAnalytic (hbn n) hκ1) (ha0 n)
    convert h1 using 1
    funext z; rw [hG, Function.comp, affineMap_apply]; ring
  obtain ⟨φ₁, G, s1, qG, l1⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric hq (zero_ne_one (α := ℂ)) E1.symm g0 g1
  obtain ⟨φ₂, H, s2, qH, l2⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric (fₙ := fun n => (Gs (φ₁ n)).symm) (fun n => symm_geometric (hq (φ₁ n))) E1.symm (zero_ne_one (α := ℂ)) (fun n => by rw [Homeomorph.symm_apply_eq, g0]) (fun n => by rw [Homeomorph.symm_apply_eq, g1])
  have cG : Continuous G := qG.2.1.isHomeomorph.continuous
  have cH : Continuous H := qH.2.1.isHomeomorph.continuous
  have j1 : ∀ z, Jt (fun n => Gs (φ₁ n)) G z := (TnE.loc_iff cG).1 l1
  have j2 : ∀ z, Jt (fun n => (Gs (φ₁ (φ₂ n))).symm) H z := (TnE.loc_iff cH).1 l2
  have t2 : Tendsto φ₂ atTop atTop := s2.tendsto_atTop
  have GH : ∀ w, G (H w) = w := fun w => by
    have h1 := (j1 (H w)).at t2 ((j2 w).at tendsto_id tendsto_const_nhds)
    simp only [id, Homeomorph.apply_symm_apply] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- the limit is `E`
  have hdf : Differentiable ℂ fun w => G (E.symm w) := by
    have hloc : TendstoLocallyUniformly (fun n w => Gs (φ₁ n) (E.symm w)) (fun w => G (E.symm w)) atTop := l1.comp _ E.symm.continuous
    intro w
    obtain ⟨R, hR⟩ := exists_nat_gt ‖E.symm w‖
    have hU : IsOpen (E '' ball (0 : ℂ) R) := E.isOpenMap _ isOpen_ball
    have hw : w ∈ E '' ball (0 : ℂ) R := ⟨E.symm w, mem_ball_zero_iff.2 hR, E.apply_symm_apply w⟩
    refine ((hloc.tendstoLocallyUniformlyOn (s := E '' ball (0 : ℂ) R)).differentiableOn ?_ hU).differentiableAt (hU.mem_nhds hw)
    filter_upwards [eventually_ge_atTop R] with n hn
    obtain ⟨L, hL⟩ := mqc_global (hF (φ₁ n)).isQCAnalytic
    have h1 := hol_quot hE (MLC.Str.mono hL (isOpen_ball (x := (0 : ℂ)) (ε := R)) (subset_univ _)) (by
      filter_upwards [(hF (φ₁ n)).isQCAnalytic.2.2] with z hz hzR
      have : (R : ℝ) ≤ φ₁ n := by exact_mod_cast hn.trans (s1.id_le n)
      rw [hz, hbs, indicator_of_mem (mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hzR).le.trans this))])
    exact (h1.sub_const _).const_mul _
  obtain ⟨α, β, hα, hab⟩ := eq_affine_of_differentiable_of_injective hdf (qG.2.1.isHomeomorph.injective.comp E.symm.injective)
  have hab : ∀ z, G z = α * E z + β := fun z => by have := congrFun hab (E z); simpa only [E.symm_apply_apply] using this
  have G0 : G 0 = 0 := tendsto_nhds_unique ((j1 0).at tendsto_id tendsto_const_nhds) (by simp only [id, g0]; exact tendsto_const_nhds)
  have G1 : G 1 = E 1 := tendsto_nhds_unique ((j1 1).at tendsto_id tendsto_const_nhds) (by simp only [id, g1]; exact tendsto_const_nhds)
  have hβ : β = 0 := by have := hab 0; rw [G0, h0, mul_zero, zero_add] at this; exact this.symm
  have hα1 : α = 1 := by have := hab 1; rw [G1, hβ, add_zero] at this; exact mul_right_cancel₀ E1 (by rw [one_mul, ← this])
  have GE : G = E := funext fun z => by rw [hab, hα1, hβ, one_mul, add_zero]
  have HE : H = E.symm := funext fun w => by rw [← E.symm_apply_apply (H w), ← GE, GH]
  exact ⟨φ₁ ∘ φ₂, fun n => bs (φ₁ (φ₂ n)), fun n => Fs (φ₁ (φ₂ n)), fun n => a (φ₁ (φ₂ n)), fun n => Gs (φ₁ (φ₂ n)), s1.comp s2, fun n => hbs _, fun n => hF _, fun n => ha0 _, fun n z => hG _ z,
    fun z => by have h1 := (j1 z).at (l := atTop ×ˢ 𝓝 z) (n := fun u : ℕ × ℂ => φ₂ u.1) (w := fun u => u.2) (t2.comp tendsto_fst) tendsto_snd; rw [GE] at h1; exact h1, fun z => by have := j2 z; rw [HE] at this; exact this⟩

/-! ## 3. Convergence of the normalized conjugates -/

lemma lim_nm {Gs : ℕ → ℂ ≃ₜ ℂ} {E : ℂ ≃ₜ ℂ} (j1 : ∀ z, Jt (fun n => Gs n) E z) (j2 : ∀ z, Jt (fun n => (Gs n).symm) E.symm z) (h0 : E 0 = 0) {W : Set ℂ} (hW : IsOpen W) (h0W : 0 ∈ W) {G : ℂ → ℂ} (hG : ContinuousOn G W)
    (hd : ∀ n, DifferentiableOn ℂ (cj (Gs n) G) (Gs n '' W)) (hc : cf (cj E G) ≠ 0) {z : ℂ} (hz : E.symm (z / cf (cj E G)) ∈ W) : Tendsto (fun n => nm (cj (Gs n) G) z) atTop (𝓝 (nm (cj E G) z)) := by
  have hs0 : E.symm 0 = 0 := by rw [E.symm_apply_eq, h0]
  have key : ∀ w, E.symm w ∈ W → Jt (fun n => cj (Gs n) G) (cj E G) w := fun w hw => by
    have h1 : Tendsto (fun u : ℕ × ℂ => G ((Gs u.1).symm u.2)) (atTop ×ˢ 𝓝 w) (𝓝 (G (E.symm w))) := ((hG.continuousAt (hW.mem_nhds hw)).tendsto).comp (j2 w)
    exact (j1 _).at tendsto_fst h1
  have hO : IsOpen (E '' W) := E.isOpenMap _ hW
  have hmO : ∀ w, w ∈ E '' W ↔ E.symm w ∈ W := fun w => ⟨by rintro ⟨u, hu, rfl⟩; rwa [E.symm_apply_apply], fun h => ⟨_, h, E.apply_symm_apply w⟩⟩
  obtain ⟨ρ, ρ0, hρ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds ((hmO 0).2 (by rwa [hs0])))
  have hdB : ∀ᶠ n in atTop, DifferentiableOn ℂ (cj (Gs n) G) (ball 0 ρ) := by
    have := tube (isCompact_closedBall (0 : ℂ) ρ) (l := atTop) (P := fun n w => (Gs n).symm w ∈ W) fun w hw => (j2 w).eventually (hW.mem_nhds ((hmO w).1 (hρ hw)))
    filter_upwards [this] with n hn
    exact (hd n).mono fun w hw => ⟨_, hn w (ball_subset_closedBall hw), (Gs n).apply_symm_apply w⟩
  have hcH : ContinuousOn (cj E G) (ball 0 ρ) := fun w hw => by
    have h1 : ContinuousAt G (E.symm w) := hG.continuousAt (hW.mem_nhds ((hmO w).1 (hρ (ball_subset_closedBall hw))))
    exact (E.continuous.continuousAt.comp (h1.comp E.symm.continuous.continuousAt)).continuousWithinAt
  have hl : TendstoLocallyUniformlyOn (fun n => cj (Gs n) G) (cj E G) atTop (ball 0 ρ) := by
    rw [isOpen_ball.tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro w hw
    have h1 : Tendsto (fun u : ℕ × ℂ => cj E G u.2) (atTop ×ˢ 𝓝 w) (𝓝 (cj E G w)) := (hcH.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp tendsto_snd
    exact (h1.prodMk_nhds (key w ((hmO w).1 (hρ (ball_subset_closedBall hw))))).mono_right (nhds_le_uniformity _)
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self ρ0
  have hl1 := hl.deriv hdB isOpen_ball
  have hl2 := hl1.deriv (hdB.mono fun n hn => hn.deriv isOpen_ball) isOpen_ball
  have lc : Tendsto (fun n => cf (cj (Gs n) G)) atTop (𝓝 (cf (cj E G))) := (hl2.tendsto_at b0).div_const 2
  exact lc.mul ((key _ hz).at tendsto_id (tendsto_const_nhds.div lc hc))

/-! ## 4. Restrictions with a bound for the modulus -/

lemma jql_bdd {g : ℂ → ℂ} {X Y : Set ℂ} (h : JQL g X Y) : Bornology.IsBounded Y := by
  obtain ⟨ψ, φ, r, r0, r1, a1, a2, a3, -, -, -, -, rfl, -, -⟩ := h
  have hr : r ^ 2 < 1 := by nlinarith
  exact ((isCompact_closedBall (0 : ℂ) (r ^ 2)).image_of_continuousOn (a3.continuousOn.mono (closedBall_subset_ball hr))).isBounded.subset (image_mono ball_subset_closedBall)

/-- a map that agrees with `h` on the source has a restriction with half the modulus -/
lemma jql_eq {g h : ℂ → ℂ} {X Y : Set ℂ} {ν : ℝ} (J : JQL h X Y) (hν : 0 < ν) (hM : ModGe X Y ν) (he : EqOn h g X) : ∃ X' Y', JQL g X' Y' ∧ Kf g X' = Kf h X ∧ ModGe X' Y' (ν / 2) ∧ X' ⊆ X := by
  obtain ⟨m, hm, hM⟩ := hM
  have Q := J.ql.congr he
  obtain ⟨cX, -⟩ := Mx.jql_cont J
  have hYo : IsOpen Y := by obtain ⟨⟨_, _, -, v2, -⟩, -⟩ := J.ql; exact isOpen_unif v2
  have hXY : closure X ⊆ Y := by obtain ⟨ψ, φ, r, -, -, -, -, -, -, -, -, -, -, -, h⟩ := J; exact h
  obtain ⟨X', Y', a1, a2, a3, a4⟩ := Mx.jql_mod Q (jql_bdd J) hν ((Funnel.modGE_of_isMod hYo (jql_bdd J) hXY cX.cpt cX.conn hM).mono hm)
  exact ⟨X', Y', a1, by rw [a2, Kf_congr he], a3, Ar.ql_sub Q a1.ql a4⟩

/-! ## 5. The paths -/

/-- **Holomorphic disks of an absolute radius `r > 1` between two maps of one class** -/
theorem paths {ν : ℝ} (hν : 0 < ν) : ∃ r > 1, ∃ ν' > 0, ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y ν → QL g' X' Y' → ModGe X' Y' ν → ∀ x : M, Cls x g X → Cls x g' X' →
    ∃ (Q : ℝ) (N A' B' : Set ℂ) (k : ℕ → ℂ → ℂ ≃ₜ ℂ), N ⊆ X ∧ (∀ i, g^[i] 0 ∈ N) ∧ (∀ n, PthK Q g N (Kf g N) r (k n)) ∧ (∀ n, ∀ t ∈ ball (0 : ℂ) r, ∃ A B, QL (cj (k n t) g) A B ∧ ModGe A B ν' ∧ Cls x (cj (k n t) g) A ∧ A ⊆ k n t '' N) ∧
      A' ⊆ X' ∧ QL g' A' B' ∧ ModGe A' B' ν' ∧ Cls x g' A' ∧
      ∀ q z, cf g'^[q] ≠ 0 → z / cf g'^[q] ∈ Wn g' A' q → Tendsto (fun n => nm (cj (k n 1) g^[q]) z) atTop (𝓝 (nm g'^[q] z)) := by
  obtain ⟨K₀, δ, δ0, hstd⟩ := std hν
  set K := max K₀ 1 with hK
  have K1 : 1 ≤ K := le_max_right _ _
  have K0 : 0 < K := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (2 : ℝ) ^ (-(s : ℝ)) ≤ δ := by
    obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one δ0 (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨s, le_trans (le_of_eq ?_) hs.le⟩
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
  set ν₁ := qm s / 2 / K / 2 / 2 with hν₁
  have ν₁0 : 0 < ν₁ := by have := qm_pos s; positivity
  set κ := (K * K - 1) / (K * K + 1) with hκd
  have KK : 1 ≤ K * K := by nlinarith
  have κ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have κ1 : κ < 1 := by rw [hκd, div_lt_one (by linarith)]; linarith
  set σ := 2 * κ / (1 + κ) with hσd
  have σ1 : σ < 1 := by rw [hσd, div_lt_one (by linarith)]; linarith
  have σ0 : 0 ≤ σ := by positivity
  set Q := (1 + σ) / (1 - σ) with hQd
  have Q0 : 0 < Q := div_pos (by linarith) (by linarith)
  set ν' := min (ν₁ / Q / 2) (ν₁ / (K * K) / 2 / 2) with hν'
  refine ⟨2 / (1 + κ), by rw [gt_iff_lt, lt_div_iff₀ (by linarith)]; linarith, ν', lt_min (by positivity) (by positivity), fun g g' X Y X' Y' hQ hM hQ' hM' x hx hx' => ?_⟩
  obtain ⟨D, S⟩ := hstd g X Y hQ hM x hx
  obtain ⟨D', S'⟩ := hstd g' X' Y' hQ' hM' x hx'
  obtain ⟨A, B, J, hAB, hB, hA, hclA, hKA⟩ := quad_jql (s : ℝ) x
  have hAδ : ∀ v ∈ A, FinOrb.Gr x v < δ := fun v hv => by
    have h1 : FinOrb.Gr x v < (2 : ℝ) ^ (-((s : ℝ) + 1)) := hA hv
    have h2 := two_lvl s
    have h3 : (0 : ℝ) < (2 : ℝ) ^ (-((s : ℝ) + 1)) := by positivity
    linarith
  have qD : IsQCGeometric D K := TnE.geo_mono S.qc (le_max_left _ _)
  have qD' : IsQCGeometric D' K := TnE.geo_mono S'.qc (le_max_left _ _)
  -- the restriction of `g`
  have eD : EqOn (cj D (f x)) g (D '' A) := by
    rintro _ ⟨v, hv, rfl⟩; rw [cj_img, S.dyn v (hAδ v hv)]
  have hDX : D '' A ⊆ X := by rintro _ ⟨v, hv, rfl⟩; exact S.mem v (hAδ v hv)
  have hm0 : 0 < qm s / 2 := half_pos (qm_pos _)
  obtain ⟨p1, X₁, Y₁, p2, p3, p4, p5⟩ := push_jql qD S.zero J hm0 hAB ((hQ.diff.mono hDX).congr eD)
  have hX₁ : X₁ ⊆ D '' A := Ar.ql_sub p1 p2.ql p5
  obtain ⟨N, V, JN, hKN, hMN, hNX⟩ := jql_eq p2 (by positivity) p4 (eD.mono hX₁)
  have hND : N ⊆ D '' A := hNX.trans hX₁
  have hKN' : Kf g N = D '' FJ x := by rw [hKN, p3, hKA]
  have h0F : (0 : ℂ) ∈ FJ x := by have := x.2; rw [← hKA]; exact hclA.1
  have h0N : 0 ∈ Kf g N := by rw [hKN']; exact ⟨0, h0F, S.zero⟩
  have hNX' : N ⊆ X := hND.trans hDX
  have hcN : Cls x g N := by
    have := Ar.kf_same hQ JN.ql h0N (Kf_subset.trans hNX')
    unfold Cls at hx ⊢; rwa [← this]
  have hNo : IsOpen N := JN.ql.isOpen
  -- the conjugacy
  set E : ℂ ≃ₜ ℂ := D.symm.trans D' with hE
  have ED : ∀ v, E (D v) = D' v := fun v => by rw [hE, Homeomorph.trans_apply, D.symm_apply_apply]
  have qE : IsQCGeometric E (K * K) := qD'.comp (symm_geometric qD)
  have E0 : E 0 = 0 := by rw [← S.zero, ED, S'.zero, S.zero]
  have hdy : ∀ z ∈ N, E (g z) = g' (E z) ∧ E z ∈ X' := fun z hz => by
    obtain ⟨v, hv, rfl⟩ := hND hz
    rw [S.dyn v (hAδ v hv), ED, ED, S'.dyn v (hAδ v hv)]
    exact ⟨rfl, S'.mem v (hAδ v hv)⟩
  have hhol : ∀ᵐ z, z ∈ Kf g N → DifferentiableAt ℂ E z := by
    filter_upwards [TnE.ae_symm qD S.hol, TnE.ae_symm qD S'.hol, TnE.ae_symm qD (TnE.ae_det qD)] with z a1 a2 a3 hz
    rw [hKN'] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    rw [D.symm_apply_apply] at a1 a2 a3
    have h1 := (a1 hv).hasDerivAt
    have h2 : deriv D v ≠ 0 := Ly.deriv_ne (a1 hv) a3.2
    have h3 : HasDerivAt D.symm (deriv D v)⁻¹ (D v) := HasDerivAt.of_local_left_inverse D.symm.continuous.continuousAt (by rwa [D.symm_apply_apply]) h2 (Eventually.of_forall D.apply_symm_apply)
    exact DifferentiableAt.comp (g := D') (f := D.symm) (D v) (by rw [D.symm_apply_apply]; exact a2 hv) h3.differentiableAt
  have hd0 : ∀ z ∈ N, z ≠ 0 → deriv g z ≠ 0 := fun z hz hz0 => Ly.ql_deriv JN.ql hz hz0
  obtain ⟨b, b1, b2, b3, b4⟩ := coef qE hNo JN.ql.diff hd0 (fun z hz => hQ'.diff.differentiableAt (hQ'.isOpen.mem_nhds (hdy z hz).2)) (fun z hz => (hdy z hz).1) JN.ql.isCompact_Kf hhol
  obtain ⟨φ, bs, Fs, a, Gs, s1, s2, s3, s4, s5, j1, j2⟩ := trunc_seq b1 E0 κ0 κ1 b2
  -- the target is in a disk
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, V ⊆ closedBall (0 : ℂ) R₀ := by
    obtain ⟨R, hR⟩ := (jql_bdd JN).subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge R
    exact ⟨n, hR.trans (closedBall_subset_closedBall hn)⟩
  have hbs : ∀ n z, z ∈ V → (bs (n + R₀)).μ z = b.μ z := fun n z hz => by
    rw [s2, indicator_of_mem]
    have : (R₀ : ℝ) ≤ φ (n + R₀) := by exact_mod_cast (Nat.le_add_left _ _).trans (s1.id_le _)
    exact closedBall_subset_closedBall this (hR₀ hz)
  have hbκ : ∀ n z, ‖(bs n).μ z‖ ≤ κ := fun n z => by rw [s2]; exact (norm_indicator_le_norm_self _ _).trans (b2 z)
  choose k hk hk1 using fun n => exists_pthK (g := g) (N := N) (K := Kf g N) (r := 2 / (1 + κ)) (σ := σ) (s3 (n + R₀)) (R' := φ (n + R₀)) (fun z hz => by rw [s2]; exact indicator_of_notMem (fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 hz)) _) κ0
    (by rw [lt_div_iff₀ (by linarith)]; linarith) (le_of_eq (by rw [hσd]; ring)) σ1 (hbκ _) (fun z hz => by
      by_contra h
      rw [s2] at h
      have h1 := mem_of_indicator_ne_zero h
      rw [indicator_of_mem h1] at h; exact h (b4 z hz)) hNo JN.ql.diff hd0 (by
      filter_upwards [b3] with z hz hzN
      rw [hbs n _ (JN.ql.mapsTo hzN), hbs n _ (JN.ql.subset hzN)]; exact hz hzN)
  -- the restriction of `g'`
  have eE : EqOn (cj E g) g' (E '' N) := by rintro _ ⟨z, hz, rfl⟩; rw [cj_img, (hdy z hz).1]
  have hEX : E '' N ⊆ X' := by rintro _ ⟨z, hz, rfl⟩; exact (hdy z hz).2
  have ν₁0' : 0 < qm s / 2 / K / 2 / 2 := ν₁0
  obtain ⟨p1', X₂, Y₂, p2', p3', p4', p5'⟩ := push_jql qE E0 JN ν₁0' hMN ((hQ'.diff.mono hEX).congr eE)
  have hX₂ : X₂ ⊆ E '' N := Ar.ql_sub p1' p2'.ql p5'
  obtain ⟨A', B', JA, hKA', hMA, hA'X⟩ := jql_eq p2' (by positivity) p4' (eE.mono hX₂)
  have hA'N : A' ⊆ E '' N := hA'X.trans hX₂
  have hcA' : Cls x g' A' := by
    have h0 : 0 ∈ Kf g' A' := by rw [hKA', p3']; exact ⟨0, h0N, E0⟩
    have := Ar.kf_same hQ' JA.ql h0 (Kf_subset.trans (hA'N.trans hEX))
    unfold Cls at hx' ⊢; rwa [← this]
  refine ⟨Q, N, A', B', k, hNX', h0N, hk, fun n t ht => ?_, hA'N.trans hEX, JA.ql, hMA.mono (min_le_right _ _), hcA', fun q z hc hz => ?_⟩
  · have P := hk n
    obtain ⟨c1, U₁, U₂, c2, c3, c4, c5⟩ := push_jql (P.qc t ht) (P.zero t ht) JN ν₁0' hMN (P.an t ht)
    have c6 := push_cls (P.qc t ht) (P.zero t ht) JN.ql hcN (P.conf t ht) c1
    refine ⟨U₁, U₂, c2.ql, c4.mono (min_le_left _ _), ?_, Ar.ql_sub c1 c2.ql c5⟩
    unfold Cls at c6 ⊢; rwa [c3, ← Ar.cj_kf]
  · -- the limit
    have hWo : IsOpen (Wn g N q) := wn_open hNo JN.ql.diff q
    have h0W : (0 : ℂ) ∈ Wn g N q := fun i _ => h0N i
    have m1 : (1 : ℂ) ∈ ball (0 : ℂ) (2 / (1 + κ)) := by rw [mem_ball_zero_iff, norm_one, lt_div_iff₀ (by linarith)]; linarith
    -- orbits
    have orb : ∀ w ∈ Wn g' A' q, E.symm w ∈ Wn g N q := fun w hw => by
      have : ∀ i ≤ q, g^[i] (E.symm w) = E.symm (g'^[i] w) := fun i => by
        induction i with
        | zero => exact fun _ => rfl
        | succ i ih =>
          intro hi
          obtain ⟨u, hu, e⟩ := hA'N (hw i (by omega))
          rw [iterate_succ_apply', ih (by omega), iterate_succ_apply', ← e, E.symm_apply_apply, ← (hdy u hu).1, E.symm_apply_apply]
      intro i hi
      obtain ⟨u, hu, e⟩ := hA'N (hw i hi)
      rw [this i hi.le, ← e, E.symm_apply_apply]; exact hu
    have hnm := Ar.nm_congr (g := g') (g' := cj E g) (W := A') (q := q) (z := z) JA.ql.isOpen JA.ql.diff (fun w hw => (eE (hA'N hw)).symm) (fun i _ => hcA'.1 i) hz
    rw [cj_iter] at hnm
    have hlim := lim_nm (Gs := fun n => Gs (n + R₀)) (E := E) (fun z => (j1 z).at (l := atTop ×ˢ 𝓝 z) (n := fun u : ℕ × ℂ => u.1 + R₀) (w := fun u => u.2) ((tendsto_add_atTop_nat R₀).comp tendsto_fst) tendsto_snd)
      (fun z => (j2 z).at (l := atTop ×ˢ 𝓝 z) (n := fun u : ℕ × ℂ => u.1 + R₀) (w := fun u => u.2) ((tendsto_add_atTop_nat R₀).comp tendsto_fst) tendsto_snd) E0 hWo h0W (G := g^[q])
    have hsc : ∀ n, cj (Gs (n + R₀)) g^[q] = sc (a (n + R₀))⁻¹ (cj (k n 1) g^[q]) := fun n => by
      have e1 : ∀ z, Gs (n + R₀) z = a (n + R₀) * k n 1 z := fun z => by rw [s5, hk1]
      have e2 : ∀ w, (Gs (n + R₀)).symm w = (k n 1).symm ((a (n + R₀))⁻¹ * w) := fun w => by
        rw [Homeomorph.symm_apply_eq, e1, (k n 1).apply_symm_apply, mul_inv_cancel_left₀ (s4 _)]
      funext w
      rw [cj, e1, e2, sc, inv_inv, cj]
    have hdf : ∀ n, DifferentiableOn ℂ (cj (k n 1) g^[q]) (k n 1 '' Wn g N q) := by
      rintro n _ ⟨u, hu, rfl⟩
      have hm : ((1 : ℂ), k n 1 u) ∈ Dm (k n) g N (2 / (1 + κ)) q := ⟨m1, by show (k n 1).symm (k n 1 u) ∈ _; rwa [(k n 1).symm_apply_apply]⟩
      have h1 := ((hk n).joint q _ hm).differentiableAt
      exact (DifferentiableAt.comp (f := fun w : ℂ => ((1 : ℂ), w)) (k n 1 u) h1 ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
    have hG : ContinuousOn g^[q] (Wn g N q) := fun w hw => (Ar.an_iter hNo JN.ql.diff q hw).continuousAt.continuousWithinAt
    have h2 := hlim hG (fun n => by
      rw [hsc n]
      rintro _ ⟨u, hu, rfl⟩
      have e1 : Gs (n + R₀) u = a (n + R₀) * k n 1 u := by rw [s5, hk1]
      have h3 : DifferentiableAt ℂ (cj (k n 1) g^[q]) ((a (n + R₀))⁻¹ * Gs (n + R₀) u) := by
        rw [e1, inv_mul_cancel_left₀ (s4 _)]
        exact (hdf n).differentiableAt (((k n 1).isOpenMap _ hWo).mem_nhds (mem_image_of_mem _ hu))
      exact ((DifferentiableAt.comp (f := fun w : ℂ => (a (n + R₀))⁻¹ * w) _ h3 (by fun_prop)).const_mul _).differentiableWithinAt) (by rw [hnm.1]; exact hc) (z := z) (by rw [hnm.1]; exact orb _ hz)
    rw [hnm.2] at h2
    refine h2.congr fun n => ?_
    simp only [hsc n, nm_sc (inv_ne_zero (s4 _))]

end MLC.Ub

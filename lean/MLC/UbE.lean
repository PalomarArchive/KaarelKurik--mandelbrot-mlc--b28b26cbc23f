module

public import MLC.UbD
public import MLC.QbA

@[expose] public section

/-! # Beau bounds at primitive levels: the heights

* `funnels_one`: `FunnelFacts.funnelFacts` for maps of dilatation one, with the constant one;
* `heights`: **the heights of the annular covers are at least `c₀/2` when the period is large**, by linear amplification;
* `res_q`: a quadratic-like restriction of `F^n` with an absolute modulus. -/

open Set Filter Topology Complex Metric Function
open scoped Real ContDiff

noncomputable section
namespace MLC.Ub
open MLC.Annul MLC.Harnack MLC.CoverFacts MLC.FunnelFacts
open MLC.Funnel hiding ex ex_inj ex_surj

/-! ## 1. The conformal case of the covering facts -/

/-- `FunnelFacts.funnelFacts` for dilatation one -/
theorem funnels_one (hU : PlaneUnif) (hRM : Ident.RiemannMapping) (hM : SmoothMRMT) :
    ∀ (F : ℂ → ℂ) (U : Set ℂ) (x₀ : ℂ) (p : ℕ) (K : ℕ → Set ℂ), Height.PlanarPair F U x₀ → Height.PrimitiveCycle F U x₀ p K →
    Height.DilLE F U (8 * p) 1 →
    ∃ (h : ℕ → ℝ) (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ), Funnel.Funnels F (F ⁻¹' U) U p K h P ∧ Funnel.Pull Qs F (F ⁻¹' U) p h P 1 χ J m ∧
      ∀ i < p, Height.AnnularCover U (Height.cyc p K) (K i) (h i) (P i) := by
  intro F U x₀ p K H C hdl
  have hR := extRiemann hRM
  have hp := C.two_le
  have hκ : (1 : ℝ) ≤ 1 := le_rfl
  have hUo := PlanarPairs.isOpen_of_unif H.disk
  have hUc : IsConnected U := by
    obtain ⟨ψ, a, h⟩ := H.disk
    rw [← h.image]; exact (isConnected_ball one_pos).image _ h.diff.continuousOn
  have hY : IsOpen (U \ Height.cyc p K) := hUo.sdiff ((finite_Iio p).isClosed_biUnion fun j hj => (C.compact j hj).isClosed)
  obtain ⟨b1, b2, b3, b4⟩ := basics H C
  obtain ⟨P, h, A⟩ : ∃ (P : ℕ → ℂ → ℂ) (h : ℕ → ℝ), ∀ i < p, AC (K i) (U \ Height.cyc p K) (P i) (h i) :=
    exists_family hU hR hUo hUc (U_bdd H) C.compact C.conn C.full C.nondeg C.disj fun i hi x hx => (C.sub i hi hx).2
  have h0 := (A 0 (by omega)).h_pos
  have Ap : AC (K p) (U \ Height.cyc p K) (P 0) (h 0) := by rw [C.cyc]; exact A 0 (by omega)
  have dl : ∀ n ≤ p, ∀ z, F^[n] z ∈ U → ‖fderiv ℝ F^[n] z‖ ^ 2 ≤ 1 * (fderiv ℝ F^[n] z).det := fun n hn => hdl n (by omega)
  -- the pullbacks
  have lifts : ∀ i < p, ∃ E, TM (K i) (U \ Height.cyc p K) E (h 0 / deg i) ∧ (∀ z ∈ S (h 0 / deg i), ∀ l < p - i, F^[l] (E z) ∈ F ⁻¹' U) ∧
      ∀ z ∈ S (h 0 / deg i), F^[p - i] (E z) = P 0 (deg i * z) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hd : ((deg 0 : ℕ) : ℝ) = 2 := by norm_num [deg]
      have hd' : ((deg 0 : ℕ) : ℂ) = 2 := by norm_num [deg]
      rw [hd, hd', Nat.sub_zero]
      exact pull_zero H C (by omega) le_rfl Ap (A 0 hi)
    · have hd : ((deg i : ℕ) : ℝ) = 1 := by simp [deg, hi0.ne']
      have hd' : ((deg i : ℕ) : ℂ) = 1 := by simp [deg, hi0.ne']
      rw [hd, hd', div_one]
      obtain ⟨E, e1, e2, e3⟩ := pull H C (by omega) le_rfl Ap (p - i) i hi0 (by omega)
      exact ⟨E, e1, e2, fun z hz => by rw [one_mul]; exact e3 z hz⟩
  have all : ∀ i, ∃ (m : ℝ) (χ J : ℂ → ℂ), i < p → Qs 1 (h 0 / deg i) m χ ∧ LM J m (h i) ∧ DifferentiableOn ℂ J (S m) ∧
      (∀ z ∈ S (h 0 / deg i), ∀ l < p - i, F^[l] (P i (J (χ z))) ∈ F ⁻¹' U) ∧ ∀ z ∈ S (h 0 / deg i), F^[p - i] (P i (J (χ z))) = P 0 (deg i * z) := fun i => by
    by_cases hi : i < p
    swap
    · exact ⟨0, fun z => z, fun z => z, fun h => absurd h hi⟩
    obtain ⟨E, T, e1, e2⟩ := lifts i hi
    have hd0 : (0 : ℝ) < deg i := by exact_mod_cast deg_pos i
    have hdc : ((deg i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (deg_pos i).ne'
    have hdm : ∀ z ∈ S (h 0 / deg i), (deg i : ℂ) * z ∈ S (h 0) := fun z hz => by
      have h2 := hz.2
      rw [lt_div_iff₀ hd0] at h2
      have h3 : ((deg i : ℂ) * z).im = deg i * z.im := by simp
      exact ⟨by rw [h3]; exact mul_pos hd0 hz.1, by rw [h3]; linarith⟩
    have hs := pull_smooth H C hκ (dl (p - i) (by omega)) Ap T.cont hdc hdm e2
    obtain ⟨m, χ, J, s1, s2, s3, s4⟩ := stoilowY hU hR hM hκ (A i hi) (b1 i hi.le) T (fun z hz => (hs z hz).1.contDiffWithinAt) fun z hz => (hs z hz).2
    exact ⟨m, χ, J, fun _ => ⟨s1, s2, s3, fun z hz l hl => by rw [s4 z hz]; exact e1 z hz l hl, fun z hz => by rw [s4 z hz]; exact e2 z hz⟩⟩
  choose m χ J hJ using all
  refine ⟨h, P, χ, J, m, funnels H C hY A, ⟨fun i hi => (hJ i hi).1, fun i hi => (hJ i hi).2.1.toHol (hJ i hi).2.2.1, fun i hi => (hJ i hi).2.1.inj, fun i hi => (hJ i hi).2.1.onto,
    fun i hi => (hJ i hi).2.2.2.1, fun i hi => (hJ i hi).2.2.2.2⟩, fun i hi => annular_of (A i hi) hY (C.compact i hi) (C.conn i hi) (b1 i hi.le)⟩

/-! ## 2. The round annulus -/

/-- the ring between two circles -/
lemma modGE_round {a b : ℝ} (ha : 0 < a) (hab : a < b) {𝒦 : Set ℂ} (h𝒦 : 𝒦 ⊆ ball 0 a) : ModGE (ball 0 b) 𝒦 (Real.log (b / a) / (2 * π)) := by
  have hpi := Real.pi_pos
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hn : ∀ z, ‖(a : ℂ) * Funnel.ex z‖ = a * Real.exp (2 * π * z.im) := fun z => by rw [norm_mul, Funnel.norm_ex, norm_real, Real.norm_of_nonneg ha.le]
  have hlo : ∀ y : ℝ, 0 < y → a < a * Real.exp (2 * π * y) := fun y hy => by
    have := Real.one_lt_exp_iff.2 (by positivity : 0 < 2 * π * y); nlinarith
  have hhi : ∀ y : ℝ, y < Real.log (b / a) / (2 * π) → a * Real.exp (2 * π * y) < b := fun y hy => by
    rw [lt_div_iff₀ (by positivity), Real.lt_log_iff_exp_lt (div_pos (ha.trans hab) ha), lt_div_iff₀ ha, mul_comm y] at hy; linarith
  refine ⟨fun z => a * Funnel.ex z, ⟨by unfold Funnel.ex; fun_prop, fun z hz => ?_, fun z _ w _ h => Funnel.ex_inj (mul_left_cancel₀ hac h),
    fun z hz => ⟨?_, fun h => ?_⟩⟩, fun y hy => ?_⟩
  · rw [(collar_ex (z.im + 1)).period z ⟨hz.1, by linarith⟩]
  · rw [mem_ball_zero_iff, hn]; exact hhi _ hz.2
  · have h1 := h𝒦 h
    rw [mem_ball_zero_iff, hn] at h1; linarith [hlo _ hz.1]
  · set r := a * Real.exp (2 * π * y) with hr
    have hr1 := hlo y hy.1
    have hr2 := hhi y hy.2
    have hl : ∀ w ∈ lvl (fun z => a * Funnel.ex z) y, ‖w‖ = r := by
      rintro _ ⟨z, hz, rfl⟩; simp only; rw [hn, show z.im = y from hz]
    have hl' : ∀ w : ℂ, ‖w‖ = r → w ∈ lvl (fun z => a * Funnel.ex z) y := by
      intro w hw
      have hw0 : w ≠ 0 := by rintro rfl; rw [norm_zero] at hw; linarith
      obtain ⟨z, hz⟩ := Funnel.ex_surj (div_ne_zero hw0 hac)
      have hz5 : a * Funnel.ex z = w := by rw [hz, mul_div_cancel₀ _ hac]
      refine ⟨z, ?_, hz5⟩
      have h1 : a * Real.exp (2 * π * z.im) = a * Real.exp (2 * π * y) := by rw [← hn, hz5, hw]
      have h2 := Real.exp_injective (mul_left_cancel₀ ha.ne' h1)
      exact mul_left_cancel₀ (by positivity) h2
    refine sep_of_open (A := ball 0 r) (B := (closedBall 0 r)ᶜ) isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_compl_right.mono_left ball_subset_closedBall) (fun w hw => ?_) (h𝒦.trans (ball_subset_ball hr1.le))
      (compl_subset_compl.2 (closedBall_subset_ball hr2)) ?_
    · rcases lt_trichotomy ‖w‖ r with h | h | h
      · exact .inl (mem_ball_zero_iff.2 h)
      · exact absurd (hl' w h) hw
      · exact .inr (by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith)
    · refine disjoint_left.2 fun w hw hwl => ?_
      have h1 := h𝒦 hw
      rw [mem_ball_zero_iff, hl w hwl] at h1; linarith

/-! ## 3. The heights -/

variable {q : ℂ → ℂ} {R ρ : ℝ} {Q : ℂ ≃ₜ ℂ} {K δ : ℝ} {h : ℂ ≃ₜ ℂ} {y : ℂ} {n : ℕ} {t t' : ℝ} {r : ℂ}

/-- the modulus around the cycle -/
def mrho (ρ : ℝ) : ℝ := Real.log (((1 + ρ) / 2) / ((1 + 3 * ρ) / 4)) / (2 * π)

lemma mrho_pos (h0 : 0 ≤ ρ) (h1 : ρ < 1) : 0 < mrho ρ :=
  div_pos (Real.log_pos ((one_lt_div (by linarith)).2 (by linarith))) Real.two_pi_pos

/-- the cycle of the pair -/
def Kq (h : ℂ ≃ₜ ℂ) (y : ℂ) (n : ℕ) (j : ℕ) : Set ℂ := h ⁻¹' ((MLC.f y)^[j] '' Tun.Kn y n)

/-- **linear amplification gives heights that do not depend on the modulus, for large periods** -/
theorem heights {c₀ : ℝ} (hc₀ : 0 < c₀) (h31 : Height.Amplification c₀) (P : TnE.Pair q R ρ) (X : Exn q Q) (T : Wd.Stn q ρ K δ h y) (Pr : Tun.Po n t t' r) (hs : ¬ LitRen.SameOrb t t') (hy : y ∈ Tun.Co n t t' r)
    (hn : 1 / mrho ρ ≤ n) : ∃ (η : ℕ → ℝ) (Pc χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ), Funnels (Fq Q) (Fq Q ⁻¹' ball 0 ((1 + ρ) / 2)) (ball 0 ((1 + ρ) / 2)) n (Kq h y n) η Pc ∧
      Pull Qs (Fq Q) (Fq Q ⁻¹' ball 0 ((1 + ρ) / 2)) n η Pc 1 χ J m ∧ ∀ i < n, c₀ / 2 ≤ η i := by
  have E : BaseFacts := Fbr.base
  have h0 := rho_nonneg P
  have h1 := P.lt_one
  have H := pair_q P X
  obtain ⟨C, a, M⟩ := marked_q P X T Pr hs hy
  have hdl := dil_q P X (8 * n)
  obtain ⟨η, Pc, χ, J, m, F1, F2, F3⟩ := funnels_one E.unif E.riemann E.mrmt _ _ _ _ _ H C hdl
  have n0 : 0 < n := by have := Pr.two_le; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast n0
  have hη := F1.h_pos 0 n0
  have hsub : Height.cyc n (Kq h y n) ⊆ ball 0 ((1 + 3 * ρ) / 4) := fun z hz => by
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
    exact closedBall_subset_ball (by linarith) (clos P X (subset_closure (C.sub i hi hz).1))
  have hhol : ∀ z ∈ Height.cyc n (Kq h y n), ∀ᶠ z' in 𝓝 z, DifferentiableAt ℂ (Fq Q) z' := fun z hz => by
    obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
    filter_upwards [(isOpen_ball.preimage H.smooth.continuous).mem_nhds (C.sub i hi hz).1] with w hw
    obtain ⟨u, hu, rfl⟩ := (pre_iff P X w).1 hw
    exact hol_Fq P X (by nlinarith [norm_nonneg u])
  have hdl' : Height.DilLE (Fq Q) (ball 0 ((1 + ρ) / 2)) (8 * n) 1.05 := fun k hk z hz => by
    have := hdl k hk z hz
    nlinarith [sq_nonneg ‖fderiv ℝ (Fq Q)^[k] z‖]
  have hμ := mrho_pos h0 h1
  have hA := h31 _ _ _ _ _ a _ _ H C hhol (M _) hdl' (F3 0 n0) _ hμ (modGE_round (by linarith) (by linarith) hsub)
  have hw : 1 / η 0 ≤ 2 / c₀ := by
    rw [le_div_iff₀ hc₀]
    have h2 : c₀ * n * (1 / η 0) ≤ 2 * n := by linarith
    have h3 : n * (1 / η 0 * c₀) ≤ n * 2 := by linarith
    exact le_of_mul_le_mul_left h3 hnR
  have hη0 : c₀ / 2 ≤ η 0 := by
    rw [div_le_div_iff₀ hη hc₀] at hw; linarith
  refine ⟨η, Pc, χ, J, m, F1, F2, fun i hi => hη0.trans ?_⟩
  have := Height.lemma_2_2 (qcFacts E.unif) F1 F2 le_rfl hi
  rwa [div_one] at this

/-! ## 4. The restriction -/

/-- a proper map `g : A → B` of disks of degree two, with the double point `c`, and orbits in `D` for `n` steps -/
structure Pd (g : ℂ → ℂ) (n : ℕ) (D A B : Set ℂ) (c : ℂ) : Prop where
  disk : IsDisk B
  disk' : IsDisk A
  cpt : IsCompact (closure A)
  sub : closure A ⊆ B
  mem : c ∈ A
  image : g^[n] '' A = B
  proper : ∀ C ⊆ B, IsCompact C → IsCompact (A ∩ g^[n] ⁻¹' C)
  crit : ∀ ζ ∈ A, g^[n] ζ = g^[n] c → ζ = c
  orb : ∀ z ∈ A, ∀ i < n, g^[i] z ∈ D
  ne : ∀ i, 1 ≤ i → i < n → g^[i] c ≠ c
  stay : ∀ k, (g^[n])^[k] c ∈ A

/-- **a restriction of `F^n` with an absolute modulus** -/
theorem res_q : ∃ ν > 0, ∀ {q : ℂ → ℂ} {R ρ : ℝ} {Q : ℂ ≃ₜ ℂ} {K δ : ℝ} {h : ℂ ≃ₜ ℂ} {y : ℂ} {n : ℕ} {t t' : ℝ} {r : ℂ}, TnE.Pair q R ρ → Exn q Q → Wd.Stn q ρ K δ h y → Tun.Po n t t' r → ¬ LitRen.SameOrb t t' →
    y ∈ Tun.Co n t t' r → 1 / mrho ρ ≤ n → ∃ V' V, Pd (Fq Q) n (Fq Q ⁻¹' ball 0 ((1 + ρ) / 2)) V' V (q 0) ∧ V ⊆ ball 0 ((1 + ρ) / 2) ∧ ModGE V (closure V') ν := by
  have E : BaseFacts := Fbr.base
  obtain ⟨c₀, hc₀, h31⟩ := Mx.prim_facts.1
  have hQ := qcFacts E.unif
  obtain ⟨s, hs, δ₁, d0, -, κν, hκ, hR⟩ := lemma_6_4 hQ (half_pos hc₀)
  refine ⟨δ₁ / 2, half_pos d0, fun {q R ρ Q K δ h y n t t' r} P X T Pr hsO hy hn => ?_⟩
  obtain ⟨η, Pc, χ, J, m, F1, F2, hη⟩ := heights hc₀ h31 P X T Pr hsO hy hn
  obtain ⟨C, -, -⟩ := marked_q P X T Pr hsO hy
  have H := pair_q P X
  have n2 := Pr.two_le
  have n0 : 0 < n := by omega
  have hx : q 0 ∈ Kq h y n 0 := C.crit
  have Rs := hR _ _ _ _ _ _ _ _ _ _ _ F1 F2 le_rfl hκ.le hη _ hx
  have hs0 : s < η 0 / 2 := by linarith [hs.2, hη 0 n0]
  have hcomp := component_eq hQ F1 F2 n0 hs.1 hs0 hx
  rw [Nat.sub_zero] at hcomp
  set W := D (Kq h y n 0) (Pc 0) s with hW
  set W' := connectedComponentIn (pre (Fq Q) (Fq Q ⁻¹' ball 0 ((1 + ρ) / 2)) n W) (q 0) with hW'
  have pr := Rs.proper
  have hstep := F1.step
  have hWU : W ⊆ ball 0 ((1 + ρ) / 2) := by
    rintro x (h | ⟨z, hz, rfl⟩)
    · exact (C.sub 0 n0 h).2
    · exact (F1.maps 0 n0 (S_mono (by linarith [F1.h_pos 0 n0]) hz)).1
  have horb : ∀ z ∈ W', ∀ i < n, (Fq Q)^[i] z ∈ Fq Q ⁻¹' ball 0 ((1 + ρ) / 2) := fun z hz => (connectedComponentIn_subset _ _ hz).1
  have hK0 : (Fq Q)^[n] (q 0) ∈ Kq h y n 0 := by
    have h1 := F1.iter (i := 0) n (by omega)
    rw [zero_add, F1.cyc] at h1
    exact h1 ▸ mem_image_of_mem _ hx
  have d2 : ((deg 0 : ℕ) : ℝ) = 2 := by simp [deg]
  have d2' : ((deg 0 : ℕ) : ℂ) = 2 := by simp [deg]
  refine ⟨W', W, ⟨Rs.disk, Rs.disk', Rs.compact, Rs.sub, Rs.core hx, pr.image, pr.proper, fun ζ hζ he => ?_, horb, fun i i1 i2 e => ?_, fun k => ?_⟩, hWU, Rs.mod_ge⟩
  rotate_left
  · have h1 := F1.iter (i := 0) i (by omega)
    rw [zero_add] at h1
    exact disjoint_left.1 (C.disj i i2 0 n0 (by omega)) (h1 ▸ mem_image_of_mem _ hx) (e.symm ▸ hx)
  · refine Rs.core ?_
    have h1 := F1.iter (i := 0) n (by omega)
    rw [zero_add, F1.cyc] at h1
    induction k with
    | zero => exact hx
    | succ k ih => rw [iterate_succ_apply']; exact h1 ▸ mem_image_of_mem _ ih
  rw [hcomp] at hζ
  rcases hζ with hζ | ⟨z, hz, rfl⟩
  · -- on the continuum
    have key : ∀ j, 1 ≤ j → j ≤ n → (Fq Q)^[j] ζ = (Fq Q)^[j] (q 0) → Fq Q ζ = Fq Q (q 0) := fun j => by
      induction j with
      | zero => intro h; omega
      | succ j ih =>
        intro _ hj e
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact e
        · rw [iterate_succ_apply', iterate_succ_apply'] at e
          have m1 : ∀ x ∈ Kq h y n 0, (Fq Q)^[j] x ∈ Kq h y n j := fun x hx => by
            have := F1.iter (i := 0) j (by omega)
            rw [zero_add] at this; exact this ▸ mem_image_of_mem _ hx
          exact ih hj0 (by omega) (C.inj j hj0 (by omega) (m1 _ hζ) (m1 _ hx) e)
    have e := key n (by omega) le_rfl he
    have hQ0 : Q.symm (q 0) = 0 := by rw [← X.eq 0 (mem_closedBall_self zero_le_one), Q.symm_apply_apply]
    have e1 : (Q.symm ζ) ^ 2 = (Q.symm (q 0)) ^ 2 := e
    rw [hQ0, zero_pow two_ne_zero, pow_eq_zero_iff two_ne_zero] at e1
    exact Q.symm.injective (e1.trans hQ0.symm)
  · exfalso
    rw [d2] at hz
    have z1 : z ∈ S (η 0 / 2) := S_mono (by linarith [hs.1]) hz
    have h1 := F2.cov 0 n0 z (by rw [d2]; exact z1)
    rw [Nat.sub_zero, d2'] at h1
    have h2 : (Fq Q)^[n] (cv Pc J χ 0 z) = Pc 0 (2 * z) := h1
    have : (2 * z).im = 2 * z.im := by simp
    have h3 := (F1.maps 0 n0 (x := 2 * z) ⟨by rw [this]; linarith [z1.1], by rw [this]; linarith [z1.2]⟩).2
    exact h3 (mem_biUnion (show 0 ∈ Iio n from n0) (by rw [← h2, he]; exact hK0))

end MLC.Ub

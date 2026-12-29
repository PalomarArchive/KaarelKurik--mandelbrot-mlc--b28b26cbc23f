module

public import MLC.ArZH
public import MLC.FunnelFactsA

@[expose] public section

/-! # Rigidity of histories, II

**`rigid`**: let `Φ` be a quasiconformal homeomorphism of the plane that fixes `0`, such that `Φ ∘ F_m ∘ Φ⁻¹` is holomorphic near the image of the filled set, for all maps `F_m` of a history (in the scale of level 0), and that is conformal almost everywhere on all these filled sets. Then `Φ` is linear.
This is McMullen's theorem that a tower has no invariant line field, for limits of the levels of parameters of bounded type. -/

open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen NoWanderingDomains

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

/-- `Φ` in the scale `A`, normalized at `0` and `1` -/
def nmz (Φ : ℂ ≃ₜ ℂ) (A : ℂ) (hA : A ≠ 0) (h : Φ A ≠ 0) : ℂ ≃ₜ ℂ := ((Homeomorph.mulLeft₀ A hA).trans Φ).trans (Homeomorph.mulLeft₀ (Φ A)⁻¹ (inv_ne_zero h))

lemma nmz_apply (Φ : ℂ ≃ₜ ℂ) {A : ℂ} (hA : A ≠ 0) (h : Φ A ≠ 0) (u : ℂ) : nmz Φ A hA h u = (Φ A)⁻¹ * Φ (A * u) := rfl

lemma nmz_symm (Φ : ℂ ≃ₜ ℂ) {A : ℂ} (hA : A ≠ 0) (h : Φ A ≠ 0) (w : ℂ) : (nmz Φ A hA h).symm w = Φ.symm (Φ A * w) / A := by
  rw [Homeomorph.symm_apply_eq, nmz_apply, mul_div_cancel₀ _ hA, Φ.apply_symm_apply, inv_mul_cancel_left₀ h]

lemma nmz_qc {Φ : ℂ ≃ₜ ℂ} {K : ℝ} (hΦ : IsQCGeometric Φ K) {A : ℂ} (hA : A ≠ 0) (h : Φ A ≠ 0) : IsQCGeometric (nmz Φ A hA h) K := by
  have h1 := isQCGeometric_affine_comp (isQCGeometric_comp_affine hΦ hA 0) (inv_ne_zero h) (d := 0)
  refine (congrArg (fun k => IsQCGeometric k K) (funext fun u => ?_)).mp h1
  simp [nmz_apply]

/-- a point where a quasiconformal map is differentiable, not conformal -/
lemma exists_pt {Φ : ℂ ≃ₜ ℂ} {K : ℝ} (hΦ : IsQCGeometric Φ K) (h0 : Φ 0 = 0) {P : ℂ → Prop} (hP : ∀ᵐ z, P z) (hne : ¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ z, Φ z = c * z) :
    ∃ x α β, P x ∧ ¬ DifferentiableAt ℂ Φ x ∧ β ≠ 0 ∧ ‖β‖ < ‖α‖ ∧ HasFDerivAt Φ (rl α β) x := by
  have hall : ¬ ∀ᵐ z, DifferentiableAt ℂ Φ z := fun h => by
    obtain ⟨b', -, hb'⟩ := isQCAnalytic_of_isQCGeometric hΦ.1 hΦ
    obtain ⟨L, hL⟩ := Str.mqc_global hb'
    have hhol : Differentiable ℂ Φ := differentiableOn_univ.1 (hL.holomorphic' isOpen_univ subset_rfl (ae_restrict_of_ae h))
    obtain ⟨c, d, hc, e⟩ := eq_affine_of_differentiable_of_injective hhol Φ.injective
    have e0 := congrFun e 0
    rw [h0, mul_zero, zero_add] at e0
    exact hne ⟨c, hc, fun z => by rw [e, ← e0]; simp only [add_zero]⟩
  obtain ⟨x, h1, ⟨h2, h3⟩, h4⟩ := ((not_eventually.1 hall).and_eventually ((TnE.ae_det hΦ).and hP)).exists
  obtain ⟨α, β, e⟩ := exists_rl (fderiv ℝ Φ x)
  have hd : HasFDerivAt Φ (rl α β) x := e ▸ h2.hasFDerivAt
  refine ⟨x, α, β, h4, h1, ?_, ?_, hd⟩
  · rintro rfl
    refine h1 (hasDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_of_restrictScalars ℝ (f' := ContinuousLinearMap.toSpanSingleton ℂ α) hd ?_)).differentiableAt
    ext1 v; simp [mul_comm]
  · rw [e, FunnelFacts.det_ab] at h3
    simp only [rl_apply, map_one, conj_I] at h3
    rw [show (α * 1 + β * 1 - I * (α * I + β * -I)) / 2 = α by linear_combination (-(α - β) / 2) * I_sq,
      show (α * 1 + β * 1 + I * (α * I + β * -I)) / 2 = β by linear_combination ((α - β) / 2) * I_sq] at h3
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- one inverse branch, near the point `x / A`, with bounds -/
lemma one_branch (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {q J t : ℕ} {v : ℂ} {r : ℝ} {ζ : ℕ → ℂ} (ho : ∀ i < t, (G s)^[i] v ∈ src s) (C : Cha (G s) (Stay (G s) (src s) q) J ((G s)^[t] v) r ζ)
    {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hρJ : 8 * ρ ≤ 1 / ((J : ℝ) + 1)) (hp : ‖ζ J - p‖ < ρ) :
    ∃ H, Br (G s) (src s) t p ρ H ∧ ball p ρ ⊆ Stay (G s) (src s) q ∧ ‖H p - v‖ ≤ 8192 ^ (J + 1) * (J + 1) * (2 * B + ρ) * ‖deriv (G s)^[t] v‖⁻¹ ∧
      (8192 ^ (J + 1) : ℝ)⁻¹ * ‖deriv (G s)^[t] v‖⁻¹ ≤ ‖deriv H p‖ ∧ ‖deriv H p‖ ≤ 8192 ^ (J + 1) * ‖deriv (G s)^[t] v‖⁻¹ := by
  have hQ := ql_G hθ hs
  obtain ⟨H, h1, h2, h3, h4⟩ := lift_chain hQ (G_diff hs) ((fun z hz => hQ.subset (hz 0 (Nat.zero_le _))) : Stay (G s) (src s) q ⊆ tgt s) C ho rfl J le_rfl
  have hr := C.pos
  have hrl : 8 * ρ ≤ r := hρJ.trans C.low
  have hrB : r ≤ 2 * B := rad_le (c := ζ J) (fun w hw => mem_closedBall_zero_iff.2 (src_bdd hθ hs (C.sub J le_rfl hw 0 (Nat.zero_le _)))) hr
  have hsub : ball (ζ J) (2 * ρ) ⊆ ball (ζ J) r := ball_subset_ball (by linarith)
  have hpb : p ∈ ball (ζ J) ρ := by rwa [mem_ball', dist_eq_norm]
  have hpr : ball p ρ ⊆ ball (ζ J) r := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw ⊢
    have : ‖w - ζ J‖ ≤ ‖w - p‖ + ‖p - ζ J‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev p] at this; linarith
  obtain ⟨m1, m2⟩ := Quad.NT.koebe_two hρ (h1.diff.mono hsub) (h1.inj.mono hsub) (mem_ball_self hρ) hpb
  obtain ⟨m3, -⟩ := Quad.NT.koebe_two hρ (h1.diff.mono hsub) (h1.inj.mono hsub) hpb (mem_ball_self hρ)
  set D := ‖deriv (G s)^[t] v‖⁻¹
  have hD : 0 ≤ D := by positivity
  have hP : (1 : ℝ) ≤ 8192 ^ J := one_le_pow₀ (by norm_num)
  have hP0 : (0 : ℝ) < 8192 ^ J := by positivity
  have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
  refine ⟨H, ⟨h1.diff.mono hpr, fun w hw => h1.orb w (hpr hw), fun w hw => h1.right w (hpr hw)⟩, hpr.trans (C.sub J le_rfl), ?_, ?_, ?_⟩
  · have b1 : ‖H p - v‖ ≤ ‖H p - H (ζ J)‖ + ‖H (ζ J) - v‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have b2 : ‖H p - H (ζ J)‖ ≤ 8192 * ρ * (8192 ^ J * D) := m2.trans (by gcongr)
    have b3 : (J : ℝ) * 8192 ^ J * r * D ≤ J * 8192 ^ J * (2 * B) * D := by gcongr
    have b4 : 0 ≤ 2 * B := hr.le.trans hrB
    calc _ ≤ 8192 * ρ * (8192 ^ J * D) + J * 8192 ^ J * (2 * B) * D := by linarith
      _ ≤ 8192 * ρ * (8192 ^ J * D) * (J + 1) + 8192 * ((J + 1) * 8192 ^ J * (2 * B) * D) := by
          have c1 : 0 ≤ 8192 * ρ * (8192 ^ J * D) * J := by positivity
          have c2 : 0 ≤ 8192 ^ J * (2 * B) * D := by positivity
          have c3 : 0 ≤ (J : ℝ) * (8192 ^ J * (2 * B) * D) := by positivity
          nlinarith
      _ = _ := by rw [pow_succ]; ring
  · rw [inv_mul_le_iff₀ (by positivity), pow_succ]
    calc D ≤ 8192 ^ J * ‖deriv H (ζ J)‖ := h2
      _ ≤ 8192 ^ J * (4096 * ‖deriv H p‖) := by gcongr
      _ ≤ 8192 ^ J * (8192 * ‖deriv H p‖) := by gcongr; norm_num
      _ = _ := by ring
  · rw [pow_succ]
    calc _ ≤ 4096 * ‖deriv H (ζ J)‖ := m1
      _ ≤ 8192 * (8192 ^ J * D) := by gcongr; norm_num
      _ = _ := by ring

/-- **rigidity of a history** -/
theorem rigid (hδ : 0 < δ) (hθ : θ < 1) {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} {n : ℕ → ℕ}
    (H : Hi b B δ θ N s a y ι) (Λ : Lm b B δ θ s a x l S d n) {Φ : ℂ ≃ₜ ℂ} {K : ℝ} (hΦ : IsQCGeometric Φ K) (h0 : Φ 0 = 0) {q : ℕ}
    (hinv : ∀ m, ∀ z ∈ Stay (G (s m)) (src (s m)) q, DifferentiableAt ℂ (fun w => Φ (scl a 0 m * G (s m) (Φ.symm w / scl a 0 m))) (Φ (scl a 0 m * z)))
    (hcon : ∀ m, ∀ᵐ z, z / scl a 0 m ∈ Kf (G (s m)) (src (s m)) → DifferentiableAt ℂ Φ z) : ∃ c : ℂ, c ≠ 0 ∧ ∀ z, Φ z = c * z := by
  by_contra hne
  obtain ⟨X, α, β, hX, hXd, hβ, hαβ, hL⟩ := exists_pt hΦ h0 (ae_all_iff.2 hcon) hne
  have hXK : ∀ m, X / scl a 0 m ∉ Kf (G (s m)) (src (s m)) := fun m h => hXd (hX m h)
  -- the constants
  obtain ⟨n₂, τ, hn, hτ, hτ1, hex⟩ := exits (B := B) (N := N) b hδ hθ (q + 5)
  obtain ⟨J, hJ⟩ := chains₁ (B := B) (N := N) b hδ hθ (q + 1) n₂
  obtain ⟨ε₀, hε₀, hbs⟩ := ball_stay (B := B) hδ hθ n₂
  -- a level where the point stays long
  obtain ⟨m, hm⟩ : ∃ m, X / scl a 0 m ∈ Stay (G (s m)) (src (s m)) n₂ := by
    have h1 : Tendsto (fun j => ‖X‖ / ‖scl a 0 j‖) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (H.scl_top hδ hθ 0)
    obtain ⟨m, hm⟩ := (h1.eventually (gt_mem_nhds hε₀)).exists
    exact ⟨m, hbs _ (y m) (H.box m) (H.cls m) (by rw [mem_ball_zero_iff, norm_div]; exact hm)⟩
  have hA : ∀ j, scl a 0 (m + j) = scl a 0 m * scl a m j := fun j => by have := scl_add a 0 m j; rwa [Nat.zero_add] at this
  have hz : ∀ j, X / scl a 0 m / scl a m j = X / scl a 0 (m + j) := fun j => by rw [hA, div_div]
  obtain ⟨C, hC, hCj⟩ := hex s a y ι x l S d n H Λ m _ hm fun j => by rw [hz]; exact hXK _
  simp only [hz] at hCj
  choose t ht1 ht2 ht3 ht4 using hCj
  choose r ζ hch using fun j => hJ s a y ι x l S d n H Λ (m + j) _ (ht2 j) (ht3 j)
  set D : ℕ → ℝ := fun j => ‖deriv (G (s (m + j)))^[t j] (X / scl a 0 (m + j))‖ with hD
  have hsn := H.scl_ne
  have hD0 : ∀ j, 0 < D j := fun j => by
    have h1 := (norm_pos_iff.2 (hsn m j)).trans_le (ht4 j)
    by_contra! h2
    exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2))
  set ε : ℕ → ℝ := fun j => ‖scl a 0 (m + j)‖ * (D j)⁻¹ with hε
  have ε0 : ∀ j, 0 < ε j := fun j => mul_pos (norm_pos_iff.2 (hsn _ _)) (inv_pos.2 (hD0 j))
  have hεl : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => ‖scl a 0 m‖ * C * τ ^ j) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hτ.le hτ1).const_mul (‖scl a 0 m‖ * C)
    refine squeeze_zero (fun j => (ε0 j).le) (fun j => ?_) h1
    simp only [hε]
    rw [← div_eq_mul_inv, div_le_iff₀ (hD0 j), hA, norm_mul, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← mul_assoc]; exact ht4 j
  -- the normalized maps
  have hΦA : ∀ j, Φ (scl a 0 (m + j)) ≠ 0 := fun j e => hsn 0 (m + j) (Φ.injective (e.trans h0.symm))
  set Ψ : ℕ → ℂ ≃ₜ ℂ := fun j => nmz Φ (scl a 0 (m + j)) (hsn _ _) (hΦA j) with hΨ
  -- subsequences
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hζB : ∀ j, ζ j J ∈ closedBall (0 : ℂ) B := fun j => mem_closedBall_zero_iff.2 (src_bdd hθ (H.box _) ((hch j).sub J le_rfl (mem_ball_self (hch j).pos) 0 (Nat.zero_le _)))
  obtain ⟨⟨⟨s₀, y₀⟩, p⟩, hp, φ, hφ, hl⟩ := (((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).prod (isCompact_closedBall (0 : ℂ) B)).tendsto_subseq
    (x := fun j => ((s (m + j), y (m + j)), ζ j J)) fun j => ⟨⟨H.box _, mem_univ _⟩, hζB j⟩
  obtain ⟨ψ, Ψ₀, hψ, -, j1, j2⟩ := Ly.sublim (D := fun i => Ψ (φ i)) (fun i => nmz_qc hΦ _ _) (fun i => by simp only [hΨ]; rw [nmz_apply, mul_zero, h0, mul_zero])
    fun i => by simp only [hΨ]; rw [nmz_apply, mul_one, inv_mul_cancel₀ (hΦA _)]
  have hs₀ : s₀ ∈ Box B δ θ := hp.1.1
  have hψt := hψ.tendsto_atTop
  have l1 : Tendsto (fun i => s (m + φ (ψ i))) atTop (𝓝 s₀) := (((continuous_fst.comp continuous_fst).tendsto _).comp hl).comp hψt
  have l2 : Tendsto (fun i => y (m + φ (ψ i))) atTop (𝓝 y₀) := (((continuous_snd.comp continuous_fst).tendsto _).comp hl).comp hψt
  have l3 : Tendsto (fun i => ζ (φ (ψ i)) J) atTop (𝓝 p) := ((continuous_snd.tendsto _).comp hl).comp hψt
  have hc₀ : Cls y₀ (G s₀) (src s₀) := limclass TnE.lyu413 hδ hθ (fun k => H.box _) hs₀ l1 l2 fun k => H.cls _
  have hy₀ : Bty b y₀ := bty_lim (fun k => H.bty _) l2
  have hpS : p ∈ Stay (G s₀) (src s₀) q := orb_bwd hδ hθ (fun k => H.box _) hs₀ l1 l3 q (.of_forall fun i => (hch _).sub J le_rfl (mem_ball_self (hch _).pos))
  have hp0 : G s₀ p = 0 := tendsto_nhds_unique (g_lim hδ hs₀ (box_nw (fun k => H.box _) l1) l3 (hpS 0 (Nat.zero_le _))) (tendsto_const_nhds.congr fun i => ((hch _).zero).symm)
  -- the maps in the coordinates
  have hR : ∀ j, ∀ z ∈ Stay (G (s (m + j))) (src (s (m + j))) q, DifferentiableAt ℂ (fun w => Ψ j (G (s (m + j)) ((Ψ j).symm w))) (Ψ j z) := fun j z hz => by
    have h1 := hinv (m + j) z hz
    simp only [hΨ, nmz_symm]
    have h2 : (fun w => nmz Φ (scl a 0 (m + j)) (hsn _ _) (hΦA j) (G (s (m + j)) (Φ.symm (Φ (scl a 0 (m + j)) * w) / scl a 0 (m + j)))) =
        fun w => (Φ (scl a 0 (m + j)))⁻¹ * (fun w => Φ (scl a 0 (m + j) * G (s (m + j)) (Φ.symm w / scl a 0 (m + j)))) (Φ (scl a 0 (m + j)) * w) := rfl
    rw [h2]
    refine (DifferentiableAt.comp (g := fun w => Φ (scl a 0 (m + j) * G (s (m + j)) (Φ.symm w / scl a 0 (m + j)))) _ ?_ (by fun_prop)).const_mul _
    rw [nmz_apply, mul_inv_cancel_left₀ (hΦA j)]; exact h1
  have hRl := lim_hol hδ hθ (fun i => H.box (m + φ (ψ i))) hs₀ l1 hc₀.1 q j1 j2 fun i => hR _
  -- the blow-up
  set ρ : ℝ := 1 / ((J : ℝ) + 1) / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 l3 ρ hρ0)
  choose Hb hb1 hb2 hb3 hb4 hb5 using fun i => one_branch hθ (H.box (m + φ (ψ (i + i₀)))) (ht1 _) (hch (φ (ψ (i + i₀)))) hρ0 (by rw [hρ]; linarith) (by rw [← dist_eq_norm]; exact hi₀ (i + i₀) (Nat.le_add_left _ _))
  have hst : Tendsto (fun i => i + i₀) atTop atTop := tendsto_add_atTop_nat i₀
  have hσ : Tendsto (fun i => φ (ψ (i + i₀))) atTop atTop := (hφ.tendsto_atTop.comp hψt).comp hst
  set P : ℝ := 8192 ^ (J + 1) with hP
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  set C' : ℝ := P * (J + 1) * (2 * B + ρ) + P with hC'
  have hB : 0 ≤ B := (norm_nonneg _).trans (src_bdd hθ hs₀ (hc₀.1 0))
  have hGd := blow (Φ := Φ) (x := X) (α := α) (β := β) (ε := fun i => ε (φ (ψ (i + i₀)))) (p := p) (ρ := ρ) (c := P⁻¹) (C := C') hβ hαβ hL (fun i => ε0 _) (hεl.comp hσ) hρ0 (by positivity)
    (k := fun i u => scl a 0 (m + φ (ψ (i + i₀))) * Hb i u) (fun i => (hb1 i).diff.const_mul _) (fun i u hu v hv e => (hb1 i).inj hu hv (mul_left_cancel₀ (hsn _ _) e)) ?_ ?_ ?_
    (Ψ := fun i => Ψ (φ (ψ (i + i₀)))) (Ψ₀ := Ψ₀) (fun z => (j2 z).at (hst.comp tendsto_fst) tendsto_snd) ?_
  · exact no_gd hδ hθ hs₀ hy₀ hc₀ hRl hpS hp0 hGd
  · intro i
    have e : scl a 0 (m + φ (ψ (i + i₀))) * Hb i p - X = scl a 0 (m + φ (ψ (i + i₀))) * (Hb i p - X / scl a 0 (m + φ (ψ (i + i₀)))) := by rw [mul_sub, mul_div_cancel₀ _ (hsn _ _)]
    rw [e, norm_mul]
    calc _ ≤ ‖scl a 0 (m + φ (ψ (i + i₀)))‖ * (P * (J + 1) * (2 * B + ρ) * (D (φ (ψ (i + i₀))))⁻¹) := mul_le_mul_of_nonneg_left (hb3 i) (norm_nonneg _)
      _ = P * (J + 1) * (2 * B + ρ) * ε (φ (ψ (i + i₀))) := by simp only [hε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hC']; linarith) (ε0 _).le
  · intro i
    have h1 : deriv (fun u => scl a 0 (m + φ (ψ (i + i₀))) * Hb i u) p = scl a 0 (m + φ (ψ (i + i₀))) * deriv (Hb i) p := deriv_const_mul _ ((hb1 i).diff.differentiableAt (ball_mem_nhds p hρ0))
    rw [h1, norm_mul]
    calc _ = ‖scl a 0 (m + φ (ψ (i + i₀)))‖ * (P⁻¹ * (D (φ (ψ (i + i₀))))⁻¹) := by simp only [hε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb4 i) (norm_nonneg _)
  · intro i
    have h1 : deriv (fun u => scl a 0 (m + φ (ψ (i + i₀))) * Hb i u) p = scl a 0 (m + φ (ψ (i + i₀))) * deriv (Hb i) p := deriv_const_mul _ ((hb1 i).diff.differentiableAt (ball_mem_nhds p hρ0))
    rw [h1, norm_mul]
    calc _ ≤ ‖scl a 0 (m + φ (ψ (i + i₀)))‖ * (P * (D (φ (ψ (i + i₀))))⁻¹) := mul_le_mul_of_nonneg_left (hb5 i) (norm_nonneg _)
      _ = P * ε (φ (ψ (i + i₀))) := by simp only [hε]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hC']; have : 0 ≤ P * (J + 1) * (2 * B + ρ) := by positivity
                                              linarith) (ε0 _).le
  · intro i u hu
    set j := φ (ψ (i + i₀))
    have h1 := lift_hol (H.ql hθ (m + j)) (G_diff (H.box _)) (hb1 i) (fun v hv k hk => hb2 i hv k (by omega)) (Ψ j) (hR j) hu
    have h2 : (fun w => Φ (scl a 0 (m + j) * Hb i ((Ψ j).symm w))) = fun w => Φ (scl a 0 (m + j)) * Ψ j (Hb i ((Ψ j).symm w)) := funext fun w => by
      simp only [hΨ]; rw [nmz_apply, mul_inv_cancel_left₀ (hΦA j)]
    rw [h2]; exact h1.const_mul _

end MLC.Ar

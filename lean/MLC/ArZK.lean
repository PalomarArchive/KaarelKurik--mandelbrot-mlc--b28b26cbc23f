module

public import MLC.ArZJ

@[expose] public section

/-! # Two histories with equal classes are equal

* `scale_lim`: scaling limits of a map at a fixed point;
* `Two.orb`, `Two.trans`: the conjugacies carry orbits to orbits, and return maps to holomorphic maps;
* `Lj`: a limit of the conjugacies, in the scale of level 0;
* `Lj.inv`, `Lj.conf`: the limit carries all maps of the history to holomorphic maps, and is conformal almost everywhere on the filled sets;
* `Hi.fine`: the filled set of level 0 in the plane of a coarser level;
* **`rig_kf`, `rig`: two histories with equal classes and letters have the same map at level 0**, by `rigid`. -/

open Set Filter Topology Metric Complex Function MeasureTheory

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen NoWanderingDomains

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

/-! ## 1. Scaling limits -/

lemma scale_lim {f : ℂ → ℂ} {d : ℂ} (h0 : f 0 = 0) (hd : HasDerivAt f d 0) {α : Type*} {l : Filter α} {A u : α → ℂ} {u₀ : ℂ} (hA : Tendsto (fun i => ‖A i‖) l atTop) (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun i => A i * f (u i / A i)) l (𝓝 (d * u₀)) := by
  have h1 : Tendsto (dslope f 0) (𝓝 0) (𝓝 d) := by
    have := (continuousAt_dslope_same.2 hd.differentiableAt).tendsto
    rwa [dslope_same, hd.deriv] at this
  have h2 : Tendsto (fun i => u i / A i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_div]; exact hu.norm.div_atTop hA
  refine ((h1.comp h2).mul hu).congr' ?_
  filter_upwards [hA.eventually (eventually_gt_atTop 0)] with i hi
  have hAi : A i ≠ 0 := norm_pos_iff.1 hi
  have h3 := sub_smul_dslope f 0 (u i / A i)
  rw [sub_zero, h0, sub_zero, smul_eq_mul] at h3
  simp only [comp_apply]
  rw [← h3]; field_simp

/-- the rescaled maps `χ` are close to the identity -/
lemma mot_scale {χ : ℂ → ℂ} {D : Set ℂ} {c : ℂ} (hD : IsOpen D) (hd : DifferentiableOn ℂ χ D) (hi : InjOn χ D) (h0 : (0 : ℂ) ∈ D) (hz : χ 0 = 0) (hc : HasDerivAt χ c 0) (hc0 : c ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → ∃ (Ω : ℂ ≃ₜ ℂ) (β : BeltramiCoeff), β.normInf ≤ ‖t‖ ∧ IsQCAnalytic Ω β ∧ (∀ a ∈ ball (0 : ℂ) (1 / 2), Ω a = χ (r * t * a) / (c * (r * t))) ∧ ∀ z, 1 ≤ ‖z‖ → Ω z = z := by
  have h1 : Tendsto (dslope χ 0) (𝓝 0) (𝓝 c) := by
    have := (continuousAt_dslope_same.2 hc.differentiableAt).tendsto
    rwa [dslope_same, hc.deriv] at this
  have hcp := norm_pos_iff.2 hc0
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 ((Metric.tendsto_nhds.1 h1 ‖c‖ hcp).and (hD.eventually_mem h0))
  have hrD : ball (0 : ℂ) r ⊆ D := fun z hz => (h2 z hz).2
  have hds : DifferentiableOn ℂ (dslope χ 0) (ball 0 r) := (Complex.differentiableOn_dslope (ball_mem_nhds 0 hr)).2 (hd.mono hrD)
  have hmem : ∀ t ∈ ball (0 : ℂ) 1, ∀ a ∈ ball (0 : ℂ) (1 / 2), (r : ℂ) * t * a ∈ ball (0 : ℂ) r := fun t ht a ha => by
    rw [mem_ball_zero_iff] at *
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
    have : ‖t‖ * ‖a‖ < 1 := by nlinarith [norm_nonneg t, norm_nonneg a]
    nlinarith
  have hF : ∀ t a, t ≠ 0 → a * dslope χ 0 (r * t * a) / c = χ (r * t * a) / (c * (r * t)) := fun t a ht => by
    have h3 := sub_smul_dslope χ 0 (r * t * a)
    rw [sub_zero, hz, sub_zero, smul_eq_mul] at h3
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    rw [← h3]; field_simp
  refine ⟨r, hr, fun t ht ht0 => ?_⟩
  have a1 : ∀ a ∈ ball (0 : ℂ) (1 / 2), (fun t a => a * dslope χ 0 (r * t * a) / c) 0 a = a := fun a _ => by
    simp only [mul_zero, zero_mul]; rw [dslope_same, hc.deriv, mul_div_cancel_right₀ _ hc0]
  have a2 : ∀ a ∈ ball (0 : ℂ) (1 / 2), DifferentiableOn ℂ (fun t : ℂ => a * dslope χ 0 (r * t * a) / c) (ball 0 1) := fun a ha =>
    ((hds.comp (f := fun t : ℂ => (r : ℂ) * t * a) (by fun_prop) fun t ht => hmem t ht a ha).const_mul a).div_const c
  have a3 : ∀ t ∈ ball (0 : ℂ) 1, InjOn (fun a : ℂ => a * dslope χ 0 (r * t * a) / c) (ball 0 (1 / 2)) := fun t ht a ha a' ha' e => by
    simp only at e
    rcases eq_or_ne t 0 with rfl | ht1
    · simpa [dslope_same, hc.deriv, hc0] using e
    · rw [hF _ _ ht1, hF _ _ ht1] at e
      have hr0 : (r : ℂ) * t ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hr.ne') ht1
      have e' := hi (hrD (hmem t ht a ha)) (hrD (hmem t ht a' ha')) ((div_left_inj₀ (mul_ne_zero hc0 hr0)).1 e)
      exact mul_left_cancel₀ hr0 e'
  have a4 : ∀ t ∈ ball (0 : ℂ) 1, ∀ a ∈ ball (0 : ℂ) (1 / 2), ‖a * dslope χ 0 (r * t * a) / c‖ < 1 := fun t ht a ha => by
    have h3 := (h2 _ (hmem t ht a ha)).1
    rw [dist_eq_norm] at h3
    have h4 : ‖dslope χ 0 (r * t * a)‖ ≤ 2 * ‖c‖ := by
      have := norm_le_norm_sub_add (dslope χ 0 (r * t * a)) c; linarith
    rw [norm_div, norm_mul, div_lt_iff₀ hcp, one_mul]
    have ha' := mem_ball_zero_iff.1 ha
    nlinarith [norm_nonneg a]
  obtain ⟨Ω, ⟨β, e1, e2⟩, e3, e4⟩ := TnE.mot_ext' (F := fun t a => a * dslope χ 0 (r * t * a) / c) a1 a2 a3 a4 ht
  exact ⟨Ω, β, e1, e2, fun a ha => (e3 a ha).trans (hF t a ht0), e4⟩

/-! ## 2. Orbits under the conjugacies -/

section
variable {S S' : ℕ → Co} {D D' : Set ℂ} {χ χ' : ℂ → ℂ} {Θ : ℕ → ℂ ≃ₜ ℂ} {K : ℝ} {n₃ : ℕ}

lemma Two.sub (T : Two S S' D D' χ χ' Θ K n₃) (φ : ℕ → ℕ) : Two (fun k => S (φ k)) (fun k => S' (φ k)) D D' χ χ' (fun k => Θ (φ k)) K n₃ :=
  ⟨T.o, T.o', T.d, T.d', T.i, T.i', T.m, T.m', T.z, T.z', fun _ => T.qc _, fun _ => T.zero _, fun _ => T.dyn _, T.bd.imp fun _ h k => h _, fun _ => T.hol _, T.mrk.imp fun _ h k => h _⟩

lemma Two.orb (T : Two S S' D D' χ χ' Θ K n₃) (k : ℕ) {P : ℕ} (hP : 1 ≤ P) {v : ℂ} (hv : ∀ i < P, (G (S k))^[i] v ∈ Stay (G (S k)) (src (S k)) n₃) :
    ∃ v', (∀ i < P, (G (S' k))^[i] v' ∈ src (S' k)) ∧ ∀ i ≤ P, (G (S' k))^[i] v' ∈ D' ∧ χ' ((G (S' k))^[i] v') = Θ k (χ ((G (S k))^[i] v)) := by
  induction P, hP using Nat.le_induction with
  | base =>
    obtain ⟨-, -, v', h1, h2, h3, h4, h5⟩ := T.dyn k v (hv 0 one_pos)
    refine ⟨v', fun i hi => by obtain rfl : i = 0 := by omega
                               exact h2, fun i hi => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · exact ⟨h1, h4⟩
    · exact ⟨h3, h5⟩
  | succ P hP ih =>
    obtain ⟨v', a1, a2⟩ := ih fun i hi => hv i (by omega)
    obtain ⟨-, -, z', h1, h2, h3, h4, h5⟩ := T.dyn k _ (hv P (Nat.lt_succ_self P))
    obtain ⟨a3, a4⟩ := a2 P le_rfl
    obtain rfl := T.i' h1 a3 (h4.trans a4.symm)
    refine ⟨v', fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact a1 i h
      · exact h2
    · rcases Nat.le_succ_iff.1 hi with h | rfl
      · exact a2 i h
      · rw [iterate_succ_apply', iterate_succ_apply']; exact ⟨h3, h5⟩

lemma Two.trans (T : Two S S' D D' χ χ' Θ K n₃) (hθ : θ < 1) (hS' : ∀ k, S' k ∈ Box B δ θ) (k : ℕ) {P : ℕ} (hP : 1 ≤ P) {V : Set ℂ} (hV : IsOpen V) (hVs : ∀ v ∈ V, ∀ i < P, (G (S k))^[i] v ∈ Stay (G (S k)) (src (S k)) n₃) {v : ℂ} (hv : v ∈ V) :
    DifferentiableAt ℂ (fun w => Θ k (χ ((G (S k))^[P] (invFunOn χ D ((Θ k).symm w))))) (Θ k (χ v)) := by
  have hVD : V ⊆ D := fun v hv => (T.dyn k v (hVs v hv 0 hP)).1
  have hU : IsOpen (src (S' k)) := (ql_G hθ (hS' k)).isOpen
  have hWo : IsOpen (Θ k '' (χ '' V)) := (Θ k).isOpenMap _ (img_op T.d.continuousOn T.i hVD hV)
  obtain ⟨v', a1, a2⟩ := T.orb k hP (hVs v hv)
  have hit : ∀ i ≤ P, DifferentiableAt ℂ (G (S' k))^[i] v' := fun i => by
    induction i with
    | zero => exact fun _ => differentiableAt_id
    | succ i ih =>
      intro hi
      rw [iterate_succ']
      exact ((G_diff (hS' k)).differentiableAt (hU.mem_nhds (a1 i (by omega)))).comp _ (ih (by omega))
  have e0 : χ' v' = Θ k (χ v) := (a2 0 (Nat.zero_le _)).2
  have hvD : v' ∈ D' := (a2 0 (Nat.zero_le _)).1
  have hI : ∀ u ∈ D', invFunOn χ' D' (χ' u) = u := fun u hu => T.i'.leftInvOn_invFunOn hu
  have hI1 : ∀ u ∈ D, invFunOn χ D (χ u) = u := fun u hu => T.i.leftInvOn_invFunOn hu
  have hd1 : DifferentiableAt ℂ (invFunOn χ' D') (Θ k (χ v)) := by
    rw [← e0]
    exact (Pt.inv_holo T.d' T.i' T.o').differentiableAt ((img_op T.d'.continuousOn T.i' subset_rfl T.o').mem_nhds (mem_image_of_mem _ hvD))
  have hd2 : DifferentiableAt ℂ (fun w => χ' ((G (S' k))^[P] (invFunOn χ' D' w))) (Θ k (χ v)) := by
    refine DifferentiableAt.comp (g := χ') (f := fun w => (G (S' k))^[P] (invFunOn χ' D' w)) _ ?_ (DifferentiableAt.comp (g := (G (S' k))^[P]) _ ?_ hd1)
    · rw [← e0, hI _ hvD]; exact T.d'.differentiableAt (T.o'.mem_nhds (a2 P le_rfl).1)
    · rw [← e0, hI _ hvD]; exact hit P le_rfl
  refine hd2.congr_of_eventuallyEq ?_
  filter_upwards [hWo.mem_nhds (mem_image_of_mem _ (mem_image_of_mem _ hv))]
  rintro _ ⟨_, ⟨v₁, hv₁, rfl⟩, rfl⟩
  obtain ⟨v₁', -, b2⟩ := T.orb k hP (hVs v₁ hv₁)
  have e1 : χ' v₁' = Θ k (χ v₁) := (b2 0 (Nat.zero_le _)).2
  have e3 : invFunOn χ' D' (χ' v₁') = v₁' := hI _ (b2 0 (Nat.zero_le _)).1
  rw [(Θ k).symm_apply_apply, hI1 _ (hVD hv₁), ← (b2 P le_rfl).2, ← e1, e3]

end

/-! ## 3. A limit of the conjugacies -/

/-- joint limits of holomorphic maps are holomorphic -/
lemma jt_diff {R : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hF : ContinuousOn F W) (hj : ∀ w ∈ W, Ly.Jt R F w) {P : ℕ → ℂ → Prop} (hP : ∀ k O, IsOpen O → ∀ w ∈ O, (∀ w ∈ O, P k w) → DifferentiableOn ℂ (R k) O) {w : ℂ} (hw : w ∈ W)
    (hev : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 w, P q.1 q.2) : DifferentiableAt ℂ F w := by
  obtain ⟨A, hA, Q, hQ, h2⟩ := eventually_prod_iff.1 hev
  obtain ⟨B', hB', hBo, hwB⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hQ (hW.mem_nhds hw))
  have h3 := Ly.jt_loc (hF.mono fun v hv => (hB' hv).2) fun v hv => hj v (hB' hv).2
  have h4 := h3.differentiableOn (hA.mono fun k hk => hP k B' hBo w hwB fun v hv => h2 hk (hB' hv).1) hBo
  exact h4.differentiableAt (hBo.mem_nhds hwB)

/-- a limit `Φ` of conjugacies between the levels `m k` of two histories, in the scale of level 0 -/
structure Lj (s : ℕ → Co) (a : ℕ → ℂ) (s' : ℕ → Co) (m : ℕ → ℕ) (D D' : Set ℂ) (χ χ' : ℂ → ℂ) (Θ : ℕ → ℂ ≃ₜ ℂ) (K : ℝ) (n₃ : ℕ) (c : ℂ) (u : ℕ → ℂ) (Ψ : ℕ → ℂ ≃ₜ ℂ) (Φ : ℂ ≃ₜ ℂ) : Prop where
  two : Two (fun k => s (m k)) (fun k => s' (m k)) D D' χ χ' Θ K n₃
  top : Tendsto m atTop atTop
  c0 : c ≠ 0
  der : HasDerivAt χ c 0
  u0 : ∀ k, u k ≠ 0
  ap : ∀ k z, u k * Ψ k z = Θ k (c * z / scl a 0 (m k))
  qc : ∀ k, IsQCGeometric (Ψ k) K
  j1 : ∀ z, Ly.Jt (fun k => Ψ k) Φ z
  j2 : ∀ z, Ly.Jt (fun k => (Ψ k).symm) Φ.symm z
  qcl : IsQCGeometric Φ K
  zero : Φ 0 = 0
  one : Φ 1 = 1

section
variable {s s' : ℕ → Co} {a a' : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} {m : ℕ → ℕ} {D D' : Set ℂ} {χ χ' : ℂ → ℂ} {Θ : ℕ → ℂ ≃ₜ ℂ} {K : ℝ} {n₃ : ℕ} {c : ℂ} {u : ℕ → ℂ} {Ψ : ℕ → ℂ ≃ₜ ℂ} {Φ : ℂ ≃ₜ ℂ}

theorem exists_lj (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (H' : Hi b B δ θ N s' a' y ι) : ∃ m D D' χ χ' Θ K n₃ c u Ψ Φ, Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hBc : IsCompact (Box B δ θ) := box_compact hδ hθ
  obtain ⟨⟨⟨s₀, s₀'⟩, y₀⟩, hp, φ, hφ, hl⟩ := ((hBc.prod hBc).prod (isCompact_univ (X := M))).tendsto_subseq (x := fun j => ((s j, s' j), y j)) fun j => ⟨⟨H.box _, H'.box _⟩, mem_univ _⟩
  obtain ⟨σ, D, D', χ, χ', Θ, K, n₃, hσ, T⟩ := conj_two hδ hθ (S := fun j => s (φ j)) (S' := fun j => s' (φ j)) (y := fun j => y (φ j)) (y₀ := y₀) (fun _ => H.box _) (fun _ => H'.box _) hp.1.1 hp.1.2
    (((continuous_fst.comp continuous_fst).tendsto _).comp hl) (((continuous_snd.comp continuous_fst).tendsto _).comp hl) (fun _ => H.cls _) (fun _ => H'.cls _) ((continuous_snd.tendsto _).comp hl)
  have hcd : HasDerivAt χ (deriv χ 0) 0 := (T.d.differentiableAt (T.o.mem_nhds T.m)).hasDerivAt
  have hc0 : deriv χ 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn T.o T.d T.i T.m
  have hA : ∀ k, deriv χ 0 / scl a 0 (φ (σ k)) ≠ 0 := fun k => div_ne_zero hc0 (H.scl_ne _ _)
  have hu : ∀ k, Θ k (deriv χ 0 / scl a 0 (φ (σ k))) ≠ 0 := fun k e => hA k ((Θ k).injective (e.trans (T.zero k).symm))
  obtain ⟨ψ, Φ, hψ, h1, j1, j2⟩ := Ly.sublim (D := fun k => nmz (Θ k) _ (hA k) (hu k)) (fun k => nmz_qc (T.qc k) _ _) (fun k => by rw [nmz_apply, mul_zero, T.zero, mul_zero])
    fun k => by rw [nmz_apply, mul_one, inv_mul_cancel₀ (hu _)]
  refine ⟨fun k => φ (σ (ψ k)), D, D', χ, χ', fun k => Θ (ψ k), K, n₃, deriv χ 0, fun k => Θ (ψ k) (deriv χ 0 / scl a 0 (φ (σ (ψ k)))), fun k => nmz (Θ (ψ k)) _ (hA _) (hu _), Φ,
    T.sub ψ, hφ.tendsto_atTop.comp (hσ.tendsto_atTop.comp hψ.tendsto_atTop), hc0, hcd, fun k => hu _, fun k z => ?_, fun k => nmz_qc (T.qc _) _ _, j1, j2, h1, ?_, ?_⟩
  · rw [nmz_apply, mul_inv_cancel_left₀ (hu _), div_mul_eq_mul_div]
  · refine tendsto_nhds_unique (j1 0).pt (tendsto_const_nhds.congr fun k => ?_)
    rw [nmz_apply, mul_zero, T.zero, mul_zero]
  · refine tendsto_nhds_unique (j1 1).pt (tendsto_const_nhds.congr fun k => ?_)
    rw [nmz_apply, mul_one, inv_mul_cancel₀ (hu _)]

lemma Lj.scl_top (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) : Tendsto (fun k => ‖scl a 0 (m k)‖) atTop atTop := (H.scl_top hδ hθ 0).comp L.top

/-- points that stay long at the level `μ` stay `n₃` steps at the level `m k`, during one period -/
lemma up_orb (H : Hi b B δ θ N s a y ι) {μ M' : ℕ} (hμ : μ ≤ M') {z : ℂ} (hz : z / scl a 0 μ ∈ Stay (G (s μ)) (src (s μ)) (2 * N + n₃ + 1)) :
    (∀ i < prd ι μ (M' - μ), (G (s M'))^[i] (z / scl a 0 M') ∈ Stay (G (s M')) (src (s M')) n₃) ∧ (G (s M'))^[prd ι μ (M' - μ)] (z / scl a 0 M') = scl a 0 μ * G (s μ) (z / scl a 0 μ) / scl a 0 M' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hμ
  have hA : scl a 0 (μ + j) = scl a 0 μ * scl a μ j := by have := scl_add a 0 μ j; rwa [Nat.zero_add] at this
  obtain ⟨h1, h2⟩ := H.up μ (n := 2 * N + n₃) (by omega) hz j
  rw [Nat.add_sub_cancel_left, hA, ← div_div]
  refine ⟨fun i hi k hk => ?_, ?_⟩
  · rw [← iterate_add_apply]; exact h1 _ (by omega)
  · rw [h2, mul_div_mul_left _ _ (H.scl_ne 0 μ)]

/-- the rescaled `χ` -/
def Xk (χ : ℂ → ℂ) (c A z : ℂ) : ℂ := A * χ (z / A) / c

lemma Lj.xk (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) {α : Type*} {l : Filter α} {k : α → ℕ} (hk : Tendsto k l atTop) {z : α → ℂ} {z₀ : ℂ} (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun i => Xk χ c (scl a 0 (m (k i))) (z i)) l (𝓝 z₀) := by
  have h1 := (scale_lim L.two.z L.der ((L.scl_top hδ hθ H).comp hk) hz).div_const c
  rwa [mul_div_cancel_left₀ _ L.c0] at h1

lemma Lj.ap' (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (H : Hi b B δ θ N s a y ι) (k : ℕ) (z : ℂ) : u k * Ψ k (Xk χ c (scl a 0 (m k)) z) = Θ k (χ (z / scl a 0 (m k))) := by
  have h1 := H.scl_ne 0 (m k); have h2 := L.c0
  rw [L.ap]; congr 1; simp only [Xk]; field_simp

/-- points that stay long at the level `μ`, in the scale of level 0 -/
def Lg (s : ℕ → Co) (a : ℕ → ℂ) (μ n : ℕ) : Set ℂ := {x : ℂ | x / scl a 0 μ ∈ Stay (G (s μ)) (src (s μ)) n}

lemma lg_op (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (μ n : ℕ) : IsOpen (Lg s a μ n) := (stay_dom (H.ql hθ μ) (H.cls μ).1 n).1.preimage (continuous_id.div_const _)

/-- the coordinate at the level `m k` of a point of the plane of `Φ` -/
def Zk (χ : ℂ → ℂ) (D : Set ℂ) (c A : ℂ) (Ψ : ℂ ≃ₜ ℂ) (w : ℂ) : ℂ := A * invFunOn χ D (c * Ψ.symm w / A)

lemma Lj.hol (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (H' : Hi b B δ θ N s' a' y ι) {μ k : ℕ} (hk : μ ≤ m k) {O : Set ℂ} (hO : IsOpen O)
    (hOw : ∀ w ∈ O, Zk χ D c (scl a 0 (m k)) (Ψ k) w ∈ Lg s a μ (2 * N + n₃ + 1) ∧ c * (Ψ k).symm w / scl a 0 (m k) ∈ χ '' D) :
    DifferentiableOn ℂ (fun w => Ψ k (Xk χ c (scl a 0 (m k)) (scl a 0 μ * G (s μ) (Zk χ D c (scl a 0 (m k)) (Ψ k) w / scl a 0 μ)))) O := by
  intro w hw
  have T := L.two
  have hAk := H.scl_ne 0 (m k)
  have hP : 1 ≤ prd ι μ (m k - μ) := (Nat.zero_le _).trans_lt (prd_lt ι μ _)
  have hVo : IsOpen {v : ℂ | scl a 0 (m k) * v / scl a 0 μ ∈ Stay (G (s μ)) (src (s μ)) (2 * N + n₃ + 1)} := (stay_dom (H.ql hθ μ) (H.cls μ).1 _).1.preimage (by fun_prop)
  have hΘ : ∀ w, (Θ k).symm (u k * w) = c * (Ψ k).symm w / scl a 0 (m k) := fun w => by
    rw [Homeomorph.symm_apply_eq, ← L.ap, (Ψ k).apply_symm_apply]
  have hZv : ∀ w, Zk χ D c (scl a 0 (m k)) (Ψ k) w / scl a 0 (m k) = invFunOn χ D ((Θ k).symm (u k * w)) := fun w => by rw [hΘ]; simp only [Zk]; rw [mul_div_cancel_left₀ _ hAk]
  have hRe : ∀ w ∈ O, Ψ k (Xk χ c (scl a 0 (m k)) (scl a 0 μ * G (s μ) (Zk χ D c (scl a 0 (m k)) (Ψ k) w / scl a 0 μ))) = (u k)⁻¹ * Θ k (χ ((G (s (m k)))^[prd ι μ (m k - μ)] (invFunOn χ D ((Θ k).symm (u k * w))))) := fun w hw => by
    rw [← hZv, (up_orb H hk (hOw w hw).1).2, ← L.ap' H, inv_mul_cancel_left₀ (L.u0 k)]
  have hd := T.trans hθ (fun k => H'.box _) k hP hVo (fun v hv i hi => by
    have := (up_orb (n₃ := n₃) H hk (z := scl a 0 (m k) * v) hv).1 i hi
    rwa [mul_div_cancel_left₀ _ hAk] at this) (v := invFunOn χ D ((Θ k).symm (u k * w))) (by
      have := (hOw w hw).1
      rwa [← mul_div_cancel₀ (Zk χ D c (scl a 0 (m k)) (Ψ k) w) hAk, hZv] at this)
  have hw2 : Θ k (χ (invFunOn χ D ((Θ k).symm (u k * w)))) = u k * w := by
    have h1 : χ (invFunOn χ D ((Θ k).symm (u k * w))) = (Θ k).symm (u k * w) := invFunOn_eq (by rw [hΘ]; exact (hOw w hw).2)
    rw [h1, (Θ k).apply_symm_apply]
  rw [hw2] at hd
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.congr_of_eventuallyEq ?_ (Filter.eventuallyEq_of_mem (hO.mem_nhds hw) hRe))
  exact (hd.comp w (f := fun w => u k * w) (by fun_prop)).const_mul _

lemma Lj.zk (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (w : ℂ) :
    Tendsto (fun q : ℕ × ℂ => Zk χ D c (scl a 0 (m q.1)) (Ψ q.1) q.2) (atTop ×ˢ 𝓝 w) (𝓝 (Φ.symm w)) := by
  have T := L.two
  have hinv0 : invFunOn χ D 0 = 0 := by have := T.i.leftInvOn_invFunOn T.m; rwa [T.z] at this
  have hinvd : HasDerivAt (invFunOn χ D) c⁻¹ 0 := by
    have := Chart.hasDerivAt_invFunOn T.o T.d T.i T.m (by rw [L.der.deriv]; exact L.c0)
    rwa [T.z, L.der.deriv] at this
  have h1 := scale_lim hinv0 hinvd ((L.scl_top hδ hθ H).comp tendsto_fst) ((L.j2 w).const_mul c)
  rw [inv_mul_cancel_left₀ L.c0] at h1
  exact h1

lemma Lj.dom (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (w : ℂ) :
    ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 w, c * (Ψ q.1).symm q.2 / scl a 0 (m q.1) ∈ χ '' D := by
  have T := L.two
  have hχD : IsOpen (χ '' D) := img_op T.d.continuousOn T.i subset_rfl T.o
  have h1 : Tendsto (fun q : ℕ × ℂ => c * (Ψ q.1).symm q.2 / scl a 0 (m q.1)) (atTop ×ˢ 𝓝 w) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]; simp only [norm_div]
    exact ((L.j2 _).const_mul c).norm.div_atTop ((L.scl_top hδ hθ H).comp tendsto_fst)
  exact h1.eventually (hχD.mem_nhds ⟨0, T.m, T.z⟩)

/-- the map of the level `μ`, in the scale of level 0 -/
def Fm (s : ℕ → Co) (a : ℕ → ℂ) (μ : ℕ) (x : ℂ) : ℂ := scl a 0 μ * G (s μ) (x / scl a 0 μ)

lemma fm_cont (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) {μ n : ℕ} {x : ℂ} (hx : x ∈ Lg s a μ n) : ContinuousAt (Fm s a μ) x := by
  have h1 : ContinuousAt (G (s μ)) (x / scl a 0 μ) := ((G_diff (H.box μ)).differentiableAt ((H.ql hθ μ).isOpen.mem_nhds (hx 0 (Nat.zero_le _)))).continuousAt
  exact (ContinuousAt.comp (f := fun x => x / scl a 0 μ) h1 (by fun_prop)).const_mul _

/-- **the limit carries all maps of the history to holomorphic maps** -/
theorem Lj.inv (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (H' : Hi b B δ θ N s' a' y ι) (μ : ℕ) :
    ∀ z ∈ Stay (G (s μ)) (src (s μ)) (2 * N + n₃ + 1), DifferentiableAt ℂ (fun w => Φ (scl a 0 μ * G (s μ) (Φ.symm w / scl a 0 μ))) (Φ (scl a 0 μ * z)) := by
  intro z hz
  have hzE : scl a 0 μ * z ∈ Lg s a μ (2 * N + n₃ + 1) := by
    show scl a 0 μ * z / scl a 0 μ ∈ Stay (G (s μ)) (src (s μ)) (2 * N + n₃ + 1)
    rw [mul_div_cancel_left₀ _ (H.scl_ne 0 μ)]; exact hz
  have hsym : ∀ w ∈ Φ '' Lg s a μ (2 * N + n₃ + 1), Φ.symm w ∈ Lg s a μ (2 * N + n₃ + 1) := by
    rintro _ ⟨x, hx, rfl⟩; rwa [Φ.symm_apply_apply]
  have hFc : ∀ w ∈ Φ '' Lg s a μ (2 * N + n₃ + 1), ContinuousAt (Fm s a μ) (Φ.symm w) := fun w hw => fm_cont hθ H (hsym w hw)
  have hjt : ∀ w ∈ Φ '' Lg s a μ (2 * N + n₃ + 1), Ly.Jt (fun k w => Ψ k (Xk χ c (scl a 0 (m k)) (Fm s a μ (Zk χ D c (scl a 0 (m k)) (Ψ k) w)))) (fun w => Φ (Fm s a μ (Φ.symm w))) w := fun w hw => by
    have h1 := (hFc w hw).tendsto.comp (L.zk hδ hθ H w)
    exact (L.j1 _).at tendsto_fst (L.xk hδ hθ H tendsto_fst h1)
  have hev : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 (Φ (scl a 0 μ * z)), μ ≤ m q.1 ∧ Zk χ D c (scl a 0 (m q.1)) (Ψ q.1) q.2 ∈ Lg s a μ (2 * N + n₃ + 1) ∧ c * (Ψ q.1).symm q.2 / scl a 0 (m q.1) ∈ χ '' D := by
    have h1 := (L.zk hδ hθ H _).eventually ((lg_op hθ H μ _).mem_nhds (hsym _ (mem_image_of_mem _ hzE)))
    exact ((L.top.comp tendsto_fst).eventually_ge_atTop μ).and (h1.and (L.dom hδ hθ H _))
  have hcont : ContinuousOn (fun w => Φ (Fm s a μ (Φ.symm w))) (Φ '' Lg s a μ (2 * N + n₃ + 1)) := fun w hw => by
    have h1 : ContinuousAt (fun w => Fm s a μ (Φ.symm w)) w := ContinuousAt.comp (f := Φ.symm) (hFc w hw) Φ.symm.continuous.continuousAt
    exact (Φ.continuous.continuousAt.comp h1).continuousWithinAt
  exact jt_diff (Φ.isOpenMap _ (lg_op hθ H μ _)) hcont hjt (P := fun k w => μ ≤ m k ∧ Zk χ D c (scl a 0 (m k)) (Ψ k) w ∈ Lg s a μ (2 * N + n₃ + 1) ∧ c * (Ψ k).symm w / scl a 0 (m k) ∈ χ '' D)
    (fun k O hO w₀ hw₀ h => L.hol hθ H H' (h w₀ hw₀).1 hO fun v hv => (h v hv).2) (mem_image_of_mem _ hzE) hev

/-- **the limit is conformal almost everywhere on the filled sets** -/
theorem Lj.conf (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (μ : ℕ) :
    ∀ᵐ z, z / scl a 0 μ ∈ Kf (G (s μ)) (src (s μ)) → DifferentiableAt ℂ Φ z := by
  have T := L.two
  have hAμ := H.scl_ne 0 μ
  have hKc : IsCompact ((fun z => scl a 0 μ * z) '' Kf (G (s μ)) (src (s μ))) := (H.ql hθ μ).isCompact_Kf.image (by fun_prop)
  obtain ⟨ρ₀, hρ₀⟩ := hKc.isBounded.exists_norm_le
  set ρ : ℝ := 2 * (|ρ₀| + 1) with hρd
  have hρ : 0 < ρ := by positivity
  have hρ1 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have hb : ∀ z, z / scl a 0 μ ∈ Kf (G (s μ)) (src (s μ)) → ‖z‖ < ρ / 2 := fun z hz => by
    have := hρ₀ z ⟨_, hz, mul_div_cancel₀ _ hAμ⟩
    rw [hρd]; linarith [le_abs_self ρ₀]
  obtain ⟨r, hr, hΩ⟩ := mot_scale T.o T.d T.i T.m T.z L.der L.c0
  have hr1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  set t : ℕ → ℂ := fun k => ρ / (scl a 0 (m k) * r) with ht
  have ht0 : ∀ k, t k ≠ 0 := fun k => div_ne_zero hρ1 (mul_ne_zero (H.scl_ne _ _) hr1)
  have htl : Tendsto (fun k => ‖t k‖) atTop (𝓝 0) := by
    simp only [ht, norm_div, norm_mul]
    exact tendsto_const_nhds.div_atTop ((L.scl_top hδ hθ H).atTop_mul_const (norm_pos_iff.2 hr1))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((htl.eventually (gt_mem_nhds one_pos)).and (L.top.eventually_ge_atTop μ))
  have hk : ∀ k, ‖t (k + k₀)‖ < 1 ∧ μ ≤ m (k + k₀) := fun k => hk₀ _ (Nat.le_add_left _ _)
  choose Ω β e1 e2 e3 e4 using fun k => hΩ (t (k + k₀)) (mem_ball_zero_iff.2 (hk k).1) (ht0 _)
  have sc : ∀ {x : ℂ} (hx : x ≠ 0) {P : ℂ → Prop}, (∀ᵐ w, P w) → ∀ᵐ w, P (x * w) := fun hx P h => by
    obtain ⟨K', hK'⟩ := Str.geometric_mul hx
    exact Ly.ae_img hK' h
  have qs : ∀ {f : ℂ ≃ₜ ℂ}, IsQCGeometric f K → IsQCGeometric ((Homeomorph.mulLeft₀ (ρ : ℂ) hρ1).trans f) K := fun {f} hf => by
    refine (congrArg (fun g => IsQCGeometric g K) (funext fun w => ?_)).mp (isQCGeometric_comp_affine hf hρ1 0)
    simp
  have hw := TnE.weak (S := {x : ℂ | ρ * x / scl a 0 μ ∈ Kf (G (s μ)) (src (s μ))}) (T := fun k => {x : ℂ | c * (ρ * x) / scl a 0 (m (k + k₀)) ∈ χ '' Kf (G (s (m (k + k₀)))) (src (s (m (k + k₀))))})
    (h := fun k => (Homeomorph.mulLeft₀ (ρ : ℂ) hρ1).trans (Ψ (k + k₀))) (h' := (Homeomorph.mulLeft₀ (ρ : ℂ) hρ1).trans Φ) (H := Ω) (b := β) (K := K) ?_ (fun k => qs (L.qc _)) (qs L.qcl) ?_ (fun k => ?_) e2
    (squeeze_zero (fun k => (β k).normInf_nonneg) e1 (htl.comp (tendsto_add_atTop_nat k₀))) e4 (fun k => ?_)
  · have h1 := sc (inv_ne_zero hρ1) hw
    filter_upwards [h1] with z hz hzK
    have h2 := hz (by rw [mem_ofPred_eq, mul_inv_cancel_left₀ hρ1]; exact hzK)
    have h3 : (Φ : ℂ → ℂ) = fun z => ((Homeomorph.mulLeft₀ (ρ : ℂ) hρ1).trans Φ) ((ρ : ℂ)⁻¹ * z) := funext fun z => by
      show Φ z = Φ (ρ * ((ρ : ℂ)⁻¹ * z)); rw [mul_inv_cancel_left₀ hρ1]
    rw [h3]
    exact h2.comp z (f := fun z => (ρ : ℂ)⁻¹ * z) (by fun_prop)
  · have e : {x : ℂ | ρ * x / scl a 0 μ ∈ Kf (G (s μ)) (src (s μ))} = (fun z => scl a 0 μ * z / ρ) '' Kf (G (s μ)) (src (s μ)) := by
      ext x; constructor
      · intro hx; exact ⟨_, hx, by field_simp⟩
      · rintro ⟨z, hz, rfl⟩
        rw [mem_ofPred_eq, mul_div_cancel₀ _ hρ1, mul_div_cancel_left₀ _ hAμ]; exact hz
    rw [e]; exact (H.ql hθ μ).isCompact_Kf.image (by fun_prop)
  · refine (TnE.loc_iff (Homeomorph.continuous _)).2 fun z => ?_
    exact (L.j1 (ρ * z)).at ((tendsto_add_atTop_nat k₀).comp tendsto_fst) (tendsto_snd.const_mul _)
  · have hAk := H.scl_ne 0 (m (k + k₀))
    have hf : c * ρ / scl a 0 (m (k + k₀)) ≠ 0 := div_ne_zero (mul_ne_zero L.c0 hρ1) hAk
    filter_upwards [sc hf (T.hol (k + k₀))] with x hx hxT
    have ex : c * ρ / scl a 0 (m (k + k₀)) * x = c * (ρ * x) / scl a 0 (m (k + k₀)) := by ring
    have h2 := hx (by rw [ex]; exact hxT)
    have h3 : (((Homeomorph.mulLeft₀ (ρ : ℂ) hρ1).trans (Ψ (k + k₀)) : ℂ ≃ₜ ℂ) : ℂ → ℂ) = fun x => (u (k + k₀))⁻¹ * Θ (k + k₀) (c * ρ / scl a 0 (m (k + k₀)) * x) := funext fun x => by
      show Ψ (k + k₀) (ρ * x) = _
      rw [show c * ρ / scl a 0 (m (k + k₀)) * x = c * (ρ * x) / scl a 0 (m (k + k₀)) by ring, ← L.ap, inv_mul_cancel_left₀ (L.u0 _)]
    rw [h3]
    exact (h2.comp x (f := fun x => c * ρ / scl a 0 (m (k + k₀)) * x) (by fun_prop)).const_mul _
  · rintro _ ⟨x, hx, rfl⟩
    have hAk := H.scl_ne 0 (m (k + k₀))
    have hx2 : x ∈ ball (0 : ℂ) (1 / 2) := by
      have := hb _ hx
      rw [norm_mul, norm_real, Real.norm_of_nonneg hρ.le] at this
      rw [mem_ball_zero_iff]; nlinarith
    rw [mem_ofPred_eq, e3 k x hx2]
    refine ⟨ρ * x / scl a 0 (m (k + k₀)), fun n => ?_, ?_⟩
    · have h1 := (up_orb (n₃ := n) H (hk k).2 (z := ρ * x) (kf_stay _ hx)).1 0 ((Nat.zero_le _).trans_lt (prd_lt ι μ _))
      exact h1 n le_rfl
    · have hc0 := L.c0
      have e : (r : ℂ) * t (k + k₀) = ρ / scl a 0 (m (k + k₀)) := by simp only [ht]; field_simp
      rw [e, show (ρ : ℂ) / scl a 0 (m (k + k₀)) * x = ρ * x / scl a 0 (m (k + k₀)) by ring]
      field_simp

/-- **the limit is the identity** -/
theorem Lj.id {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} {n : ℕ → ℕ} (L : Lj s a s' m D D' χ χ' Θ K n₃ c u Ψ Φ) (hδ : 0 < δ) (hθ : θ < 1) (H : Hi b B δ θ N s a y ι) (Λ : Lm b B δ θ s a x l S d n)
    (H' : Hi b B δ θ N s' a' y ι) (z : ℂ) : Φ z = z := by
  obtain ⟨C, -, h⟩ := rigid hδ hθ H Λ L.qcl L.zero (L.inv hδ hθ H H') (L.conf hδ hθ H)
  have h1 := h 1
  rw [L.one, mul_one] at h1
  rw [h, ← h1, one_mul]

end

/-! ## 4. The two histories -/

/-- the filled set of level 0 in the plane of the level `M'`: a quadratic-like restriction of the iterate `prd ι 0 M'` around it, with orbits that stay `n₃` steps -/
lemma Hi.fine {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} (H : Hi b B δ θ N s a y ι) (hθ : θ < 1) (n₃ M' : ℕ) : ∃ E F, QL (G (s M'))^[prd ι 0 M'] E F ∧ Kf (G (s M'))^[prd ι 0 M'] E = pre (scl a 0 M') (Kf (G (s 0)) (src (s 0))) ∧
    F ⊆ Stay (G (s M')) (src (s M')) n₃ ∧ ∀ z ∈ E, ∀ i < prd ι 0 M', (G (s M'))^[i] z ∈ Stay (G (s M')) (src (s M')) n₃ := by
  have hA := H.scl_ne 0 M'
  have h0 := (H.cls 0).1
  set q := 2 * N + n₃ + 1 with hq
  have e0 : ∀ v, scl a 0 M' * v / scl a 0 0 = scl a 0 M' * v := fun v => by rw [show scl a 0 0 = 1 from rfl, div_one]
  have key : ∀ v ∈ pre (scl a 0 M') (Stay (G (s 0)) (src (s 0)) q), (∀ i < prd ι 0 M', (G (s M'))^[i] v ∈ Stay (G (s M')) (src (s M')) n₃) ∧ (G (s M'))^[prd ι 0 M'] v = sc (scl a 0 M') (G (s 0)) v := fun v hv => by
    obtain ⟨h1, h2⟩ := up_orb (n₃ := n₃) H (Nat.zero_le M') (z := scl a 0 M' * v) (by rw [e0]; exact hv)
    rw [Nat.sub_zero, mul_div_cancel_left₀ _ hA] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, e0, show scl a 0 0 = 1 from rfl, one_mul, sc, div_eq_inv_mul]
  have hs : Stay (G (s 0)) (src (s 0)) (q + 1) ⊆ Stay (G (s 0)) (src (s 0)) q := stay_mono (Nat.le_succ q)
  have hQ := ((stay_ql (H.ql hθ 0) h0 q).sc hA).congr (g' := (G (s M'))^[prd ι 0 M']) fun v hv => (key v (hs hv)).2.symm
  refine ⟨_, _, hQ, ?_, fun v hv => (key v hv).1 0 ((Nat.zero_le _).trans_lt (prd_lt ι 0 _)), fun v hv => (key v (hs hv)).1⟩
  rw [← Kf_congr (g := sc (scl a 0 M') (G (s 0))) fun v hv => (key v (hs hv)).2.symm, Kf_sc hA]
  exact congrArg _ (Subset.antisymm (fun z (hz : ∀ k, _) k => hz k 0 (Nat.zero_le _)) fun z hz k => kf_stay (q + 1) (kf_iter hz k))

/-- **two histories with equal classes and letters have the same map at level 0**, on the filled set too -/
theorem rig_kf (hδ : 0 < δ) (hθ : θ < 1) {s s' : ℕ → Co} {a a' : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} {n : ℕ → ℕ}
    (H : Hi b B δ θ N s a y ι) (Λ : Lm b B δ θ s a x l S d n) (H' : Hi b B δ θ N s' a' y ι) : (∀ᶠ z in 𝓝 0, G (s 0) z = G (s' 0) z) ∧ Kf (G (s 0)) (src (s 0)) ⊆ Kf (G (s' 0)) (src (s' 0)) := by
  obtain ⟨m, D, D', χ, χ', Θ, K, n₃, c, u, Ψ, Φ, L⟩ := exists_lj hδ hθ H H'
  have T := L.two
  have hΦ := L.id hδ hθ H Λ H'
  have hX : ∀ z, Tendsto (fun k => Ψ k (Xk χ c (scl a 0 (m k)) z)) atTop (𝓝 z) := fun z => by
    have := (L.j1 z).at tendsto_id (L.xk hδ hθ H tendsto_id (tendsto_const_nhds (x := z)))
    rwa [hΦ] at this
  -- the constants `u k` tend to `0`
  have hu : Tendsto (fun k => ‖(u k)⁻¹‖) atTop atTop := by
    obtain ⟨C, hC⟩ := T.bd
    obtain ⟨ε₀, hε₀, hbs⟩ := ball_stay (B := B) hδ hθ (2 * N + n₃ + 1)
    refine Filter.tendsto_atTop.2 fun R => ?_
    set Q : ℝ := (|R| + 1) * (|C| + 1) + 1 with hQ
    have hQ0 : 0 < Q := by positivity
    obtain ⟨μ, hμ⟩ : ∃ μ, (Q : ℂ) / scl a 0 μ ∈ Stay (G (s μ)) (src (s μ)) (2 * N + n₃ + 1) := by
      have h1 : Tendsto (fun j => ‖(Q : ℂ)‖ / ‖scl a 0 j‖) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (H.scl_top hδ hθ 0)
      obtain ⟨μ, hμ⟩ := (h1.eventually (gt_mem_nhds hε₀)).exists
      exact ⟨μ, hbs _ (y μ) (H.box μ) (H.cls μ) (by rw [mem_ball_zero_iff, norm_div]; exact hμ)⟩
    have h2 : ∀ᶠ k in atTop, Q - 1 < ‖Ψ k (Xk χ c (scl a 0 (m k)) Q)‖ := (hX Q).norm.eventually (lt_mem_nhds (by rw [norm_real, Real.norm_of_nonneg hQ0.le]; linarith))
    filter_upwards [h2, L.top.eventually_ge_atTop μ] with k h3 h4
    have h5 := hC k _ ((up_orb (n₃ := n₃) H h4 hμ).1 0 ((Nat.zero_le _).trans_lt (prd_lt ι μ _)))
    rw [iterate_zero, id, ← L.ap' H, norm_mul] at h5
    have hup := norm_pos_iff.2 (L.u0 k)
    rw [norm_inv, ← one_div, le_div_iff₀ hup]
    have h6 : ‖u k‖ * ((|R| + 1) * (|C| + 1)) ≤ |C| + 1 := by
      calc _ ≤ ‖u k‖ * ‖Ψ k (Xk χ c (scl a 0 (m k)) Q)‖ := mul_le_mul_of_nonneg_left (by linarith) hup.le
        _ ≤ _ := h5.trans (by linarith [le_abs_self C])
    have h7 : ‖u k‖ * (|R| + 1) ≤ 1 := by
      have hC1 : 0 < |C| + 1 := by positivity
      by_contra! h8
      nlinarith
    nlinarith [le_abs_self R]
  -- the points of the second history
  have hinv0 : invFunOn χ' D' 0 = 0 := by have := T.i'.leftInvOn_invFunOn T.m'; rwa [T.z'] at this
  have hc' : deriv χ' 0 ≠ 0 := Koebe.deriv_ne_zero_of_injOn T.o' T.d' T.i' T.m'
  have hinvd : HasDerivAt (invFunOn χ' D') (deriv χ' 0)⁻¹ 0 := by
    have := Chart.hasDerivAt_invFunOn T.o' T.d' T.i' T.m' hc'
    rwa [T.z'] at this
  set Z : ℕ → ℂ → ℂ := fun k z => scl a' 0 (m k) * invFunOn χ' D' (u k * Ψ k (Xk χ c (scl a 0 (m k)) z)) with hZ
  have hdyn : ∀ k, ∀ z ∈ Stay (G (s 0)) (src (s 0)) (2 * N + n₃ + 1), Z k z ∈ Stay (G (s' 0)) (src (s' 0)) (2 * N + n₃ + 1) → Z k (G (s 0) z) = G (s' 0) (Z k z) := fun k z hz hz' => by
    have hA' := H'.scl_ne 0 (m k)
    have e0 : ∀ a : ℕ → ℂ, scl a 0 0 = 1 := fun a => rfl
    have hP : 1 ≤ prd ι 0 (m k - 0) := (Nat.zero_le _).trans_lt (prd_lt ι 0 _)
    obtain ⟨h1, h2⟩ := up_orb (n₃ := n₃) H (Nat.zero_le (m k)) (z := z) (by rw [e0, div_one]; exact hz)
    obtain ⟨-, h4⟩ := up_orb (n₃ := n₃) H' (Nat.zero_le (m k)) (z := Z k z) (by rw [e0, div_one]; exact hz')
    rw [e0, div_one, one_mul] at h2 h4
    obtain ⟨v', -, h5⟩ := T.orb k hP h1
    obtain ⟨h6, h7⟩ := h5 0 (Nat.zero_le _)
    obtain ⟨h8, h9⟩ := h5 _ le_rfl
    have e1 : Z k z / scl a' 0 (m k) = v' := by
      simp only [hZ]; rw [mul_div_cancel_left₀ _ hA', L.ap' H]
      exact (congrArg _ h7.symm).trans (T.i'.leftInvOn_invFunOn h6)
    have e2 : Z k (G (s 0) z) = scl a' 0 (m k) * (G (s' (m k)))^[prd ι 0 (m k - 0)] v' := by
      simp only [hZ]; rw [L.ap' H, ← h2, ← h9, T.i'.leftInvOn_invFunOn h8]
    rw [e2, ← e1, h4, mul_div_cancel₀ _ hA']
  have h00 : (0 : ℂ) ∈ Stay (G (s 0)) (src (s 0)) (2 * N + n₃ + 1) := kf_stay _ (H.cls 0).1
  have h00' : (0 : ℂ) ∈ Stay (G (s' 0)) (src (s' 0)) (2 * N + n₃ + 1) := kf_stay _ (H'.cls 0).1
  have hZ0 : ∀ k, Z k 0 = 0 := fun k => by simp only [hZ]; rw [L.ap' H, zero_div, T.z, T.zero, hinv0, mul_zero]
  have g1 := g0_ne hθ (H.box 0) (H.bty 0) (H.cls 0)
  have g2 := g0_ne hθ (H'.box 0) (H'.bty 0) (H'.cls 0)
  -- the constant
  have hlim : ∀ z, Tendsto (fun k => (u k)⁻¹ * invFunOn χ' D' (u k * Ψ k (Xk χ c (scl a 0 (m k)) z))) atTop (𝓝 ((deriv χ' 0)⁻¹ * z)) := fun z =>
    (scale_lim hinv0 hinvd hu (hX z)).congr fun k => by rw [div_inv_eq_mul, mul_comm (Ψ k _)]
  set κ : ℂ := G (s' 0) 0 / G (s 0) 0 with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero g2 g1
  have hZe : ∀ k z, Z k z = scl a' 0 (m k) * u k * ((u k)⁻¹ * invFunOn χ' D' (u k * Ψ k (Xk χ c (scl a 0 (m k)) z))) := fun k z => by
    have := L.u0 k
    simp only [hZ]; field_simp
  have ht : Tendsto (fun k => scl a' 0 (m k) * u k) atTop (𝓝 (G (s' 0) 0 / ((deriv χ' 0)⁻¹ * G (s 0) 0))) := by
    have hne : (deriv χ' 0)⁻¹ * G (s 0) 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc') g1
    refine ((tendsto_const_nhds (x := G (s' 0) 0)).div (hlim (G (s 0) 0)) hne).congr' ?_
    filter_upwards [(hlim (G (s 0) 0)).eventually_ne hne] with k hk
    have h1 := hdyn k 0 h00 (by rw [hZ0]; exact h00')
    rw [hZ0, hZe] at h1
    rw [Pi.div_apply, ← h1, mul_div_cancel_right₀ _ hk]
  have hZl : ∀ z, Tendsto (fun k => Z k z) atTop (𝓝 (κ * z)) := fun z => by
    have h1 := ht.mul (hlim z)
    have e : G (s' 0) 0 / ((deriv χ' 0)⁻¹ * G (s 0) 0) * ((deriv χ' 0)⁻¹ * z) = κ * z := by rw [hκ]; field_simp
    rw [e] at h1
    exact h1.congr fun k => (hZe k z).symm
  have o1 := (stay_dom (H.ql hθ 0) (H.cls 0).1 (2 * N + n₃ + 1)).1
  have o2 := (stay_dom (H'.ql hθ 0) (H'.cls 0).1 (2 * N + n₃ + 1)).1
  have hU' : IsOpen (src (s' 0)) := (H'.ql hθ 0).isOpen
  have hkey : ∀ᶠ z in 𝓝 0, κ * G (s 0) z = G (s' 0) (κ * z) := by
    have h1 : Tendsto (fun z : ℂ => κ * z) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul κ).tendsto 0
    filter_upwards [o1.mem_nhds h00, h1.eventually (o2.mem_nhds h00')] with z hz hz'
    have h2 : Tendsto (fun k => G (s' 0) (Z k z)) atTop (𝓝 (G (s' 0) (κ * z))) :=
      ((G_diff (H'.box 0)).differentiableAt (hU'.mem_nhds (hz' 0 (Nat.zero_le _)))).continuousAt.tendsto.comp (hZl z)
    refine tendsto_nhds_unique (hZl (G (s 0) z)) (h2.congr' ?_)
    filter_upwards [(hZl z).eventually (o2.mem_nhds hz')] with k hk
    exact (hdyn k z hz hk).symm
  have hκ1 : κ = 1 := by
    have h1 := (nrm_lim hδ (H.box 0)).const_mul κ
    have h2 : Tendsto (fun z : ℂ => κ * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using ((continuous_const_mul κ).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using mul_ne_zero hκ0 hz
    have h3 := ((nrm_lim hδ (H'.box 0)).comp h2).const_mul (κ ^ 2)
    have h4 := tendsto_nhds_unique (h1.congr' ?_) h3
    · rw [mul_one, mul_one, sq] at h4
      exact (mul_left_cancel₀ hκ0 (by rw [mul_one]; exact h4)).symm
    · filter_upwards [nhdsWithin_le_nhds hkey, self_mem_nhdsWithin] with z hz hz0
      have hz1 : z ≠ 0 := hz0
      have h5 := hkey.self_of_nhds
      rw [mul_zero] at h5
      simp only [comp_apply]
      rw [← hz, ← h5]; field_simp
  refine ⟨?_, fun z hz => ?_⟩
  · filter_upwards [hkey] with z hz
    rwa [hκ1, one_mul, one_mul] at hz
  · obtain ⟨n₄, hmk⟩ := T.mrk
    have h1 := hZl z
    rw [hκ1, one_mul] at h1
    refine (H'.ql hθ 0).isCompact_Kf.isClosed.mem_of_tendsto h1 (.of_forall fun k => ?_)
    obtain ⟨E, F, e1, e2, e3, e4⟩ := H.fine hθ n₄ (m k)
    obtain ⟨E', F', e1', e2', e3', e4'⟩ := H'.fine hθ n₄ (m k)
    have hA := H.scl_ne 0 (m k); have hA' := H'.scl_ne 0 (m k)
    have c0 : ∀ A : ℂ, ∀ X : Set ℂ, (0 : ℂ) ∈ X → (0 : ℂ) ∈ pre A X := fun A X h => by show A * 0 ∈ X; rwa [mul_zero]
    have hcn : IsConnected (pre (scl a 0 (m k)) (Kf (G (s 0)) (src (s 0)))) := by
      have e5 : pre (scl a 0 (m k)) (Kf (G (s 0)) (src (s 0))) = (fun z => (scl a 0 (m k))⁻¹ * z) '' Kf (G (s 0)) (src (s 0)) := by
        ext v; constructor
        · exact fun hv => ⟨_, hv, inv_mul_cancel_left₀ hA v⟩
        · rintro ⟨w, hw, rfl⟩; show scl a 0 (m k) * ((scl a 0 (m k))⁻¹ * w) ∈ Kf (G (s 0)) (src (s 0)); rwa [mul_inv_cancel_left₀ hA]
      rw [e5]; exact (H.cls 0).2.1.image _ (by fun_prop)
    obtain ⟨v', w1, w2, w3⟩ := hmk k _ E F E' F' ((Nat.zero_le _).trans_lt (prd_lt ι 0 _)) e1 e1' (by rw [e2]; exact c0 _ _ (H.cls 0).1) (by rw [e2]; exact hcn) (by rw [e2']; exact c0 _ _ (H'.cls 0).1) e3 e4 e3' e4'
      (z / scl a 0 (m k)) (by rw [e2]; show scl a 0 (m k) * (z / scl a 0 (m k)) ∈ Kf (G (s 0)) (src (s 0)); rwa [mul_div_cancel₀ _ hA])
    rw [e2'] at w2
    have e6 : Z k z = scl a' 0 (m k) * v' := by
      simp only [hZ]; rw [L.ap' H, ← w3]; exact congrArg _ (T.i'.leftInvOn_invFunOn w1)
    rw [e6]; exact w2

/-- **two histories with equal classes and letters have the same map at level 0** -/
theorem rig (hδ : 0 < δ) (hθ : θ < 1) {s s' : ℕ → Co} {a a' : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} {n : ℕ → ℕ}
    (H : Hi b B δ θ N s a y ι) (Λ : Lm b B δ θ s a x l S d n) (H' : Hi b B δ θ N s' a' y ι) : ∀ᶠ z in 𝓝 0, G (s 0) z = G (s' 0) z := (rig_kf hδ hθ H Λ H').1

end MLC.Ar

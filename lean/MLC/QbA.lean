module

public import MLC.ArZQ
public import MLC.MxTB

@[expose] public section

/-! # Levels of quadratic-like maps, I: copies

Beau bounds for quadratic-like maps, `notes-review/Beau-plan.md`.
* `jql_sc`, `jql_congr`: Jordan restrictions under a change of scale;
* `box_jql`: the maps of one compact box have Jordan restrictions with one modulus, with ranges in their sources;
* `exists_copy`: **a quadratic-like map of modulus `≥ μ` and class `x` contains a copy of `{G_x < δ}`, with dilatation `≤ K`**, `K`, `δ` depend on `μ` only;
* `copy_lvl`: **a renormalization of `f_x` in `{G_x < δ}` gives one of the map**, with the class and a bound for the modulus. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen
open MLC.Ck (JQL)
open MLC.Mx (ModGe Cg trg)
open MLC.FinOrb (Gr)

variable {B δ θ : ℝ} {b : ℕ}

/-! ## 1. Scale -/

lemma pre_img {l : ℂ} (hl : l ≠ 0) (U : Set ℂ) : pre l U = (fun z => l⁻¹ * z) '' U := by
  ext v; constructor
  · exact fun hv => ⟨_, hv, inv_mul_cancel_left₀ hl v⟩
  · rintro ⟨w, hw, rfl⟩; show l * (l⁻¹ * w) ∈ U; rwa [mul_inv_cancel_left₀ hl]

lemma jql_sc {g : ℂ → ℂ} {X Y : Set ℂ} {l : ℂ} (hl : l ≠ 0) (h : JQL g X Y) : JQL (sc l g) (pre l X) (pre l Y) := by
  obtain ⟨ψ, φ, r, r0, r1, a1, a2, a3, a4, a5, a6, rfl, rfl, a7, a8⟩ := h
  have hl' := inv_ne_zero hl
  refine ⟨fun t => l⁻¹ * ψ t, fun t => l⁻¹ * φ t, r, r0, r1, a1.const_mul _, fun x hx y hy e => a2 hx hy (mul_left_cancel₀ hl' e), a3.const_mul _, fun x hx y hy e => a4 hx hy (mul_left_cancel₀ hl' e),
    by simp only [a5, mul_zero], fun t ht => ?_, by rw [pre_img hl, image_image], by rw [pre_img hl, image_image], ?_, ?_⟩
  · rw [sc, mul_inv_cancel_left₀ hl, a6 t ht]
  · rw [closure_pre' hl, pre_img hl]; exact a7.image (by fun_prop)
  · rw [closure_pre' hl]; exact fun z hz => a8 hz

/-- a map that agrees with `g` on the range `Y` has the same Jordan restriction -/
lemma jql_congr {g g' : ℂ → ℂ} {X Y : Set ℂ} (h : JQL g X Y) (he : EqOn g g' Y) : JQL g' X Y := by
  have hYo : IsOpen Y := by obtain ⟨⟨_, _, -, u2, -⟩, -⟩ := h.ql; exact isOpen_unif u2
  obtain ⟨ψ, φ, r, r0, r1, a1, a2, a3, a4, a5, a6, rfl, rfl, a7, a8⟩ := h
  -- a larger disk whose image is in `Y`
  have hUo : IsOpen (ball (0 : ℂ) 1 ∩ ψ ⁻¹' (φ '' ball 0 (r ^ 2))) := a1.continuousOn.isOpen_inter_preimage isOpen_ball hYo
  have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 ∩ ψ ⁻¹' (φ '' ball 0 (r ^ 2)) := fun t ht => by
    have h1 : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball r1
    refine ⟨h1 ht, a8 ?_⟩
    have h2 : ContinuousWithinAt ψ (ball 0 r) t := (a1.continuousOn t (h1 ht)).mono (ball_subset_ball r1.le)
    exact h2.mem_closure_image (by rw [closure_ball _ r0.ne']; exact ht)
  obtain ⟨η, η0, hη⟩ := (isCompact_closedBall (0 : ℂ) r).exists_thickening_subset_open hUo hsub
  rw [thickening_closedBall η0 r0.le] at hη
  obtain ⟨T, T1, T2⟩ := exists_between (show r < min 1 (η + r) from lt_min r1 (by linarith))
  have T3 : T < 1 := T2.trans_le (min_le_left _ _)
  have hT : ball (0 : ℂ) T ⊆ ball (0 : ℂ) 1 ∩ ψ ⁻¹' (φ '' ball 0 (r ^ 2)) := (ball_subset_ball (T2.le.trans (min_le_right _ _))).trans hη
  have T0 : 0 < T := r0.trans T1
  have Tc : (T : ℂ) ≠ 0 := by exact_mod_cast T0.ne'
  have sm : ∀ {T : ℝ}, 0 < T → ∀ {ρ : ℝ} {t : ℂ}, t ∈ ball (0 : ℂ) ρ → (T : ℂ) * t ∈ ball (0 : ℂ) (T * ρ) := fun {T} T0 {ρ t} ht => by
    rw [mem_ball_zero_iff] at ht ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg T0.le]; exact mul_lt_mul_of_pos_left ht T0
  have im : ∀ {T : ℝ}, 0 < T → ∀ ρ : ℝ, (fun t : ℂ => (T : ℂ) * t) '' ball 0 (ρ / T) = ball 0 ρ := fun {T} T0 ρ => by
    have Tc : (T : ℂ) ≠ 0 := by exact_mod_cast T0.ne'
    ext t; constructor
    · rintro ⟨u, hu, rfl⟩
      have := sm T0 hu; rwa [mul_div_cancel₀ _ T0.ne'] at this
    · intro ht
      refine ⟨t / T, ?_, mul_div_cancel₀ _ Tc⟩
      rw [mem_ball_zero_iff] at ht ⊢; rw [norm_div, norm_real, Real.norm_of_nonneg T0.le]; exact div_lt_div_of_pos_right ht T0
  have T20 : 0 < T ^ 2 := by positivity
  have T21 : T ^ 2 < 1 := pow_lt_one₀ T0.le T3 two_ne_zero
  have m1 : MapsTo (fun t : ℂ => (T : ℂ) * t) (ball 0 1) (ball 0 1) := fun t ht => ball_subset_ball (by linarith) (sm T0 ht)
  have m2 : MapsTo (fun t : ℂ => ((T ^ 2 : ℝ) : ℂ) * t) (ball 0 1) (ball 0 1) := fun t ht => ball_subset_ball (by linarith) (sm T20 ht)
  refine ⟨fun t => ψ (T * t), fun t => φ ((T ^ 2 : ℝ) * t), r / T, div_pos r0 T0, (div_lt_one T0).2 T1, a1.comp (by fun_prop) m1, fun x hx y hy e => mul_left_cancel₀ Tc (a2 (m1 hx) (m1 hy) e),
    a3.comp (by fun_prop) m2, fun x hx y hy e => mul_left_cancel₀ (by exact_mod_cast T20.ne') (a4 (m2 hx) (m2 hy) e), by simp only [mul_zero, a5], fun t ht => ?_, ?_, ?_, a7, a8⟩
  · have h1 := hT (by have := sm T0 ht; rwa [mul_one] at this)
    rw [← he h1.2, a6 _ h1.1]; congr 1; push_cast; ring
  · rw [← image_image ψ (fun t : ℂ => (T : ℂ) * t), im T0]
  · rw [← image_image φ (fun t : ℂ => ((T ^ 2 : ℝ) : ℂ) * t), div_pow, im T20]

lemma modGe_pre {l : ℂ} (hl : l ≠ 0) {X Y : Set ℂ} {μ : ℝ} (h : ModGe X Y μ) : ModGe (pre l X) (pre l Y) μ := by
  obtain ⟨m, h1, h2⟩ := h
  exact ⟨m, h1, by rw [closure_pre' hl]; exact mod_pre hl h2⟩

/-- **one modulus for a box**, with ranges in the sources -/
theorem box_jql (hδ : 0 < δ) (hθ : θ < 1) : ∃ μ > 0, ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → ∃ X Y, JQL (G s) X Y ∧ Kf (G s) X = Kf (G s) (src s) ∧ ModGe X Y μ ∧ Y ⊆ src s := by
  obtain ⟨ε, hε, r₃, μ, hμ, H⟩ := near_rs hδ hθ (B := B) 0
  refine ⟨μ, hμ, fun s hs y hc => ?_⟩
  have h0 : Stay (G s) (src s) 0 ⊆ src s := fun z hz => hz 0 le_rfl
  obtain ⟨U, V, -, h2, h3, h4, X, Y, h5, h6, h7, h8⟩ := H s hs y hc (G s) ⟨(G_diff hs).mono h0, fun z _ => by rw [sub_self, norm_zero]; exact hε.le⟩ (nrm_G hδ hs)
  exact ⟨X, Y, h5, by rw [h6]; exact kf_eq_of ((kf_stay r₃).trans h2) (h3.trans h0), h7, h8.trans (h4.trans h0)⟩

/-! ## 2. The copy -/

/-- **a copy of `{G_x < δ}` in a quadratic-like map of class `x`**, with constants that depend on the modulus only; `HH` is the conjugacy to `f_x` -/
theorem exists_copy {μ : ℝ} (hμ : 0 < μ) : ∃ K δ : ℝ, 0 < δ ∧ ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ x : M, Cls x g X →
    ∃ (h : ℂ ≃ₜ ℂ) (Φ HH : ℂ → ℂ) (W X' T : Set ℂ), Cg g x K δ W h Φ ∧ Bornology.IsBounded W ∧ W ⊆ X ∧ Cnj g W X' T x HH ∧ (∀ v, Gr x v < δ → HH (Φ (h.symm v)) = v) ∧ ∀ z ∈ X', HH z ∈ FJ x → z ∈ T := by
  obtain ⟨R, ρ, ρ₂, h2, hnf⟩ := Mx.nf hμ
  obtain ⟨K, δ, δ0, hs⟩ := Mx.uni_pair R ρ h2
  refine ⟨K, δ, δ0, fun g X Y hQ ⟨m, hμm, hm⟩ x hx => ?_⟩
  obtain ⟨ψ, φ, χ, q, W, X', S, h0W, -, ⟨hw, hz⟩, hWX, hKW⟩ := hnf g X Y m hQ hm hμm hx.1
  have hCW : Cls x g W := by unfold Cls at hx ⊢; rwa [← hKW]
  obtain ⟨h, y, D⟩ := hs q S.pair hw hz (S.zero h0W)
  obtain rfl : y = x := Str.strUnique _ _ _ ⟨y, D.mem⟩ x S.ql (S.cls h0W D.mem D.cj D.hl) hCW |> congrArg Subtype.val
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have C0 := cnj_of S D.cj D.hl
  have hΦ : ∀ u, Gr x (h u) < δ → φ u ∈ W := fun u hu => by
    obtain ⟨w, w1, rfl, -⟩ := D.step u hu
    have hw := mem_ball_zero_iff.2 w1
    rw [S.φp hw]; exact S.mψ hw
  refine ⟨h, φ, fun z => h (χ z), W, X', X' ∩ χ ⁻¹' TnE.Kp q, ⟨D.cj.qc, S.tgt.diff, S.tgt.inj, fun u hu => mem_ball_zero_iff.2 (D.near u hu), hΦ, fun u hu => ?_, ?_, fun u hu => ?_⟩,
    S.ql.2.1.isBounded.subset subset_closure, hWX, ⟨C0.isOpen, S.ql.subset, C0.zero, fun z hz => ?_, C0.mqc, C0.det, C0.nul, C0.hol⟩, fun v hv => ?_, fun z hz hzJ => ⟨hz, ?_⟩⟩
  · obtain ⟨w, w1, rfl, w3⟩ := D.step u hu
    have hw := mem_ball_zero_iff.2 w1
    exact ⟨w ^ 2, w3, by rw [S.φp hw, S.dyn w hw]⟩
  · have e : h.symm 0 = q 0 := by rw [Homeomorph.symm_apply_eq, D.cj.zero]
    rw [e, S.φp b0, S.src.zero]
  · exact S.ql.diff.differentiableAt (S.ql.isOpen.mem_nhds (hΦ u hu))
  · obtain ⟨w, hw, rfl⟩ : z ∈ ψ '' ball 0 1 := by rw [S.src.image]; exact hz
    rw [S.dyn w hw, S.left _ (sq_mem_ball hw), S.eq w hw]; exact D.dyn w (mem_ball_zero_iff.1 hw)
  · have h1 := D.near (h.symm v) (by rw [h.apply_symm_apply]; exact hv)
    simp only
    rw [S.left _ (mem_ball_zero_iff.2 h1), h.apply_symm_apply]
  · rw [← D.cj.img] at hzJ
    obtain ⟨u, hu, e⟩ := hzJ
    rw [mem_preimage, ← h.injective e]; exact hu

/-- a restriction with a smaller range has a smaller domain -/
lemma ql_sub {g : ℂ → ℂ} {U V X Y : Set ℂ} (h : QL g U V) (h' : QL g X Y) (hY : Y ⊆ V) : X ⊆ U := by
  obtain ⟨⟨ψ, φ, u1, u2, u3⟩, -⟩ := id h'
  have hXp : IsPreconnected X := by rw [← u1.image]; exact ((convex_ball (0 : ℂ) 1).isPreconnected).image _ u1.diff.continuousOn
  have hVo : IsOpen V := by obtain ⟨⟨_, _, -, v2, -⟩, -⟩ := h; exact isOpen_unif v2
  refine hXp.subset_of_closure_inter_subset h.isOpen ⟨0, h'.zero_mem, h.zero_mem⟩ fun x ⟨hx, hxX⟩ => ?_
  have h1 : g x ∈ V := hY (by rw [← Primitive.ql_image h']; exact mem_image_of_mem _ hxX)
  obtain ⟨r, r0, hr⟩ := nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds h1)
  have hc := (h'.diff.differentiableAt (h'.isOpen.mem_nhds hxX)).continuousAt
  have h2 := (Primitive.ql_proper h _ hr (isCompact_closedBall _ _)).isClosed
  have h3 : x ∈ closure (U ∩ g ⁻¹' closedBall (g x) r) := by
    rw [mem_closure_iff_nhds] at hx ⊢
    intro O hO
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := hx _ (inter_mem hO (hc (closedBall_mem_nhds _ r0)))
    exact ⟨z, z1, z3, z2⟩
  rw [h2.closure_eq] at h3
  exact h3.1

/-- **a renormalization of `f_x` in `{G_x < δ}` gives one of a map with a copy**, with the class `d` -/
theorem copy_lvl {g Φ HH : ℂ → ℂ} {h : ℂ ≃ₜ ℂ} {W X' T Xs Ys : Set ℂ} {x d : M} {K δ ν : ℝ} {a : ℂ} {q : ℕ} (C : Cg g x K δ W h Φ) (hW : Bornology.IsBounded W) (D : Cnj g W X' T x HH) (hinv : ∀ v, Gr x v < δ → HH (Φ (h.symm v)) = v)
    (hT : ∀ z ∈ X', HH z ∈ FJ x → z ∈ T) (hq : 1 ≤ q) (hν : 0 < ν) (ha : a ≠ 0) (hexp : (fun z => g^[q] z - g^[q] 0 - a * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3) (J : JQL (f x)^[q] Xs Ys) (hM : ModGe Xs Ys ν)
    (hY : Ys ⊆ {z | Gr x z < δ}) (hd : Cls d (f x)^[q] Xs) (hJ : Kf (f x)^[q] Xs ⊆ FJ x) :
    ∃ X₁ Y₁, JQL g^[q] X₁ Y₁ ∧ Kf g^[q] X₁ = (fun z => Φ (h.symm z)) '' Kf (f x)^[q] Xs ∧ ModGe X₁ Y₁ (ν / K / 2) ∧ Cls d g^[q] X₁ ∧ ∀ z ∈ X₁, ∀ i ≤ q, g^[i] z ∈ W := by
  obtain ⟨h1, h2, h3, h4, X₁, Y₁, b1, b2, b3, b4⟩ := trg C hν ha hexp hW J hd.1 hM hY
  have hXY := J.ql.subset
  have e1 : HH '' ((fun z => Φ (h.symm z)) '' Xs) = Xs := by
    rw [image_image]
    exact (image_congr fun v hv => hinv v (hY (hXY hv))).trans (image_id' _)
  have hc : Cls d g^[q] ((fun z => Φ (h.symm z)) '' Xs) := by
    refine D.pull hq h1 (h2.trans D.sub) (fun z hz i hi => ?_) (fun z hz => ?_) (by rw [e1]; exact hd)
    · obtain ⟨u, u1, u2⟩ := h4 z hz i hi.le
      rw [← u2]; exact C.maps u u1
    · rw [h3] at hz
      obtain ⟨v, hv, rfl⟩ := hz
      have hvY := hY (hXY (hv 0))
      exact hT _ (D.sub (h2 (mem_image_of_mem _ (hXY (hv 0))))) (by simp only; rw [hinv v hvY]; exact hJ hv)
  refine ⟨X₁, Y₁, b1, b2.trans h3, b3, by unfold Cls at hc ⊢; rwa [b2], fun z hz i hi => ?_⟩
  obtain ⟨u, u1, u2⟩ := h4 z (ql_sub h1 b1.ql b4 hz) i hi
  rw [← u2]; exact C.maps u u1

end MLC.Ar

module

public import MLC.MxTA
public import MLC.MxI

@[expose] public section

/-! # Transfer of a quadratic-like restriction from the straightening

Step (T) of `notes-review/DL-mixed-short.md`, section 1, second part.
* `tr`: **if `f_c^n` is a copy of `f_x` on `{G_x < δ}` with dilatation `K`, a restriction of `f_x^s` with range in `{G_x < δ}` and modulus `≥ ν` gives one of `f_c^(ns)` with modulus `≥ ν / 2K`**, with range in the copy;
* `co_ql`: a frame with `|p| ≤ ρ` gives modulus `≥ log (1/ρ) / 4π`. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Mx
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts MLC.Pt MLC.Wd MLC.Ck
open MLC.HC (QL Kf iter_expand)
open MLC.FinOrb (Gr Gr_nonneg Gr_f Gr_iter)

lemma jql_bdd {g : ℂ → ℂ} {X Y : Set ℂ} (h : JQL g X Y) : Bornology.IsBounded Y := by
  obtain ⟨ψ, φ, r, r0, r1, -, -, a3, -, -, -, -, rfl, -, -⟩ := h
  have h1 : closedBall (0 : ℂ) (r ^ 2) ⊆ ball 0 1 := closedBall_subset_ball (pow_lt_one₀ r0.le r1 two_ne_zero)
  exact ((isCompact_closedBall _ _).image_of_continuousOn (a3.continuousOn.mono h1)).isBounded.subset (image_mono ball_subset_closedBall)

lemma _root_.MLC.Funnel.ModGE.anti {V K K' : Set ℂ} {μ : ℝ} (h : ModGE V K μ) (hK : K' ⊆ K) : ModGE V K' μ := by
  obtain ⟨E, h1, h2⟩ := h
  exact ⟨E, ⟨h1.diff, h1.period, h1.inj, fun z hz => ⟨(h1.maps hz).1, fun h => (h1.maps hz).2 (hK h)⟩⟩, fun y hy a ha => h2 y hy a (hK ha)⟩

/-- the copy of a disk is a disk -/
lemma push_disk {h : ℂ ≃ₜ ℂ} {Φ : ℂ → ℂ} (h1 : DifferentiableOn ℂ Φ (ball 0 1)) (h2 : InjOn Φ (ball 0 1)) {U : Set ℂ} (hU : IsDisk U) (hb : h ⁻¹' U ⊆ ball (0 : ℂ) 1) (hB : Bornology.IsBounded (Φ '' (h ⁻¹' U))) :
    IsDisk (Φ '' (h ⁻¹' U)) ∧ ∃ ψ a, Unif ψ (Φ '' (h ⁻¹' U)) a := by
  have e : ∀ s, h ⁻¹' s = h.symm '' s := fun s => (h.symm.image_eq_preimage_symm s).symm
  have hD : IsDisk (h ⁻¹' U) := by
    refine ⟨hU.1.preimage h.continuous, ?_, ?_⟩
    · rw [e]; exact hU.2.1.image _ h.symm.continuous.continuousOn
    · rw [← preimage_compl, e]; exact hU.2.2.image _ h.symm.continuous.continuousOn
  obtain ⟨a, ha⟩ := hD.2.1.nonempty
  obtain ⟨ψ, hψ⟩ := Primitive.unif_of_isDisk Fbr.base.riemann hD (isBounded_ball.subset hb) ha
  have m : MapsTo ψ (ball 0 1) (ball 0 1) := fun t ht => hb (hψ.image ▸ mem_image_of_mem ψ ht)
  have u : Unif (fun t => Φ (ψ t)) (Φ '' (h ⁻¹' U)) (Φ a) := ⟨h1.comp hψ.diff m, fun x hx y hy exy => hψ.inj hx hy (h2 (m hx) (m hy) exy), by rw [← image_image Φ ψ, hψ.image], by simp only [hψ.zero]⟩
  exact ⟨Primitive.isDisk_unif u hB, _, _, u⟩

/-- `Φ ∘ h⁻¹` is a copy of `{G_x < δ}` for the map `g`, with values in `Z`; `h` is `K`-quasiconformal, `Φ` is holomorphic -/
structure Cg (g : ℂ → ℂ) (x : ℂ) (K δ : ℝ) (Z : Set ℂ) (h : ℂ ≃ₜ ℂ) (Φ : ℂ → ℂ) : Prop where
  qc : NoWanderingDomains.IsQCGeometric h K
  diff : DifferentiableOn ℂ Φ (ball 0 1)
  inj : InjOn Φ (ball 0 1)
  near : ∀ u, Gr x (h u) < δ → u ∈ ball (0 : ℂ) 1
  maps : ∀ u, Gr x (h u) < δ → Φ u ∈ Z
  dyn : ∀ u, Gr x (h u) < δ → ∃ u', h u' = f x (h u) ∧ Φ u' = g (Φ u)
  zero : Φ (h.symm 0) = 0
  hol : ∀ u, Gr x (h u) < δ → DifferentiableAt ℂ g (Φ u)

lemma _root_.MLC.Wd.Cpy.cg {c x : ℂ} {n : ℕ} {K δ : ℝ} {Z : Set ℂ} {h : ℂ ≃ₜ ℂ} {Φ : ℂ → ℂ} (C : Cpy c n x K δ Z h Φ) : Cg (f c)^[n] x K δ Z h Φ :=
  ⟨C.qc, C.diff, C.inj, C.near, C.maps, C.dyn, C.zero, fun _ _ => Pseudo.f_iter_diff c n _⟩

/-- **transfer from the straightening**, for the iterates of any map with a copy: the images of the disks, their filled set and orbits, and a restriction to Jordan disks with a bound for the modulus -/
theorem trg {g : ℂ → ℂ} {x a : ℂ} {s : ℕ} {K δ ν : ℝ} {Z X Y : Set ℂ} {h : ℂ ≃ₜ ℂ} {Φ : ℂ → ℂ} (C : Cg g x K δ Z h Φ) (hν : 0 < ν) (ha : a ≠ 0) (hexp : (fun z => g^[s] z - g^[s] 0 - a * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3)
    (hZ : Bornology.IsBounded Z) (J : JQL (f x)^[s] X Y) (h0 : 0 ∈ Kf (f x)^[s] X) (hM' : ModGe X Y ν) (hYδ : Y ⊆ {z | Gr x z < δ}) :
    QL g^[s] ((fun z => Φ (h.symm z)) '' X) ((fun z => Φ (h.symm z)) '' Y) ∧ (fun z => Φ (h.symm z)) '' Y ⊆ Z ∧ Kf g^[s] ((fun z => Φ (h.symm z)) '' X) = (fun z => Φ (h.symm z)) '' Kf (f x)^[s] X ∧
      (∀ w ∈ (fun z => Φ (h.symm z)) '' X, ∀ i ≤ s, ∃ u, Gr x (h u) < δ ∧ Φ u = g^[i] w) ∧
      ∃ X' Y', JQL g^[s] X' Y' ∧ Kf g^[s] X' = Kf g^[s] ((fun z => Φ (h.symm z)) '' X) ∧ ModGe X' Y' (ν / K / 2) ∧ Y' ⊆ (fun z => Φ (h.symm z)) '' Y := by
  obtain ⟨m, hm, hmod⟩ := hM'
  have K1 : 1 ≤ K := C.qc.1
  have K0 : 0 < K := one_pos.trans_le K1
  have Q := J.ql
  obtain ⟨cX, E₀, e1, e2, e3⟩ := jql_cont J
  have hXY := Q.subset
  have hcXY : closure X ⊆ Y := Q.2.2
  have hYb := jql_bdd J
  obtain ⟨⟨ψ, φ, u1, u2, u3⟩, -, -⟩ := id Q
  have hYo : IsOpen Y := HC.isOpen_unif u2
  have h0X : (0 : ℂ) ∈ X := h0 0
  -- the ring in the plane of `f_x` and its image
  obtain ⟨m', P, m1, F⟩ := fil_of ⟨φ, _, u2⟩ hYb hcXY cX.cpt cX.conn cX.full cX.ntr hν ((modGE_of_isMod hYo hYb hcXY cX.cpt cX.conn hmod).mono hm)
  have hb : h ⁻¹' Y ⊆ ball 0 1 := fun u hu => C.near u (hYδ hu)
  obtain ⟨P', H', A', a1⟩ := ac_push K1 (qc_of_geo C.qc) C.diff C.inj cX hYo hcXY F.ac hb
  set Θ : ℂ → ℂ := fun z => Φ (h.symm z) with hΘ
  have im : ∀ U : Set ℂ, Φ '' (h ⁻¹' U) = Θ '' U := fun U => by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨h u, hu, by simp [hΘ]⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨h.symm v, by simpa using hv, rfl⟩
  have mb : ∀ z ∈ Y, h.symm z ∈ ball (0 : ℂ) 1 := fun z hz => hb (by simpa using hz)
  have Θi : InjOn Θ Y := fun a ha b hb' e => h.symm.injective (C.inj (mb a ha) (mb b hb') e)
  have Θc : ContinuousOn Θ Y := C.diff.continuousOn.comp h.symm.continuous.continuousOn mb
  have Θ0 : Θ 0 = 0 := C.zero
  -- the conjugacy
  have orb : ∀ z ∈ X, ∀ i ≤ s, ∃ u, Gr x (h u) < δ ∧ h u = (f x)^[i] z ∧ Φ u = g^[i] (Θ z) := fun z hz => by
    have h1 : (f x)^[s] z ∈ Y := by rw [← Primitive.ql_image Q]; exact mem_image_of_mem _ hz
    have h2 : 2 ^ s * Gr x z < δ := by have := hYδ h1; rwa [mem_ofPred_eq, Gr_iter] at this
    have hG : ∀ i ≤ s, Gr x ((f x)^[i] z) < δ := fun i hi => by
      rw [Gr_iter]; exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (Gr_nonneg x z)).trans_lt h2
    have h3 : ∀ i ≤ s, ∃ u, h u = (f x)^[i] z ∧ Φ u = g^[i] (Θ z) := fun i => by
      induction i with
      | zero => exact fun _ => ⟨h.symm z, by simp, rfl⟩
      | succ i ih =>
        intro hi
        obtain ⟨u, v1, v2⟩ := ih (by omega)
        obtain ⟨u', v3, v4⟩ := C.dyn u (by rw [v1]; exact hG i (by omega))
        exact ⟨u', by rw [v3, v1, iterate_succ_apply'], by rw [v4, v2, iterate_succ_apply']⟩
    intro i hi
    obtain ⟨u, v1, v2⟩ := h3 i hi
    exact ⟨u, by rw [v1]; exact hG i hi, v1, v2⟩
  have cj : ∀ z ∈ X, g^[s] (Θ z) = Θ ((f x)^[s] z) := fun z hz => by
    obtain ⟨u, -, v1, v2⟩ := orb z hz s le_rfl
    rw [← v2, hΘ]; simp only; rw [← v1, h.symm_apply_apply]
  have hgm : ∀ z ∈ X, (f x)^[s] z ∈ Y := fun z hz => by rw [← Primitive.ql_image Q]; exact mem_image_of_mem _ hz
  -- the disks
  have hVZ : Θ '' Y ⊆ Z := by rintro _ ⟨z, hz, rfl⟩; exact C.maps _ (by simpa using hYδ hz)
  have hVb : Bornology.IsBounded (Θ '' Y) := hZ.subset hVZ
  have hEV : Θ '' X ⊆ Θ '' Y := image_mono hXY
  obtain ⟨dV, wV⟩ := push_disk C.diff C.inj (Primitive.isDisk_unif u2 hYb) hb (by rw [im]; exact hVb)
  obtain ⟨dE, -⟩ := push_disk C.diff C.inj (Primitive.isDisk_unif u1 (hYb.subset hXY)) ((preimage_mono hXY).trans hb) (by rw [im]; exact hVb.subset hEV)
  rw [im] at dV wV dE
  have cB : Cont (Θ '' closure X) := by
    have e4 : (fun t => Θ (E₀ t)) '' closedBall 0 1 = Θ '' closure X := by rw [← image_image Θ E₀, e3]
    have m2 : MapsTo E₀ (closedBall 0 1) Y := fun t ht => hcXY (e3 ▸ mem_image_of_mem E₀ ht)
    refine ⟨cX.cpt.image_of_continuousOn (Θc.mono hcXY), cX.conn.image _ (Θc.mono hcXY), ?_, ?_⟩
    · rw [← e4]; exact ParamFacts.disk_compl (Θc.comp e1 m2) fun a ha b hb' e => e2 ha hb' (Θi (m2 ha) (m2 hb') e)
    · exact cX.ntr.image_of_injOn (Θi.mono hcXY)
  have hBV : Θ '' closure X ⊆ Θ '' Y := image_mono hcXY
  have hcE : closure (Θ '' X) ⊆ Θ '' closure X := closure_minimal (image_mono subset_closure) cB.cpt.isClosed
  -- the modulus
  rw [im, im] at A'
  obtain ⟨ψ', a', w1⟩ := id wV
  obtain ⟨H₂, P₂, F₂⟩ := Fl.filled_self dV.1 dV.2.1 hVb (hull_of_unif w1 hVb) hBV cB.cpt cB.conn cB.full cB.ntr
  have ho : IsOpen (Θ '' closure X ∪ (Θ '' Y \ Θ '' closure X)) := by rw [union_sdiff_cancel hBV]; exact dV.1
  have h4 : H' ≤ H₂ := ac_mono cB A' F₂.ac Subset.rfl disjoint_sdiff_right disjoint_sdiff_right ho ho
  have h5 : ν / K ≤ H₂ := by
    have p1 := F.ac.h_pos
    have p2 := A'.h_pos
    have h6 : m' ≤ K * H' := by rw [mul_one_div, div_le_div_iff₀ p2 p1] at a1; linarith
    rw [div_le_iff₀ K0]; nlinarith
  have hM : ModGE (Θ '' Y) (closure (Θ '' X)) (ν / K) := ((modGE_of_isMod dV.1 hVb hBV cB.cpt cB.conn F₂.isMod).mono h5).anti hcE
  -- the map
  have hg : DifferentiableOn ℂ g^[s] (Θ '' X) := by
    rintro _ ⟨z, hz, rfl⟩
    have h1 : ∀ i ≤ s, DifferentiableAt ℂ g^[i] (Θ z) := fun i => by
      induction i with
      | zero => exact fun _ => differentiableAt_id
      | succ i ih =>
        intro hi
        obtain ⟨u, v0, -, v2⟩ := orb z hz i (by omega)
        rw [iterate_succ']
        exact DifferentiableAt.comp _ (by rw [← v2]; exact C.hol u v0) (ih (by omega))
    exact (h1 s le_rfl).differentiableWithinAt
  have h0E : (0 : ℂ) ∈ Θ '' X := ⟨0, h0X, Θ0⟩
  have him : g^[s] '' (Θ '' X) = Θ '' Y := by
    rw [image_image, ← Primitive.ql_image Q, image_image]; exact image_congr cj
  have hpr : ∀ D ⊆ Θ '' Y, IsCompact D → IsCompact (Θ '' X ∩ g^[s] ⁻¹' D) := fun D hD hDc => by
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv isOpen_ball C.diff C.inj
    have hD' : D ⊆ Φ '' ball 0 1 := fun d hd => by obtain ⟨z, hz, rfl⟩ := hD hd; exact mem_image_of_mem Φ (mb z hz)
    set D₁ : Set ℂ := (fun d => h (σ d)) '' D with hD₁
    have k1 : IsCompact D₁ := hDc.image_of_continuousOn (h.continuous.comp_continuousOn (s2.continuousOn.mono hD'))
    have k2 : ∀ z ∈ Y, Θ z ∈ D ↔ z ∈ D₁ := fun z hz => by
      have k3 : h (σ (Θ z)) = z := by rw [hΘ]; simp only; rw [s5 _ (mb z hz), h.apply_symm_apply]
      constructor
      · exact fun hd => ⟨Θ z, hd, k3⟩
      · rintro ⟨d, hd, rfl⟩
        rw [hΘ]; simp only; rw [h.symm_apply_apply, s4 _ (hD' hd)]; exact hd
    have k4 : D₁ ⊆ Y := by
      rintro _ ⟨d, hd, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hD hd
      simp only [hΘ]; rw [s5 _ (mb z hz), h.apply_symm_apply]; exact hz
    have k5 := Primitive.ql_proper Q D₁ k4 k1
    have k6 : Θ '' X ∩ g^[s] ⁻¹' D = Θ '' (X ∩ (f x)^[s] ⁻¹' D₁) := by
      ext w; constructor
      · rintro ⟨⟨z, hz, rfl⟩, hw⟩
        rw [mem_preimage, cj z hz] at hw
        exact ⟨z, ⟨hz, (k2 _ (hgm z hz)).1 hw⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hw⟩, rfl⟩
        exact ⟨mem_image_of_mem _ hz, by rw [mem_preimage, cj z hz]; exact (k2 _ (hgm z hz)).2 hw⟩
    rw [k6]; exact k5.image_of_continuousOn (Θc.mono (inter_subset_left.trans hXY))
  have hcr : ∀ ζ ∈ Θ '' X, g^[s] ζ = g^[s] 0 → ζ = 0 := by
    rintro _ ⟨z, hz, rfl⟩ e
    have e' : Θ ((f x)^[s] z) = Θ ((f x)^[s] 0) := by rw [← cj z hz, e, ← cj 0 h0X, Θ0]
    have e5 := Θi (hgm z hz) (hgm 0 h0X) e'
    obtain ⟨t, ht, rfl⟩ : z ∈ ψ '' ball 0 1 := by rw [u1.image]; exact hz
    have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    rw [u3 t ht, ← u2.zero] at e5
    have e6 := u2.inj (HC.sq_mem_ball ht) b0 e5
    rw [pow_eq_zero_iff two_ne_zero] at e6
    rw [e6, u1.zero, Θ0]
  have hQ' := Primitive.ql_of_proper Fbr.base.riemann dE dV hVb (cB.cpt.of_isClosed_subset isClosed_closure hcE) (hcE.trans hBV) h0E hg him hpr hcr ha hexp
  have hKf : Kf g^[s] (Θ '' X) = Θ '' Kf (f x)^[s] X := by
    ext w; constructor
    · intro hw
      obtain ⟨z, hz, rfl⟩ := hw 0
      have e7 : ∀ k, ((f x)^[s])^[k] z ∈ X ∧ (g^[s])^[k] (Θ z) = Θ (((f x)^[s])^[k] z) := fun k => by
        induction k with
        | zero => exact ⟨hz, rfl⟩
        | succ k ih =>
          have e8 : (g^[s])^[k + 1] (Θ z) = Θ (((f x)^[s])^[k + 1] z) := by rw [iterate_succ_apply', ih.2, cj _ ih.1, iterate_succ_apply']
          obtain ⟨z', hz', e9⟩ := hw (k + 1)
          have e10 : ((f x)^[s])^[k + 1] z ∈ Y := by rw [iterate_succ_apply']; exact hgm _ ih.1
          have e11 := Θi (hXY hz') e10 (e9.trans e8)
          exact ⟨e11 ▸ hz', e8⟩
      exact ⟨z, fun k => (e7 k).1, rfl⟩
    · rintro ⟨z, hz, rfl⟩ k
      have e7 : (g^[s])^[k] (Θ z) = Θ (((f x)^[s])^[k] z) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [iterate_succ_apply', ih, cj _ (hz k), iterate_succ_apply']
      rw [e7]; exact mem_image_of_mem _ (hz k)
  obtain ⟨X', Y', b1, b2, b3, b4⟩ := jql_mod hQ' hVb (by positivity) hM
  refine ⟨hQ', hVZ, hKf, ?_, X', Y', b1, b2, b3, b4⟩
  rintro _ ⟨z, hz, rfl⟩ i hi
  obtain ⟨u, v0, -, v2⟩ := orb z hz i hi
  exact ⟨u, v0, v2⟩

/-- **transfer from the straightening** -/
theorem tr {c x : ℂ} {n s : ℕ} {K δ ν : ℝ} {Z : Set ℂ} {h : ℂ ≃ₜ ℂ} {Φ : ℂ → ℂ} (C : Cpy c n x K δ Z h Φ) (hn : 0 < n) (hs : 0 < s) (hν : 0 < ν) (hc : ∀ j, 1 ≤ j → (f c)^[j] 0 ≠ 0) (hZ : Bornology.IsBounded Z)
    (hQ : QLIn x s ν {z | Gr x z < δ}) : QLIn c (n * s) (ν / K / 2) Z := by
  obtain ⟨X, Y, J, h0, hcn, hM, hYδ⟩ := hQ
  have e : (f c)^[n * s] = ((f c)^[n])^[s] := iterate_mul _ _ _
  have hne : HC.A (n * s) c ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2 fun j hj => hc j (Finset.mem_Ico.1 hj).1)
  obtain ⟨-, h1, h2, -, X', Y', b1, b2, b3, b4⟩ := trg C.cg hν hne (by rw [← e]; exact iter_expand (Nat.mul_pos hn hs) c) hZ J h0 hM hYδ
  have hKY : Kf (f x)^[s] X ⊆ Y := fun z hz => J.ql.subset (hz 0)
  have hcΘ : ContinuousOn (fun z => Φ (h.symm z)) (Kf (f x)^[s] X) :=
    C.diff.continuousOn.comp h.symm.continuous.continuousOn fun z hz => C.near _ (by rw [h.apply_symm_apply]; exact hYδ (hKY hz))
  rw [QLIn, e]
  exact ⟨X', Y', b1, by rw [b2, h2]; exact ⟨0, h0, C.zero⟩, by rw [b2, h2]; exact hcn.image _ hcΘ, b3, b4.trans h1⟩

/-- **the modulus of a frame** -/
theorem co_ql {c : ℂ} {n : ℕ} {ψ φ χ p : ℂ → ℂ} {W X : Set ℂ} {R ρ : ℝ} (T : TnE.Co (f c)^[n] ψ φ χ p W X R ρ) (hX : Bornology.IsBounded X) (h0 : 0 ∈ Kf (f c)^[n] W) (hc : IsConnected (Kf (f c)^[n] W)) :
    0 < Real.log (1 / ρ) / (2 * π) / 2 ∧ QLIn c n (Real.log (1 / ρ) / (2 * π) / 2) X := by
  have hρ := T.pair.nonneg
  have hρ1 := T.pair.lt_one
  have hpi := Real.pi_pos
  have hlog : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).2 hρ1)
  set m : ℝ := Real.log (1 / ρ) / (2 * π) with hm
  have m0 : 0 < m := by positivity
  have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
  have hXo : IsOpen X := HC.isOpen_unif T.tgt
  have hBX : φ '' closedBall 0 ρ ⊆ X := by rw [← T.tgt.image]; exact image_mono hsub
  have hBc : IsCompact (φ '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn (T.tgt.diff.continuousOn.mono hsub)
  have hWB : closure W ⊆ φ '' closedBall 0 ρ := by
    refine closure_minimal (fun z hz => ?_) hBc.isClosed
    rw [← T.src.image] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨p w, mem_closedBall_zero_iff.2 (T.pair.bd w (ball_subset_ball T.pair.one_lt.le hw)), T.φp hw⟩
  have nE : ∀ z, ‖(ρ : ℂ) * Funnel.ex z‖ = ρ * Real.exp (2 * π * z.im) := fun z => by rw [norm_mul, norm_ex, norm_real, Real.norm_of_nonneg hρ.le]
  have hb : ∀ z : ℂ, z ∈ S m ↔ ρ < ‖(ρ : ℂ) * Funnel.ex z‖ ∧ ‖(ρ : ℂ) * Funnel.ex z‖ < 1 := fun z => by
    rw [nE]
    have h1 : ρ < ρ * Real.exp (2 * π * z.im) ↔ 0 < z.im := by
      rw [lt_mul_iff_one_lt_right hρ, Real.one_lt_exp_iff]; exact mul_pos_iff_of_pos_left (by positivity)
    have h2 : ρ * Real.exp (2 * π * z.im) < 1 ↔ z.im < m := by
      rw [← lt_div_iff₀' hρ, ← Real.lt_log_iff_exp_lt (by positivity), hm, lt_div_iff₀ (by positivity), mul_comm]
    rw [h1, h2]; rfl
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hM : IsMod (X \ φ '' closedBall 0 ρ) m := by
    have mE : MapsTo (fun z => (ρ : ℂ) * Funnel.ex z) (S m) (ball 0 1) := fun z hz => mem_ball_zero_iff.2 ((hb z).1 hz).2
    refine ⟨m0, fun z => φ (ρ * Funnel.ex z), ⟨T.tgt.diff.comp (by unfold Funnel.ex; fun_prop) mE, fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ⟨?_, ?_⟩⟩, ?_⟩
    · rw [(collar_ex (z.im + 1)).period z ⟨hz.1, by linarith⟩]
    · exact Funnel.ex_inj (mul_left_cancel₀ hρc (T.tgt.inj (mE hz) (mE hw) e))
    · rw [← T.tgt.image]; exact mem_image_of_mem φ (mE hz)
    · rintro ⟨v, hv, e⟩
      have := T.tgt.inj (hsub hv) (mE hz) e
      rw [this, mem_closedBall_zero_iff] at hv
      exact absurd ((hb z).1 hz).1 (not_lt.2 hv)
    · refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨by rw [← T.tgt.image]; exact mem_image_of_mem φ (mE hz), ?_⟩
        rintro ⟨v, hv, e⟩
        have := T.tgt.inj (hsub hv) (mE hz) e
        rw [this, mem_closedBall_zero_iff] at hv
        exact absurd ((hb z).1 hz).1 (not_lt.2 hv)
      · rintro u ⟨hu, hn⟩
        rw [← T.tgt.image] at hu
        obtain ⟨v, hv, rfl⟩ := hu
        have v1 : ρ < ‖v‖ := by by_contra! h; exact hn (mem_image_of_mem φ (mem_closedBall_zero_iff.2 h))
        have v0 : v ≠ 0 := norm_pos_iff.1 (hρ.trans v1)
        obtain ⟨z, hz⟩ := Funnel.ex_surj (div_ne_zero v0 hρc)
        have e : (ρ : ℂ) * Funnel.ex z = v := by rw [hz, mul_div_cancel₀ _ hρc]
        exact ⟨z, (hb z).2 (by rw [e]; exact ⟨v1, mem_ball_zero_iff.1 hv⟩), by simp only [e]⟩
  have h1 := (modGE_of_isMod hXo hX hBX hBc (((convex_closedBall (0 : ℂ) ρ).isConnected ⟨0, by simp [hρ.le]⟩).image φ (T.tgt.diff.continuousOn.mono hsub)) hM).anti hWB
  obtain ⟨X', Y', b1, b2, b3, b4⟩ := jql_mod T.ql hX m0 h1
  exact ⟨by positivity, X', Y', b1, by rwa [b2], by rwa [b2], b3, b4⟩

end MLC.Mx

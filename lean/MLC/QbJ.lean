module

public import MLC.QbI

@[expose] public section

/-! # The rate of convergence, II: the renormalizations contract near a tower

* `push_jql`, `push_cls`: the conjugate of a quadratic-like map by a quasiconformal homeomorphism, holomorphic, is quadratic-like, with a bound for the modulus and with the same class if the homeomorphism is conformal on the filled set;
* `attr_nm`: attraction to the towers, with the normalization `nm`;
* `Near`, `loc`: **for maps `F`, `F'` of one class near a tower, the deep renormalizations are much closer to each other than `F` and `F'`.** The maps are joined by a holomorphic path of maps of the class, of length `~ 1 / |F - F'|` (`Ly.Close`, `Pth`); all the renormalizations of the path are in a small ball; Schwarz's lemma. -/

open Set Filter Topology Metric Complex Function MeasureTheory NoWanderingDomains
open scoped ComplexConjugate

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Str
open MLC.Ck (JQL)
open MLC.Mx (ModGe)
open MLC.Pt (Cont)

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Transport along a homeomorphism -/

section
variable {D : ℂ ≃ₜ ℂ} {g : ℂ → ℂ} {X Y : Set ℂ} {κ ν : ℝ}

lemma cj_kf : Kf (cj D g) (D '' X) = D '' Kf g X := by
  have e : ∀ n z, (cj D g)^[n] (D z) = D (g^[n] z) := fun n z => by rw [cj_iter, cj_img]
  ext w; constructor
  · intro h
    refine ⟨D.symm w, fun n => ?_, D.apply_symm_apply w⟩
    obtain ⟨u, hu, h1⟩ := h n
    rw [← D.apply_symm_apply w, e] at h1
    rwa [← D.injective h1]
  · rintro ⟨z, hz, rfl⟩ n; rw [e]; exact mem_image_of_mem D (hz n)

/-- the conjugate has a simple critical point -/
lemma cj_two (hQ : QL g X Y) (h0 : D 0 = 0) (hd : DifferentiableOn ℂ (cj D g) (D '' X)) : AnalyticAt ℂ (cj D g) 0 ∧ deriv (cj D g) 0 = 0 ∧ deriv (deriv (cj D g)) 0 ≠ 0 := by
  have hs : D.symm 0 = 0 := by rw [D.symm_apply_eq, h0]
  have hXo := hQ.isOpen
  have hDX : D '' X ∈ 𝓝 (0 : ℂ) := (D.isOpenMap _ hXo).mem_nhds ⟨0, hQ.zero_mem, h0⟩
  have ha := hd.analyticAt hDX
  obtain ⟨⟨ψ, φ, u1, u2, u3⟩, -, -⟩ := id hQ
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ : Tendsto ψ (𝓝 0) (𝓝 0) := by have := (u1.diff.differentiableAt (isOpen_ball.mem_nhds b0)).continuousAt.tendsto; rwa [u1.zero] at this
  have hDc : Tendsto D (𝓝 0) (𝓝 0) := by simpa [h0] using D.continuous.tendsto 0
  have hneg : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℂ)).tendsto 0
  have d0 : deriv (cj D g) 0 = 0 := by
    by_contra hne
    obtain ⟨W, w1, w2, -, w4⟩ := inj_near (D.isOpenMap _ hXo) hd ⟨0, hQ.zero_mem, h0⟩ hne
    have h1 : ∀ᶠ t in 𝓝 (0 : ℂ), D (ψ t) ∈ W := (hDc.comp hψ).eventually (w1.mem_nhds w2)
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds (hneg.eventually h1), nhdsWithin_le_nhds (isOpen_ball.mem_nhds b0), self_mem_nhdsWithin] with t t1 t2 t3 (t4 : t ≠ 0)
      have t3' : -t ∈ ball (0 : ℂ) 1 := by simpa using t3
      have h3 : D (ψ t) = D (ψ (-t)) := w4 t1 t2 (by rw [cj_img, cj_img, u3 t t3, u3 _ t3', neg_sq])
      have h4 := u1.inj t3 t3' (D.injective h3)
      exact t4 (self_eq_neg.1 h4)
    exact h2.exists.elim fun _ h => h
  refine ⟨ha, d0, fold2 ha d0 ?_⟩
  -- at most two preimages
  obtain ⟨χ, c1, c2, c3, c4⟩ := u1.exists_inv
  have key : ∀ a ∈ D '' X, ∀ b ∈ D '' X, cj D g a = cj D g b → χ (D.symm a) = χ (D.symm b) ∨ χ (D.symm a) = -χ (D.symm b) := by
    rintro _ ⟨a, ha', rfl⟩ _ ⟨b, hb', rfl⟩ e
    rw [cj_img, cj_img] at e
    have e1 := D.injective e
    rw [← c4 a ha', ← c4 b hb', u3 _ (c2 ha'), u3 _ (c2 hb')] at e1
    rw [D.symm_apply_apply, D.symm_apply_apply]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (u2.inj (sq_mem_ball (c2 ha')) (sq_mem_ball (c2 hb')) e1)
  have inj : ∀ a ∈ D '' X, ∀ b ∈ D '' X, χ (D.symm a) = χ (D.symm b) → a = b := by
    rintro _ ⟨a, ha', rfl⟩ _ ⟨b, hb', rfl⟩ e
    rw [D.symm_apply_apply, D.symm_apply_apply] at e
    rw [← c4 a ha', e, c4 b hb']
  filter_upwards [prod_mem_nhds hDX (prod_mem_nhds hDX hDX)] with p ⟨p1, p2, p3⟩ e1 e2
  rcases key _ p1 _ p2 e1 with a | a
  · exact .inl (inj _ p1 _ p2 a)
  rcases key _ p1 _ p3 e2 with b | b
  · exact .inr (.inl (inj _ p1 _ p3 b))
  · exact .inr (.inr (inj _ p2 _ p3 (neg_injective (a.symm.trans b))))

/-- **the conjugate of a quadratic-like map is quadratic-like**, with a bound for the modulus -/
theorem push_jql (hK : IsQCGeometric D κ) (h0 : D 0 = 0) (J : JQL g X Y) (hν : 0 < ν) (hM : ModGe X Y ν) (hd : DifferentiableOn ℂ (cj D g) (D '' X)) :
    QL (cj D g) (D '' X) (D '' Y) ∧ ∃ X' Y', JQL (cj D g) X' Y' ∧ Kf (cj D g) X' = D '' Kf g X ∧ ModGe X' Y' (ν / κ / 2) ∧ Y' ⊆ D '' Y := by
  obtain ⟨m, hm, hmod⟩ := hM
  have K1 : 1 ≤ κ := hK.1
  have K0 : 0 < κ := one_pos.trans_le K1
  have Q := J.ql
  obtain ⟨cX, -⟩ := Mx.jql_cont J
  have hXY := Q.subset
  have hcXY : closure X ⊆ Y := Q.2.2
  have hYb := Mx.jql_bdd J
  obtain ⟨⟨ψ, φ, u1, u2, u3⟩, -, -⟩ := id Q
  have hYo : IsOpen Y := HC.isOpen_unif u2
  have h0X := Q.zero_mem
  have hVb : Bornology.IsBounded (D '' Y) := (hYb.isCompact_closure.image D.continuous).isBounded.subset (image_mono subset_closure)
  have dV := disk_img D (Primitive.isDisk_unif u2 hYb)
  have dE := disk_img D (Primitive.isDisk_unif u1 (hYb.subset hXY))
  have hcl : closure (D '' X) = D '' closure X := (D.image_closure X).symm
  obtain ⟨a1, a2, a3⟩ := cj_two Q h0 hd
  have hgm : ∀ z ∈ X, g z ∈ Y := fun z hz => by rw [← Primitive.ql_image Q]; exact mem_image_of_mem _ hz
  have hQ' : QL (cj D g) (D '' X) (D '' Y) := by
    refine Primitive.ql_of_proper Fbr.base.riemann dE dV hVb (by rw [hcl]; exact cX.cpt.image D.continuous) (by rw [hcl]; exact image_mono hcXY) ⟨0, h0X, h0⟩ hd ?_ ?_ ?_ (div_ne_zero a3 two_ne_zero) (Ly.taylor2 a1 a2)
    · rw [image_image, ← Primitive.ql_image Q, image_image]; exact image_congr fun z _ => cj_img z
    · intro S hS hSc
      have b1 := Primitive.ql_proper Q (D ⁻¹' S) (fun z hz => by obtain ⟨w, hw, e⟩ := hS hz; rwa [← D.injective e]) (by rw [← D.image_symm]; exact hSc.image D.symm.continuous)
      convert b1.image D.continuous using 1
      ext z; constructor
      · rintro ⟨⟨w, hw, rfl⟩, h⟩; exact ⟨w, ⟨hw, by rw [mem_preimage, cj_img] at h; exact h⟩, rfl⟩
      · rintro ⟨w, ⟨hw, h⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, by rw [mem_preimage, cj_img]; exact h⟩
    · rintro _ ⟨z, hz, rfl⟩ h
      have h1 : D (g z) = D (g 0) := by rw [← cj_img, h, ← cj_img, h0]
      rw [Primitive.ql_crit Q z hz (D.injective h1), h0]
  -- the modulus: scale the image into the unit disk
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ D '' Y ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := hVb.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  set h : ℂ ≃ₜ ℂ := (Ly.mulH D (inv_ne_zero hRc)).symm with hh
  have h1 : ∀ u, h u = D.symm (R * u) := fun u => by rw [hh, Ly.mulH_symm, div_inv_eq_mul, mul_comm]
  have hqc : IsQCGeometric h κ := by
    refine symm_geometric ?_
    have := isQCGeometric_affine_comp (d := 0) hK (inv_ne_zero hRc)
    convert this using 1
    funext z; rw [Ly.mulH_apply, comp_apply, affineMap_apply, add_zero]
  have im : ∀ S : Set ℂ, (fun u : ℂ => (R : ℂ) * u) '' (h ⁻¹' S) = D '' S := fun S => by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩; rw [mem_preimage, h1] at hu; exact ⟨_, hu, D.apply_symm_apply _⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(R : ℂ)⁻¹ * D z, ?_, mul_inv_cancel_left₀ hRc _⟩
      rw [mem_preimage, h1, mul_inv_cancel_left₀ hRc, D.symm_apply_apply]; exact hz
  have hb : h ⁻¹' Y ⊆ ball 0 1 := fun u hu => by
    have h2 := hR (im Y ▸ mem_image_of_mem _ hu)
    rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hR0.le] at h2
    rw [mem_ball_zero_iff]; exact lt_of_mul_lt_mul_left (by simpa using h2) hR0.le
  obtain ⟨m', P, m1, F⟩ := Mx.fil_of ⟨φ, _, u2⟩ hYb hcXY cX.cpt cX.conn cX.full cX.ntr hν ((Funnel.modGE_of_isMod hYo hYb hcXY cX.cpt cX.conn hmod).mono hm)
  obtain ⟨P', H', A', b1⟩ := Wd.ac_push K1 (Wd.qc_of_geo hqc) (Φ := fun u => (R : ℂ) * u) (by fun_prop) (fun a _ b _ e => mul_left_cancel₀ hRc e) cX hYo hcXY F.ac hb
  rw [im, im] at A'
  have cB : Cont (D '' closure X) := by
    refine ⟨cX.cpt.image D.continuous, cX.conn.image _ D.continuous.continuousOn, ?_, cX.ntr.image D.injective⟩
    rw [← image_compl_eq D.bijective]; exact cX.full.image _ D.continuous.continuousOn
  have hBV : D '' closure X ⊆ D '' Y := image_mono hcXY
  obtain ⟨ψ', w1⟩ := Primitive.unif_of_isDisk Fbr.base.riemann dV hVb ⟨0, hXY h0X, h0⟩
  obtain ⟨H₂, P₂, F₂⟩ := Fl.filled_self dV.1 dV.2.1 hVb (MLC.Pt.hull_of_unif w1 hVb) hBV cB.cpt cB.conn cB.full cB.ntr
  have ho : IsOpen (D '' closure X ∪ (D '' Y \ D '' closure X)) := by rw [union_sdiff_cancel hBV]; exact dV.1
  have h4 : H' ≤ H₂ := MLC.Pt.ac_mono cB A' F₂.ac Subset.rfl disjoint_sdiff_right disjoint_sdiff_right ho ho
  have h5 : ν / κ ≤ H₂ := by
    have p1 := F.ac.h_pos
    have p2 := A'.h_pos
    have h6 : m' ≤ κ * H' := by rw [mul_one_div, div_le_div_iff₀ p2 p1] at b1; linarith
    rw [div_le_iff₀ K0]; nlinarith
  have hM : Funnel.ModGE (D '' Y) (closure (D '' X)) (ν / κ) := by rw [hcl]; exact (Funnel.modGE_of_isMod dV.1 hVb hBV cB.cpt cB.conn F₂.isMod).mono h5
  obtain ⟨X', Y', c1, c2, c3, c4⟩ := Mx.jql_mod hQ' hVb (by positivity) hM
  exact ⟨hQ', X', Y', c1, by rw [c2, cj_kf], c3, c4⟩

/-- **the class is that of the map**, if the homeomorphism is conformal on the filled set -/
theorem push_cls {x : M} (hK : IsQCGeometric D κ) (h0 : D 0 = 0) (hQ : QL g X Y) (hc : Cls x g X) (hf : ∀ᵐ z, z ∈ Kf g X → DifferentiableAt ℂ D z) (hQ' : QL (cj D g) (D '' X) (D '' Y)) : Cls x (cj D g) (D '' X) := by
  obtain ⟨H, O, L⟩ := Ly.glob hQ hc
  obtain ⟨L₀, hL₀⟩ := L.qc
  have hkf := cj_kf (D := D) (g := g) (X := X)
  have hq' := symm_geometric hK
  have L' : Ly.Gl (cj D g) (D '' X) x (D.symm.trans H) (D '' O) := by
    refine ⟨⟨_, hL₀.comp hq'⟩, D.isOpenMap _ L.openO, by rw [hkf]; exact image_mono L.sub, image_mono L.le, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [cj_img, Homeomorph.trans_apply, Homeomorph.trans_apply, D.symm_apply_apply, D.symm_apply_apply, L.dyn z hz]
    · rw [hkf, ← L.img, image_image]; exact image_congr fun z _ => by simp
    · rw [Homeomorph.trans_apply, D.symm_apply_eq.2 h0.symm, L.zero]
    · filter_upwards [TnE.ae_symm hK hf, TnE.ae_symm hK L.hol, TnE.ae_symm hK (TnE.ae_det hK)] with w w1 w2 w3 hw
      rw [hkf] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [D.symm_apply_apply] at w1 w2 w3
      have h1 : HasDerivAt D.symm (deriv D z)⁻¹ (D z) := by
        refine HasDerivAt.of_local_left_inverse D.symm.continuous.continuousAt ?_ (Ly.deriv_ne (w1 hz) w3.2) (.of_forall D.apply_symm_apply)
        rw [D.symm_apply_apply]; exact (w1 hz).hasDerivAt
      refine DifferentiableAt.comp (g := H) (f := D.symm) (D z) ?_ h1.differentiableAt
      rw [D.symm_apply_apply]; exact w2 hz
  refine ⟨?_, ?_, L'.hyb hQ'⟩
  · rw [hkf]; exact ⟨0, hc.1, h0⟩
  · rw [hkf]; exact hc.2.1.image _ D.continuous.continuousOn
end

/-! ## 2. Attraction, with the normalization `nm` -/

/-- `F` is holomorphic on `O`, `η`-near `g`, normalized, and has a quadratic-like restriction of class `x` with filled set in the `η`-neighborhood of `K` -/
structure Near (O K : Set ℂ) (g : ℂ → ℂ) (η : ℝ) (x : M) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F O
  near : ∀ z ∈ O, ‖F z - g z‖ ≤ η
  nrm : Nrm F
  cls : ∃ S V, QL F S V ∧ Cls x F S ∧ Kf F S ⊆ thickening η K

lemma Near.kf {O K : Set ℂ} {g F : ℂ → ℂ} {η : ℝ} {x : M} (H : Near O K g η x F) {W V : Set ℂ} (hQ : QL F W V) (hW : thickening η K ⊆ W) : Cls x F W := by
  obtain ⟨S, V', h1, h2, h3⟩ := H.cls
  have h4 := kf_same hQ h1 h2.1 (h3.trans hW)
  exact h2.transfer h4 h1.isOpen Kf_subset fun _ _ => rfl

/-- normalized iterates agree where the maps agree along the orbits -/
lemma nm_congr {g g' : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hg : DifferentiableOn ℂ g W) (he : EqOn g g' W) {q : ℕ} (h0 : 0 ∈ Wn g W q) {z : ℂ} (hz : z / cf g^[q] ∈ Wn g W q) : cf g'^[q] = cf g^[q] ∧ nm g'^[q] z = nm g^[q] z := by
  have h1 : cf g'^[q] = cf g^[q] := cf_congr (by
    filter_upwards [(wn_open hW hg q).mem_nhds h0] with w hw using iter_eqOn he q fun j hj => hw j hj)
  exact ⟨h1, by rw [nm, nm, h1, iter_eqOn he q fun j hj => hz j hj]⟩

variable {b N : ℕ} {B δ θ ρ : ℝ}

/-- the normalized iterates of a map with a multiple in a box -/
lemma nm_box (hδ : 0 < δ) (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) {a : ℂ} (ha : a ≠ 0) {h : ℂ → ℂ} (he : EqOn (sc a h) (G s) (src s)) {q : ℕ} (hq : 1 ≤ q) (hA : ar q (G s) ≠ 0) :
    cf h^[q] ≠ 0 ∧ ∀ z, (∀ i < q, (G s)^[i] ((ar q (G s))⁻¹ * z) ∈ src s) → ren q (G s) z = nm h^[q] z ∧ ∀ i ≤ q, h^[i] (z / cf h^[q]) = a * (G s)^[i] ((ar q (G s))⁻¹ * z) := by
  have hso := isOpen_unif (unif_src hs)
  have hd := G_diff hs
  have e0 : ∀ w, (∀ i < q, (G s)^[i] w ∈ src s) → ∀ i ≤ q, (G s)^[i] w = a⁻¹ * h^[i] (a * w) := fun w hw i hi => by
    rw [← sc_iterate ha]; exact (iter_eqOn he.symm i fun j hj => hw j (hj.trans_le hi)).symm
  have h1 : ar q (G s) = a * cf h^[q] := by
    have e1 : cf (G s)^[q] = a * cf h^[q] := by
      rw [← cf_sc ha]
      refine cf_congr ?_
      filter_upwards [(wn_open hso hd q).mem_nhds (fun i _ => h0 i)] with w hw using e0 w hw q le_rfl
    have e2 : cf (ren q (G s)) = 1 := by
      refine cf_one ?_ (nrm_ren hδ hθ hs h0 hq hA)
      have h2 : AnalyticAt ℂ (G s)^[q] ((ar q (G s))⁻¹ * 0) := by rw [mul_zero]; exact an_iter hso hd q fun i _ => h0 i
      exact analyticAt_const.mul (h2.comp (f := fun z => (ar q (G s))⁻¹ * z) (analyticAt_const.mul analyticAt_id))
    rw [ren, cf_sc (inv_ne_zero hA), e1, inv_mul_eq_one₀ hA] at e2
    exact e2
  have hc : cf h^[q] ≠ 0 := fun h2 => hA (by rw [h1, h2, mul_zero])
  refine ⟨hc, fun z hz => ?_⟩
  have e3 : a * ((ar q (G s))⁻¹ * z) = z / cf h^[q] := by rw [h1]; field_simp
  have e4 : ∀ i ≤ q, h^[i] (z / cf h^[q]) = a * (G s)^[i] ((ar q (G s))⁻¹ * z) := fun i hi => by
    rw [e0 _ hz i hi, e3, mul_inv_cancel_left₀ ha]
  refine ⟨?_, e4⟩
  rw [ren, sc, inv_inv, nm, e4 q le_rfl, h1]; ring

/-- **attraction to the towers** for maps with a bound for the modulus; the level `n` is `Near` the map of the tower -/
theorem attr_nm (K : Tc b B δ θ N ρ) (hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y) {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) : ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g X → (𝕋).Itin x l →
    (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁, cf g^[lp l n] ≠ 0 ∧ ∀ ω, Bd b ω → (∀ j : ℕ, ω (j - n) = l j) → ∀ s y, Tow b B δ θ ω s y →
      (∃ d, (𝕋).Itin d (fun j => l (n + 1 + j)) ∧ Near (thickening ρ (Kf (G (s 0)) (src (s 0)))) (Kf (G (s 0)) (src (s 0))) (G (s 0)) ε d (nm g^[lp l n])) ∧
      ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))), (∀ i < lp l n, g^[i] (z / cf g^[lp l n]) ∈ X) ∧ ‖nm g^[lp l n] z - G (s 0) z‖ ≤ ε := by
  obtain ⟨B₁, δ₁, θ₁, hδ₁, hθ₁, hbox⟩ := box_of hμ
  obtain ⟨n₁, H⟩ := tow_attr K hex hδ₁ hθ₁ hε (B := B₁)
  refine ⟨n₁, fun g X Y hQ hM x l hcl hl hb n hn => ?_⟩
  obtain ⟨a, ha, hN⟩ := exists_nrm hQ
  obtain ⟨m, hm, hm'⟩ := modGe_pre ha hM
  have hca := hcl.sc ha
  obtain ⟨t, ht, t1, -, t3, t4⟩ := hbox _ _ _ m (hQ.sc ha) hN hm' hm hca.1
  have hct : Cls x (G t) (src t) := hca.transfer t4 (isOpen_unif (unif_src ht)) (by rw [← t4]; exact Kf_subset) t3.symm
  obtain ⟨hA, H⟩ := H t ht x l hct hl hb n hn
  obtain ⟨c1, c2⟩ := nm_box hδ₁ hθ₁ ht hct.1 ha t3.symm (lp_pos _ _) hA
  refine ⟨c1, fun ω hω hωl s y T => ?_⟩
  obtain ⟨⟨S, V, d, s1, s2, s3, s4, s5⟩, o⟩ := H ω hω hωl s y T
  have key : ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))), (∀ i < lp l n, g^[i] (z / cf g^[lp l n]) ∈ X) ∧ ‖nm g^[lp l n] z - G (s 0) z‖ ≤ ε := fun z hz => by
    obtain ⟨o1, o2⟩ := o z hz
    obtain ⟨c3, c4⟩ := c2 z o1
    exact ⟨fun i hi => by rw [c4 i hi.le]; exact t1 (o1 i hi), by rwa [← c3]⟩
  have hsub := thickening_subset_cthickening ρ (Kf (G (s 0)) (src (s 0)))
  have e : EqOn (ren (lp l n) (G t)) (nm g^[lp l n]) S := fun z hz => (c2 z (s5 z hz)).1
  refine ⟨⟨d, s3, ⟨fun z hz => ?_, fun z hz => (key z (hsub hz)).2, ?_, S, V, s1.congr e, s2.transfer (Kf_congr e).symm s1.isOpen Kf_subset e, by rw [← Kf_congr e]; exact s4⟩⟩, key⟩
  · have h1 := (an_iter hQ.isOpen hQ.diff (lp l n) (key z (hsub hz)).1).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w => g^[lp l n] (w / cf g^[lp l n])) z := DifferentiableAt.comp (g := g^[lp l n]) (f := fun w => w / cf g^[lp l n]) z h1 (by fun_prop)
    exact (h2.const_mul _).differentiableWithinAt
  · refine Ar.Nrm.congr (nrm_ren hδ₁ hθ₁ ht hct.1 (lp_pos _ _) hA) ?_
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ Wn (G t) (src t) (lp l n) := (wn_open (isOpen_unif (unif_src ht)) (G_diff ht) _).mem_nhds fun i _ => hct.1 i
    have h2 : Tendsto (fun z : ℂ => (ar (lp l n) (G t))⁻¹ * z) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul (ar (lp l n) (G t))⁻¹).tendsto (0 : ℂ)
    filter_upwards [h2.eventually h1] with z hz using (c2 z hz).1

/-! ## 3. Principal solutions near the identity -/

lemma exists_zero : ∃ b : BeltramiCoeff, ∀ z, b.μ z = 0 := ⟨⟨fun _ => 0, measurable_const, by
  rw [show (fun _ : ℂ => (0 : ℂ)) = 0 from rfl, eLpNormEssSup_zero]; exact one_pos⟩, fun _ => rfl⟩

/-- principal solutions with small coefficient are near the identity -/
theorem princ_small (R : ℝ) {τ : ℝ} (hτ : 0 < τ) : ∃ κ > 0, ∀ (b : BeltramiCoeff) (φ : ℂ → ℂ), IsPrincipalSolution b φ → (∀ z, R < ‖z‖ → b.μ z = 0) → (∀ z, ‖b.μ z‖ ≤ κ) → ∀ z, ‖φ z - z‖ < τ := by
  by_contra! hcon
  choose bs φ h1 h2 h3 z hz using fun n : ℕ => hcon (1 / ((n : ℝ) + 2)) (by positivity)
  obtain ⟨b₀, hb₀⟩ := exists_zero
  obtain ⟨F, hF⟩ := exists_isPrincipalSolution b₀ (R := R) fun z _ => hb₀ z
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 2) ≤ 1 / 2 := fun n => by
    apply one_div_le_one_div_of_le two_pos; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have hl : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
    exact this.inv_tendsto_atTop.congr fun n => (one_div _).symm
  have h4 := isPrincipalSolution_tendstoUniformly_of_ae_tendsto (bs := bs) (b := b₀) (k := 1 / 2) (R := R) (by norm_num) (by norm_num) (fun n => (normInf_le (by norm_num) fun z => (h3 n z).trans (hle n)).1)
    (normInf_le (by norm_num) fun z => by rw [hb₀, norm_zero]; norm_num).1 h2 (fun z _ => hb₀ z) (.of_forall fun z => by rw [hb₀]; exact squeeze_zero_norm (fun n => h3 n z) hl) h1 hF
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 h4 τ hτ).exists
  have h5 := hn (z n)
  rw [Rd.princ_zero hb₀ hF, dist_comm, dist_eq_norm] at h5
  exact absurd h5 (not_lt.2 (hz n))

/-! ## 4. The contraction near one tower -/

/-- **the contraction**: for maps of one class near the tower, `n` renormalizations reduce the distance by any given factor, for all large `n` -/
theorem loc (K : Tc b B δ θ N ρ) (hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y) {s₀ : Co} (hs₀ : s₀ ∈ Box B δ θ) {y₀ : M} (hy₀ : Cls y₀ (G s₀) (src s₀)) {O : Set ℂ} (hO : IsOpen O) (hKO : Kf (G s₀) (src s₀) ⊆ O) (hOs : O ⊆ src s₀) :
    ∃ η > 0, ∀ ε > 0, ∃ n₁ : ℕ, ∀ (F F' : ℂ → ℂ) (x : M) (l : ℕ → (𝕋).P), Near O (Kf (G s₀) (src s₀)) (G s₀) η x F → Near O (Kf (G s₀) (src s₀)) (G s₀) η x F' → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) →
      ∀ Δ > 0, (∀ z ∈ O, ‖F z - F' z‖ ≤ Δ) → ∀ n ≥ n₁, ∀ ω, Bd b ω → (∀ j : ℕ, ω (j - n) = l j) → ∀ s y, Tow b B δ θ ω s y → ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))), ‖nm F^[lp l n] z - nm F'^[lp l n] z‖ ≤ ε * Δ := by
  have hδ := K.hδ
  have hθ := K.hθ
  set K₀ := Kf (G s₀) (src s₀) with hK₀
  have hQ₀ := ql_G hθ hs₀
  have hKc : IsCompact K₀ := hQ₀.isCompact_Kf
  have thk : ∀ {W : Set ℂ}, IsOpen W → K₀ ⊆ W → ∃ η > 0, thickening η K₀ ⊆ W := fun hW h => hKc.exists_thickening_subset_open hW h
  -- the slice, the conjugacies between close maps, the restrictions
  obtain ⟨U, Q, h₀, ψ, φ, R₀, S, -, b1, b2, b3⟩ := exists_slice hQ₀ (nrm_G hδ hs₀) hy₀ hO hKO
  obtain ⟨W₀, R, C, d₀, w1, w2, w3, hd₀, hcl⟩ := Dh.lyClose y₀ U Q h₀ S
  obtain ⟨T, -, -, hG⟩ := Lg.good_near S
  obtain ⟨d₁, hd₁, hG⟩ := Metric.eventually_nhds_iff_ball.1 hG
  have hUo : IsOpen U := by obtain ⟨V, hV⟩ := S.src; exact hV.isOpen
  have hUO : closure U ⊆ O := b1.trans inter_subset_left
  have hbd : Bornology.IsBounded U := by obtain ⟨V, hV⟩ := S.src; exact hV.2.1.isBounded.subset subset_closure
  have hQo : IsOpen Q := isOpen_unif S.ql.1.choose_spec.choose_spec.2.1
  have hQU : Q ⊆ U := subset_closure.trans S.subQ
  have hK₁ : Kf (fn h₀) (cs (fn h₀) U Q) = K₀ := by
    have h1 : cs (fn h₀) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
    have h2 : EqOn (fn h₀) (G s₀) (cs (fn h₀) U Q) := fun z hz => b3 z (subset_closure (h1 hz))
    rw [Kf_congr h2]
    exact (McM.mcm511 _ _ _ _ _ hQ₀ (S.ql.congr h2) (h1.trans (subset_closure.trans (hUO.trans hOs))))
  rw [hK₁] at w2
  obtain ⟨r, hr⟩ := stay_small hQ₀ w1 w2
  obtain ⟨ε₁, hε₁, r₁, μ₁, -, hR₁⟩ := near_rs (B := B) hδ hθ r
  obtain ⟨ε₂, hε₂, r₂, μ, hμ, hR₂⟩ := near_rs (B := B) hδ hθ r₁
  have hSt : ∀ n, IsOpen (Stay (G s₀) (src s₀) n) := fun n => (stay_dom hQ₀ hy₀.1 n).1
  obtain ⟨τ, hτ, hτ'⟩ := Metric.isOpen_iff.1 (hSt r₁) 0 (kf_stay r₁ hy₀.1)
  obtain ⟨κ₁, hκ₁, hsm⟩ := princ_small R hτ
  obtain ⟨η₁, hη₁, hη₁'⟩ := thk (hQo.inter (hSt r₂)) (subset_inter b2 (kf_stay r₂))
  obtain ⟨η₂, hη₂, hη₂'⟩ := thk (hSt r₁) (kf_stay r₁)
  set C₁ := max C 1 with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set η := min (min (min d₀ d₁) (min ε₁ ε₂)) (min (min η₁ η₂) (min (1 / (8 * C₁)) (κ₁ / (4 * C₁)))) / 2 with hη
  have hη0 : 0 < η := by positivity
  have l0 : η < min (min (min d₀ d₁) (min ε₁ ε₂)) (min (min η₁ η₂) (min (1 / (8 * C₁)) (κ₁ / (4 * C₁)))) := half_lt_self (by positivity)
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, ⟨l5, l6⟩, l7, l8⟩ : ((η < d₀ ∧ η < d₁) ∧ η < ε₁ ∧ η < ε₂) ∧ (η < η₁ ∧ η < η₂) ∧ η < 1 / (8 * C₁) ∧ η < κ₁ / (4 * C₁) := by simpa only [lt_min_iff] using l0
  refine ⟨η, hη0, fun ε hε => ?_⟩
  obtain ⟨n₁, hn₁⟩ := attr_nm K hex (μ := μ / 3 / 2) (by positivity) (ε := ε / (4 * C₁)) (by positivity)
  refine ⟨n₁, fun F F' x l hF hF' hl hb Δ₀ hΔ₀ hFF n hn ω hω hωl s y Tw z hz => ?_⟩
  -- the distance may be taken `≤ 2 η`
  set Δ := min Δ₀ (2 * η) with hΔd
  have hΔ : 0 < Δ := lt_min hΔ₀ (by positivity)
  have hΔ' : ∀ z ∈ O, ‖F z - F' z‖ ≤ Δ := fun z hz => le_min (hFF z hz) (by
    have h1 := hF.near z hz
    have h2 := hF'.near z hz
    calc ‖F z - F' z‖ = ‖(F z - G s₀ z) - (F' z - G s₀ z)‖ := by congr 1; ring
      _ ≤ 2 * η := (norm_sub_le _ _).trans (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_le_left Δ₀ (2 * η)) hε.le)
  -- the points of the slice
  have pt : ∀ F, Near O K₀ (G s₀) η x F → ∃ h ∈ ball h₀ (min d₀ d₁), (∀ z ∈ closure U, fn h z = F z) ∧ Cls x (fn h) (cs (fn h) U Q) ∧ Nr r ε₁ s₀ F ∧ Nr r₁ ε₂ s₀ F := fun F hF => by
    obtain ⟨h, hh⟩ := exists_tan (U := U) (F := fun z => F z - z ^ 2) hbd (DifferentiableOn.diffContOnCl fun z hz => ((hF.diff.differentiableAt (hO.mem_nhds (hUO hz))).sub (by fun_prop)).differentiableWithinAt)
      (hF.nrm.congr_left fun z => by ring)
    have e1 : ∀ z ∈ closure U, fn h z = F z := fun z hz => by rw [fn_of h hz, hh ⟨z, hz⟩]; ring
    have e2 : ‖h - h₀‖ ≤ η := tan_dist_le hη0.le fun z hz => by rw [e1 z hz, b3 z hz]; exact hF.near z (hUO hz)
    have e3 : h ∈ ball h₀ (min d₀ d₁) := mem_ball_iff_norm.2 (e2.trans_lt (lt_min l1 l2))
    have q1 := (hG h (ball_subset_ball (min_le_right _ _) e3)).ql
    have hcU : cs (fn h) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
    have e4 : EqOn (fn h) F (cs (fn h) U Q) := fun z hz => e1 z (subset_closure (hcU hz))
    obtain ⟨S', V', a1, a2, a3⟩ := hF.cls
    have a4 : Kf F S' ⊆ Q := a3.trans ((thickening_mono l5.le _).trans (hη₁'.trans inter_subset_left))
    have a5 : Kf F S' ⊆ cs (fn h) U Q := a2.2.1.isPreconnected.subset_connectedComponentIn a2.1 fun z hz => ⟨hQU (a4 hz), by rw [e1 z (subset_closure (hQU (a4 hz)))]; exact a4 (Kf_maps hz)⟩
    have a6 := kf_same (q1.congr e4) a1 a2.1 a5
    have a7 : Cls x (fn h) (cs (fn h) U Q) := a2.transfer (by rw [Kf_congr e4]; exact a6) q1.isOpen a5 e4.symm
    have hrO : Stay (G s₀) (src s₀) r ⊆ O := (hr r le_rfl).trans (w3.trans (subset_closure.trans hUO))
    have n1 : Nr r ε₁ s₀ F := ⟨hF.diff.mono hrO, fun z hz => (hF.near z (hrO hz)).trans l3.le⟩
    refine ⟨h, e3, e1, a7, n1, ?_⟩
    obtain ⟨U₁, V₁, -, c2, c3, -⟩ := hR₁ s₀ hs₀ y₀ hy₀ F n1 hF.nrm
    have hrO' : Stay (G s₀) (src s₀) r₁ ⊆ O := c2.trans (c3.trans hrO)
    exact ⟨hF.diff.mono hrO', fun z hz => (hF.near z (hrO' hz)).trans l4.le⟩
  obtain ⟨h, p1, p2, p3, p4, p5⟩ := pt F hF
  obtain ⟨h', p1', p2', p3', p4', -⟩ := pt F' hF'
  have hhh : ‖h' - h‖ ≤ Δ := tan_dist_le hΔ.le fun z hz => by rw [p2' z hz, p2 z hz, norm_sub_rev]; exact hΔ' z (hUO hz)
  obtain ⟨bc, φ₁, c1, c2, c3, c4, c5, c6⟩ := hcl h (ball_subset_ball (min_le_left _ _) p1) h' (ball_subset_ball (min_le_left _ _) p1') x p3 p3'
  -- the coefficient is at most `κ`
  set κ := C₁ * Δ with hκ
  have hκ0 : 0 < κ := by positivity
  have hκη : κ ≤ C₁ * (2 * η) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁0.le
  have hκ2 : κ < 1 / 2 := by
    have h1 : C₁ * η < 1 / 8 := by rw [lt_div_iff₀ (by positivity)] at l7; linarith
    linarith
  have hκκ : κ ≤ κ₁ := by
    have h1 : 4 * (C₁ * η) < κ₁ := by rw [lt_div_iff₀ (by positivity)] at l8; linarith
    linarith [mul_pos hC₁0 hη0]
  have hbκ : ∀ z, ‖bc.μ z‖ ≤ κ := fun z => (c2 z).trans (by
    have h1 : C * ‖h' - h‖ ≤ C₁ * ‖h' - h‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left hhh hC₁0.le))
  -- the restrictions of `F` and `F'`
  obtain ⟨U₁, V₁, g1, g2, g3, -, -⟩ := hR₁ s₀ hs₀ y₀ hy₀ F p4 hF.nrm
  obtain ⟨U₁', V₁', g1', g2', -, -, -⟩ := hR₁ s₀ hs₀ y₀ hy₀ F' p4' hF'.nrm
  obtain ⟨U₂, V₂, i1, i2, i3, i4, X, Y, i5, i6, i7, i8⟩ := hR₂ s₀ hs₀ y₀ hy₀ F p5 hF.nrm
  have hU₁W : U₁ ⊆ W₀ := g3.trans (hr r le_rfl)
  have hU₁U : ∀ z ∈ U₁, z ∈ closure U := fun z hz => subset_closure (w3 (hU₁W hz))
  have hYU : Y ⊆ U₁ := i8.trans (i4.trans g2)
  have hXU : X ⊆ U₁ := i5.ql.subset.trans hYU
  have clU : Cls x F U₂ := hF.kf i1 ((thickening_mono l5.le _).trans (hη₁'.trans (inter_subset_right.trans i2)))
  have clX : Cls x F X := by unfold Cls at clU ⊢; rwa [i6]
  have clU₁ : Cls x F U₁ := hF.kf g1 ((thickening_mono l6.le _).trans (hη₂'.trans g2))
  have hcs : EqOn (fn h) F (cs (fn h) U Q) := fun z hz => p2 z (subset_closure (cs_subset _ _ _ hz).1)
  have hKX : ∀ z ∈ Kf F X, bc.μ z = 0 := fun z hz => c5 z (by
    -- both are the filled set of `F`
    have q1 := (hG h (ball_subset_ball (min_le_right _ _) p1)).ql
    obtain ⟨S', V', a1, a2, a3⟩ := hF.cls
    have a4 : Kf F S' ⊆ Q := a3.trans ((thickening_mono l5.le _).trans (hη₁'.trans inter_subset_left))
    have a5 : Kf F S' ⊆ cs (fn h) U Q := a2.2.1.isPreconnected.subset_connectedComponentIn a2.1 fun z hz => ⟨hQU (a4 hz), by rw [p2 z (subset_closure (hQU (a4 hz)))]; exact a4 (Kf_maps hz)⟩
    rw [Kf_congr hcs, kf_same (q1.congr hcs) a1 a2.1 a5, ← kf_same i1 a1 a2.1 (a3.trans ((thickening_mono l5.le _).trans (hη₁'.trans (inter_subset_right.trans i2)))), ← i6]; exact hz)
  -- the homeomorphism
  set E := ph c1 with hE
  have hEφ : ∀ z, E z = φ₁ z := fun z => rfl
  have cjF : ∀ z ∈ U₁, E z ∈ closure U ∧ E (F z) = F' (E z) := fun z hz => by
    obtain ⟨a1, a2⟩ := c6 z (hU₁W hz)
    rw [p2 z (hU₁U z hz)] at a2
    exact ⟨subset_closure a1, by rw [hEφ, hEφ, a2, p2' _ (subset_closure a1)]⟩
  have hE0 : E 0 = 0 := by
    have h1 : E 0 ∈ U₁' := g2' (hτ' (by have := hsm bc φ₁ c1 c3 (fun z => (hbκ z).trans hκκ) 0; rwa [sub_zero, ← mem_ball_zero_iff] at this))
    by_contra hne
    obtain ⟨W, v1, v2, v3, v4⟩ := inj_near g1'.isOpen g1'.diff h1 (Ly.ql_deriv g1' h1 hne)
    obtain ⟨⟨ψ₁, φ₂, u1, u2, u3⟩, -, -⟩ := id g1
    have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have t1 : Tendsto (fun t => E (ψ₁ t)) (𝓝 0) (𝓝 (E 0)) := by
      have := (u1.diff.differentiableAt (isOpen_ball.mem_nhds b0)).continuousAt.tendsto
      rw [u1.zero] at this; exact (E.continuous.tendsto 0).comp this
    have t2 : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℂ)).tendsto 0
    have t3 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds (t1.eventually (v1.mem_nhds v2)), nhdsWithin_le_nhds ((t1.comp t2).eventually (v1.mem_nhds v2)), nhdsWithin_le_nhds (isOpen_ball.mem_nhds b0), self_mem_nhdsWithin] with t a1 a2 a3 (a4 : t ≠ 0)
      have a3' : -t ∈ ball (0 : ℂ) 1 := by simpa using a3
      have m : ∀ t ∈ ball (0 : ℂ) 1, ψ₁ t ∈ U₁ := fun t ht => u1.image ▸ mem_image_of_mem ψ₁ ht
      have a2' : E (ψ₁ (-t)) ∈ W := a2
      have h3 := v4 a1 a2' (by rw [← (cjF _ (m t a3)).2, ← (cjF _ (m _ a3')).2, u3 t a3, u3 _ a3', neg_sq])
      exact a4 (self_eq_neg.1 (u1.inj a3 a3' (E.injective h3)))
    exact t3.exists.elim fun _ h => h
  -- the path
  have hinv : ∀ᵐ z, z ∈ U₁ → bc.μ (F z) * conj (deriv F z) = bc.μ z * deriv F z := by
    filter_upwards [c4] with z a1 hz
    have a2 : fn h =ᶠ[𝓝 z] F := by filter_upwards [hUo.mem_nhds (w3 (hU₁W hz))] with u hu using p2 u (subset_closure hu)
    have := a1 (hU₁W hz)
    rwa [a2.deriv_eq, a2.eq_of_nhds] at this
  obtain ⟨k, P, hk1⟩ := exists_pth (K := Kf F X) c1 hE0 c3 hκ0 hκ2 hbκ hKX g1.isOpen g1.diff (fun z hz hz0 => Ly.ql_deriv g1 hz hz0) hinv
  set rr := 1 / (2 * κ) with hrr
  have hrr1 : 1 < rr := by rw [hrr, lt_div_iff₀ (by positivity)]; linarith
  set q := lp l n with hq
  have h0O : (0 : ℂ) ∈ Wn F U₁ q := fun i _ => clU₁.1 i
  -- the renormalizations of the maps of the path
  have key : ∀ t ∈ ball (0 : ℂ) rr, cf (cj (k t) F^[q]) ≠ 0 ∧ (k t).symm (z / cf (cj (k t) F^[q])) ∈ Wn F U₁ q ∧ ‖nm (cj (k t) F^[q]) z - G (s 0) z‖ ≤ ε / (4 * C₁) := fun t ht => by
    obtain ⟨a1, X', Y', a2, a3, a4, a5⟩ := push_jql (P.qc t ht) (P.zero t ht) i5 hμ i7 ((P.an t ht).mono (image_mono hXU))
    have a6 := push_cls (P.qc t ht) (P.zero t ht) i5.ql clX (P.conf t ht) a1
    have a7 : Cls x (cj (k t) F) X' := by unfold Cls at a6 ⊢; rwa [a3, ← cj_kf]
    obtain ⟨a8, a9⟩ := hn₁ _ X' Y' a2.ql a4 x l a7 hl hb n hn
    obtain ⟨a10, a11⟩ := (a9 ω hω hωl s y Tw).2 z hz
    simp only [cj_iter] at a8 a10 a11
    refine ⟨a8, fun i hi => ?_, a11⟩
    obtain ⟨u, hu, e⟩ := a5 (a2.ql.subset (a10 i hi))
    rw [cj] at e
    rw [← (k t).injective e]; exact hYU hu
  have m0 : (0 : ℂ) ∈ ball (0 : ℂ) rr := mem_ball_self (one_pos.trans hrr1)
  have m1 : (1 : ℂ) ∈ ball (0 : ℂ) rr := by rw [mem_ball_zero_iff, norm_one]; exact hrr1
  have e0 : cj (k 0) F^[q] = F^[q] := by rw [P.start]; rfl
  have fin := P.schwarz hrr1 h0O (z := z) (ε := 2 * (ε / (4 * C₁))) fun t ht => by
    obtain ⟨a1, a2, a3⟩ := key t ht
    obtain ⟨-, -, a4⟩ := key 0 m0
    rw [e0] at a4
    refine ⟨a1, a2, ?_⟩
    calc ‖nm (cj (k t) F^[q]) z - nm F^[q] z‖ = ‖(nm (cj (k t) F^[q]) z - G (s 0) z) - (nm F^[q] z - G (s 0) z)‖ := by congr 1; ring
      _ ≤ 2 * (ε / (4 * C₁)) := (norm_sub_le _ _).trans (by linarith)
  -- the end of the path is `F'`
  have e1 : nm F'^[q] z = nm (cj (k 1) F^[q]) z := by
    have hsub : EqOn (cj (k 1) F) F' (k 1 '' U₁) := by
      rintro _ ⟨u, hu, rfl⟩; rw [cj_img, hk1]; exact (cjF u hu).2
    have a1 : ∀ u, (k 1).symm u ∈ Wn F U₁ q → u ∈ Wn (cj (k 1) F) (k 1 '' U₁) q := fun u hu i hi => by
      rw [cj_iter]; exact mem_image_of_mem _ (hu i hi)
    have a2 := (nm_congr ((k 1).isOpenMap _ g1.isOpen) (P.an 1 m1) hsub (q := q) (z := z) (a1 0 (by rw [(k 1).symm_apply_eq.2 (P.zero 1 m1).symm]; exact h0O)) (a1 _ (by rw [cj_iter]; exact (key 1 m1).2.1))).2
    rwa [cj_iter] at a2
  rw [norm_sub_rev, e1]
  refine fin.trans (le_of_eq ?_)
  rw [hrr, hκ]; field_simp; norm_num; exact hΔd

end MLC.Ar

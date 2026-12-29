module

public import MLC.MxF
public import MLC.CkA

@[expose] public section

/-! # Primitive levels: the bounds of [Jas26a] at the constructed copies

* `prim_facts`: the facts that `Primitive.new8` and `PlanarPairs.lemma63K` take, for the constructed tuning data (the first part of the proof of `Bd.sizes₁`);
* `prim_pair`: at a primitive copy, `f_c` with the little Julia sets `f_c^j (Kn c n)` is a planar pair;
* `prim_height`: the annular covers of `D₈` without the cycle have heights `≥ ν`, `ν` absolute;
* `prim_ql`: a quadratic-like restriction with an absolute modulus. -/

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Mx
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize

local notation "𝕋" => Tn.TT Tn.dht

/-- the facts about the primitive copies of the constructed tuning data -/
theorem prim_facts : Height.Theorem31 ∧ (𝕋).Quarter ∧ SizeFacts 𝕋 ∧ Prim.SmallJuliaSets 𝕋 (Tn.KK 𝕋) ∧ TuningClass 𝕋 (Tn.KK 𝕋) ∧ CenterFacts 𝕋 Btt.Rb := by
  have G := Tn.good_of Tn.dht TnI.tuneRay
  have hAll := (Tn.sys Tn.dht).allCenters Tn.dht
  have hCop := G.copies
  have A'' := copyLit Tn.dht
  have S := G.sat
  have E : BaseFacts := Fbr.base
  have hPU := E.unif
  have hRM := E.riemann
  have hSch := E.schottky
  have G : SurfaceMin := ((((((SurfaceI.mk Sf.arcBound_all).full.full).full E.schoenflies).full E.schoenflies).full).full).full
  have M71 := McL.mcM71
  have C := McL.mcM94P McL.almost
  have hRL := RayL.raysLand E.flower
  have hO1 := RootMap.oneCycle E.flower
  have hC := juliaRays hRM
  have hRays := Btt.rays
  have hBoe := Btt.boe
  have hRY := Btt.hRY
  have hΦ := Btt.extMap
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E hΦ N'
  have P₁ := RootP.mil00bU.full RayL.janiszewski hRays hBoe hRY hRL hΦ Btt.dh
  have P₂ := P₁.full hRM RayL.janiszewski hRays hBoe hRY hRL
  have P₃ := P₂.full E.flower RayL.janiszewski hRays hBoe hRY hRL
  have P₄ := (P₃.full RayL.janiszewski hRays hBoe hRY hRL).full E.flower hRays hBoe hRY hRL
  have hU := Str.strUnique
  have L : Lit.LitRen 𝕋 := Ck.out.ren
  have H := Gehr.hybHol
  obtain ⟨hq, hT, F, hrot, P⟩ := base₁ A'' (Lit.renormAnyP L hU M71 A''.tuning) S hO1 H E.charts E.riemann hRays hBoe hRY hRL
  have : (𝕋).Quarter := ⟨hq⟩
  have hPar := PlaneRest.parabolicFact E.flower
  have hA : RecordWire.PortraitAngles Btt.Yb := Lit.portraitAngles hPar E.sat.unif' E.sat.gaussBonnet N N' hRays hRY
  have B₀ : RayRest Btt.Yb Btt.Phi := ⟨Slod.moving hSch, hBoe, Btt.dh, hA⟩
  have h31 : Height.Theorem31 := theorem31_min E G B₀ hC
  have hCe : CenterFacts 𝕋 Btt.Rb := BasinDisj.centerFacts E.schoenflies (KahnTree.basinJordan E.schoenflies E.riemann E.hyp) (MFacts.modelFacts' E.plane B₀ (hC.vertex E)) F P.small P.tuning P.star
  exact ⟨h31, this, F, P.small, P.tuning, hCe⟩

variable {n : ℕ} {t t' : ℝ} {r c : ℂ}

lemma conn_M' : IsPreconnected M := Btt.conn_M.isPreconnected

/-- **at a primitive copy, `f_c` with the little Julia sets is a planar pair** in the sense of [Jas26a, Section 6] -/
theorem prim_pair (P : Po n t t' r) (hs : ¬ SameOrb t t') (hc : c ∈ Co n t t' r) :
    Pseudo.PlanarPair c (Homeomorph.refl ℂ) n 1 0 fun j => (f c)^[j] '' Kn c n := by
  obtain ⟨-, hQ, F, S, hT, hC⟩ := prim_facts
  have E : BaseFacts := Fbr.base
  obtain ⟨w, i, rfl, h2, h3⟩ := Wr.word_of (Tn.sys Tn.dht) Tn.dht Ck.out.ren P
  rw [h2] at hc
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hc
  have hp : 2 ≤ HC.per 𝕋 w i := P.two_le
  obtain ⟨X, V, h4, h5, -, H⟩ := case_a (w := w) E.plane.disk E.plane.collapse E.plane.jordan E.plane.arc McL.mcM71 conn_M' F S hT Btt.rays hC (fun h => hs (h3.2 h)) hp y
  have e : Kn (HC.pt 𝕋 w i y) (HC.per 𝕋 w i) = Kf (f (HC.pt 𝕋 w i y))^[HC.per 𝕋 w i] X := Tn.kn_of (by omega) h4.ql h5.1 h5.2.1
  rw [← e] at H
  exact H

/-- **the annular covers of `D₈` without the little Julia sets have heights at least `ν`**, `ν` absolute -/
theorem prim_height : ∃ ν > 0, ∀ {n : ℕ} {t t' : ℝ} {r c : ℂ}, Po n t t' r → ¬ SameOrb t t' → c ∈ Co n t t' r → ∃ (h : ℕ → ℝ) (P χ J : ℕ → ℂ → ℂ) (m : ℕ → ℝ),
    Funnel.Funnels (f c) (f c ⁻¹' ball 0 8) (ball 0 8) n (fun j => (f c)^[j] '' Kn c n) h P ∧ Funnel.Pull Funnel.Rot (f c) (f c ⁻¹' ball 0 8) n h P 1 χ J m ∧ ∀ i < n, ν ≤ h i := by
  have E : BaseFacts := Fbr.base
  obtain ⟨ν, hν, H⟩ := PlanarPairs.lemma63K Funnel.qcFacts_rot prim_facts.1
  refine ⟨ν, hν, fun {n t t' r c} P hs hc => ?_⟩
  have h := prim_pair P hs hc
  obtain ⟨a, Q, χ, J, m, F1, F2⟩ := CoverFacts.coverConf E.unif E.riemann _ _ _ h P.two_le
  exact ⟨a, Q, χ, J, m, F1, F2, H c _ n 1 0 _ a Q χ J m ⟨h.c_lt, h.fix, h.dom, h.sub5, h.cycle.zero_mem, F1, F2, h.supp⟩ (PlanarPairs.markedPair_of_planarPair E.plane.collapse h P.two_le) P.two_le le_rfl (by norm_num)⟩

/-- **a quadratic-like restriction with absolute constants** ([Jas26a, Proposition 6.1]) -/
theorem prim_rec : ∃ m₀ > 0, ∃ b > 0, ∃ D > 0, ∀ {n : ℕ} {t t' : ℝ} {r c : ℂ}, Po n t t' r → ¬ SameOrb t t' → c ∈ Co n t t' r → ∃ V V', Funnel.Recovered c n (Kn c n) m₀ b D V V' := by
  have E : BaseFacts := Fbr.base
  obtain ⟨κ, h1, m₀, h2, b, h3, D, h4, h5⟩ := PlanarPairs.prop61 E.plane.textbook.qc E.plane.textbook.covers E.plane.collapse prim_facts.1
  refine ⟨m₀, h2, b, h3, D, h4, fun {n t t' r c} P hs hc => ?_⟩
  have := h5 c _ n 1 0 _ (prim_pair P hs hc) P.two_le le_rfl h1.le h3
  simpa using this

/-- `D₈` lies in `{G_c < 4}` -/
lemma gr_ball (hc : c ∈ M) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 8) : FinOrb.Gr c z < 4 := by
  have h1 : ‖c‖ ≤ 2 := by simpa using M_subset hc
  have h2 := FinOrb.Gr_le c z
  have h3 : ‖z‖ < 8 := by simpa using hz
  have h4 : FinOrb.Lp z ≤ Real.log 8 := by
    rw [FinOrb.Lp]; exact Real.log_le_log (by positivity) (max_le (by norm_num) h3.le)
  have h5 : Real.log (1 + ‖c‖) ≤ Real.log 3 := Real.log_le_log (by positivity) (by linarith)
  have h6 : Real.log 8 + Real.log 3 < 4 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    calc (8 * 3 : ℝ) < 2.7 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := by gcongr; linarith
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  linarith

/-- **the starting value**: the width at a primitive level is at most `2 / ν` -/
theorem prim_width : ∃ W₀ : ℝ, ∀ {n : ℕ} {t t' : ℝ} {r c : ℂ}, Po n t t' r → ¬ SameOrb t t' → c ∈ Co n t t' r → c ∈ M → Blk c n n → ∀ w, MLC.PBw.WidthAt (MLC.PBw.Vg c) (PBw.Lit c n) (PBw.Bu c n) w → w ≤ W₀ := by
  obtain ⟨ν, hν, H⟩ := prim_height
  refine ⟨2 / ν, fun {n t t' r c} P hs hc hcM B w hw => ?_⟩
  obtain ⟨h, Q, χ, J, m, F, G, hh⟩ := H P hs hc
  have hn : 0 < n := by have := P.two_le; omega
  obtain ⟨g, R, A, rfl⟩ := hw
  have e0 : PBw.Bu c n = (f c)^[0] '' Kn c n := by rw [B.bu, bsh_self c hn]
  have eL : PBw.Lit c n = ⋃ j ∈ Iio n, (f c)^[j] '' Kn c n := by simp [PBw.Lit]
  obtain ⟨hm, a, hχ⟩ := G.qc 0 hn
  have hdeg : ((Funnel.deg 0 : ℕ) : ℝ) = 2 := by simp [Funnel.deg]
  have hm0 : m 0 = h 0 / 2 := by rw [← hm, hdeg]
  have hpos : 0 < m 0 := by rw [hm0]; exact half_pos (F.h_pos 0 hn)
  have hJ := G.hol 0 hn
  have C := F.collar 0 hn
  have key : m 0 ≤ g := by
    refine Wd.collar_le (R := fun z => Q 0 (J 0 z)) A (by rw [B.bu]; exact B.bsh_lit 0) hpos ((F.holo 0 hn).comp hJ.diff hJ.maps) (fun z hz => ?_) (fun z hz => ?_) (fun O hO hK => ?_) ?_ fun t ht => ?_
    · obtain ⟨h1, h2⟩ := F.maps 0 hn (hJ.maps z hz)
      refine ⟨?_, by rw [eL]; exact h2⟩
      -- `f^n` of the point is in `D₈`
      have hz' : z - a ∈ Funnel.S (h 0 / (Funnel.deg 0 : ℕ)) := by rw [hm]; simpa [Funnel.S] using hz
      have h3 := G.orbit 0 hn _ hz' (n - 1) (by omega)
      have e1 : χ 0 (z - a) = z := by rw [hχ]; simp
      rw [e1, mem_preimage, ← Function.iterate_succ_apply' (f c)] at h3
      have h4 := gr_ball hcM h3
      rw [FinOrb.Gr_iter, Nat.succ_eq_add_one] at h4
      have h5 : (4 : ℝ) ≤ 2 ^ (n - 1 + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact pow_le_pow_right₀ one_le_two (by have := P.two_le; omega)
      have h6 := FinOrb.Gr_nonneg c (Q 0 (J 0 z))
      show FinOrb.Gr c (Q 0 (J 0 z)) < 1
      nlinarith
    · show Q 0 (J 0 (z + 1)) = Q 0 (J 0 z)
      rw [hJ.period z hz, F.period 0 hn _ (hJ.maps z hz)]
    · rw [e0] at hK
      obtain ⟨ε, hε, h1⟩ := C.low O hO hK
      obtain ⟨d, hd, h2⟩ := hJ.lower (min (ε / 2) (h 0 / 4)) (lt_min (by linarith) (by have := F.h_pos 0 hn; linarith))
      refine ⟨d, hd, fun z hz hzd => ?_⟩
      have h3 := h2 z hz hzd
      have h4 := (hJ.maps z hz).1
      have := F.h_pos 0 hn
      exact h1 _ ⟨h4, by have := h3.trans (min_le_right _ _); linarith⟩ (by have := h3.trans (min_le_left _ _); linarith)
    · obtain ⟨ε, hε, h1⟩ := G.inj 0 hn
      obtain ⟨d, hd, h2⟩ := hJ.lower (h 0 / 4) (by have := F.h_pos 0 hn; linarith)
      have h0 := F.h_pos 0 hn
      refine ⟨min ε d, lt_min hε hd, fun z hz z' hz' h3 h4 h5 => ?_⟩
      have low : ∀ x ∈ Funnel.S (m 0), x.im < min ε d → J 0 x ∈ Funnel.S (h 0 / 2) := fun x hx h => ⟨(hJ.maps x hx).1, by have := h2 x hx (h.trans_le (min_le_right _ _)); linarith⟩
      obtain ⟨k, hk⟩ := C.inj _ (low z hz h3) _ (low z' hz' h4) h5
      refine ⟨k, ?_⟩
      have hzk : z + k ∈ Funnel.S (m 0) := by simpa [Funnel.S] using hz
      have e2 : J 0 (z + k) = J 0 z + k := by simpa using Funnel.per_int hJ.period hz k
      exact (h1 _ hzk _ hz' (by simpa using h3.trans_le (min_le_left _ _)) (h4.trans_le (min_le_left _ _)) (by rw [e2, hk])).symm
    · obtain ⟨d, hd, h1⟩ := G.onto 0 hn t ht
      have h0 := F.h_pos 0 hn
      have ht' : 0 < min d (h 0 / 2) / 2 := by have := lt_min hd (half_pos h0); linarith
      refine ⟨_, C.nhd (min d (h 0 / 2) / 2) ht' (by have := min_le_right d (h 0 / 2); linarith), by rw [e0]; exact subset_union_left, ?_⟩
      rintro u (hu | ⟨x, hx, rfl⟩) hu'
      · exact absurd (by rw [e0]; exact hu) hu'
      · have h2 := min_le_left d (h 0 / 2); have h3 := min_le_right d (h 0 / 2)
        have hx' := hx.2
        obtain ⟨z, hz, h4, h5⟩ := h1 x ⟨hx.1, by linarith⟩ (by linarith)
        exact ⟨z, hz, h4, by rw [h5]⟩
  have h1 : ν / 2 ≤ g := by have := hh 0 hn; linarith
  calc 1 / g ≤ 1 / (ν / 2) := one_div_le_one_div_of_le (by positivity) h1
    _ = 2 / ν := by field_simp

end MLC.Mx

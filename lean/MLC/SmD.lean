module

public import MLC.SmC

@[expose] public section

/-! # Conformality along the copies, IV: the interior of `M`

* `comp_mult`: a tuning map preserves the multipliers of the attracting cycles, up to a power;
* **`comp_hol`: the tuning maps are holomorphic on the interior of `M`**;
* **`from_idx`: an estimate for `comp u w`, `comp v w` at the points `w` of `∂M` holds at all points of `M`** (maximum principle on the components of the interior; an infinitely renormalizable parameter is not in the closure of a component). -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.FinOrb MLC.ParamFacts MLC.Quad

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-! ## 1. Multipliers -/

/-- **a map of class `y` has a cycle with the multiplier of the attracting cycle of `f_y`** -/
lemma cls_mult {y : M} {c : ℂ} {n : ℕ} {U V : Set ℂ} (hQ : QL (f c)^[n] U V) (hc : Cls y (f c)^[n] U) {p : ℕ} {z l : ℂ} (C : IsCycle y p z l) (hl : ‖l‖ < 1) : ∃ x, (f c)^[n * p] x = x ∧ deriv (f c)^[n * p] x = l := by
  obtain ⟨-, -, N₀, h, H₀, hr⟩ := hc
  have hh : Fib.HybVia h (f c)^[n] (Kf (f c)^[n] U) y := ⟨N₀, H₀, hr⟩
  have hg : Differentiable ℂ (f c)^[n] := Pseudo.f_iter_diff c n
  have hz : z ∈ {z | Bornology.IsBounded (range fun n : ℕ => (f (y : ℂ))^[n] z)} := by
    have hp : IsPeriodicPt (f (y : ℂ)) p z := C.fix
    have hf : (range fun n : ℕ => (f (y : ℂ))^[n] z) ⊆ (fun n : ℕ => (f (y : ℂ))^[n] z) '' Iio p := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n % p, Nat.mod_lt _ C.pos, hp.iterate_mod_apply n⟩
    exact ((finite_Iio p).image _ |>.subset hf).isBounded
  have hh' := hh
  obtain ⟨N, H, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hh
  rw [← h8] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  have hKm : MapsTo (f c)^[n] (Kf (f c)^[n] U) (Kf (f c)^[n] U) := fun _ hz => Kf_maps hz
  have e : ((f c)^[n])^[p] x = x := h4 (h2 (hKm.iterate p hx)) (h2 hx) (by rw [Yoc.hyb_iter h2 hKm h7 hx p, C.fix])
  have h9 := Yoc.mult_per hg hQ.isOpen hh' hx C.pos e (.inr (by rw [C.mult]; exact hl.le))
  exact ⟨x, by rw [iterate_mul]; exact e, by rw [iterate_mul, ← h9, C.mult]⟩

/-- **a tuning map preserves the attracting multiplier, up to a power** -/
theorem comp_mult (v : List (𝕋).P) : ∃ n : ℕ, 0 < n ∧ ∀ {y : M} {p : ℕ} {z l : ℂ}, IsCycle y p z l → ‖l‖ < 1 → ∃ m x μ, IsCycle ((𝕋).comp v y : M) m x μ ∧ ‖μ‖ < 1 ∧ ∃ k, 0 < k ∧ n * p = m * k ∧ μ ^ k = l := by
  rcases List.eq_nil_or_concat v with rfl | ⟨w, i, rfl⟩
  · exact ⟨1, one_pos, fun {y p z l} C hl => ⟨p, z, l, C, hl, 1, one_pos, by ring, pow_one l⟩⟩
  rw [List.concat_eq_append]
  obtain ⟨s, s', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht w i
  refine ⟨_, Tn.npos P, fun {y p z l} C hl => ?_⟩
  have hy : (y : ℂ) ∈ interior M := Hyp.interior_eq.symm.subset (attP_sub ⟨z, l, C, hl⟩)
  have hyq : y ≠ Tun.q4 := by rintro rfl; exact TnE.quart hy
  obtain ⟨U, V, hQ, hc⟩ := T.cls y (.inl hyq)
  obtain ⟨x, h1, h2⟩ := cls_mult hQ hc C hl
  have hnp := Nat.mul_pos (Tn.npos P) C.pos
  obtain ⟨m, μ, C', hμ⟩ := exists_cycle hnp h1 (by rw [h2]; exact hl.le)
  have hd : m ∣ _ := C'.per ▸ (show IsPeriodicPt _ _ x from h1).minimalPeriod_dvd
  obtain ⟨k, hk⟩ := hd
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hk; omega
  have h3 : μ ^ k = l := by rw [← h2, hk, RootP.mult_pow C'.fix, C'.mult]
  refine ⟨m, x, μ, C', ?_, k, hk0, hk, h3⟩
  by_contra h
  have := one_le_pow₀ (not_lt.1 h) (n := k)
  rw [← norm_pow, h3] at this; linarith

/-! ## 2. Holomorphy -/

/-- a tuning map as a map of the plane -/
def ce (v : List (𝕋).P) (z : ℂ) : ℂ := by classical exact if hz : z ∈ M then ((𝕋).comp v ⟨z, hz⟩ : ℂ) else 0

lemma ce_eq (v : List (𝕋).P) (y : M) : ce v y = (𝕋).comp v y := by unfold ce; exact dite_eq_left y.2

lemma ce_cont (v : List (𝕋).P) : ContinuousOn (ce v) M := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_subtype_val.comp ((𝕋).continuous_comp v)).congr fun z => (ce_eq v z).symm

/-- a continuous `k`-th root is holomorphic outside of `0` -/
lemma root_diff {k : ℕ} (hk : 0 < k) {g : ℂ → ℂ} {l : ℂ} (hl : l ≠ 0) (hg : ContinuousAt g l) (h : ∀ᶠ t in 𝓝 l, g t ^ k = t) : DifferentiableAt ℂ g l := by
  have h0 : g l ≠ 0 := fun e => hl (by rw [← h.self_of_nhds, e, zero_pow hk.ne'])
  exact (HasDerivAt.of_local_left_inverse hg (hasDerivAt_pow k (g l)) (mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (pow_ne_zero _ h0)) h).differentiableAt

/-- **the tuning maps are holomorphic on the interior of `M`** -/
theorem comp_hol (v : List (𝕋).P) : DifferentiableOn ℂ (ce v) (interior M) := by
  obtain ⟨n, hn, H⟩ := comp_mult v
  intro c hc
  obtain ⟨p, z, l, hp, hl⟩ : ∃ p z l, IsCycle c p z l ∧ ‖l‖ < 1 := by
    obtain ⟨p, z, l, h1, h2⟩ := Hyp.att_of_not_rep hc fun h => by
      obtain ⟨n, hn, w, hw, hd⟩ := Hyp.interior_eq.subset hc
      exact absurd (h n hn w hw) (not_lt.2 hd.le)
    exact ⟨p, z, l, h1, h2⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  have chart : ∀ {c : ℂ} {p : ℕ} [NeZero p] {z l : ℂ}, IsCycle c p z l → ‖l‖ < 1 → ∃ ψ, MultChart p ψ ∧ ψ l = c := fun {c p _ z l} h1 h2 => by
    obtain ⟨B, -, h3, h4⟩ := SatRoot.cycle_of_isCycle h1
    obtain ⟨ψ, h5, h6⟩ := Qch.charts p c B (by rwa [h3])
    exact ⟨ψ, h5, by rw [← h3]; exact h6⟩
  obtain ⟨ψ, hψ, hψl⟩ := chart hp hl
  have hB : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have him : ψ '' ball 0 1 ⊆ interior M := (chart_sub hψ).trans (attP_sub.trans Hyp.interior_eq.symm.subset)
  -- in the coordinate
  have hG : ContinuousOn (fun t => ce v (ψ t)) (ball 0 1) := (ce_cont v).comp hψ.diff.continuousOn fun t ht => interior_subset (him ⟨t, ht, rfl⟩)
  have key : DifferentiableOn ℂ (fun t => ce v (ψ t)) (ball 0 1) := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff (hB.mem_nhds (mem_ball_self one_pos))).1 ⟨fun t ht => ?_, hG.continuousAt (hB.mem_nhds (mem_ball_self one_pos))⟩
    obtain ⟨ht1, ht0⟩ := ht
    have cyc : ∀ t (ht : t ∈ ball (0 : ℂ) 1), ∃ m x μ, IsCycle (ce v (ψ t)) m x μ ∧ ‖μ‖ < 1 ∧ ∃ k, 0 < k ∧ n * p = m * k ∧ μ ^ k = t := fun t ht => by
      obtain ⟨ζ, hζ⟩ := multChart_cycle hψ ht
      have := H (y := ⟨ψ t, interior_subset (him ⟨t, ht, rfl⟩)⟩) hζ (mem_ball_zero_iff.1 ht)
      rwa [← ce_eq] at this
    obtain ⟨m, x, μ, C, hμ, k, hk, e1, e2⟩ := cyc t ht1
    have : NeZero m := ⟨C.pos.ne'⟩
    obtain ⟨φ, hφ, hφμ⟩ := chart C hμ
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv hB hφ.diff hφ.inj
    have hμB : μ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hμ
    have hG' : ContinuousAt (fun t => ce v (ψ t)) t := hG.continuousAt (hB.mem_nhds ht1)
    have h1 : ∀ᶠ t' in 𝓝 t, t' ∈ ball (0 : ℂ) 1 ∧ ce v (ψ t') ∈ φ '' ball 0 1 := (hB.eventually_mem ht1).and (hG'.eventually (s1.mem_nhds ⟨μ, hμB, hφμ⟩))
    set g : ℂ → ℂ := fun t' => σ (ce v (ψ t')) with hg
    have hgc : ContinuousAt g t := ContinuousAt.comp (f := fun t => ce v (ψ t)) ((s2.differentiableAt (s1.mem_nhds ⟨μ, hμB, hφμ⟩)).continuousAt) hG'
    have h2 : ∀ᶠ t' in 𝓝 t, g t' ^ k = t' := h1.mono fun t' ⟨a1, a2⟩ => by
      obtain ⟨m', x', μ', C', hμ', k', -, e1', e2'⟩ := cyc t' a1
      have b1 := s3 a2
      obtain ⟨ζ, hζ⟩ := multChart_cycle hφ b1
      rw [s4 _ a2] at hζ
      obtain ⟨b2, b3⟩ := NoSize.attr_eq hζ C' (mem_ball_zero_iff.1 b1) hμ'
      have b4 : k' = k := Nat.eq_of_mul_eq_mul_left C.pos (by rw [← e1, e1', b2])
      rw [show g t' = μ' from b3, ← b4]; exact e2'
    have h3 := root_diff hk ht0 hgc h2
    have h4 : DifferentiableAt ℂ φ (g t) := hφ.diff.differentiableAt (hB.mem_nhds (s3 h1.self_of_nhds.2))
    have h5 : DifferentiableAt ℂ (fun t' => φ (g t')) t := h4.comp t h3
    exact (h5.congr_of_eventuallyEq (h1.mono fun t' ht' => (s4 _ ht'.2).symm)).differentiableWithinAt
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv hB hψ.diff hψ.inj
  have hcm : c ∈ ψ '' ball 0 1 := ⟨l, mem_ball_zero_iff.2 hl, hψl⟩
  have h1 : DifferentiableOn ℂ (fun w => ce v (ψ (σ w))) (ψ '' ball 0 1) := key.comp s2 s3
  exact ((h1.differentiableAt (s1.mem_nhds hcm)).congr_of_eventuallyEq (by filter_upwards [s1.mem_nhds hcm] with w hw; rw [s4 w hw])).differentiableWithinAt

/-! ## 3. The maximum principle -/

/-- the parameters of one component of the interior have attracting cycles of one period -/
lemma comp_attP {W : Set ℂ} (hW : IsPreconnected W) (hWi : W ⊆ interior M) (hne : W.Nonempty) : ∃ p, W ⊆ AttP p := by
  obtain ⟨c, hc⟩ := hne
  have hall : ∀ c ∈ W, ∃ p, c ∈ AttP p := fun c hc => Hyp.att_of_not_rep (hWi hc) fun h => by
    obtain ⟨n, hn, w, hw, hd⟩ := Hyp.interior_eq.subset (hWi hc)
    exact absurd (h n hn w hw) (not_lt.2 hd.le)
  obtain ⟨p, hp⟩ := hall c hc
  refine ⟨p, hW.subset_left_of_subset_union (v := ⋃ q ∈ {q | q ≠ p}, AttP q) (attP_open Qch.charts p) (isOpen_biUnion fun q _ => attP_open Qch.charts q) ?_ (fun d hd => ?_) ⟨c, hc, hp⟩⟩
  · refine disjoint_left.2 fun d hd hd' => ?_
    obtain ⟨q, hq, h⟩ := mem_iUnion₂.1 hd'
    exact hq (attP_unique h hd)
  · obtain ⟨q, hq⟩ := hall d hd
    rcases eq_or_ne q p with rfl | h
    · exact .inl hq
    · exact .inr (mem_iUnion₂.2 ⟨q, h, hq⟩)

/-- **an estimate at the points of `∂M` holds at all points of `M`**, with powers -/
theorem from_idx_pow {x : M} {l : ℕ → (𝕋).P} (hx : (𝕋).Itin x l) (u v : List (𝕋).P) (a : ℂ) {E : ℝ} (p q : ℕ) (h : ∀ w ∈ Idx, ‖((𝕋).comp u w - (𝕋).comp u x - a * ((𝕋).comp v w - (𝕋).comp v x) : ℂ)‖ ^ q ≤ E * ‖((𝕋).comp v w - (𝕋).comp v x : ℂ)‖ ^ p) (w : M) :
    ‖((𝕋).comp u w - (𝕋).comp u x - a * ((𝕋).comp v w - (𝕋).comp v x) : ℂ)‖ ^ q ≤ E * ‖((𝕋).comp v w - (𝕋).comp v x : ℂ)‖ ^ p := by
  by_cases hw : (w : ℂ) ∈ interior M
  swap
  · exact h w (.inl ⟨subset_closure w.2, hw⟩)
  set W := connectedComponentIn (interior M) w with hWd
  have hWi : W ⊆ interior M := connectedComponentIn_subset _ _
  have hwW : (w : ℂ) ∈ W := mem_connectedComponentIn hw
  have hMc : IsClosed M := isCompact_M.isClosed
  have hcl : closure W ⊆ M := closure_minimal (hWi.trans interior_subset) hMc
  have hfr : frontier W ⊆ frontier M := fun z hz => by
    refine ⟨subset_closure (hcl hz.1), ?_⟩
    have := Surf.frontier_comp_sub (L := (interior M)ᶜ) isOpen_interior.isClosed_compl (w : ℂ)
    rw [compl_compl] at this
    exact this hz
  obtain ⟨p₀, hp⟩ := comp_attP isPreconnected_connectedComponentIn hWi ⟨_, hwW⟩
  have hxW : (x : ℂ) ∉ closure W := fun h1 => closure_attP (closure_mono hp h1) (Fbr.mcM81 (Bd.renPeriods_infinite₀ Hyp.out hx)).1
  have hne : ∀ z (hz : z ∈ closure W), ce v z - ce v x ≠ 0 := fun z hz h1 => hxW (by
    have h2 := hcl hz
    rw [ce_eq v ⟨z, h2⟩, ce_eq] at h1
    have := (𝕋).comp_injective v (Subtype.ext (sub_eq_zero.1 h1))
    rw [← this]; exact hz)
  set g : ℂ → ℂ := fun z => (ce u z - ce u x - a * (ce v z - ce v x)) ^ q * ((ce v z - ce v x) ^ p)⁻¹ with hg
  have hd : DiffContOnCl ℂ g W := by
    refine ⟨?_, ?_⟩
    · have h1 := (comp_hol u).mono hWi
      have h2 := (comp_hol v).mono hWi
      exact (((h1.sub_const _).sub ((h2.sub_const _).const_mul a)).fun_pow q).fun_mul (((h2.sub_const _).fun_pow p).fun_inv fun z hz => pow_ne_zero p (hne z (subset_closure hz)))
    · have h1 := (ce_cont u).mono hcl
      have h2 := (ce_cont v).mono hcl
      exact (((h1.sub continuousOn_const).sub (continuousOn_const.mul (h2.sub continuousOn_const))).pow q).mul (((h2.sub continuousOn_const).pow p).inv₀ fun z hz => pow_ne_zero p (hne z hz))
  have h1 := norm_le_of_forall_mem_frontier_norm_le (isCompact_M.isBounded.subset (subset_closure.trans hcl)) hd (C := E) (fun z hz => by
    have h2 := h ⟨z, hcl hz.1⟩ (.inl (hfr hz))
    simp only [hg]
    rw [norm_mul, norm_inv, norm_pow, norm_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hne z hz.1)) p), ce_eq u ⟨z, hcl hz.1⟩, ce_eq v ⟨z, hcl hz.1⟩, ce_eq, ce_eq]
    exact h2) (subset_closure hwW)
  simp only [hg] at h1
  rwa [norm_mul, norm_inv, norm_pow, norm_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (norm_pos_iff.2 (hne _ (subset_closure hwW))) p), ce_eq, ce_eq, ce_eq, ce_eq] at h1

/-- the case without powers -/
theorem from_idx {x : M} {l : ℕ → (𝕋).P} (hx : (𝕋).Itin x l) (u v : List (𝕋).P) (a : ℂ) {E : ℝ} (h : ∀ w ∈ Idx, ‖((𝕋).comp u w - (𝕋).comp u x - a * ((𝕋).comp v w - (𝕋).comp v x) : ℂ)‖ ≤ E * ‖((𝕋).comp v w - (𝕋).comp v x : ℂ)‖) (w : M) :
    ‖((𝕋).comp u w - (𝕋).comp u x - a * ((𝕋).comp v w - (𝕋).comp v x) : ℂ)‖ ≤ E * ‖((𝕋).comp v w - (𝕋).comp v x : ℂ)‖ := by
  have := from_idx_pow hx u v a 1 1 (fun w hw => by simpa only [pow_one] using h w hw) w
  simpa only [pow_one] using this

end MLC.Ar

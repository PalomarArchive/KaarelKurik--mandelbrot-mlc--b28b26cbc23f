module

public import MLC.UdA
public import MLC.Quotient
public import MLC.Main
public import MLC.CoverF
public import MLC.Lemniscate

@[expose] public section

/-! # Parameter disks of definite size at primitive copies, I: one point of the copy

`notes-review/Unbounded-plan.md`, section 5, step 1.

* `Quot.bound`: the weighted maximum principle of [Jas26a, Proposition 9.1] (`Quot.quotient_bound`) for compact sets in the place of `closure (O i) ∩ Ω`, where (8.3) is needed only where the quotient is large;
* `Charts.lvl`: the component `lvl` of the point `x` in the set where an equation of its class is `< e`; `comp_bound`: a holomorphic function on it with
  values in the unit disk and a zero at `x` is at most `C` times the equation, `C` independent of the copy. -/

open Set Filter Topology Metric Function
open scoped ComplexConjugate

namespace MLC.Quot

variable {ι : Type*} [Fintype ι]

/-- **The weighted maximum over compact sets.** The constant depends only on `Ms`, `S` and `R`. -/
theorem bound {n : ι → Type*} [∀ i, Fintype (n i)] {Ms S R : ℝ} (hMs : 1 < Ms) :
    ∃ C : ℝ, ∀ (Q : ι → Set ℂ) (Ξ : ι → ℂ → ℂ) (J : ∀ i, n i → ℂ → ℂ) (e : ∀ i, n i → ℂ),
      (∀ i, IsCompact (Q i)) → (∀ i, ∀ c ∈ Q i, DifferentiableAt ℂ (Ξ i) c) →
      (∀ i, ∀ c ∈ Q i, ∀ l k, DifferentiableAt ℂ (J l k) c) →
      (∀ i, ∀ c ∈ Q i, ‖c‖ ≤ R) →
      (∀ i, ∀ c ∈ Q i, ∑ l, ∑ k, ‖J l k c‖ ^ 2 ≤ S ∧ ∑ k, ‖J i k c - e i k‖ ^ 2 ≤ S) →
      (∀ i, ∀ c ∈ Q i, Ms < ‖Ξ i c‖ → 3 ≤ ∑ k, ‖J i k c - e i k‖ ^ 2 ∨ Q i ∈ 𝓝 c) →
      (∀ i, ∀ c ∈ Q i, Ms < ‖Ξ i c‖ → ∃ l, c ∈ Q l ∧ ∑ k, ‖J l k c - e l k‖ ^ 2 < 1 ∧ ‖Ξ i c‖ / Ms ≤ ‖Ξ l c‖) →
      ∀ i, ∀ c ∈ Q i, ‖Ξ i c‖ ≤ C := by
  classical
  have hlog : 0 < Real.log Ms := Real.log_pos hMs
  set β := Real.log Ms with hβ
  refine ⟨Ms * Real.exp (β * (S + R ^ 2)) * Real.exp (β * S), ?_⟩
  intro Q Ξ J e hQ hΞ hJ hR hSb hb ht i₀ c₀ hc₀
  -- the weight
  let w : ι → ℂ → ℝ := fun i c =>
    β * ((∑ l, ∑ k, ‖J l k c‖ ^ 2) - ∑ k, ‖J i k c - e i k‖ ^ 2 + ‖c‖ ^ 2)
  let u : ι → ℂ → ℝ := fun i c => ‖Ξ i c‖ * Real.exp (w i c)
  have hucont : ∀ i, ContinuousOn (u i) (Q i) := by
    intro i c hc
    have hj := fun l k => (hJ i c hc l k).continuousAt
    refine ContinuousAt.continuousWithinAt ((hΞ i c hc).continuousAt.norm.mul
      (Real.continuous_exp.continuousAt.comp (ContinuousAt.mul continuousAt_const
        (ContinuousAt.add (ContinuousAt.sub ?_ ?_) (continuous_norm.continuousAt.pow 2)))))
    · exact tendsto_finsetSum _ fun l _ => tendsto_finsetSum _ fun k _ => ((hj l k).norm.pow 2)
    · exact tendsto_finsetSum _ fun k _ => (((hj i k).sub continuousAt_const).norm.pow 2)
  -- a maximum over all charts
  obtain ⟨i, c, hc, hmax⟩ : ∃ i, ∃ c ∈ Q i, ∀ i', ∀ c' ∈ Q i',
      u i' c' ≤ u i c := by
    have hne : (Finset.univ.filter fun i => (Q i).Nonempty).Nonempty :=
      ⟨i₀, by simpa using ⟨c₀, hc₀⟩⟩
    choose! m hm1 hm2 using fun i (h : (Q i).Nonempty) =>
      (hQ i).exists_isMaxOn h (hucont i)
    obtain ⟨i, hi, him⟩ := Finset.exists_max_image _ (fun i => u i (m i)) hne
    have hi' := (Finset.mem_filter.1 hi).2
    refine ⟨i, m i, hm1 i hi', fun i' c' hc' => ?_⟩
    exact (hm2 i' ⟨c', hc'⟩ hc').trans (him i' (by simpa using ⟨c', hc'⟩))
  have hwle : ∀ i, ∀ c ∈ Q i, w i c ≤ β * (S + R ^ 2) := by
    intro i c hc
    refine mul_le_mul_of_nonneg_left ?_ hlog.le
    have h1 := (hSb i c hc).1
    have h2 : 0 ≤ ∑ k, ‖J i k c - e i k‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
    have h3 : ‖c‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR i c hc) 2
    linarith
  have hwge : ∀ i, ∀ c ∈ Q i, -(β * S) ≤ w i c := by
    intro i c hc
    have h1 := (hSb i c hc).2
    have h2 : 0 ≤ ∑ l, ∑ k, ‖J l k c‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    have : β * (-S) ≤ w i c := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖c‖]) hlog.le
    linarith
  -- the quotient at the maximum is at most `Ms`
  have hsmall : ‖Ξ i c‖ ≤ Ms := by
    by_contra hbig
    push Not at hbig
    have hΞ0 : Ξ i c ≠ 0 := norm_pos_iff.1 (by linarith)
    rcases (hb i c hc hbig).symm with hin | h3
    · -- interior maximum
      have hnhds : Q i ∈ 𝓝 c := hin
      -- the harmonic part `‖J i‖² - ‖J i - e i‖² = Re (2 conj e J) - ‖e‖²`
      let H : ℂ → ℂ := fun z => β * (2 * ∑ k, conj (e i k) * J i k z)
      let G : ℂ → ℂ := fun z => Ξ i z * Complex.exp (H z)
      let f : (Σ l : {l // l ≠ i}, n l) → ℂ → ℂ := fun k => J k.1 k.2
      have hsplit : ∀ z, w i z = (H z).re + β * (∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2)
          - β * ∑ k, ‖e i k‖ ^ 2 := by
        intro z
        have h1 : ∑ l, ∑ k, ‖J l k z‖ ^ 2 = ∑ k, ‖J i k z‖ ^ 2 + ∑ k, ‖f k z‖ ^ 2 := by
          rw [Fintype.sum_sigma, Fintype.sum_eq_add_sum_subtype_ne _ i]
        have h2 : ∑ k, ‖J i k z‖ ^ 2 = ∑ k, ‖e i k‖ ^ 2 + 2 * (∑ k, conj (e i k) * J i k z).re
            - 2 * ∑ k, ‖e i k‖ ^ 2 + ∑ k, ‖J i k z - e i k‖ ^ 2 := by
          rw [Complex.re_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq_expand (J i k z) (e i k), mul_sub, Complex.sub_re, mul_comm (conj (e i k)) (e i k),
            Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          ring
        have h3 : (H z).re = β * (2 * (∑ k, conj (e i k) * J i k z).re) := by
          simp only [H]
          rw [Complex.re_ofReal_mul]
          congr 1
          rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        simp only [w]; rw [h1, h2, h3]; ring
      have hG : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ G z := by
        filter_upwards [hnhds] with z hz
        have hz' : z ∈ Q i := hz
        refine (hΞ i z hz').mul (DifferentiableAt.cexp (DifferentiableAt.const_mul
          (DifferentiableAt.const_mul ?_ _) _))
        exact DifferentiableAt.fun_sum fun k _ => (hJ i z hz i k).const_mul _
      have hf : ∀ k, ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ (f k) z := by
        intro k
        filter_upwards [hnhds] with z hz using hJ i z hz _ _
      refine no_local_max (β := β) hlog hG hf (mul_ne_zero hΞ0 (Complex.exp_ne_zero _)) ?_
      filter_upwards [hnhds] with z hz
      have hz' : z ∈ Q i := hz
      have := hmax i z hz'
      have hrew : ∀ z, ‖G z‖ * Real.exp (β * (∑ k, ‖f k z‖ ^ 2 + ‖z‖ ^ 2))
          = u i z * Real.exp (β * ∑ k, ‖e i k‖ ^ 2) := by
        intro z
        simp only [G, u]
        rw [norm_mul, Complex.norm_exp, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, hsplit]
        congr 2; ring
      simp only [hrew]
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    · -- boundary maximum: another chart has a larger value
      obtain ⟨l, hl, hl1, hl2⟩ := ht i c hc hbig
      have hlc : c ∈ Q l := hl
      have hw : w i c + 2 * β < w l c := by
        simp only [w]; nlinarith
      have hcon := hmax l c hlc
      have : u i c < u l c := by
        have hpos : 0 < ‖Ξ i c‖ := norm_pos_iff.2 hΞ0
        calc u i c = ‖Ξ i c‖ / Ms * Real.exp (w i c + β) := by
              rw [Real.exp_add, hβ, Real.exp_log (by linarith)]
              simp only [u]; field_simp
          _ < ‖Ξ i c‖ / Ms * Real.exp (w l c) :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) (by positivity)
          _ ≤ u l c := mul_le_mul_of_nonneg_right hl2 (Real.exp_pos _).le
      linarith
  -- conclusion
  have h1 := hmax i₀ c₀ hc₀
  have h2 : u i c ≤ Ms * Real.exp (β * (S + R ^ 2)) :=
    mul_le_mul hsmall (Real.exp_le_exp.2 (hwle i c hc)) (Real.exp_pos _).le (by linarith)
  have h3 : ‖Ξ i₀ c₀‖ * Real.exp (-(β * S)) ≤ u i₀ c₀ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hwge i₀ c₀ hc₀)) (norm_nonneg _)
  have h4 : ‖Ξ i₀ c₀‖ = ‖Ξ i₀ c₀‖ * Real.exp (-(β * S)) * Real.exp (β * S) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [h4]
  exact mul_le_mul_of_nonneg_right (h3.trans (h1.trans h2)) (Real.exp_pos _).le

end MLC.Quot

noncomputable section
namespace MLC.Charts

variable {T : TuningData} {Ω : List T.P → T.P → Set ℂ} {y : M} {ι : Type} {n : ι → Type} [Fintype ι] [∀ j, Fintype (n j)] {O : List T.P → T.P → ι → Set ℂ} {Ψ : List T.P → T.P → ι → ℂ → ℂ}
    {J : List T.P → T.P → ∀ j, n j → ℂ → ℂ} {e : ∀ j, n j → ℂ} {S R δ K : ℝ}

/-- where an equation is `< ε` -/
def sm (Ω : List T.P → T.P → Set ℂ) (O : List T.P → T.P → ι → Set ℂ) (Ψ : List T.P → T.P → ι → ℂ → ℂ) (ε : ℝ) (w : List T.P) (i : T.P) : Set ℂ :=
  {c ∈ Ω w i | ∃ l, c ∈ O w i l ∧ ‖Ψ w i l c‖ < ε}

/-- its component that contains the point of class `y` -/
def lvl (Ω : List T.P → T.P → Set ℂ) (O : List T.P → T.P → ι → Set ℂ) (Ψ : List T.P → T.P → ι → ℂ → ℂ) (y : M) (ε : ℝ) (w : List T.P) (i : T.P) : Set ℂ :=
  connectedComponentIn (sm Ω O Ψ ε w i) (T.comp (w ++ [i]) y : M)

variable {w : List T.P} {i : T.P} {ε : ℝ}

lemma sm_open (H : Charts T Ω y O Ψ J e S R δ K) (hi : ¬ T.satellite i) (hΩ : IsOpen (Ω w i)) : IsOpen (sm Ω O Ψ ε w i) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨h1, l, h2, h3⟩
  filter_upwards [hΩ.mem_nhds h1, (H.isOpen w i hi l).mem_nhds h2, (H.diffΨ w i hi l c ⟨subset_closure h2, h1⟩).self_of_nhds.continuousAt.norm.eventually_lt_const h3] with c' k1 k2 k3
  exact ⟨k1, l, k2, k3⟩

/-- the closure of the component stays in the union of the closed charts -/
lemma lvl_closure (H : Charts T Ω y O Ψ J e S R δ K) (hi : ¬ T.satellite i) : closure (lvl Ω O Ψ y ε w i) ⊆ ⋃ l, closure (O w i l) ∩ Ω w i := by
  refine closure_minimal (fun c hc => ?_) (isClosed_iUnion_of_finite fun l => (H.compact w i hi l).isClosed)
  obtain ⟨h1, l, h2, -⟩ := connectedComponentIn_subset _ _ hc
  exact mem_iUnion.2 ⟨l, subset_closure h2, h1⟩

/-- a point of the closure where an equation is small is in the component -/
lemma lvl_mem (H : Charts T Ω y O Ψ J e S R δ K) (hi : ¬ T.satellite i) (hε : 0 < ε) (hK : 0 ≤ K) {c : ℂ} (hc : c ∈ closure (lvl Ω O Ψ y ε w i)) {j : ι}
    (hj : c ∈ closure (O w i j) ∩ Ω w i) (h1 : ‖Ψ w i j c‖ < δ) (h2 : ‖Ψ w i j c‖ < ε / (K + 1)) : c ∈ lvl Ω O Ψ y ε w i := by
  obtain ⟨l, hl, -, q, -, hq, hev⟩ := H.transfer w i hi j c hj h1
  have h3 : c ∈ sm Ω O Ψ ε w i := by
    refine ⟨hj.2, l, hl, ?_⟩
    rw [hev.self_of_nhds, norm_mul]
    rw [lt_div_iff₀ (by linarith)] at h2
    nlinarith [norm_nonneg (Ψ w i j c)]
  have hne : (lvl Ω O Ψ y ε w i).Nonempty := closure_nonempty_iff.1 ⟨c, hc⟩
  have hx := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
  exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert c _) (insert_subset hc subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _ hx)
    (insert_subset h3 (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- **A holomorphic function on the component, with values in the unit disk and a zero at `x`, is at most `C` times the equation.** -/
theorem comp_bound (hδ : 0 < δ) (H : Charts T Ω y O Ψ J e S R δ K) (hΩ : ∀ w i, ¬ T.satellite i → IsOpen (Ω w i)) (hε : 0 < ε) :
    ∃ C > 0, ∀ w i, ¬ T.satellite i → ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (lvl Ω O Ψ y ε w i) → (∀ c ∈ lvl Ω O Ψ y ε w i, ‖g c‖ ≤ 1) → g (T.comp (w ++ [i]) y : M) = 0 →
      ∀ j, ∀ c ∈ lvl Ω O Ψ y ε w i, c ∈ closure (O w i j) → ‖g c‖ ≤ C * ‖Ψ w i j c‖ := by
  classical
  set K' := max K 0 with hK'
  have hK0 : 0 ≤ K' := le_max_right _ _
  -- the transfer constant may be taken nonnegative
  have hT : ∀ w i, ¬ T.satellite i → ∀ j, ∀ c ∈ closure (O w i j) ∩ Ω w i, ‖Ψ w i j c‖ < δ → ∃ l, c ∈ O w i l ∧ ∑ k, ‖J w i l k c - e l k‖ ^ 2 < 1 ∧
      ∃ q : ℂ → ℂ, ContinuousAt q c ∧ ‖q c‖ ≤ K' ∧ ∀ᶠ c' in 𝓝 c, Ψ w i l c' = q c' * Ψ w i j c' := fun w i hi j c hc h => by
    obtain ⟨l, h1, h2, q, h3, h4, h5⟩ := H.transfer w i hi j c hc h
    exact ⟨l, h1, h2, q, h3, h4.trans (le_max_left _ _), h5⟩
  replace H : Charts T Ω y O Ψ J e S R δ K' :=
    ⟨H.isOpen, H.compact, H.diffΨ, H.diffJ, H.zero, H.norm_le, H.sum_le, H.boundary, hT, H.small⟩
  set d := min δ (ε / (K' + 1)) with hd
  have hd0 : 0 < d := lt_min hδ (by positivity)
  set d₁ := d / (2 * (K' + 1)) with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  have hd₁d : d₁ ≤ d := div_le_self hd0.le (by linarith)
  set Ms := max (max 2 (2 / d₁)) K' with hMs
  have hMs2 : 2 ≤ Ms := (le_max_left _ _).trans (le_max_left _ _)
  have hMsδ : 2 / d₁ ≤ Ms := (le_max_right _ _).trans (le_max_left _ _)
  have hMsK : K' ≤ Ms := le_max_right _ _
  obtain ⟨C, hC⟩ := Quot.bound (ι := ι) (n := n) (Ms := Ms) (S := S) (R := R) (by linarith)
  refine ⟨max (|C| + 1) (2 / d), lt_max_of_lt_left (by positivity), fun w i hi g hgd hgm hgx j c hc hj => ?_⟩
  set x : ℂ := ((T.comp (w ++ [i]) y : M) : ℂ) with hx
  set D := lvl Ω O Ψ y ε w i with hD
  have hDo : IsOpen D := (sm_open H hi (hΩ w i hi)).connectedComponentIn
  have hDΩ : D ⊆ Ω w i := fun c hc => (connectedComponentIn_subset _ _ hc).1
  let Q : ι → Set ℂ := fun j => {c ∈ closure (O w i j) ∩ Ω w i | c ∈ closure D ∧ ‖Ψ w i j c‖ ≤ d / 2}
  have hQD : ∀ j, Q j ⊆ D := fun j c hc => lvl_mem H hi hε hK0 hc.2.1 hc.1 ((hc.2.2.trans_lt (half_lt_self hd0)).trans_le (min_le_left _ _)) ((hc.2.2.trans_lt (half_lt_self hd0)).trans_le (min_le_right _ _))
  have hΨc : ∀ j, ContinuousOn (fun c => ‖Ψ w i j c‖) (closure (O w i j) ∩ Ω w i) := fun j c hc => (H.diffΨ w i hi j c hc).self_of_nhds.continuousAt.norm.continuousWithinAt
  have hQc : ∀ j, IsCompact (Q j) := fun j => by
    have h1 := (hΨc j).preimage_isClosed_of_isClosed (H.compact w i hi j).isClosed (isClosed_Iic (a := d / 2))
    have h2 : Q j = closure (O w i j) ∩ Ω w i ∩ (fun c => ‖Ψ w i j c‖) ⁻¹' Iic (d / 2) ∩ closure D := by
      ext c; simp only [Q, mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq]; tauto
    exact (H.compact w i hi j).of_isClosed_subset (h2 ▸ h1.inter isClosed_closure) fun c hc => hc.1
  have hgev : ∀ c ∈ D, ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ g z := fun c hc => by
    filter_upwards [hDo.mem_nhds hc] with z hz using hgd.differentiableAt (hDo.mem_nhds hz)
  have hbig : ∀ j, ∀ c ∈ Q j, Ms < ‖quot g (Ψ w i j) x c‖ → ‖Ψ w i j c‖ < d₁ := fun j c hc hb => by
    by_contra hge
    push Not at hge
    have h0 : Ψ w i j c ≠ 0 := norm_pos_iff.1 (hd₁0.trans_le hge)
    rw [quot_of_not fun h => h0 (by rw [h.1]; exact h.2), norm_div] at hb
    have h2 : ‖g c‖ / ‖Ψ w i j c‖ ≤ 1 / d₁ := div_le_div₀ zero_le_one (hgm c (hQD j hc)) hd₁0 hge
    have h3 : 1 / d₁ ≤ 2 / d₁ := by gcongr; norm_num
    linarith
  have hmain := hC Q (fun j => quot g (Ψ w i j) x) (J w i) e hQc
    (fun j c hc => quot_diff (hgev c (hQD j hc)) (H.diffΨ w i hi j c hc.1) hgx (H.zero w i hi j c hc.1))
    (fun j c hc l k => H.diffJ w i hi j c hc.1 l k) (fun j c hc => H.norm_le w i hi j c hc.1) (fun j c hc => H.sum_le w i hi j c hc.1) (fun j c hc hb => ?_) (fun j c hc hb => ?_)
  · rcases le_or_gt ‖Ψ w i j c‖ (d / 2) with h1 | h1
    · have h2 := hmain j c ⟨⟨hj, hDΩ hc⟩, subset_closure hc, h1⟩
      by_cases h0 : Ψ w i j c = 0
      · rw [(H.zero w i hi j c ⟨hj, hDΩ hc⟩ h0).1, ← hx, hgx, norm_zero]; positivity
      · rw [quot_of_not fun h => h0 (by rw [h.1]; exact h.2), norm_div, div_le_iff₀ (norm_pos_iff.2 h0)] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right (((le_abs_self C).trans (by linarith)).trans (le_max_left _ _)) (norm_nonneg _))
    · calc ‖g c‖ ≤ 1 := hgm c hc
        _ = 2 / d * (d / 2) := by field_simp
        _ ≤ max (|C| + 1) (2 / d) * ‖Ψ w i j c‖ := mul_le_mul (le_max_right _ _) h1.le (by positivity) (by positivity)
  · -- interior or boundary of the chart
    have h1 := hbig j c hc hb
    by_cases hin : c ∈ O w i j
    · right
      have h2 : d₁ ≤ d / 2 := by
        rw [hd₁]; exact div_le_div_of_nonneg_left hd0.le two_pos (by linarith)
      filter_upwards [(H.isOpen w i hi j).mem_nhds hin, hDo.mem_nhds (hQD j hc), (H.diffΨ w i hi j c hc.1).self_of_nhds.continuousAt.norm.eventually_lt_const (h1.trans_le h2)] with c' k1 k2 k3
      exact ⟨⟨subset_closure k1, hDΩ k2⟩, subset_closure k2, k3.le⟩
    · left
      exact H.boundary w i hi j c ⟨by rw [(H.isOpen w i hi j).frontier_eq]; exact ⟨hc.1.1, hin⟩, hc.1.2⟩
  · -- transfer
    have h1 := hbig j c hc hb
    obtain ⟨l, hl, hP, q, hq, hqK, hev⟩ := H.transfer w i hi j c hc.1 (h1.trans_le (hd₁d.trans (min_le_left _ _)))
    have hcl : c ∈ closure (O w i l) ∩ Ω w i := ⟨subset_closure hl, hc.1.2⟩
    have h2 := quot_transfer (π := g) (x := x) hq hev (H.diffΨ w i hi j c hc.1).self_of_nhds (H.diffΨ w i hi l c hcl).self_of_nhds hgx (H.zero w i hi l c hcl)
    refine ⟨l, ⟨hcl, hc.2.1, ?_⟩, hP, ?_⟩
    · rw [hev.self_of_nhds, norm_mul]
      have h3 : d₁ * (2 * (K' + 1)) = d := by rw [hd₁]; field_simp
      nlinarith [norm_nonneg (Ψ w i j c), mul_le_mul hqK h1.le (norm_nonneg _) hK0]
    · rw [h2, norm_mul, div_le_iff₀ (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_left (hqK.trans hMsK) (norm_nonneg _)

end MLC.Charts

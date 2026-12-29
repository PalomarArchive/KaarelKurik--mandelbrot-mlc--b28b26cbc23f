module

public import MLC.AlignModel
public import MLC.PlaneRest
public import MLC.CoverFacts
public import MLC.FlN
public import MLC.RgH
public import MLC.PtW
public import MLC.LitB
public import MLC.Wr5E
public import MLC.CpG
public import MLC.WrC
public import MLC.RgG

/-!
# A counterexample to Lemma 2.2 of [DL]

[DL]: D. Dudko, M. Lyubich, *MLC at Feigenbaum points*, Publ. Math. IHES 143 (2026), 97-141. Nothing else in the library uses this file.

Lemma 2.2 says that an invariant horizontal arc diagram on the complement of the little bushes is aligned with the Hubbard continuum. For real parameters that continuum is an interval of the real line. With the definitions below, which are our reading of Section 2.4 of [DL], this does not hold for period doubling. The comparison of the definitions with the paper was made by AI agents only.

This concerns the lemma, not the main theorems of [DL]: Theorems A, B and D are proved in this library by other arguments (`MLC.Ar.beau`, `MLC.mlc_unconditional`, `MLC.Ar.self_sim_all`).

**The idea.** The obstacle `B 0` is a proper part of the component `Y = B 0 ∪ -B 0` of `f⁻¹(⋃ B)`, also on the real line. The diagram consists of the real gaps between neighbouring obstacles, and of one arc `u` that passes below `B 0` from its left neighbour to its right one. In a thin neighbourhood of `Y` an arc can pass below `B 0`, so `u` is made of lifts of gaps.

**The definitions of the statement**
* `PHom V γ δ`: proper homotopy in `V` (it leaves every compact subset of `V` at both ends; the ends may slide along the ideal boundary);
* `Joins V C C' γ`: `γ` is an open path in `V` from `C` to `C'`;  `Triv V γ`: `γ` is trivial;
* `Diagram X B A`: `A` is a horizontal arc diagram on `X \ ⋃ B`: finitely many disjoint simple nontrivial arcs, pairwise not homotopic;
* `Inv₁ c X F A`: `A` is invariant: every arc has representatives in every neighbourhood of `f⁻¹(F ∪ Γ)`;
* `Inv₂ c X F A`: invariant in the form (2.10): every arc is a finite concatenation of lifts of arcs of `A`, up to proper homotopy in `f⁻¹(X \ F)`, and of pieces in `f⁻¹(F)`. This is the form that is used in the paper;
* `AlignedWith X F L γ`: `γ` has representatives in every neighbourhood of (the closure of) a connected subset of `L \ F`;
* `Cy c P B`: `B i`, `i : ZMod P`, are disjoint full continua, symmetric to the real line, `f (B i) = B (i + 1)`, `0 ∈ B 0`, and `B 0 ∩ ℝ ≠ -B 0 ∩ ℝ`;
* `Dom c X F`: what is asked of the domain `X`.

**The theorems**
* `Cy.counterexample`: for every such cycle with `P ≥ 3` there is a diagram that is invariant in both forms, with an arc that is not aligned with the real line;
* `bush_counterexample`: this applies to the bushes of a real polynomial, `X = {G_c < 1}`, if the levels up to `N` are satellite and `n (N - 1) ≥ 3`;
* `feigenbaum_counterexample`: there is a real parameter with the periods `2, 4, 8, …`, and there it applies at every level `n ≥ 2`.

Primitive levels are not treated here: for them `Cy` would have to be verified.
-/

@[expose] public section

/-! # The lower half of a symmetric domain -/

noncomputable section PieceA
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM

namespace MLC.Lm

local notation "σ" => starRingEnd ℂ

/-! ## 1. The lower half of a symmetric domain -/

/-- half the distance to the complement -/
def gapd (O : Set ℂ) (z : ℂ) : ℝ := infDist z Oᶜ / 2
/-- move down by half the distance to the complement -/
def low (O : Set ℂ) (z : ℂ) : ℂ := z - (gapd O z : ℂ) * I
/-- fold into the closed lower half plane -/
def fold (z : ℂ) : ℂ := ⟨z.re, -|z.im|⟩

lemma gapd_cont (O : Set ℂ) : Continuous (gapd O) := (continuous_infDist_pt _).div_const _
lemma low_cont (O : Set ℂ) : Continuous (low O) := by unfold low; have := gapd_cont O; fun_prop
lemma fold_cont : Continuous fold := by
  have : fold = fun z : ℂ => (z.re : ℂ) + ((-|z.im| : ℝ) : ℂ) * I := by funext z; apply Complex.ext <;> simp [fold]
  rw [this]; fun_prop

variable {O X F W : Set ℂ}

lemma gapd_pos (hO : IsOpen O) (hne : Oᶜ.Nonempty) {z : ℂ} (hz : z ∈ O) : 0 < gapd O z :=
  half_pos ((hO.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hz))

lemma low_mem (hO : IsOpen O) (hne : Oᶜ.Nonempty) {z : ℂ} (hz : z ∈ O) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : z - (s * gapd O z : ℝ) * I ∈ O := by
  by_contra h
  have h1 := infDist_le_dist_of_mem (x := z) (s := Oᶜ) h
  have h2 := gapd_pos hO hne hz
  rw [dist_eq_norm, sub_sub_cancel, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.1 h2.le)] at h1
  have h3 : infDist z Oᶜ = 2 * gapd O z := by unfold gapd; ring
  nlinarith [hs.2]

lemma low_mem' (hO : IsOpen O) (hne : Oᶜ.Nonempty) {z : ℂ} (hz : z ∈ O) : low O z ∈ O := by
  simpa [low] using low_mem hO hne hz (s := 1) ⟨zero_le_one, le_rfl⟩

lemma low_im (O : Set ℂ) (z : ℂ) : (low O z).im = z.im - gapd O z := by simp [low]
lemma low_re (O : Set ℂ) (z : ℂ) : (low O z).re = z.re := by simp [low]

lemma fold_mem (hs : ∀ z ∈ O, σ z ∈ O) {z : ℂ} (hz : z ∈ O) : fold z ∈ O := by
  rcases le_total z.im 0 with h | h
  · convert hz using 1; apply Complex.ext <;> simp [fold, abs_of_nonpos h]
  · convert hs z hz using 1; apply Complex.ext <;> simp [fold, abs_of_nonneg h]

/-- **the lower half of a symmetric domain is connected** -/
lemma low_conn (hO : IsOpen O) (hc : IsPreconnected O) (hs : ∀ z ∈ O, σ z ∈ O) (hne : Oᶜ.Nonempty) : IsPreconnected (O ∩ {z | z.im < 0}) := by
  set g : ℂ → ℂ := fun z => low O (fold z)
  have hg : ∀ z ∈ O, g z ∈ O ∩ {z | z.im < 0} := fun z hz => by
    have h1 := fold_mem hs hz
    refine ⟨low_mem' hO hne h1, ?_⟩
    have h2 := gapd_pos hO hne h1
    have h3 : (fold z).im ≤ 0 := by simp [fold]
    rw [mem_ofPred_eq, low_im]; linarith
  have h1 : IsPreconnected (g '' O) := hc.image _ ((low_cont O).comp fold_cont).continuousOn
  have hself : ∀ z : ℂ, z.im < 0 → fold z = z := fun z h => by apply Complex.ext <;> simp [fold, abs_of_neg h]
  -- every point is joined to the image by a vertical segment
  have h2 : ∀ z ∈ O ∩ {z | z.im < 0}, ∃ t ⊆ O ∩ {z | z.im < 0}, z ∈ t ∧ IsPreconnected t ∧ g '' O ⊆ t := fun z hz => by
    set S : Set ℂ := (fun s : ℝ => z - (s * gapd O z : ℝ) * I) '' Icc 0 1
    have s1 : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
    have s2 : S ⊆ O ∩ {z | z.im < 0} := by
      rintro _ ⟨s, hs', rfl⟩
      refine ⟨low_mem hO hne hz.1 hs', ?_⟩
      have h3 := mul_nonneg hs'.1 (gapd_pos hO hne hz.1).le
      have h4 : z.im < 0 := hz.2
      simp only [mem_ofPred_eq, sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]; linarith
    have s3 : g z ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [g, hself z hz.2, low]⟩
    exact ⟨S ∪ g '' O, union_subset s2 (by rintro _ ⟨w, hw, rfl⟩; exact hg w hw), .inl ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩,
      s1.union (g z) s3 ⟨z, hz.1, rfl⟩ h1, subset_union_right⟩
  rcases O.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
  · simpa using isPreconnected_empty
  refine isPreconnected_of_forall (g w) fun z hz => ?_
  obtain ⟨t, t1, t2, t3, t4⟩ := h2 z hz
  exact ⟨t, t1, t4 ⟨w, hw, rfl⟩, t2, t3⟩

/-! ## 2. Real points of a symmetric full continuum -/

lemma ext_conn {R : ℝ} (hR : 0 < R) : IsPreconnected {z : ℂ | R < ‖z‖} := by
  have h : {z : ℂ | R < ‖z‖} = exp '' {z | Real.log R < z.re} := by
    ext z; constructor
    · intro hz
      have h0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
      exact ⟨log z, by rw [mem_ofPred_eq, log_re]; exact Real.log_lt_log hR hz, exp_log h0⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ofPred_eq, norm_exp]; exact (Real.log_lt_iff_lt_exp hR).1 hw
  rw [h]
  exact ((convex_halfSpace_re_gt _).isPreconnected).image _ continuous_exp.continuousOn

lemma real_ord {K : Set ℂ} (hK : IsCompact K) (hc : IsPreconnected K) (hf : IsPreconnected Kᶜ) (hne : K.Nonempty) (hs : ∀ z ∈ K, σ z ∈ K) : OrdConnected {x : ℝ | (x : ℂ) ∈ K} := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
  have hsc : ∀ z ∈ Kᶜ, σ z ∈ Kᶜ := fun z hz h => hz (by simpa using hs _ h)
  have hL := low_conn hK.isClosed.isOpen_compl hf hsc (by rwa [compl_compl])
  set Q : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-R) R
  have hU : IsPreconnected (σ '' (Kᶜ ∩ {z | z.im < 0})) := hL.image _ continuous_conj.continuousOn
  have hE := ext_conn hR
  have e : (K ∪ Q)ᶜ = (Kᶜ ∩ {z | z.im < 0}) ∪ {z : ℂ | R < ‖z‖} ∪ σ '' (Kᶜ ∩ {z | z.im < 0}) := by
    ext z; constructor
    · intro hz
      rw [compl_union] at hz
      rcases lt_trichotomy z.im 0 with h | h | h
      · exact .inl (.inl ⟨hz.1, h⟩)
      · refine .inl (.inr ?_)
        by_contra h1
        have h2 : z = (z.re : ℂ) := by apply Complex.ext <;> simp [h]
        refine hz.2 ⟨z.re, ?_, h2.symm⟩
        rw [mem_ofPred_eq, not_lt, h2, Complex.norm_real] at h1
        exact abs_le.1 h1
      · exact .inr ⟨σ z, ⟨hsc z hz.1, by simpa using h⟩, by simp⟩
    · rintro ((⟨h1, h2⟩ | h) | ⟨w, ⟨h1, h2⟩, rfl⟩)
      · refine fun h => h.elim h1 ?_
        rintro ⟨x, -, rfl⟩; simp at h2
      · refine fun h' => h'.elim (fun h1 => ?_) ?_
        · have := mem_ball_zero_iff.1 (hKR h1); exact lt_asymm h this
        · rintro ⟨x, hx, rfl⟩
          rw [mem_ofPred_eq, Complex.norm_real] at h; exact absurd (abs_le.2 hx) (not_le.2 h)
      · refine fun h => h.elim (fun h3 => hsc w h1 h3) ?_
        rintro ⟨x, -, e⟩
        have := congrArg Complex.im e
        simp only [ofReal_im, conj_im] at this
        simp only [mem_ofPred_eq] at h2; linarith
  have hn : ∀ t : ℝ, ‖(t : ℂ) * I‖ = |t| := fun t => by simp
  have p1 : (((-(R + 1) : ℝ) : ℂ) * I) ∈ Kᶜ ∩ {z : ℂ | z.im < 0} ∧ R < ‖(((-(R + 1) : ℝ) : ℂ) * I)‖ := by
    have : R < ‖(((-(R + 1) : ℝ) : ℂ) * I)‖ := by rw [hn, abs_neg, abs_of_pos (by linarith)]; linarith
    refine ⟨⟨fun h => lt_asymm this (mem_ball_zero_iff.1 (hKR h)), ?_⟩, this⟩
    simp; linarith
  have h1 : IsPreconnected (K ∪ Q)ᶜ := by
    rw [e]
    refine IsPreconnected.union (σ (((-(R + 1) : ℝ) : ℂ) * I)) (.inr ?_) ⟨_, p1.1, rfl⟩ (hL.union _ p1.1 p1.2 hE) hU
    rw [mem_ofPred_eq, Complex.norm_conj]; exact p1.2
  have hQ : IsCompact Q := isCompact_Icc.image continuous_ofReal
  have h2 := RayL.janiszewski K Q hK hQ hc (isPreconnected_Icc.image _ continuous_ofReal.continuousOn) h1
  have h3 := h2.image _ Complex.continuous_re.continuousOn
  have h4 : {x : ℝ | (x : ℂ) ∈ K} = Complex.re '' (K ∩ Q) := by
    ext x; constructor
    · intro hx
      have := mem_ball_zero_iff.1 (hKR hx)
      rw [Complex.norm_real] at this
      exact ⟨x, ⟨hx, x, abs_le.1 this.le, rfl⟩, ofReal_re x⟩
    · rintro ⟨_, ⟨h, y, -, rfl⟩, rfl⟩; simpa using h
  rw [h4]; exact h3.ordConnected

/-! ## 3. Homotopies in the lower half -/

lemma low_hull (hX : Unif.Hull X) (hF : ∀ x ∈ F, ∃ S ⊆ F, x ∈ S ∧ IsPreconnected S ∧ ∃ y ∈ S, y.im = 0) :
    Unif.Hull ((X \ F) ∩ {z | z.im < 0}) := fun K hK hKc x hx hb => by
  by_contra hxW
  have hH : IsPreconnected {z : ℂ | 0 ≤ z.im} := (convex_halfSpace_im_ge 0).isPreconnected
  have hHb : ¬ Bornology.IsBounded {z : ℂ | 0 ≤ z.im} := fun h => by
    obtain ⟨R, hR⟩ := h.subset_closedBall 0
    have := hR (show (((|R| + 1 : ℝ) : ℂ) * I) ∈ {z : ℂ | 0 ≤ z.im} by simp; positivity)
    rw [mem_closedBall_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
    linarith [le_abs_self R]
  have hHK : {z : ℂ | 0 ≤ z.im} ⊆ Kᶜ := fun z hz h => absurd (show z.im < 0 from (hK h).2) (not_lt.2 hz)
  have key : ∀ S : Set ℂ, x ∈ S → S ⊆ Kᶜ → IsPreconnected S → ¬ Bornology.IsBounded S → False := fun S h1 h2 h3 h4 => h4 (hb.subset (h3.subset_connectedComponentIn h1 h2))
  by_cases h1 : x.im < 0
  · have h2 : x ∈ X := hX K (fun z hz => (hK hz).1.1) hKc x hx hb
    have h3 : x ∈ F := by by_contra h; exact hxW ⟨⟨h2, h⟩, h1⟩
    obtain ⟨S, s1, s2, s3, y, s4, s5⟩ := hF x h3
    exact key (S ∪ {z | 0 ≤ z.im}) (.inl s2) (union_subset (fun z hz h => (hK h).1.2 (s1 hz)) hHK) (s3.union y s4 (by simp [s5]) hH) fun h => hHb (h.subset subset_union_right)
  · exact key _ (not_lt.1 h1) hHK hH hHb

/-- two arcs of a simply connected domain that agree near the ends are homotopic -/
lemma low_hom (hWo : IsOpen W) (hWc : IsPreconnected W) (hWh : Unif.Hull W) (hW0 : W ≠ univ) (hWX : W ⊆ X \ F) {γ δ : ℝ → ℂ} (hγ : OPath F γ) (hδ : ContinuousOn δ (Ioo 0 1))
    (mγ : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ W) (mδ : ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ W) {a b : ℝ} (ha : 0 < a) (hb : b < 1) (h1 : ∀ t ∈ Ioc 0 a, δ t = γ t) (h2 : ∀ t ∈ Ico b 1, δ t = γ t) : OHomV X F γ δ := by
  obtain ⟨ψ, χ, p1, p2, p3, p4, p5, p6, -⟩ := Sd.riemannMapping W hWo hWc hW0 hWh (γ (1 / 2)) (mγ _ (by constructor <;> norm_num))
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, ((1 - s : ℝ) : ℂ) * χ (γ t) + (s : ℂ) * χ (δ t) ∈ ball (0 : ℂ) 1 := fun s hs t ht => by
    have := (convex_ball (0 : ℂ) 1) (p4 (mγ t ht)) (p4 (mδ t ht)) (sub_nonneg.2 hs.2) hs.1 (by ring)
    simpa only [Complex.real_smul] using this
  have he : ∀ s : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1, δ t = γ t → ψ (((1 - s : ℝ) : ℂ) * χ (γ t) + (s : ℂ) * χ (δ t)) = γ t := fun s t ht e => by
    rw [e, ← add_mul, ← ofReal_add, sub_add_cancel, ofReal_one, one_mul, p6 _ (mγ t ht)]
  refine ⟨fun q => ψ (((1 - q.1 : ℝ) : ℂ) * χ (γ q.2) + (q.1 : ℂ) * χ (δ q.2)), ⟨?_, fun s hs t ht => (hWX (p2 (hm s hs t ht))).2, fun O hO hF => ?_, fun O hO hF => ?_⟩,
    fun s hs t ht => (hWX (p2 (hm s hs t ht))).1, fun t ht => by simp [p6 _ (mγ t ht)], fun t ht => by simp [p6 _ (mδ t ht)]⟩
  · refine p1.continuousOn.comp ?_ fun q hq => hm _ hq.1 _ hq.2
    have c1 : ContinuousOn (fun q : ℝ × ℝ => χ (γ q.2)) (Icc 0 1 ×ˢ Ioo 0 1) := (p3.continuousOn.comp hγ.cont mγ).comp continuousOn_snd fun q hq => hq.2
    have c2 : ContinuousOn (fun q : ℝ × ℝ => χ (δ q.2)) (Icc 0 1 ×ˢ Ioo 0 1) := (p3.continuousOn.comp hδ mδ).comp continuousOn_snd fun q hq => hq.2
    exact ((by fun_prop : Continuous fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ)).continuousOn.mul c1).add ((by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 : ℂ)).continuousOn.mul c2)
  · obtain ⟨d, d1, d2⟩ := hγ.src O hO hF
    refine ⟨min d a, lt_min d1 ha, fun s _ t ht h => ?_⟩
    dsimp only; rw [he s t ht (h1 t ⟨ht.1, (h.trans_le (min_le_right _ _)).le⟩)]; exact d2 t ht (h.trans_le (min_le_left _ _))
  · obtain ⟨d, d1, d2⟩ := hγ.tgt O hO hF
    refine ⟨min d (1 - b), lt_min d1 (by linarith), fun s _ t ht h => ?_⟩
    have h3 := h.trans_le (min_le_right _ _)
    dsimp only; rw [he s t ht (h2 t ⟨by linarith, ht.2⟩)]; exact d2 t ht (h.trans_le (min_le_left _ _))

/-- pushing an arc down is a homotopy -/
lemma push_hom (hX : IsOpen X) (hF : IsCompact F) (hFn : F.Nonempty) {γ : ℝ → ℂ} (hγ : OPath F γ) (mγ : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ X) : OHomV X F γ fun t => low (X \ F) (γ t) := by
  have hO : IsOpen (X \ F) := hX.sdiff hF.isClosed
  have hne : (X \ F)ᶜ.Nonempty := hFn.mono fun z hz h => h.2 hz
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ t - (s * gapd (X \ F) (γ t) : ℝ) * I ∈ X \ F := fun s hs t ht => low_mem hO hne ⟨mγ t ht, hγ.avoid t ht⟩ hs
  have hd : ∀ {ε : ℝ} {z : ℂ} {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → z ∈ thickening (ε / 2) F → z - (s * gapd (X \ F) z : ℝ) * I ∈ thickening ε F := fun {ε z s} hs hz => by
    obtain ⟨w, hw, h⟩ := mem_thickening_iff.1 hz
    have h1 : infDist z (X \ F)ᶜ ≤ dist z w := infDist_le_dist_of_mem fun h => h.2 hw
    have h0 : 0 ≤ gapd (X \ F) z := div_nonneg infDist_nonneg (by norm_num)
    have h2 : gapd (X \ F) z ≤ ε / 2 := by unfold gapd at *; linarith [infDist_nonneg (x := z) (s := (X \ F)ᶜ)]
    refine mem_thickening_iff.2 ⟨w, hw, ?_⟩
    have h3 : dist (z - (s * gapd (X \ F) z : ℝ) * I) z ≤ gapd (X \ F) z := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hs.1 h0)]
      nlinarith [hs.2]
    linarith [dist_triangle (z - (s * gapd (X \ F) z : ℝ) * I) z w]
  refine ⟨fun q => γ q.2 - (q.1 * gapd (X \ F) (γ q.2) : ℝ) * I, ⟨?_, fun s hs t ht => (hm s hs t ht).2, fun O hO' hFO => ?_, fun O hO' hFO => ?_⟩,
    fun s hs t ht => (hm s hs t ht).1, fun t ht => by simp, fun t ht => by simp [low]⟩
  · have c1 : ContinuousOn (fun q : ℝ × ℝ => γ q.2) (Icc 0 1 ×ˢ Ioo 0 1) := hγ.cont.comp continuousOn_snd fun q hq => hq.2
    have c2 : ContinuousOn (fun q : ℝ × ℝ => gapd (X \ F) (γ q.2)) (Icc 0 1 ×ˢ Ioo 0 1) := (gapd_cont _).comp_continuousOn c1
    exact c1.sub ((continuous_ofReal.comp_continuousOn (continuousOn_fst.mul c2)).mul continuousOn_const)
  · obtain ⟨ε, e1, e2⟩ := hF.exists_thickening_subset_open hO' hFO
    obtain ⟨d, d1, d2⟩ := hγ.src _ isOpen_thickening (self_subset_thickening (half_pos e1) F)
    exact ⟨d, d1, fun s hs t ht h => e2 (hd hs (d2 t ht h))⟩
  · obtain ⟨ε, e1, e2⟩ := hF.exists_thickening_subset_open hO' hFO
    obtain ⟨d, d1, d2⟩ := hγ.tgt _ isOpen_thickening (self_subset_thickening (half_pos e1) F)
    exact ⟨d, d1, fun s hs t ht h => e2 (hd hs (d2 t ht h))⟩

end MLC.Lm

end PieceA

/-! # Sliding an end along a full continuum -/

noncomputable section PieceB
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM MLC.Annul

namespace MLC.Lm
variable {Y X₁ F₁ : Set ℂ} {φ Θ : ℂ → ℂ}

/-! ## Sliding the end of an arc along a full continuum -/

lemma log_ico {g : ℝ → ℂ} (hg : ContinuousOn g (Ico 0 1)) (h0 : ∀ t ∈ Ico (0 : ℝ) 1, g t ≠ 0) : ∃ l : ℝ → ℂ, ContinuousOn l (Ico 0 1) ∧ ∀ t ∈ Ico (0 : ℝ) 1, exp (l t) = g t := by
  have hm : ∀ t ∈ Iio (1 : ℝ), max 0 t ∈ Ico (0 : ℝ) 1 := fun t ht => ⟨le_max_left _ _, max_lt one_pos ht⟩
  have hs : IsSimplyConnected (Iio (1 : ℝ)) := by
    have : ContractibleSpace (Iio (1 : ℝ)) := (convex_Iio (1 : ℝ)).contractibleSpace ⟨0, one_pos⟩
    exact (inferInstance : SimplyConnectedSpace (Iio (1 : ℝ)))
  obtain ⟨l, l1, l2⟩ := exists_continuousOn_eqOn_exp_comp hs isOpen_Iio (g := fun t => g (max 0 t)) (hg.comp (by fun_prop) hm) (by rintro ⟨t, ht, e⟩; exact h0 _ (hm t ht) e)
  exact ⟨l, l1.mono fun t ht => ht.2, fun t ht => by have := l2 (show t ∈ Iio (1 : ℝ) from ht.2); simpa [max_eq_right ht.1] using this⟩

/-- **two paths that tend to a full continuum `Y` in a thin ring around it, with the same starting point, are homotopic in the ring** -/
theorem end_hom (E : Ext Y φ Θ) {ρ : ℝ} {η η' : ℝ → ℂ} (c : ContinuousOn η (Ico 0 1)) (c' : ContinuousOn η' (Ico 0 1)) (m : ∀ t ∈ Ico (0 : ℝ) 1, η t ∉ Y ∧ ‖Θ (η t)‖ < Real.exp ρ)
    (m' : ∀ t ∈ Ico (0 : ℝ) 1, η' t ∉ Y ∧ ‖Θ (η' t)‖ < Real.exp ρ) (h0 : η 0 = η' 0) (l : ∀ O, IsOpen O → Y ⊆ O → ∃ ε > 0, ∀ t ∈ Ico (0 : ℝ) 1, 1 - t < ε → η t ∈ O)
    (l' : ∀ O, IsOpen O → Y ⊆ O → ∃ ε > 0, ∀ t ∈ Ico (0 : ℝ) 1, 1 - t < ε → η' t ∈ O) :
    ∃ H : ℝ × ℝ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ Ico 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, H (s, t) ∉ Y ∧ ‖Θ (H (s, t))‖ < Real.exp ρ) ∧ (∀ t ∈ Ico (0 : ℝ) 1, H (0, t) = η t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, H (1, t) = η' t) ∧ (∀ s, H (s, 0) = η 0) ∧ ∀ O, IsOpen O → Y ⊆ O → ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, 1 - t < ε → H (s, t) ∈ O := by
  have i0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have key : ∀ η : ℝ → ℂ, ContinuousOn η (Ico 0 1) → (∀ t ∈ Ico (0 : ℝ) 1, η t ∉ Y ∧ ‖Θ (η t)‖ < Real.exp ρ) → ∃ L : ℝ → ℂ, ContinuousOn L (Ico 0 1) ∧ ∀ t ∈ Ico (0 : ℝ) 1, exp (L t) = Θ (η t) := fun η c m =>
    log_ico (fun t ht => (E.Θ_cont (m t ht).1).comp_continuousWithinAt (c t ht)) fun t ht h => by have := E.Θ_norm _ (m t ht).1; rw [h, norm_zero] at this; linarith
  obtain ⟨L, L1, L2⟩ := key η c m
  obtain ⟨M₀, M1, M2₀⟩ := key η' c' m'
  set M : ℝ → ℂ := fun t => M₀ t + (L 0 - M₀ 0)
  have M2 : ∀ t ∈ Ico (0 : ℝ) 1, exp (M t) = Θ (η' t) := fun t ht => by
    simp only [M]; rw [exp_add, exp_sub, L2 0 i0, M2₀ 0 i0, h0, div_self (by have := E.Θ_norm _ (m' 0 i0).1; exact norm_pos_iff.1 (by linarith)), mul_one, M2₀ t ht]
  have hre : ∀ {w v : ℂ}, exp w = v → w.re = Real.log ‖v‖ := fun h => by rw [← h, norm_exp, Real.log_exp]
  have hr : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L t).re ∧ 0 < (M t).re := fun t ht => ⟨by rw [hre (L2 t ht)]; exact Real.log_pos (E.Θ_norm _ (m t ht).1), by rw [hre (M2 t ht)]; exact Real.log_pos (E.Θ_norm _ (m' t ht).1)⟩
  have hb : ∀ {r t : ℝ}, t ∈ Ico (0 : ℝ) 1 → ‖Θ (η t)‖ < Real.exp r → ‖Θ (η' t)‖ < Real.exp r → ∀ s ∈ Icc (0 : ℝ) 1, 1 < ‖exp (((1 - s : ℝ) : ℂ) * L t + (s : ℂ) * M t)‖ ∧ ‖exp (((1 - s : ℝ) : ℂ) * L t + (s : ℂ) * M t)‖ < Real.exp r := fun {r t} ht h1 h2 s hs => by
    rw [← L2 t ht, norm_exp, Real.exp_lt_exp] at h1
    rw [← M2 t ht, norm_exp, Real.exp_lt_exp] at h2
    obtain ⟨h3, h4⟩ := hr t ht
    have e : (((1 - s : ℝ) : ℂ) * L t + (s : ℂ) * M t).re = (1 - s) * (L t).re + s * (M t).re := by simp only [add_re, re_ofReal_mul]
    rw [norm_exp, Real.exp_lt_exp, Real.one_lt_exp_iff, e]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]; constructor <;> linarith
    · constructor <;> nlinarith [hs.2, sub_nonneg.2 hs.2]
  refine ⟨fun q => φ (exp (((1 - q.1 : ℝ) : ℂ) * L q.2 + (q.1 : ℂ) * M q.2)), ?_, fun s hs t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun s => ?_, fun O hO hYO => ?_⟩
  · refine E.φ_diff.continuousOn.comp (continuous_exp.comp_continuousOn ?_) fun q hq => (hb hq.2 (m _ hq.2).2 (m' _ hq.2).2 _ hq.1).1
    have c1 : ContinuousOn (fun q : ℝ × ℝ => L q.2) (Icc 0 1 ×ˢ Ico 0 1) := L1.comp continuousOn_snd fun q hq => hq.2
    have c2 : ContinuousOn (fun q : ℝ × ℝ => M q.2) (Icc 0 1 ×ˢ Ico 0 1) := (M1.add continuousOn_const).comp continuousOn_snd fun q hq => hq.2
    exact ((by fun_prop : Continuous fun q : ℝ × ℝ => ((1 - q.1 : ℝ) : ℂ)).continuousOn.mul c1).add ((by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 : ℂ)).continuousOn.mul c2)
  · have h := hb ht (m t ht).2 (m' t ht).2 s hs
    exact ⟨E.φ_notMem _ h.1, by rw [E.Θ_φ _ h.1]; exact h.2⟩
  · simp [L2 t ht, E.φ_Θ _ (m t ht).1]
  · simp [M2 t ht, E.φ_Θ _ (m' t ht).1]
  · have : ((1 - s : ℝ) : ℂ) * L 0 + (s : ℂ) * M 0 = L 0 := by simp only [M]; push_cast; ring
    dsimp only; rw [this, L2 0 i0, E.φ_Θ _ (m 0 i0).1]
  · obtain ⟨r, r1, r2⟩ := E.far hO hYO
    have h1 : {u | u ∈ Y ∨ ‖Θ u‖ < Real.exp r} ∈ 𝓝ˢ Y := mem_nhdsSet_iff_forall.2 fun x hx => by
      filter_upwards [E.near hx (sub_pos.2 (Real.one_lt_exp_iff.2 r1))] with u hu
      by_cases h : u ∈ Y
      · exact .inl h
      · exact .inr (by linarith [hu h])
    obtain ⟨O', o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 h1
    obtain ⟨d, d1, d2⟩ := l O' o1 o2
    obtain ⟨d', d1', d2'⟩ := l' O' o1 o2
    refine ⟨min d d', lt_min d1 d1', fun s hs t ht h => ?_⟩
    have h2 := (o3 (d2 t ht (h.trans_le (min_le_left _ _)))).resolve_left (m t ht).1
    have h3 := (o3 (d2' t ht (h.trans_le (min_le_right _ _)))).resolve_left (m' t ht).1
    have h4 := hb ht h2 h3 s hs
    exact r2 _ h4.1 h4.2

/-- **sliding an end**: two arcs that agree up to the time `τ`, and then stay in a thin ring around `Y` and tend to `Y`, are homotopic -/
theorem tail_hom (E : Ext Y φ Θ) (hY : Y ⊆ F₁) {ρ τ : ℝ} (hA : ∀ z ∉ Y, ‖Θ z‖ < Real.exp ρ → z ∈ X₁ \ F₁) (h0 : 0 < τ) (h1 : τ < 1) {γ γ' : ℝ → ℂ} (c : ContinuousOn γ (Ioo 0 1)) (c' : ContinuousOn γ' (Ioo 0 1))
    (e : ∀ t ∈ Ioc 0 τ, γ t = γ' t) (m : ∀ t ∈ Ioc 0 τ, γ t ∈ X₁ \ F₁) (hs : ∀ O, IsOpen O → F₁ ⊆ O → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < ε → γ t ∈ O)
    (r : ∀ t ∈ Ico τ 1, γ t ∉ Y ∧ ‖Θ (γ t)‖ < Real.exp ρ) (r' : ∀ t ∈ Ico τ 1, γ' t ∉ Y ∧ ‖Θ (γ' t)‖ < Real.exp ρ)
    (l : ∀ O, IsOpen O → Y ⊆ O → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < ε → γ t ∈ O) (l' : ∀ O, IsOpen O → Y ⊆ O → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < ε → γ' t ∈ O) : OHomV X₁ F₁ γ γ' := by
  have hτ : 0 < 1 - τ := by linarith
  set j : ℝ → ℝ := fun t => τ + (1 - τ) * t
  have j1 : ∀ t ∈ Ico (0 : ℝ) 1, j t ∈ Ico τ 1 := fun t ht => ⟨by simp only [j]; nlinarith [ht.1], by simp only [j]; nlinarith [ht.2]⟩
  have j2 : ∀ t ∈ Ico (0 : ℝ) 1, j t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨h0.trans_le (j1 t ht).1, (j1 t ht).2⟩
  have jc : Continuous j := by fun_prop
  have jl : ∀ γ : ℝ → ℂ, (∀ O, IsOpen O → Y ⊆ O → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < ε → γ t ∈ O) → ∀ O, IsOpen O → Y ⊆ O → ∃ ε > 0, ∀ t ∈ Ico (0 : ℝ) 1, 1 - t < ε → γ (j t) ∈ O := fun γ l O hO hYO => by
    obtain ⟨d, d1, d2⟩ := l O hO hYO
    exact ⟨d, d1, fun t ht h => d2 _ (j2 t ht) (by simp only [j]; nlinarith [ht.2])⟩
  obtain ⟨H, a1, a2, a3, a4, a5, a6⟩ := end_hom E (c.comp jc.continuousOn j2) (c'.comp jc.continuousOn j2) (fun t ht => r _ (j1 t ht)) (fun t ht => r' _ (j1 t ht)) (by simp only [comp, j, mul_zero, add_zero]; exact e τ ⟨h0, le_rfl⟩) (jl γ l) (jl γ' l')
  set k : ℝ → ℝ := fun t => (t - τ) / (1 - τ)
  have k1 : ∀ t ∈ Ioo (0 : ℝ) 1, τ ≤ t → k t ∈ Ico (0 : ℝ) 1 := fun t ht h => ⟨div_nonneg (by linarith) hτ.le, (div_lt_one hτ).2 (by linarith [ht.2])⟩
  have kj : ∀ t, j (k t) = t := fun t => by simp only [j, k]; field_simp; ring
  have key : ∀ (P : ℝ → ℂ → Prop), (∀ t ∈ Ioo (0 : ℝ) 1, t ≤ τ → P t (γ t)) → (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, τ ≤ t → P t (H (s, k t))) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, P t (if t ≤ τ then γ t else H (s, k t)) := fun P p1 p2 s hs t ht => by
    split_ifs with h
    · exact p1 t ht h
    · exact p2 s hs t ht (not_le.1 h).le
  refine ⟨fun q => if q.2 ≤ τ then γ q.2 else H (q.1, k q.2), ⟨?_, key (fun _ z => z ∉ F₁) (fun t ht h => (m t ⟨ht.1, h⟩).2) fun s hs t ht h => (hA _ (a2 s hs _ (k1 t ht h)).1 (a2 s hs _ (k1 t ht h)).2).2,
      fun O hO hF => ?_, fun O hO hF => ?_⟩, key (fun _ z => z ∈ X₁) (fun t ht h => (m t ⟨ht.1, h⟩).1) fun s hs t ht h => (hA _ (a2 s hs _ (k1 t ht h)).1 (a2 s hs _ (k1 t ht h)).2).1, fun t ht => ?_, fun t ht => ?_⟩
  · refine glue_on (k := fun q : ℝ × ℝ => q.2) continuous_snd (c.comp continuousOn_snd fun q hq => hq.1.2) (a1.comp (by fun_prop) fun q hq => ⟨hq.1.1, k1 _ hq.1.2 hq.2⟩) ?_
    rintro ⟨s, t⟩ hq (rfl : t = τ)
    have : k t = 0 := by simp [k]
    dsimp only; rw [this, a5]; simp [j]
  · obtain ⟨d, d1, d2⟩ := hs O hO hF
    exact ⟨min d τ, lt_min d1 h0, key (fun t z => t < min d τ → z ∈ O) (fun t ht _ h => d2 t ht (h.trans_le (min_le_left _ _))) fun s hs t ht h h' => absurd (h'.trans_le (min_le_right _ _)) (not_lt.2 h)⟩
  · obtain ⟨d, d1, d2⟩ := a6 O hO (hY.trans hF)
    refine ⟨min d 1 * (1 - τ), mul_pos (lt_min d1 one_pos) hτ, key (fun t z => 1 - t < min d 1 * (1 - τ) → z ∈ O) (fun t ht h h' => ?_) fun s hs t ht h h' => d2 s hs _ (k1 t ht h) ?_⟩
    · nlinarith [min_le_right d 1]
    · have h2 : 1 - k t = (1 - t) / (1 - τ) := by simp only [k]; field_simp; ring
      rw [h2, div_lt_iff₀ hτ]; exact h'.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.le)
  · dsimp only; split_ifs with h
    · rfl
    · rw [a3 _ (k1 t ht (not_le.1 h).le), comp, kj]
  · dsimp only; split_ifs with h
    · exact e t ⟨ht.1, h⟩
    · rw [a4 _ (k1 t ht (not_le.1 h).le), comp, kj]

end MLC.Lm

end PieceB

/-! # Definitions; ends of arcs; what is not aligned -/

noncomputable section PieceD
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM

namespace MLC.Lm

/-! ## Definitions -/

/-- `γ` and `δ` are properly homotopic in the open surface `V`: the homotopy leaves every compact subset of `V` at both ends, uniformly. The ends may slide along the ideal boundary. -/
def PHom (V : Set ℂ) (γ δ : ℝ → ℂ) : Prop :=
  ∃ H : ℝ × ℝ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ V) ∧
    (∀ K ⊆ V, IsCompact K → ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, t < ε ∨ 1 - t < ε → H (s, t) ∉ K) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = γ t) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = δ t

/-- `γ t` tends to the set `C` as `t → 0` -/
def Starts (γ : ℝ → ℂ) (C : Set ℂ) : Prop := ∀ O, IsOpen O → C ⊆ O → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < ε → γ t ∈ O

/-- `γ` is an open path of `V` from `C` to `C'` -/
structure Joins (V C C' : Set ℂ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Ioo 0 1)
  mem : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ V
  src : Starts γ C
  tgt : Starts (flip γ) C'

/-- `γ` can be moved into any neighbourhood of the ideal boundary of `V` -/
def Triv (V : Set ℂ) (γ : ℝ → ℂ) : Prop := ∀ K ⊆ V, IsCompact K → ∃ δ, PHom V γ δ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ K

/-! ## Ends -/

lemma phom_of {X F : Set ℂ} {γ δ : ℝ → ℂ} (h : OHomV X F γ δ) : PHom (X \ F) γ δ := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h
  refine ⟨H, h1.cont, fun s hs t ht => ⟨h2 s hs t ht, h1.avoid s hs t ht⟩, fun K hK hKc => ?_, h3, h4⟩
  have hF : F ⊆ Kᶜ := fun z hz h => (hK h).2 hz
  obtain ⟨a, a1, a2⟩ := h1.src _ hKc.isClosed.isOpen_compl hF
  obtain ⟨b, b1, b2⟩ := h1.tgt _ hKc.isClosed.isOpen_compl hF
  exact ⟨min a b, lt_min a1 b1, fun s hs t ht h => h.elim (fun h => a2 s hs t ht (h.trans_le (min_le_left _ _))) fun h => b2 s hs t ht (h.trans_le (min_le_right _ _))⟩

variable {X F C C' : Set ℂ} {γ δ : ℝ → ℂ}

/-- a wall in `X \ F` around a compact part `C` of `F` -/
lemma exists_wall (hX : IsOpen X) (hC : IsCompact C) (hCF : C ⊆ F) (hFX : F ⊆ X) (hF' : IsClosed (F \ C)) {O : Set ℂ} (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ U K, IsOpen U ∧ C ⊆ U ∧ U ⊆ O ∧ Disjoint (closure U) (F \ C) ∧ IsCompact K ∧ K ⊆ X \ F ∧ ∀ S : Set ℂ, IsPreconnected S → Disjoint S K → (S ∩ U).Nonempty → S ⊆ U := by
  obtain ⟨L, l1, l2, l3⟩ := exists_compact_between hC ((hO.inter hX).inter hF'.isOpen_compl) (subset_inter (subset_inter hCO (hCF.trans hFX)) fun z hz h => h.2 hz)
  refine ⟨interior L, L \ interior L, isOpen_interior, l2, interior_subset.trans (l3.trans (inter_subset_left.trans inter_subset_left)),
    disjoint_left.2 fun z hz h => (l3 (closure_minimal interior_subset l1.isClosed hz)).2 h, l1.diff isOpen_interior, fun z hz => ⟨(l3 hz.1).1.2, fun h => (l3 hz.1).2 ⟨h, fun h' => hz.2 (l2 h')⟩⟩, fun S hS hd hn => ?_⟩
  refine hS.subset_left_of_subset_union isOpen_interior l1.isClosed.isOpen_compl (disjoint_left.2 fun z hz h => h (interior_subset hz)) (fun z hz => ?_) hn
  by_cases h : z ∈ L
  · exact .inl (by_contra fun h' => disjoint_left.1 hd hz ⟨h, h'⟩)
  · exact .inr h

/-- **a proper homotopy does not change the end component** -/
lemma starts_of (hX : IsOpen X) (hC : IsCompact C) (hCF : C ⊆ F) (hFX : F ⊆ X) (hF' : IsClosed (F \ C)) (h : PHom (X \ F) γ δ) (hγ : Starts γ C) : Starts δ C := fun O hO hCO => by
  obtain ⟨U, K, u1, u2, u3, -, k1, k2, k3⟩ := exists_wall hX hC hCF hFX hF' hO hCO
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨a, a1, a2⟩ := h3 K k2 k1
  obtain ⟨b, b1, b2⟩ := hγ U u1 u2
  refine ⟨min a b, lt_min a1 b1, fun t ht hlt => u3 ?_⟩
  have h6 := k3 ((fun s => H (s, t)) '' Icc 0 1) (isPreconnected_Icc.image _ (h1.comp (by fun_prop) fun s hs => ⟨hs, ht⟩))
    (disjoint_left.2 (by rintro _ ⟨s, hs, rfl⟩; exact a2 s hs t ht (.inl (hlt.trans_le (min_le_left _ _)))))
    ⟨γ t, ⟨0, ⟨le_rfl, zero_le_one⟩, h4 t ht⟩, b2 t ht (hlt.trans_le (min_le_right _ _))⟩
  exact h6 ⟨1, ⟨zero_le_one, le_rfl⟩, h5 t ht⟩

lemma phom_flip {V : Set ℂ} (h : PHom V γ δ) : PHom V (flip γ) (flip δ) := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  have io : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → 1 - t ∈ Ioo (0 : ℝ) 1 := fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun q => H (q.1, 1 - q.2), h1.comp (by fun_prop) fun q hq => ⟨hq.1, io hq.2⟩, fun s hs t ht => h2 s hs _ (io ht), fun K hK hKc => ?_, fun t ht => h4 _ (io ht), fun t ht => h5 _ (io ht)⟩
  obtain ⟨e, e1, e2⟩ := h3 K hK hKc
  exact ⟨e, e1, fun s hs t ht h => e2 s hs _ (io ht) (h.elim (fun h => .inr (by linarith)) fun h => .inl h)⟩

/-- the two ends of a path are in one component of a neighbourhood -/
lemma path_conn {γ : ℝ → ℂ} (h : ContinuousOn γ (Ioo 0 1)) : IsPreconnected (γ '' Ioo 0 1) := isPreconnected_Ioo.image _ h

/-- an arc with its ends at two different components is not trivial -/
lemma not_triv (hX : IsOpen X) (hC : IsCompact C) (hCF : C ⊆ F) (hFX : F ⊆ X) (hF' : IsClosed (F \ C)) (hC' : IsCompact C') (hCF' : C' ⊆ F) (hF'' : IsClosed (F \ C')) (hd : Disjoint C C')
    (hγ : Starts γ C) (hγ' : Starts (flip γ) C') : ¬ Triv (X \ F) γ := fun h => by
  obtain ⟨U, K, u1, u2, -, u4, k1, k2, k3⟩ := exists_wall hX hC hCF hFX hF' isOpen_univ (subset_univ C)
  obtain ⟨δ, d1, d2⟩ := h K k2 k1
  have e1 := starts_of hX hC hCF hFX hF' d1 hγ
  have e2 := starts_of hX hC' hCF' hFX hF'' (phom_flip d1) hγ'
  obtain ⟨H, h1, h2, -, -, h5⟩ := d1
  have hδ : ContinuousOn δ (Ioo 0 1) := (h1.comp (g := H) (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩).congr fun t ht => (h5 t ht).symm
  have hs : ∀ a > 0, min (a / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 ∧ min (a / 2) (1 / 2) < a := fun a ha => ⟨⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, (min_le_left _ _).trans_lt (by linarith)⟩
  obtain ⟨a, a1, a2⟩ := e1 U u1 u2
  -- the whole arc is inside the wall, and its other end is outside
  have h6 := k3 _ (path_conn hδ) (disjoint_left.2 (by rintro _ ⟨t, ht, rfl⟩; exact d2 t ht)) ⟨_, ⟨_, (hs a a1).1, rfl⟩, a2 _ (hs a a1).1 (hs a a1).2⟩
  have h7 : C' ⊆ (closure U)ᶜ := fun z hz h => disjoint_left.1 u4 h ⟨hCF' hz, disjoint_right.1 hd hz⟩
  obtain ⟨b, b1, b2⟩ := e2 _ isClosed_closure.isOpen_compl h7
  have hb := (hs b b1).1
  exact b2 _ hb (hs b b1).2 (subset_closure (h6 ⟨_, ⟨by linarith [hb.2], by linarith [hb.1]⟩, rfl⟩))

/-- arcs with the first ends at different components are not homotopic -/
lemma not_phom (hX : IsOpen X) (hC : IsCompact C) (hCF : C ⊆ F) (hFX : F ⊆ X) (hF' : IsClosed (F \ C)) (hC' : IsCompact C') (hd : Disjoint C C') (hγ : Starts γ C) (hδ : Starts δ C') : ¬ PHom (X \ F) γ δ := fun h => by
  obtain ⟨U, V, u1, v1, u2, v2, h1⟩ := SeparatedNhds.of_isCompact_isCompact hC hC' hd
  obtain ⟨a, a1, a2⟩ := starts_of hX hC hCF hFX hF' h hγ U u1 u2
  obtain ⟨b, b1, b2⟩ := hδ V v1 v2
  have ht : min (min a b / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
  have h3 : min (min a b / 2) (1 / 2) < min a b := (min_le_left _ _).trans_lt (by linarith [lt_min a1 b1])
  exact disjoint_left.1 h1 (a2 _ ht (h3.trans_le (min_le_left _ _))) (b2 _ ht (h3.trans_le (min_le_right _ _)))

/-- `γ` can be moved into any neighbourhood of the closure of a connected subset `T` of `L \ F`. (This asks for less than neighbourhoods of `T` itself, and `T` does not have to connect two components of `F`; so `¬ AlignedWith` is the strongest reading of "not aligned".) -/
def AlignedWith (X F L : Set ℂ) (γ : ℝ → ℂ) : Prop := ∃ T ⊆ L \ F, IsPreconnected T ∧ ∀ N, IsOpen N → closure T ⊆ N → ∃ δ, PHom (X \ F) γ δ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ N

/-- **an arc between components on different sides of `0 ∈ F` is not aligned with the real line** -/
theorem not_aligned (hX : IsOpen X) (hFX : F ⊆ X) (hC : IsCompact C) (hCF : C ⊆ F) (hF' : IsClosed (F \ C)) (hC' : IsCompact C') (hCF' : C' ⊆ F) (hF'' : IsClosed (F \ C')) (h0 : (0 : ℂ) ∈ F)
    (hn : ∀ x : ℝ, (x : ℂ) ∈ C → x < 0) (hp : ∀ x : ℝ, (x : ℂ) ∈ C' → 0 < x) (hγ : Starts γ C) (hγ' : Starts (flip γ) C') : ¬ AlignedWith X F {z | z.im = 0} γ := by
  rintro ⟨T, t1, t2, t3⟩
  have hre : ∀ {z : ℂ}, z.im = 0 → z = (z.re : ℂ) := fun h => by apply Complex.ext <;> simp [h]
  -- `T` is on one side of `0`
  have side : (∀ z ∈ T, z.re < 0) ∨ ∀ z ∈ T, 0 < z.re := by
    have h1 : ∀ z ∈ T, z.re ≠ 0 := fun z hz h => (t1 hz).2 (by rw [hre (t1 hz).1, h]; exact h0)
    by_contra! h
    obtain ⟨⟨z, z1, z2⟩, w, w1, w2⟩ := h
    obtain ⟨v, v1, v2⟩ := (t2.image _ Complex.continuous_re.continuousOn).ordConnected.out ⟨w, w1, rfl⟩ ⟨z, z1, rfl⟩ ⟨w2, z2⟩
    exact h1 v v1 v2
  -- so its closure does not meet one of the two components
  have key : ∀ (C : Set ℂ) (γ : ℝ → ℂ), IsCompact C → C ⊆ F → IsClosed (F \ C) → Starts γ C → Disjoint (closure T) C → (∀ N, IsOpen N → closure T ⊆ N → ∃ δ, PHom (X \ F) γ δ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ N) → False := fun C γ hC hCF hF' hγ hd t3 => by
    obtain ⟨V, U, v1, u1, v2, u2, h1⟩ := SeparatedNhds.of_isCompact_isClosed hC isClosed_closure hd.symm
    obtain ⟨δ, d1, d2⟩ := t3 U u1 u2
    obtain ⟨a, a1, a2⟩ := starts_of hX hC hCF hFX hF' d1 hγ V v1 v2
    have ht : min (a / 2) (1 / 2) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩
    exact disjoint_left.1 h1 (a2 _ ht ((min_le_left _ _).trans_lt (by linarith))) (d2 _ ht)
  rcases side with h | h
  · refine key C' (flip γ) hC' hCF' hF'' hγ' (disjoint_left.2 fun z hz hz' => ?_) fun N hN hT => ?_
    · have h1 : closure T ⊆ {z | z.im = 0} ∩ {z | z.re ≤ 0} := closure_minimal (fun z hz => ⟨(t1 hz).1, (h z hz).le⟩) ((isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_re continuous_const))
      have h2 := hp z.re (hre (h1 hz).1 ▸ hz')
      exact absurd (h1 hz).2 (not_le.2 h2)
    · obtain ⟨δ, d1, d2⟩ := t3 N hN hT
      exact ⟨_, phom_flip d1, fun t ht => d2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩
  · refine key C γ hC hCF hF' hγ (disjoint_left.2 fun z hz hz' => ?_) t3
    have h1 : closure T ⊆ {z | z.im = 0} ∩ {z | 0 ≤ z.re} := closure_minimal (fun z hz => ⟨(t1 hz).1, (h z hz).le⟩) ((isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re))
    have h2 := hn z.re (hre (h1 hz).1 ▸ hz')
    exact absurd (h1 hz).2 (not_le.2 h2)

end MLC.Lm

end PieceD

/-! # Real segments and their lifts -/

noncomputable section PieceR
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM

namespace MLC.Lm

/-! ## Gaps of the real line and real arcs -/

/-- the real segment from `x` to `y`, as an open path -/
def seg (x y : ℝ) (t : ℝ) : ℂ := ((x + (y - x) * t : ℝ) : ℂ)

/-- `(x, y)` is a bounded component of `ℝ \ F` -/
def RGap (F : Set ℂ) (x y : ℝ) : Prop := x < y ∧ (x : ℂ) ∈ F ∧ (y : ℂ) ∈ F ∧ ∀ z ∈ Ioo x y, (z : ℂ) ∉ F

variable {X F X₁ F₁ : Set ℂ} {x y : ℝ}

lemma aff_mem (h : x < y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : x + (y - x) * t ∈ Ioo x y := ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
lemma seg_cont (x y : ℝ) : Continuous (seg x y) := by unfold seg; fun_prop
lemma seg_inj (h : x < y) : Injective (seg x y) := fun s t e => by
  have h1 : x + (y - x) * s = x + (y - x) * t := ofReal_injective e
  exact mul_left_cancel₀ (sub_pos.2 h).ne' (by linarith)
lemma seg_img (h : x < y) : seg x y '' Ioo 0 1 = (fun u : ℝ => (u : ℂ)) '' Ioo x y := by
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, aff_mem h ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have h0 := sub_pos.2 h
    refine ⟨(u - x) / (y - x), ⟨div_pos (by linarith [hu.1]) h0, (div_lt_one h0).2 (by linarith [hu.2])⟩, ?_⟩
    simp only [seg]; congr 1; field_simp; ring
lemma seg_flip (x y : ℝ) : AlignM.flip (seg x y) = seg y x := by funext t; simp only [AlignM.flip, seg]; congr 1; ring

/-- a monotone or not: two real paths through the same gap are homotopic -/
lemma real_hom (hx : (x : ℂ) ∈ F) (hy : (y : ℂ) ∈ F) (hm : ∀ z ∈ uIoo x y, (z : ℂ) ∈ X \ F) {κ κ' : ℝ → ℝ} (c : ContinuousOn κ (Ioo 0 1)) (c' : ContinuousOn κ' (Ioo 0 1)) (m : MapsTo κ (Ioo 0 1) (uIoo x y)) (m' : MapsTo κ' (Ioo 0 1) (uIoo x y))
    (l : Tendsto κ (𝓝[>] 0) (𝓝 x)) (l' : Tendsto κ' (𝓝[>] 0) (𝓝 x)) (r : Tendsto κ (𝓝[<] 1) (𝓝 y)) (r' : Tendsto κ' (𝓝[<] 1) (𝓝 y)) : OHomV X F (fun t => (κ t : ℂ)) fun t => (κ' t : ℂ) := by
  have hc : ∀ {S : Set ℝ} {a b s : ℝ}, Convex ℝ S → a ∈ S → b ∈ S → s ∈ Icc (0 : ℝ) 1 → (1 - s) * a + s * b ∈ S := fun hS ha hb hs => hS ha hb (sub_nonneg.2 hs.2) hs.1 (by ring)
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (((1 - s) * κ t + s * κ' t : ℝ) : ℂ) ∈ X \ F := fun s hs t ht => hm _ (hc (convex_Ioo _ _) (m ht) (m' ht) hs)
  have key : ∀ {p : ℝ}, (p : ℂ) ∈ F → ∀ O, IsOpen O → F ⊆ O → ∃ r > 0, ∀ a ∈ ball p r, ∀ b ∈ ball p r, ∀ s ∈ Icc (0 : ℝ) 1, (((1 - s) * a + s * b : ℝ) : ℂ) ∈ O := fun {p} hp O hO hF => by
    obtain ⟨r, r1, r2⟩ := Metric.isOpen_iff.1 (hO.preimage continuous_ofReal) p (hF hp)
    exact ⟨r, r1, fun a ha b hb s hs => r2 (hc (convex_ball p r) ha hb hs)⟩
  refine ⟨fun q => (((1 - q.1) * κ q.2 + q.1 * κ' q.2 : ℝ) : ℂ), ⟨?_, fun s hs t ht => (h1 s hs t ht).2, fun O hO hF => ?_, fun O hO hF => ?_⟩, fun s hs t ht => (h1 s hs t ht).1, fun t ht => by simp, fun t ht => by simp⟩
  · have c1 : ContinuousOn (fun q : ℝ × ℝ => κ q.2) (Icc 0 1 ×ˢ Ioo 0 1) := c.comp continuousOn_snd fun q hq => hq.2
    have c2 : ContinuousOn (fun q : ℝ × ℝ => κ' q.2) (Icc 0 1 ×ˢ Ioo 0 1) := c'.comp continuousOn_snd fun q hq => hq.2
    exact continuous_ofReal.comp_continuousOn (((continuousOn_const.sub continuousOn_fst).mul c1).add (continuousOn_fst.mul c2))
  · obtain ⟨p, p1, p2⟩ := key hx O hO hF
    obtain ⟨d, d1, d2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem (l (ball_mem_nhds x p1)) (l' (ball_mem_nhds x p1)))
    exact ⟨d, d1, fun s hs t ht h => p2 _ (d2 ⟨ht.1, h⟩).1 _ (d2 ⟨ht.1, h⟩).2 s hs⟩
  · obtain ⟨p, p1, p2⟩ := key hy O hO hF
    obtain ⟨d, d1, d2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem (r (ball_mem_nhds y p1)) (r' (ball_mem_nhds y p1)))
    refine ⟨1 - d, by have : d < 1 := d1; linarith, fun s hs t ht h => ?_⟩
    have ht' : t ∈ Ioo d 1 := ⟨by linarith, ht.2⟩
    exact p2 _ (d2 ht').1 _ (d2 ht').2 s hs

lemma aff_l (x y : ℝ) : Tendsto (fun t : ℝ => x + (y - x) * t) (𝓝[>] 0) (𝓝 x) := by
  have : Tendsto (fun t : ℝ => x + (y - x) * t) (𝓝 0) (𝓝 (x + (y - x) * 0)) := (by fun_prop : Continuous fun t : ℝ => x + (y - x) * t).tendsto 0
  rw [mul_zero, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
lemma aff_r (x y : ℝ) : Tendsto (fun t : ℝ => x + (y - x) * t) (𝓝[<] 1) (𝓝 y) := by
  have : Tendsto (fun t : ℝ => x + (y - x) * t) (𝓝 1) (𝓝 (x + (y - x) * 1)) := (by fun_prop : Continuous fun t : ℝ => x + (y - x) * t).tendsto 1
  rw [mul_one, add_sub_cancel] at this; exact this.mono_left nhdsWithin_le_nhds

/-- a real path through the gap is homotopic to the segment -/
lemma seg_hom (h : RGap F x y) (hX : ∀ z ∈ Ioo x y, (z : ℂ) ∈ X) {κ : ℝ → ℝ} (c : ContinuousOn κ (Ioo 0 1)) (m : MapsTo κ (Ioo 0 1) (Ioo x y)) (l : Tendsto κ (𝓝[>] 0) (𝓝 x)) (r : Tendsto κ (𝓝[<] 1) (𝓝 y)) :
    OHomV X F (fun t => (κ t : ℂ)) (seg x y) :=
  real_hom h.2.1 h.2.2.1 (by rw [uIoo_of_lt h.1]; exact fun z hz => ⟨hX z hz, h.2.2.2 z hz⟩) c (by fun_prop) (by rwa [uIoo_of_lt h.1]) (by rw [uIoo_of_lt h.1]; exact fun t ht => aff_mem h.1 ht) l (aff_l x y) r (aff_r x y)

/-- `ℓ` is a lift of `γ` under `z ↦ z² + c` -/
def IsLift (c : ℂ) (ℓ γ : ℝ → ℂ) : Prop := ContinuousOn ℓ (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, f c (ℓ t) = γ t

/-- **a gap of the preimage is a lift of a gap** -/
theorem gap_lift {c : ℝ} (hF : F₁ = f (c : ℂ) ⁻¹' F) (h : RGap F₁ x y) (h0 : (0 : ℂ) ∈ F₁) (hX : ∀ z ∈ Ioo x y, (z : ℂ) ∈ X₁) :
    ∃ u v, RGap F u v ∧ ∃ ℓ, OHomV X₁ F₁ (seg x y) ℓ ∧ (IsLift c ℓ (seg u v) ∨ IsLift c ℓ (AlignM.flip (seg u v))) := by
  have hf : ∀ z : ℝ, f (c : ℂ) z = ((z ^ 2 + c : ℝ) : ℂ) := fun z => by simp [f]
  have hF' : ∀ z : ℝ, (z : ℂ) ∈ F₁ ↔ ((z ^ 2 + c : ℝ) : ℂ) ∈ F := fun z => by rw [hF, mem_preimage, hf]
  have h0' : (0 : ℝ) ∉ Ioo x y := fun h1 => h.2.2.2 0 h1 (by simpa using h0)
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hsq : ∀ w : ℝ, 0 ≤ w → (√w) ^ 2 = w := fun w hw => Real.sq_sqrt hw
  rcases le_or_gt 0 x with hx | hx'
  · have hu : x ^ 2 + c < y ^ 2 + c := by nlinarith
    have hs : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ x ^ 2 + (y ^ 2 - x ^ 2) * t := fun t ht => by nlinarith [ht.1, mul_pos ht.1 (sub_pos.2 hu)]
    have m : ∀ w ∈ Ioo (x ^ 2) (y ^ 2), √w ∈ Ioo x y := fun w hw => ⟨Real.lt_sqrt_of_sq_lt hw.1, (Real.sqrt_lt' (by linarith)).2 hw.2⟩
    refine ⟨x ^ 2 + c, y ^ 2 + c, ⟨hu, (hF' x).1 h2, (hF' y).1 h3, fun z hz h => ?_⟩, fun t => ((√(x ^ 2 + (y ^ 2 - x ^ 2) * t) : ℝ) : ℂ), ?_, .inl ⟨by fun_prop, fun t ht => ?_⟩⟩
    · have hz' : z - c ∈ Ioo (x ^ 2) (y ^ 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      refine h4 _ (m _ hz') ((hF' _).2 ?_)
      rw [hsq _ ((sq_nonneg x).trans hz'.1.le)]; simpa using h
    · refine (seg_hom ⟨h1, h2, h3, h4⟩ hX (κ := fun t => √(x ^ 2 + (y ^ 2 - x ^ 2) * t)) (by fun_prop) (fun t ht => m _ (aff_mem (by nlinarith) ht)) ?_ ?_).symm
      · have h := (Real.continuous_sqrt.tendsto _).comp (aff_l (x ^ 2) (y ^ 2)); rw [Real.sqrt_sq hx] at h; exact h
      · have h := (Real.continuous_sqrt.tendsto _).comp (aff_r (x ^ 2) (y ^ 2)); rw [Real.sqrt_sq (hx.trans h1.le)] at h; exact h
    · rw [hf, hsq _ (hs t ht), seg]; congr 1; ring
  · have hx := hx'.le
    have hy : y ≤ 0 := by by_contra! hy; exact h0' ⟨hx', hy⟩
    have hu : y ^ 2 + c < x ^ 2 + c := by nlinarith
    have m : ∀ w ∈ Ioo (y ^ 2) (x ^ 2), -√w ∈ Ioo x y := fun w hw => by
      have a1 : √w < -x := (Real.sqrt_lt' (by linarith)).2 (by rw [neg_sq]; exact hw.2)
      have a2 : -y < √w := Real.lt_sqrt_of_sq_lt (by rw [neg_sq]; exact hw.1)
      constructor <;> linarith
    have hs : ∀ t ∈ Ioo (0 : ℝ) 1, x ^ 2 + (y ^ 2 - x ^ 2) * t ∈ Ioo (y ^ 2) (x ^ 2) := fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    refine ⟨y ^ 2 + c, x ^ 2 + c, ⟨hu, (hF' y).1 h3, (hF' x).1 h2, fun z hz h => ?_⟩, fun t => ((-√(x ^ 2 + (y ^ 2 - x ^ 2) * t) : ℝ) : ℂ), ?_, .inr ⟨by fun_prop, fun t ht => ?_⟩⟩
    · have hz' : z - c ∈ Ioo (y ^ 2) (x ^ 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      refine h4 _ (m _ hz') ((hF' _).2 ?_)
      rw [neg_sq, hsq _ ((sq_nonneg y).trans hz'.1.le)]; simpa using h
    · refine (seg_hom ⟨h1, h2, h3, h4⟩ hX (κ := fun t => -√(x ^ 2 + (y ^ 2 - x ^ 2) * t)) (by fun_prop) (fun t ht => m _ (hs t ht)) ?_ ?_).symm
      · have h := ((Real.continuous_sqrt.tendsto _).comp (aff_l (x ^ 2) (y ^ 2))).neg; rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hx, neg_neg] at h; exact h
      · have h := ((Real.continuous_sqrt.tendsto _).comp (aff_r (x ^ 2) (y ^ 2))).neg; rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hy, neg_neg] at h; exact h
    · rw [hf, neg_sq, hsq _ ((sq_nonneg y).trans (hs t ht).1.le), seg_flip, seg]; congr 1; ring

/-- finitely many gaps -/
theorem gaps_fin {ι : Type*} [Finite ι] {C : ι → Set ℂ} (hF : F = ⋃ i, C i) (ho : ∀ i, OrdConnected {x : ℝ | (x : ℂ) ∈ C i}) : {q : ℝ × ℝ | RGap F q.1 q.2}.Finite := by
  rcases isEmpty_or_nonempty ι with h0 | h0
  · have : {q : ℝ × ℝ | RGap F q.1 q.2} = ∅ := eq_empty_of_forall_notMem fun q hq => by have := hq.2.1; rw [hF] at this; obtain ⟨i, -⟩ := mem_iUnion.1 this; exact h0.elim i
    rw [this]; exact finite_empty
  have h : ∀ q ∈ {q : ℝ × ℝ | RGap F q.1 q.2}, ∃ i, (q.1 : ℂ) ∈ C i := fun q hq => by have := hq.2.1; rw [hF] at this; exact mem_iUnion.1 this
  choose! g hg using h
  refine Set.Finite.of_injOn (f := g) (t := univ) (mapsTo_univ _ _) ?_ finite_univ
  have hle : ∀ p ∈ {q : ℝ × ℝ | RGap F q.1 q.2}, ∀ q ∈ {q : ℝ × ℝ | RGap F q.1 q.2}, g p = g q → q.1 ≤ p.1 := fun p hp q hq e => by
    by_contra! h
    have h1 : p.2 ≤ q.1 := by by_contra! h2; exact hp.2.2.2 _ ⟨h, h2⟩ hq.2.1
    have h2 : (((p.1 + p.2) / 2 : ℝ) : ℂ) ∈ C (g p) := (ho (g p)).out (hg p hp) (e ▸ hg q hq) ⟨by linarith [hp.1], by linarith [hp.1]⟩
    exact hp.2.2.2 _ ⟨by linarith [hp.1], by linarith [hp.1]⟩ (hF ▸ mem_iUnion.2 ⟨_, h2⟩)
  intro p hp q hq e
  have h1 : p.1 = q.1 := le_antisymm (hle q hq p hp e.symm) (hle p hp q hq e)
  refine Prod.ext h1 ?_
  rcases lt_trichotomy p.2 q.2 with h | h | h
  · exact absurd hp.2.2.1 (hq.2.2.2 _ ⟨h1 ▸ hp.1, h⟩)
  · exact h
  · exact absurd hq.2.2.1 (hp.2.2.2 _ ⟨h1 ▸ hq.1, h⟩)

end MLC.Lm

end PieceR

/-! # The simple arc below -/

noncomputable section PieceU
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM

namespace MLC.Lm
variable {X F : Set ℂ}

/-- first the real segment from `xa` to `p`, then `m`, then the real segment from `q` to `xb` -/
def bump (xa p q xb : ℝ) (m : ℝ → ℂ) (t : ℝ) : ℂ := if t ≤ 1 / 3 then ((xa + (p - xa) * (3 * t) : ℝ) : ℂ) else if t ≤ 2 / 3 then m t else ((q + (xb - q) * (3 * t - 2) : ℝ) : ℂ)

section
variable {xa p q xb : ℝ} {m : ℝ → ℂ}

lemma bump_l {t : ℝ} (h : t ≤ 1 / 3) : bump xa p q xb m t = ((xa + (p - xa) * (3 * t) : ℝ) : ℂ) := by rw [bump, ite_eq_left h]
lemma bump_m (h1 : m (1 / 3) = p) {t : ℝ} (h : 1 / 3 ≤ t) (h' : t ≤ 2 / 3) : bump xa p q xb m t = m t := by
  rcases h.eq_or_lt with rfl | h
  · rw [bump_l le_rfl, h1]; norm_num
  · rw [bump, ite_eq_right (not_le.2 h), ite_eq_left h']
lemma bump_r (h2 : m (2 / 3) = q) {t : ℝ} (h : 2 / 3 ≤ t) : bump xa p q xb m t = ((q + (xb - q) * (3 * t - 2) : ℝ) : ℂ) := by
  rcases h.eq_or_lt with rfl | h
  · rw [bump, ite_eq_right (by norm_num), ite_eq_left le_rfl, h2]; norm_num
  · rw [bump, ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]

/-- continuous gluing of three pieces -/
lemma cont3 {g₁ g₂ g₃ : ℝ → ℂ} {S : Set ℝ} (c1 : ContinuousOn g₁ (S ∩ Iic (1 / 3))) (c2 : ContinuousOn g₂ (Icc (1 / 3) (2 / 3))) (c3 : ContinuousOn g₃ (S ∩ Ici (2 / 3))) (e1 : g₁ (1 / 3) = g₂ (1 / 3)) (e2 : g₂ (2 / 3) = g₃ (2 / 3)) :
    ContinuousOn (fun t => if t ≤ 1 / 3 then g₁ t else if t ≤ 2 / 3 then g₂ t else g₃ t) S := by
  refine glue_on (k := fun t : ℝ => t) continuous_id c1 ?_ ?_
  · refine glue_on (k := fun t : ℝ => t) continuous_id (c2.mono fun t ht => ⟨ht.1.2, ht.2⟩) (c3.mono fun t ht => ⟨ht.1.1, ht.2⟩) ?_
    rintro t - (rfl : t = 2 / 3); exact e2
  · rintro t - (rfl : t = 1 / 3); rw [ite_eq_left (by norm_num)]; exact e1

lemma bump_cont (hm : ContinuousOn m (Icc (1 / 3) (2 / 3))) (h1 : m (1 / 3) = p) (h2 : m (2 / 3) = q) : ContinuousOn (bump xa p q xb m) univ :=
  cont3 (by fun_prop) hm (by fun_prop) (by rw [h1]; norm_num) (by rw [h2]; norm_num)

lemma bump_all {Q : ℂ → Prop} (hap : xa < p) (hqb : q < xb) (h1 : m (1 / 3) = p) (h2 : m (2 / 3) = q) (l : ∀ x ∈ Ioc xa p, Q (x : ℂ)) (r : ∀ x ∈ Ico q xb, Q (x : ℂ)) (hm : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), Q (m t)) :
    ∀ t ∈ Ioo (0 : ℝ) 1, Q (bump xa p q xb m t) := fun t ht => by
  rcases le_total t (1 / 3) with h | h
  · rw [bump_l h]; exact l _ ⟨by nlinarith [ht.1], by nlinarith⟩
  rcases le_total t (2 / 3) with h' | h'
  · rw [bump_m h1 h h']; exact hm t ⟨h, h'⟩
  · rw [bump_r h2 h']; exact r _ ⟨by nlinarith, by nlinarith [ht.2]⟩

lemma bump_opath (hap : xa < p) (hqb : q < xb) (hm : ContinuousOn m (Icc (1 / 3) (2 / 3))) (h1 : m (1 / 3) = p) (h2 : m (2 / 3) = q) (ha : (xa : ℂ) ∈ F) (hb : (xb : ℂ) ∈ F)
    (l : ∀ x ∈ Ioc xa p, (x : ℂ) ∉ F) (r : ∀ x ∈ Ico q xb, (x : ℂ) ∉ F) (hmF : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), m t ∉ F) : OPath F (bump xa p q xb m) := by
  have hc := (bump_cont (xa := xa) (xb := xb) hm h1 h2)
  have e0 : bump xa p q xb m 0 = xa := by rw [bump_l (by norm_num)]; norm_num
  have e1 : bump xa p q xb m 1 = xb := by rw [bump_r h2 (by norm_num)]; norm_num
  have hc' : Continuous (bump xa p q xb m) := continuousOn_univ.1 hc
  refine ⟨hc'.continuousOn, bump_all (Q := (· ∉ F)) hap hqb h1 h2 l r hmF, fun O hO hF => ?_, fun O hO hF => ?_⟩
  · obtain ⟨d, d1, d2⟩ := Metric.isOpen_iff.1 (hO.preimage hc') 0 (by rw [mem_preimage, e0]; exact hF ha)
    exact ⟨d, d1, fun t ht h => d2 (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact h)⟩
  · obtain ⟨d, d1, d2⟩ := Metric.isOpen_iff.1 (hO.preimage hc') 1 (by rw [mem_preimage, e1]; exact hF hb)
    exact ⟨d, d1, fun t ht h => d2 (by rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht.2])]; exact h)⟩
end

/-- the lower half of `X \ F` -/
def Wl (X F : Set ℂ) : Set ℂ := (X \ F) ∩ {z | z.im < 0}

/-- what is used of `X`, `F` -/
structure Half (X F : Set ℂ) : Prop where
  opn : IsOpen X
  cpt : IsCompact F
  ne : F.Nonempty
  conn : IsPreconnected (Wl X F)
  hull : Unif.Hull (Wl X F)

namespace Half
variable (H : Half X F)
include H
lemma opn' : IsOpen (X \ F) := H.opn.sdiff H.cpt.isClosed
lemma ne' : (X \ F)ᶜ.Nonempty := H.ne.mono fun _ hz h => h.2 hz
lemma wopn : IsOpen (Wl X F) := H.opn'.inter (isOpen_lt continuous_im continuous_const)
lemma low_w {z : ℂ} (hz : z ∈ X \ F) (h : z.im ≤ 0) : low (X \ F) z ∈ Wl X F := ⟨low_mem' H.opn' H.ne' hz, by rw [mem_ofPred_eq, low_im]; linarith [gapd_pos H.opn' H.ne' hz]⟩
omit H in
lemma low_F {z : ℂ} (hz : z ∈ F) : low (X \ F) z = z := by
  have : gapd (X \ F) z = 0 := by rw [gapd, infDist_zero_of_mem (show z ∈ (X \ F)ᶜ from fun h => h.2 hz), zero_div]
  simp [low, this]

variable {xa xb s₁ s₂ : ℝ}

/-- **the simple arc `u`** below the real line, from the gap on the left to the gap on the right -/
theorem exists_u (ha : (xa : ℂ) ∈ F) (hb : (xb : ℂ) ∈ F) (h1 : xa < s₁) (h12 : s₁ < s₂) (h2 : s₂ < xb) (l : ∀ x ∈ Ioc xa s₁, (x : ℂ) ∈ X \ F) (r : ∀ x ∈ Ico s₂ xb, (x : ℂ) ∈ X \ F) :
    ∃ p q : ℝ, ∃ u : ℝ → ℂ, p ∈ Ioc xa s₁ ∧ q ∈ Ico s₂ xb ∧ ContinuousOn u (Ioo 0 1) ∧ InjOn u (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ Wl X F) ∧
      (∀ t ∈ Ioc (0 : ℝ) (1 / 3), u t = low (X \ F) ((xa + (p - xa) * (3 * t) : ℝ) : ℂ)) ∧ ∀ t ∈ Ico (2 / 3 : ℝ) 1, u t = low (X \ F) ((q + (xb - q) * (3 * t - 2) : ℝ) : ℂ) := by
  set g : ℝ → ℂ := fun x => low (X \ F) (x : ℂ) with hg
  have gc : Continuous g := (low_cont _).comp continuous_ofReal
  have gre : ∀ x, (g x).re = x := fun x => by simp [g, low_re]
  have gW : ∀ x : ℝ, (x : ℂ) ∈ X \ F → g x ∈ Wl X F := fun x hx => H.low_w hx (by simp)
  have g0 : ∀ x : ℝ, (x : ℂ) ∈ F → g x ∉ Wl X F := fun x hx h => by simp only [g] at h; rw [low_F hx] at h; exact h.1.2 hx
  have hj : JoinedIn (Wl X F) (g s₁) (g s₂) := (H.wopn.isConnected_iff_isPathConnected.1 ⟨⟨_, gW _ (l _ ⟨h1, le_rfl⟩)⟩, H.conn⟩).joinedIn _ (gW _ (l _ ⟨h1, le_rfl⟩)) _ (gW _ (r _ ⟨le_rfl, h2⟩))
  obtain ⟨A, hA, γ, a, b, hab, c1, c2, c3, c4, c5⟩ := PlaneRest.arc_of_path hj
  have hγW : ∀ t ∈ Icc a b, γ t ∈ Wl X F := fun t ht => hA (c5 ▸ mem_image_of_mem γ ht)
  -- the last point on the left curve
  have hcl : ∀ S : Set ℝ, IsClosed S → ∀ a' b', a ≤ a' → b' ≤ b → IsCompact {t ∈ Icc a' b' | (γ t).re ∈ S ∧ γ t = g (γ t).re} := fun S hS a' b' ha' hb' => by
    have hc := c1.mono (Icc_subset_Icc ha' hb')
    have hr : ContinuousOn (fun t => (γ t).re) (Icc a' b') := continuous_re.comp_continuousOn hc
    have e : {t ∈ Icc a' b' | (γ t).re ∈ S ∧ γ t = g (γ t).re} = Icc a' b' ∩ (fun t => ((γ t).re, γ t - g (γ t).re)) ⁻¹' (S ×ˢ {0}) := by
      ext t; simp [sub_eq_zero]
    rw [e]
    exact isCompact_Icc.of_isClosed_subset ((hr.prodMk (hc.sub (gc.comp_continuousOn hr))).preimage_isClosed_of_isClosed isClosed_Icc (hS.prod isClosed_singleton)) inter_subset_left
  obtain ⟨t₁, m1, M1⟩ := (hcl (Icc xa s₁) isClosed_Icc a b le_rfl le_rfl).exists_isGreatest ⟨a, ⟨⟨le_rfl, hab⟩, by rw [c3, gre]; exact ⟨h1.le, le_rfl⟩, by rw [c3, gre]⟩⟩
  obtain ⟨t₂, m2, M2⟩ := (hcl (Icc s₂ xb) isClosed_Icc t₁ b m1.1.1 le_rfl).exists_isLeast ⟨b, ⟨⟨m1.1.2, le_rfl⟩, by rw [c4, gre]; exact ⟨le_rfl, h2.le⟩, by rw [c4, gre]⟩⟩
  have ht2 : t₂ ∈ Icc a b := ⟨m1.1.1.trans m2.1.1, m2.1.2⟩
  have h3 : t₁ < t₂ := m2.1.1.lt_of_ne fun h => by have := m1.2.1.2; have h' := m2.2.1.1; rw [← h] at h'; linarith
  set p := (γ t₁).re
  set q := (γ t₂).re
  have hp : p ∈ Ioc xa s₁ := ⟨m1.2.1.1.lt_of_ne fun h => g0 xa ha (by rw [h]; exact m1.2.2 ▸ hγW _ m1.1), m1.2.1.2⟩
  have hq : q ∈ Ico s₂ xb := ⟨m2.2.1.1, m2.2.1.2.lt_of_ne fun h => g0 xb hb (by rw [← h]; exact m2.2.2 ▸ hγW _ ht2)⟩
  have hap : 0 < p - xa := sub_pos.2 hp.1
  have hqb : 0 < xb - q := sub_pos.2 hq.2
  have h3' : 0 < t₂ - t₁ := sub_pos.2 h3
  set j : ℝ → ℝ := fun t => t₁ + (t₂ - t₁) * (3 * t - 1)
  have j1 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), j t ∈ Icc t₁ t₂ := fun t ht => ⟨by simp only [j]; nlinarith [ht.1], by simp only [j]; nlinarith [ht.2]⟩
  have hsub : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc m1.1.1 ht2.2
  set u : ℝ → ℂ := fun t => if t ≤ 1 / 3 then g (xa + (p - xa) * (3 * t)) else if t ≤ 2 / 3 then γ (j t) else g (q + (xb - q) * (3 * t - 2)) with hu
  have e1 : g (xa + (p - xa) * (3 * (1 / 3))) = γ (j (1 / 3)) := by simp only [j]; norm_num; exact m1.2.2.symm
  have e2 : γ (j (2 / 3)) = g (q + (xb - q) * (3 * (2 / 3) - 2)) := by simp only [j]; norm_num; exact m2.2.2
  have u1 : ∀ t ≤ 1 / 3, u t = g (xa + (p - xa) * (3 * t)) := fun t ht => ite_eq_left ht
  have u2 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), u t = γ (j t) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, u1 _ le_rfl, e1]
    · simp only [u]; rw [ite_eq_right (not_le.2 h), ite_eq_left ht.2]
  have u3 : ∀ t, 2 / 3 ≤ t → u t = g (q + (xb - q) * (3 * t - 2)) := fun t ht => by
    rcases ht.eq_or_lt with h | h
    · rw [← h, u2 _ ⟨by norm_num, le_rfl⟩, e2]
    · simp only [u]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]
  have p1 : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), xa + (p - xa) * (3 * t) ∈ Ioc xa p := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have p3 : ∀ t ∈ Ico (2 / 3 : ℝ) 1, q + (xb - q) * (3 * t - 2) ∈ Ico q xb := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨p, q, u, hp, hq, ?_, ?_, fun t ht => ?_, fun t ht => u1 t ht.2, fun t ht => u3 t ht.1⟩
  · exact cont3 (gc.comp (by fun_prop)).continuousOn (c1.comp (by fun_prop) fun t ht => hsub (j1 t ht)) (gc.comp (by fun_prop)).continuousOn e1 e2
  · -- injective
    have k12 : ∀ s ∈ Ioc (0 : ℝ) (1 / 3), ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), u s = u t → t = 1 / 3 ∧ s = 1 / 3 := fun s hs t ht e => by
      rw [u1 s hs.2, u2 t ht] at e
      have h := p1 s hs
      have hj := j1 t ht
      have h4 : j t ≤ t₁ := M1 ⟨hsub hj, by rw [← e, gre]; exact ⟨h.1.le, h.2.trans hp.2⟩, by rw [← e, gre]⟩
      have h5 : j t = t₁ := le_antisymm h4 hj.1
      have h6 : t = 1 / 3 := by simp only [j] at h5; nlinarith
      refine ⟨h6, ?_⟩
      rw [h5, show γ t₁ = g p from m1.2.2] at e
      have := congrArg Complex.re e
      rw [gre, gre] at this; nlinarith
    have k23 : ∀ s ∈ Icc (1 / 3 : ℝ) (2 / 3), ∀ t ∈ Ico (2 / 3 : ℝ) 1, u s = u t → s = 2 / 3 ∧ t = 2 / 3 := fun s hs t ht e => by
      rw [u2 s hs, u3 t ht.1] at e
      have h := p3 t ht
      have hj := j1 s hs
      have h4 : t₂ ≤ j s := M2 ⟨⟨hj.1, (hsub hj).2⟩, by rw [e, gre]; exact ⟨hq.1.trans h.1, h.2.le⟩, by rw [e, gre]⟩
      have h5 : j s = t₂ := le_antisymm hj.2 h4
      have h6 : s = 2 / 3 := by simp only [j] at h5; nlinarith
      refine ⟨h6, ?_⟩
      rw [h5, show γ t₂ = g q from m2.2.2] at e
      have := congrArg Complex.re e
      rw [gre, gre] at this; nlinarith
    have k13 : ∀ s ∈ Ioc (0 : ℝ) (1 / 3), ∀ t ∈ Ico (2 / 3 : ℝ) 1, u s ≠ u t := fun s hs t ht e => by
      rw [u1 s hs.2, u3 t ht.1] at e
      have := congrArg Complex.re e
      rw [gre, gre] at this
      linarith [(p1 s hs).2, (p3 t ht).1, hp.2, hq.1]
    intro s hs t ht e
    rcases le_total s (1 / 3) with a1 | a1
    · rcases le_total t (1 / 3) with b1 | b1
      · rw [u1 s a1, u1 t b1] at e
        have := congrArg Complex.re e
        rw [gre, gre] at this; nlinarith
      rcases le_total t (2 / 3) with b2 | b2
      · obtain ⟨h, h'⟩ := k12 s ⟨hs.1, a1⟩ t ⟨b1, b2⟩ e; rw [h, h']
      · exact absurd e (k13 s ⟨hs.1, a1⟩ t ⟨b2, ht.2⟩)
    rcases le_total s (2 / 3) with a2 | a2
    · rcases le_total t (1 / 3) with b1 | b1
      · obtain ⟨h, h'⟩ := k12 t ⟨ht.1, b1⟩ s ⟨a1, a2⟩ e.symm; rw [h, h']
      rcases le_total t (2 / 3) with b2 | b2
      · rw [u2 s ⟨a1, a2⟩, u2 t ⟨b1, b2⟩] at e
        have := c2 (hsub (j1 s ⟨a1, a2⟩)) (hsub (j1 t ⟨b1, b2⟩)) e
        simp only [j] at this; nlinarith
      · obtain ⟨h, h'⟩ := k23 s ⟨a1, a2⟩ t ⟨b2, ht.2⟩ e; rw [h, h']
    · rcases le_total t (1 / 3) with b1 | b1
      · exact absurd e.symm (k13 t ⟨ht.1, b1⟩ s ⟨a2, hs.2⟩)
      rcases le_total t (2 / 3) with b2 | b2
      · obtain ⟨h, h'⟩ := k23 t ⟨b1, b2⟩ s ⟨a2, hs.2⟩ e.symm; rw [h, h']
      · rw [u3 s a2, u3 t b2] at e
        have := congrArg Complex.re e
        rw [gre, gre] at this; nlinarith
  · rcases le_total t (1 / 3) with h | h
    · rw [u1 t h]; exact gW _ (l _ ⟨(p1 t ⟨ht.1, h⟩).1, (p1 t ⟨ht.1, h⟩).2.trans hp.2⟩)
    rcases le_total t (2 / 3) with h' | h'
    · rw [u2 t ⟨h, h'⟩]; exact hγW _ (hsub (j1 t ⟨h, h'⟩))
    · rw [u3 t h']; exact gW _ (r _ ⟨hq.1.trans (p3 t ⟨h', ht.2⟩).1, (p3 t ⟨h', ht.2⟩).2⟩)

/-- **every arc in the closed lower half that starts and ends like `u` is homotopic to `u`** -/
theorem hom_u {p q : ℝ} {u m : ℝ → ℂ} (ha : (xa : ℂ) ∈ F) (hb : (xb : ℂ) ∈ F) (hap : xa < p) (hqb : q < xb) (l : ∀ x ∈ Ioc xa p, (x : ℂ) ∈ X \ F) (r : ∀ x ∈ Ico q xb, (x : ℂ) ∈ X \ F)
    (uc : ContinuousOn u (Ioo 0 1)) (uW : ∀ t ∈ Ioo (0 : ℝ) 1, u t ∈ Wl X F) (ul : ∀ t ∈ Ioc (0 : ℝ) (1 / 3), u t = low (X \ F) ((xa + (p - xa) * (3 * t) : ℝ) : ℂ))
    (ur : ∀ t ∈ Ico (2 / 3 : ℝ) 1, u t = low (X \ F) ((q + (xb - q) * (3 * t - 2) : ℝ) : ℂ))
    (hm : ContinuousOn m (Icc (1 / 3) (2 / 3))) (h1 : m (1 / 3) = p) (h2 : m (2 / 3) = q) (hmF : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), m t ∈ X \ F ∧ (m t).im ≤ 0) : OHomV X F u (bump xa p q xb m) := by
  have o := bump_opath hap hqb hm h1 h2 ha hb (fun x hx => (l x hx).2) (fun x hx => (r x hx).2) fun t ht => (hmF t ht).1.2
  have a := bump_all (Q := fun z => z ∈ X \ F ∧ z.im ≤ 0) hap hqb h1 h2 (fun x hx => ⟨l x hx, by simp⟩) (fun x hx => ⟨r x hx, by simp⟩) hmF
  have b := push_hom H.opn H.cpt H.ne o fun t ht => (a t ht).1.1
  have hW0 : Wl X F ≠ univ := fun h => by
    have : (0 : ℂ) ∈ Wl X F := h ▸ mem_univ _
    exact lt_irrefl _ (show (0 : ℂ).im < 0 from this.2)
  have hp : OPath F fun t => low (X \ F) (bump xa p q xb m t) := by
    obtain ⟨K, k1, -, k2, k3⟩ := b.symm
    refine ⟨(low_cont _).comp_continuousOn o.cont, fun t ht => (H.low_w (a t ht).1 (a t ht).2).1.2, fun O hO hF => ?_, fun O hO hF => ?_⟩
    · obtain ⟨d, d1, d2⟩ := k1.src O hO hF
      exact ⟨d, d1, fun t ht h => by have := d2 0 ⟨le_rfl, zero_le_one⟩ t ht h; rwa [k2 t ht] at this⟩
    · obtain ⟨d, d1, d2⟩ := k1.tgt O hO hF
      exact ⟨d, d1, fun t ht h => by have := d2 0 ⟨le_rfl, zero_le_one⟩ t ht h; rwa [k2 t ht] at this⟩
  refine (b.trans (low_hom H.wopn H.conn H.hull hW0 (fun z hz => hz.1) hp uc (fun t ht => H.low_w (a t ht).1 (a t ht).2) uW (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (fun t ht => ?_) fun t ht => ?_)).symm
  · rw [ul t ht, bump_l ht.2]
  · rw [ur t ht, bump_r h2 ht.1]
end Half

end MLC.Lm

end PieceU

/-! # The passage next to a full continuum; decompositions -/

noncomputable section PieceT
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM MLC.Annul

namespace MLC.Lm
local notation "σ" => starRingEnd ℂ
variable {X F X₁ F₁ Y G : Set ℂ}

/-! ## A path below `Y` in a thin neighbourhood -/

/-- **around a symmetric full continuum `Y`, in any neighbourhood, one can pass below** -/
theorem ring_path (hY : IsCompact Y) (hYc : IsConnected Y) (hYf : IsPreconnected Yᶜ) (hYn : Y.Nontrivial) (hYs : ∀ z ∈ Y, σ z ∈ Y) {e : ℝ} (he : 0 < e) (hYe : ∀ x : ℝ, (x : ℂ) ∈ Y ↔ |x| ≤ e) (hG : IsOpen G) (hYG : Y ⊆ G) :
    ∃ ε > 0, (∀ x : ℝ, e < |x| → |x| < e + ε → (x : ℂ) ∈ G \ Y) ∧ ∀ p ∈ Ioo (-e - ε) (-e), ∀ q ∈ Ioo e (e + ε), JoinedIn ((G \ Y) ∩ {z | z.im ≤ 0}) (p : ℂ) (q : ℂ) := by
  have h0Y : (0 : ℂ) ∈ Y := by simpa using (hYe 0).2 (by simpa using he.le)
  set O := connectedComponentIn (G ∩ σ ⁻¹' G) 0
  have hGo : IsOpen (G ∩ σ ⁻¹' G) := hG.inter (hG.preimage continuous_conj)
  have hYO' : Y ⊆ G ∩ σ ⁻¹' G := fun z hz => ⟨hYG hz, hYG (hYs z hz)⟩
  have hOo : IsOpen O := hGo.connectedComponentIn
  have hYO : Y ⊆ O := hYc.isPreconnected.subset_connectedComponentIn h0Y hYO'
  have hOG : O ⊆ G := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hOs : ∀ z ∈ O, σ z ∈ O := fun z hz => by
    have h1 : IsPreconnected (σ '' O) := isPreconnected_connectedComponentIn.image _ continuous_conj.continuousOn
    have h2 : σ '' O ⊆ G ∩ σ ⁻¹' G := by
      rintro _ ⟨w, hw, rfl⟩
      have := connectedComponentIn_subset _ _ hw
      exact ⟨this.2, by simpa using this.1⟩
    exact h1.subset_connectedComponentIn ⟨0, hYO h0Y, by simp⟩ h2 ⟨z, hz, rfl⟩
  obtain ⟨φ, Θ, E⟩ := extRiemann Sd.riemannMapping Y hY hYc hYf hYn
  have hc := CoverFacts.conn_sdiff E hY.isClosed hOo isPreconnected_connectedComponentIn hYO
  have hOY : IsOpen (O \ Y) := hOo.sdiff hY.isClosed
  have hne : (O \ Y)ᶜ.Nonempty := ⟨0, fun h => h.2 h0Y⟩
  have hL := low_conn hOY hc (fun z hz => ⟨hOs z hz.1, fun h => hz.2 (by simpa using hYs _ h)⟩) hne
  have hLo : IsOpen ((O \ Y) ∩ {z | z.im < 0}) := hOY.inter (isOpen_lt continuous_im continuous_const)
  obtain ⟨ε, e1, e2⟩ := Metric.isOpen_iff.1 (hOo.preimage continuous_ofReal) e (hYO ((hYe e).2 (abs_of_pos he).le))
  obtain ⟨ε', e1', e2'⟩ := Metric.isOpen_iff.1 (hOo.preimage continuous_ofReal) (-e) (hYO ((hYe (-e)).2 (by rw [abs_neg, abs_of_pos he])))
  have hm : ∀ x : ℝ, e < |x| → |x| < e + min ε ε' → (x : ℂ) ∈ O \ Y := fun x h1 h2 => by
    refine ⟨?_, fun h => absurd ((hYe x).1 h) (not_le.2 h1)⟩
    rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at h1 h2
    · exact e2 (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left ε ε'])
    · exact e2' (by rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_right ε ε'])
  have hsub : (O \ Y) ∩ {z | z.im < 0} ⊆ (G \ Y) ∩ {z | z.im ≤ 0} := fun z hz => ⟨⟨hOG hz.1.1, hz.1.2⟩, le_of_lt (show z.im < 0 from hz.2)⟩
  -- one can go down from a real point
  have down : ∀ x : ℝ, (x : ℂ) ∈ O \ Y → JoinedIn ((G \ Y) ∩ {z | z.im ≤ 0}) (x : ℂ) (low (O \ Y) x) ∧ low (O \ Y) x ∈ (O \ Y) ∩ {z | z.im < 0} := fun x hx => by
    have hd := gapd_pos hOY hne hx
    refine ⟨⟨⟨⟨fun s => (x : ℂ) - ((s : ℝ) * gapd (O \ Y) x : ℝ) * I, by fun_prop⟩, by simp, by simp [low]⟩, fun s => ?_⟩, low_mem' hOY hne hx, by rw [mem_ofPred_eq, low_im]; simpa using hd⟩
    have := low_mem hOY hne hx s.2
    refine ⟨⟨hOG this.1, this.2⟩, ?_⟩
    have := mul_nonneg s.2.1 hd.le
    change ((x : ℂ) - ((s : ℝ) * gapd (O \ Y) x : ℝ) * I).im ≤ 0
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero]; linarith
  refine ⟨min ε ε', lt_min e1 e1', fun x h1 h2 => ⟨hOG (hm x h1 h2).1, (hm x h1 h2).2⟩, fun p hp q hq => ?_⟩
  obtain ⟨a1, a2⟩ := down p (hm p (by rw [abs_of_neg (by linarith [hp.2])]; linarith [hp.2]) (by rw [abs_of_neg (by linarith [hp.2])]; linarith [hp.1]))
  obtain ⟨b1, b2⟩ := down q (hm q (by rw [abs_of_pos (by linarith [hq.1])]; exact hq.1) (by rw [abs_of_pos (by linarith [hq.1])]; exact hq.2))
  exact (a1.trans (((hLo.isConnected_iff_isPathConnected.1 ⟨⟨_, a2⟩, hL⟩).joinedIn _ a2 _ b2).mono hsub)).trans b1.symm

/-! ## Decomposition of an arc into gaps of `F₁` -/

/-- the part of `δ` over the interval `q` -/
def piece (δ : ℝ → ℂ) (q : ℝ × ℝ) (t : ℝ) : ℂ := δ (q.1 + (q.2 - q.1) * t)

/-- **the arc `δ` over `(a, b)` consists of finitely many pieces that are homotopic to gaps of `F₁`, and is in `F₁` otherwise** -/
def Dec (X₁ F₁ : Set ℂ) (δ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∃ T : Set (ℝ × ℝ), T.Finite ∧ (∀ q ∈ T, a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b ∧ ∃ x y, RGap F₁ x y ∧ (∀ z ∈ Ioo x y, (z : ℂ) ∈ X₁) ∧ (OHomV X₁ F₁ (piece δ q) (seg x y) ∨ OHomV X₁ F₁ (piece δ q) (AlignM.flip (seg x y)))) ∧
    (∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → Disjoint (Ioo q.1 q.2) (Ioo q'.1 q'.2)) ∧ ∀ t ∈ Ioo a b, (∀ q ∈ T, t ∉ Ioo q.1 q.2) → δ t ∈ F₁

lemma Dec.trans {δ : ℝ → ℂ} {a b d : ℝ} (h : Dec X₁ F₁ δ a b) (h' : Dec X₁ F₁ δ b d) (hab : a ≤ b) (hbd : b ≤ d) (hb : a < b → b < d → δ b ∈ F₁) : Dec X₁ F₁ δ a d := by
  obtain ⟨T, t1, t2, t3, t4⟩ := h
  obtain ⟨S, s1, s2, s3, s4⟩ := h'
  have hd : ∀ q ∈ T, ∀ q' ∈ S, Disjoint (Ioo q.1 q.2) (Ioo q'.1 q'.2) := fun q hq q' hq' => disjoint_left.2 fun t h1 h2 => by linarith [(t2 q hq).2.2.1, (s2 q' hq').1, h1.2, h2.1]
  refine ⟨T ∪ S, t1.union s1, ?_, ?_, fun t ht h => ?_⟩
  · rintro q (hq | hq)
    · obtain ⟨a1, a2, a3, a4⟩ := t2 q hq; exact ⟨a1, a2, a3.trans hbd, a4⟩
    · obtain ⟨a1, a2, a3, a4⟩ := s2 q hq; exact ⟨hab.trans a1, a2, a3, a4⟩
  · rintro q (hq | hq) q' (hq' | hq') hne
    · exact t3 q hq q' hq' hne
    · exact hd q hq q' hq'
    · exact (hd q' hq' q hq).symm
    · exact s3 q hq q' hq' hne
  · rcases lt_trichotomy t b with h1 | rfl | h1
    · exact t4 t ⟨ht.1, h1⟩ fun q hq => h q (.inl hq)
    · exact hb ht.1 ht.2
    · exact s4 t ⟨h1, ht.2⟩ fun q hq => h q (.inr hq)

lemma dec_empty {δ : ℝ → ℂ} {a : ℝ} : Dec X₁ F₁ δ a a := ⟨∅, finite_empty, by simp, by simp, fun t ht => absurd (ht.1.trans ht.2) (lt_irrefl _)⟩

/-- a real point between two points of a closed set is in the set or in a gap -/
lemma gap_of (hF : IsClosed F) {p q z : ℝ} (hp : (p : ℂ) ∈ F) (hq : (q : ℂ) ∈ F) (hz : z ∈ Icc p q) (h : (z : ℂ) ∉ F) : ∃ u v, RGap F u v ∧ z ∈ Ioo u v ∧ p ≤ u ∧ v ≤ q := by
  have hF' : IsClosed {x : ℝ | (x : ℂ) ∈ F} := hF.preimage continuous_ofReal
  obtain ⟨u, ⟨u1, u2⟩, u3⟩ := (isCompact_Icc.inter_right hF' : IsCompact (Icc p z ∩ {x : ℝ | (x : ℂ) ∈ F})).exists_isGreatest ⟨p, ⟨le_rfl, hz.1⟩, hp⟩
  obtain ⟨v, ⟨v1, v2⟩, v3⟩ := (isCompact_Icc.inter_right hF' : IsCompact (Icc z q ∩ {x : ℝ | (x : ℂ) ∈ F})).exists_isLeast ⟨q, ⟨hz.2, le_rfl⟩, hq⟩
  have h1 : u < z := u1.2.lt_of_ne fun e => h (e ▸ u2)
  have h2 : z < v := v1.1.lt_of_ne fun e => h (e ▸ v2)
  refine ⟨u, v, ⟨h1.trans h2, u2, v2, fun w hw hw' => ?_⟩, ⟨h1, h2⟩, u1.1, v1.2⟩
  rcases le_total w z with h3 | h3
  · exact absurd (u3 ⟨⟨u1.1.trans hw.1.le, h3⟩, hw'⟩) (not_le.2 hw.1)
  · exact absurd (v3 ⟨⟨h3, hw.2.le.trans v1.2⟩, hw'⟩) (not_le.2 hw.2)

/-- **an arc that runs once along the real line** -/
theorem trav (hF : IsClosed F₁) (hfin : {q : ℝ × ℝ | RGap F₁ q.1 q.2}.Finite) {κ : ℝ → ℝ} {δ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn κ (Icc a b)) (hs : StrictMonoOn κ (Icc a b)) (ha : ((κ a : ℝ) : ℂ) ∈ F₁)
    (hb : ((κ b : ℝ) : ℂ) ∈ F₁) (hX : ∀ x ∈ Icc (κ a) (κ b), (x : ℂ) ∈ X₁) (hδ : ∀ t ∈ Ioo a b, δ t = (κ t : ℂ)) : Dec X₁ F₁ δ a b := by
  have hsurj : ∀ x ∈ Icc (κ a) (κ b), ∃ t ∈ Icc a b, κ t = x := fun x hx => intermediate_value_Icc hab hc hx
  choose! g g1 g2 using hsurj
  have hlt : ∀ x ∈ Icc (κ a) (κ b), ∀ t ∈ Icc a b, (g x < t ↔ x < κ t) ∧ (t < g x ↔ κ t < x) := fun x hx t ht => by
    constructor
    · rw [← hs.lt_iff_lt (g1 x hx) ht, g2 x hx]
    · rw [← hs.lt_iff_lt ht (g1 x hx), g2 x hx]
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | RGap F₁ q.1 q.2} ∩ {q | κ a ≤ q.1 ∧ q.2 ≤ κ b}
  have hS : ∀ q ∈ S, q.1 ∈ Icc (κ a) (κ b) ∧ q.2 ∈ Icc (κ a) (κ b) := fun q hq => ⟨⟨hq.2.1, hq.1.1.le.trans hq.2.2⟩, hq.2.1.trans hq.1.1.le, hq.2.2⟩
  have hcov : ∀ q ∈ S, ∀ t ∈ Ioo (g q.1) (g q.2), t ∈ Ioo a b ∧ κ t ∈ Ioo q.1 q.2 := fun q hq t ht => by
    obtain ⟨h1, h2⟩ := hS q hq
    have h3 : t ∈ Ioo a b := ⟨(g1 _ h1).1.trans_lt ht.1, ht.2.trans_le (g1 _ h2).2⟩
    exact ⟨h3, ((hlt _ h1 t (Ioo_subset_Icc_self h3)).1).1 ht.1, ((hlt _ h2 t (Ioo_subset_Icc_self h3)).2).1 ht.2⟩
  refine ⟨(fun q : ℝ × ℝ => (g q.1, g q.2)) '' S, (hfin.inter_of_left _).image _, ?_, ?_, fun t ht h => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h1, h2⟩ := hS q hq
    have h3 : g q.1 < g q.2 := (hlt _ h1 _ (g1 _ h2)).1.2 (by rw [g2 _ h2]; exact hq.1.1)
    have hX' : ∀ z ∈ Ioo q.1 q.2, (z : ℂ) ∈ X₁ := fun z hz => hX z ⟨h1.1.trans hz.1.le, hz.2.le.trans h2.2⟩
    refine ⟨(g1 _ h1).1, h3, (g1 _ h2).2, q.1, q.2, hq.1, hX', .inl ?_⟩
    have hm : ∀ t ∈ Ioo (0 : ℝ) 1, g q.1 + (g q.2 - g q.1) * t ∈ Ioo (g q.1) (g q.2) := fun t ht => aff_mem h3 ht
    have hsub : Icc (g q.1) (g q.2) ⊆ Icc a b := Icc_subset_Icc (g1 _ h1).1 (g1 _ h2).2
    refine (seg_hom hq.1 hX' (κ := fun t => κ (g q.1 + (g q.2 - g q.1) * t)) (hc.comp (by fun_prop) fun t ht => hsub (Ioo_subset_Icc_self (hm t ht))) (fun t ht => (hcov q hq _ (hm t ht)).2) ?_ ?_).congr
      (fun t ht => (hδ _ (hcov q hq _ (hm t ht)).1).symm) fun t ht => rfl
    · have h4 := (hc _ (g1 _ h1)).tendsto
      rw [g2 _ h1] at h4
      refine h4.comp (tendsto_nhdsWithin_iff.2 ⟨aff_l _ _, ?_⟩)
      filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht using hsub (Ioo_subset_Icc_self (hm t ht))
    · have h4 := (hc _ (g1 _ h2)).tendsto
      rw [g2 _ h2] at h4
      refine h4.comp (tendsto_nhdsWithin_iff.2 ⟨aff_r _ _, ?_⟩)
      filter_upwards [Ioo_mem_nhdsLT (one_pos : (0 : ℝ) < 1)] with t ht using hsub (Ioo_subset_Icc_self (hm t ht))
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    refine disjoint_left.2 fun t h1 h2 => hne ?_
    have h3 := (hcov q hq t h1).2
    have h4 := (hcov q' hq' t h2).2
    have key : ∀ q ∈ S, ∀ q' ∈ S, κ t ∈ Ioo q.1 q.2 → κ t ∈ Ioo q'.1 q'.2 → q'.1 ≤ q.1 ∧ q.2 ≤ q'.2 := fun q hq q' hq' h3 h4 =>
      ⟨not_lt.1 fun h => hq.1.2.2.2 _ ⟨h, h4.1.trans h3.2⟩ hq'.1.2.1, not_lt.1 fun h => hq.1.2.2.2 _ ⟨h3.1.trans h4.2, h⟩ hq'.1.2.2.1⟩
    have k1 := key q hq q' hq' h3 h4
    have k2 := key q' hq' q hq h4 h3
    rw [Prod.ext (le_antisymm k2.1 k1.1) (le_antisymm k1.2 k2.2)]
  · by_contra hn
    rw [hδ t ht] at hn
    have ht' := Ioo_subset_Icc_self ht
    have h1 : κ t ∈ Icc (κ a) (κ b) := ⟨hs.monotoneOn ⟨le_rfl, hab⟩ ht' ht'.1, hs.monotoneOn ht' ⟨hab, le_rfl⟩ ht'.2⟩
    obtain ⟨u, v, u1, u2, u3, u4⟩ := gap_of hF ha hb h1 hn
    have hq : (u, v) ∈ S := ⟨u1, u3, u4⟩
    obtain ⟨h2, h3⟩ := hS _ hq
    exact h _ ⟨_, hq, rfl⟩ ⟨(hlt _ h2 t ht').1.2 u2.1, (hlt _ h3 t ht').2.2 u2.2⟩

end MLC.Lm

end PieceT

/-! # The passage below `B 0`, one side -/

noncomputable section PieceJ
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM MLC.Annul

namespace MLC.Lm
local notation "σ" => starRingEnd ℂ
variable {X F X₁ F₁ Y : Set ℂ} {xa e p q xb : ℝ}

/-- the picture at `B_0 ⊆ Y = f⁻¹(B_1)`: `F` has no point in `(xa, -e)` and `(e, xb)`, where `Y ∩ ℝ = [-e, e]` -/
structure Pic (X F X₁ F₁ Y : Set ℂ) (xa e p q xb : ℝ) : Prop where
  cl : IsClosed F₁
  fin : {q : ℝ × ℝ | RGap F₁ q.1 q.2}.Finite
  cpt : IsCompact Y
  conn : IsConnected Y
  full : IsPreconnected Yᶜ
  ntr : Y.Nontrivial
  symm : ∀ z ∈ Y, σ z ∈ Y
  pos : 0 < e
  re : ∀ x : ℝ, (x : ℂ) ∈ Y ↔ |x| ≤ e
  yF : Y ⊆ F₁
  rest : IsClosed (F₁ \ Y)
  sub : F ⊆ F₁
  opn : IsOpen X
  opn₁ : IsOpen X₁
  yX : Y ⊆ X
  yX₁ : Y ⊆ X₁
  dom : ∀ x ∈ Icc xa xb, (x : ℂ) ∈ X ∧ (x : ℂ) ∈ X₁
  ha : (xa : ℂ) ∈ F
  hb : (xb : ℂ) ∈ F
  hp : p ∈ Ioo xa (-e)
  hq : q ∈ Ioo e xb
  gl : ∀ x ∈ Ioo xa (-e), (x : ℂ) ∉ F
  gr : ∀ x ∈ Ioo e xb, (x : ℂ) ∉ F

lemma cont_zero {γ : ℝ → ℂ} (hc : Continuous γ) {O : Set ℂ} (hO : IsOpen O) (h : γ 0 ∈ O) : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < ε → γ t ∈ O := by
  obtain ⟨d, d1, d2⟩ := Metric.isOpen_iff.1 (hO.preimage hc) 0 h
  exact ⟨d, d1, fun t ht h => d2 (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact h)⟩
lemma cont_one {γ : ℝ → ℂ} (hc : Continuous γ) {O : Set ℂ} (hO : IsOpen O) (h : γ 1 ∈ O) : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t < ε → γ t ∈ O := by
  obtain ⟨d, d1, d2⟩ := Metric.isOpen_iff.1 (hO.preimage hc) 1 h
  exact ⟨d, d1, fun t ht h => d2 (by rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [ht.2])]; exact h)⟩

/-- piecewise affine, increasing -/
def two (c a₁ b₁ a₂ b₂ : ℝ) (t : ℝ) : ℝ := if t ≤ c then a₁ + b₁ * t else a₂ + b₂ * t
lemma two_cont {c a₁ b₁ a₂ b₂ : ℝ} (h : a₁ + b₁ * c = a₂ + b₂ * c) : Continuous (two c a₁ b₁ a₂ b₂) :=
  Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => by rw [show t = c from ht]; exact h
lemma two_l {c a₁ b₁ a₂ b₂ t : ℝ} (h : t ≤ c) : two c a₁ b₁ a₂ b₂ t = a₁ + b₁ * t := ite_eq_left h
lemma two_r {c a₁ b₁ a₂ b₂ t : ℝ} (e : a₁ + b₁ * c = a₂ + b₂ * c) (h : c ≤ t) : two c a₁ b₁ a₂ b₂ t = a₂ + b₂ * t := by
  rcases h.eq_or_lt with rfl | h
  · rw [two_l le_rfl, e]
  · exact ite_eq_right (not_le.2 h)
lemma two_mono {c a₁ b₁ a₂ b₂ : ℝ} (e : a₁ + b₁ * c = a₂ + b₂ * c) (h1 : 0 < b₁) (h2 : 0 < b₂) : StrictMono (two c a₁ b₁ a₂ b₂) := fun s t h => by
  rcases le_total t c with a | a
  · rw [two_l (h.le.trans a), two_l a]; nlinarith
  rcases le_total s c with b | b
  · rw [two_l b, two_r e a]
    have h3 : b₁ * s ≤ b₁ * c := mul_le_mul_of_nonneg_left b h1.le
    have h4 : b₂ * c ≤ b₂ * t := mul_le_mul_of_nonneg_left a h2.le
    rcases b.eq_or_lt with rfl | b
    · have := mul_lt_mul_of_pos_left h h2; linarith
    · have := mul_lt_mul_of_pos_left b h1; linarith
  · rw [two_r e b, two_r e a]; nlinarith

set_option maxHeartbeats 800000 in
/-- **the arc that passes below `B_0`, near `Y`, is a chain of lifts**: the case that the right end `e` of `Y ∩ ℝ` is not in `F` -/
theorem Pic.pass (P : Pic X F X₁ F₁ Y xa e p q xb) (he : (e : ℂ) ∉ F) :
    ∃ m : ℝ → ℂ, ContinuousOn m (Icc (1 / 3) (2 / 3)) ∧ m (1 / 3) = p ∧ m (2 / 3) = q ∧ (∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), m t ∈ X \ F ∧ (m t).im ≤ 0) ∧ Dec X₁ F₁ (bump xa p q xb m) 0 1 := by
  obtain ⟨φ, Θ, E⟩ := extRiemann Sd.riemannMapping Y P.cpt P.conn P.full P.ntr
  -- the ring
  obtain ⟨r, r1, r2⟩ := E.far ((P.opn.inter P.opn₁).inter P.rest.isOpen_compl) fun z hz => ⟨⟨P.yX hz, P.yX₁ hz⟩, fun h => h.2 hz⟩
  have hA' : ∀ z ∉ Y, ‖Θ z‖ < Real.exp r → (z ∈ X ∧ z ∈ X₁) ∧ z ∉ F₁ := fun z hz h => by
    have h1 := r2 (Θ z) (E.Θ_norm z hz) h
    rw [E.φ_Θ z hz] at h1
    exact ⟨h1.1, fun h2 => h1.2 ⟨h2, hz⟩⟩
  have hn : {u | u ∈ Y ∨ ‖Θ u‖ < Real.exp r} ∈ 𝓝ˢ Y := mem_nhdsSet_iff_forall.2 fun x hx => by
    filter_upwards [E.near hx (sub_pos.2 (Real.one_lt_exp_iff.2 r1))] with u hu
    by_cases h : u ∈ Y
    · exact .inl h
    · exact .inr (by linarith [hu h])
  obtain ⟨G, g1, g2, g3⟩ := mem_nhdsSet_iff_exists.1 hn
  have hG : ∀ z ∈ G \ Y, z ∉ Y ∧ ‖Θ z‖ < Real.exp r := fun z hz => ⟨hz.2, (g3 hz.1).resolve_left hz.2⟩
  have hG' : ∀ z ∈ G \ Y, (z ∈ X ∧ z ∈ X₁) ∧ z ∉ F₁ := fun z hz => hA' z hz.2 (hG z hz).2
  obtain ⟨ε, e1, e2, e3⟩ := ring_path P.cpt P.conn P.full P.ntr P.symm P.pos P.re g1 g2
  have he0 := P.pos
  obtain ⟨p', p1, p2⟩ : ∃ p', max p (-e - ε) < p' ∧ p' < -e := exists_between (max_lt P.hp.2 (by linarith))
  obtain ⟨q', q1, q2⟩ : ∃ q', e < q' ∧ q' < min xb (e + ε) := exists_between (lt_min (P.hq.1.trans P.hq.2) (by linarith))
  have p3 : p < p' := (le_max_left _ _).trans_lt p1
  have p4 : -e - ε < p' := (le_max_right _ _).trans_lt p1
  have q3 : q' < xb := q2.trans_le (min_le_left _ _)
  have q4 : q' < e + ε := q2.trans_le (min_le_right _ _)
  have hxa := P.hp.1
  have hxb := P.hq.2
  have hqe := P.hq.1
  have hlr : ∀ x ∈ Ico p' (-e), (x : ℂ) ∈ G \ Y := fun x hx => e2 x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]) (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.1])
  have hrr : ∀ x ∈ Ioc e q', (x : ℂ) ∈ G \ Y := fun x hx => e2 x (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1) (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.2])
  have hY1 : ((-e : ℝ) : ℂ) ∈ Y := (P.re _).2 (by rw [abs_neg, abs_of_pos he0])
  have hY2 : ((e : ℝ) : ℂ) ∈ Y := (P.re _).2 (by rw [abs_of_pos he0])
  -- the gap of `F₁` to the left of `Y`
  obtain ⟨x', v, v1, v2, v3, v4⟩ := gap_of P.cl (P.sub P.ha) (P.yF hY1) ⟨(hxa.trans p3).le, p2.le⟩ (hG' _ (hlr p' ⟨le_rfl, p2⟩)).2
  obtain rfl : v = -e := v4.eq_or_lt.resolve_right fun h => (hG' _ (hlr v ⟨v2.2.le, h⟩)).2 v1.2.2.1
  -- the path below `Y`
  obtain ⟨g, hg⟩ := e3 p' ⟨p4, p2⟩ q' ⟨q1, q4⟩
  have gc : Continuous g.extend := g.continuous_extend
  have gm : ∀ t ∈ Icc (0 : ℝ) 1, g.extend t ∈ (G \ Y) ∩ {z | z.im ≤ 0} := fun t ht => by rw [g.extend_apply ht]; exact hg _
  set A : ℝ → ℂ := fun t => ((q' + (e - q') * (18 * t - 9) : ℝ) : ℂ) with hAd
  set R : ℝ → ℂ := fun t => ((e + (q - e) * (9 * t - 5) : ℝ) : ℂ) with hRd
  set L : ℝ → ℂ := fun t => ((p + (p' - p) * (9 * t - 3) : ℝ) : ℂ) with hLd
  set m : ℝ → ℂ := fun t => if t ≤ 4 / 9 then L t else if t ≤ 1 / 2 then g.extend (18 * t - 8) else if t ≤ 5 / 9 then A t else R t with hm
  have mc : Continuous m := by
    refine Continuous.if_le (by fun_prop) (Continuous.if_le (gc.comp (by fun_prop)) (Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_) continuous_id continuous_const ?_) continuous_id continuous_const ?_
    · intro t ht; rw [show t = 5 / 9 from ht]; simp only [A, R]; norm_num
    · intro t ht; rw [show t = 1 / 2 from ht, ite_eq_left (by norm_num)]; simp only [A]; norm_num
    · intro t ht; rw [show t = 4 / 9 from ht, ite_eq_left (by norm_num)]; simp only [L]; norm_num
  have mL : ∀ t ≤ 4 / 9, m t = L t := fun t ht => ite_eq_left ht
  have mG : ∀ t, 4 / 9 ≤ t → t ≤ 1 / 2 → m t = g.extend (18 * t - 8) := fun t h h' => by
    rcases h.eq_or_lt with h | h
    · rw [← h, mL _ le_rfl]; simp only [L]; norm_num
    · simp only [m]; rw [ite_eq_right (not_le.2 h), ite_eq_left h']
  have mA : ∀ t, 1 / 2 < t → t ≤ 5 / 9 → m t = A t := fun t h h' => by simp only [m]; rw [ite_eq_right (by linarith), ite_eq_right (not_le.2 h), ite_eq_left h']
  have mR : ∀ t, 5 / 9 ≤ t → m t = R t := fun t h => by
    rcases h.eq_or_lt with h | h
    · rw [← h, mA _ (by norm_num) le_rfl]; simp only [A, R]; norm_num
    · simp only [m]; rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (not_le.2 h)]
  have m1 : m (1 / 3) = p := by rw [mL _ (by norm_num)]; simp only [L]; norm_num
  have m2 : m (2 / 3) = q := by rw [mR _ (by norm_num)]; simp only [R]; norm_num
  have hreal : ∀ x : ℝ, (x ∈ Ioo xa (-e) ∨ x ∈ Ico e xb) → (x : ℂ) ∈ X \ F ∧ (x : ℂ).im ≤ 0 := fun x hx => by
    refine ⟨⟨(P.dom x ?_).1, ?_⟩, by simp⟩
    · rcases hx with h | h <;> constructor <;> linarith [h.1, h.2]
    · rcases hx with h | h
      · exact P.gl x h
      · rcases h.1.eq_or_lt with h' | h'
        · exact h' ▸ he
        · exact P.gr x ⟨h', h.2⟩
  have mring : ∀ t, 4 / 9 ≤ t → t < 5 / 9 → m t ∈ G \ Y ∧ (m t).im ≤ 0 := fun t h h' => by
    rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [mG t h h2]; exact gm _ ⟨by linarith, by linarith⟩
    · rw [mA t h2 h'.le]; exact ⟨hrr _ ⟨by nlinarith, by nlinarith⟩, by simp only [A, ofReal_im]; exact le_rfl⟩
  refine ⟨m, mc.continuousOn, m1, m2, fun t ht => ?_, ?_⟩
  · rcases le_total t (4 / 9) with h | h
    · rw [mL t h]; exact hreal _ (.inl ⟨by nlinarith [ht.1], by nlinarith [ht.1]⟩)
    rcases lt_or_ge t (5 / 9) with h2 | h2
    · obtain ⟨a1, a2⟩ := mring t h h2
      exact ⟨⟨(hG' _ a1).1.1, fun h => (hG' _ a1).2 (P.sub h)⟩, a2⟩
    · rw [mR t h2]; exact hreal _ (.inr ⟨by nlinarith, by nlinarith [ht.2]⟩)
  -- the decomposition
  set δ := bump xa p q xb m with hδ
  have δc : Continuous δ := continuousOn_univ.1 (bump_cont mc.continuousOn m1 m2)
  have eL : xa + (p - xa) * 3 * (1 / 3) = (p - 3 * (p' - p)) + 9 * (p' - p) * (1 / 3) := by ring
  have eR : (e - 5 * (q - e)) + 9 * (q - e) * (2 / 3) = (q - 2 * (xb - q)) + 3 * (xb - q) * (2 / 3) := by ring
  set κ : ℝ → ℝ := two (1 / 3) xa ((p - xa) * 3) (p - 3 * (p' - p)) (9 * (p' - p)) with hκ
  set κ' : ℝ → ℝ := two (2 / 3) (e - 5 * (q - e)) (9 * (q - e)) (q - 2 * (xb - q)) (3 * (xb - q)) with hκ'
  have kc : Continuous κ := two_cont eL
  have kc' : Continuous κ' := two_cont eR
  have km : StrictMono κ := two_mono eL (by linarith) (by linarith)
  have km' : StrictMono κ' := two_mono eR (by linarith) (by linarith)
  have k0 : κ 0 = xa := by rw [hκ, two_l (by norm_num)]; ring
  have k4 : κ (4 / 9) = p' := by rw [hκ, two_r eL (by norm_num)]; ring
  have k5 : κ' (5 / 9) = e := by rw [hκ', two_l (by norm_num)]; ring
  have k1 : κ' 1 = xb := by rw [hκ', two_r eR (by norm_num)]; ring
  have dL : ∀ t ≤ 4 / 9, δ t = (κ t : ℂ) := fun t ht => by
    rcases le_total t (1 / 3) with h | h
    · rw [hδ, bump_l h, hκ, two_l h]; congr 1; ring
    · rw [hδ, bump_m m1 h (by linarith), mL t ht, hκ, two_r eL h]; simp only [L]; congr 1; ring
  have dR : ∀ t, 5 / 9 ≤ t → δ t = (κ' t : ℂ) := fun t ht => by
    rcases le_total t (2 / 3) with h | h
    · rw [hδ, bump_m m1 (by linarith) h, mR t ht, hκ', two_l h]; simp only [R]; congr 1; ring
    · rw [hδ, bump_r m2 h, hκ', two_r eR h]; congr 1; ring
  obtain ⟨s, s1, s2⟩ : ∃ s ∈ Icc (0 : ℝ) (4 / 9), κ s = x' := intermediate_value_Icc (by norm_num) kc.continuousOn ⟨by rw [k0]; exact v3, by rw [k4]; exact v2.1.le⟩
  have s3 : s < 4 / 9 := s1.2.lt_of_ne fun h => by rw [h, k4] at s2; linarith [v2.1]
  have hx'b : ∀ x ∈ Icc xa xb, (x : ℂ) ∈ X₁ := fun x hx => (P.dom x hx).2
  have D1 : Dec X₁ F₁ δ 0 s := trav P.cl P.fin s1.1 kc.continuousOn (km.strictMonoOn _) (by rw [k0]; exact P.sub P.ha) (by rw [s2]; exact v1.2.1) (fun x hx => by
    rw [k0, s2] at hx; exact hx'b x ⟨hx.1, by linarith [hx.2, v2.1]⟩) fun t ht => dL t (ht.2.le.trans s1.2)
  have D3 : Dec X₁ F₁ δ (5 / 9) 1 := trav P.cl P.fin (by norm_num) kc'.continuousOn (km'.strictMonoOn _) (by rw [k5]; exact P.yF hY2) (by rw [k1]; exact P.sub P.hb) (fun x hx => by
    rw [k5, k1] at hx; exact hx'b x ⟨by linarith [hx.1], hx.2⟩) fun t ht => dR t ht.1.le
  have hgX : ∀ z ∈ Ioo x' (-e), (z : ℂ) ∈ X₁ := fun z hz => hx'b z ⟨v3.trans hz.1.le, by linarith [hz.2]⟩
  -- the piece that ends at `Y`
  have key : OHomV X₁ F₁ (piece δ (s, 5 / 9)) (seg x' (-e)) := by
    have eK : (p - 3 * (p' - p)) + 9 * (p' - p) * (4 / 9) = (p' - 4 * (-e - p')) + 9 * (-e - p') * (4 / 9) := by ring
    set j : ℝ → ℝ := fun t => s + (5 / 9 - s) * t
    have hs9 : 0 < 5 / 9 - s := by linarith
    have jc : Continuous j := by fun_prop
    set M : ℝ → ℝ := fun t => if t ≤ 4 / 9 then κ t else p' + (-e - p') * (9 * t - 4)
    have Mc : Continuous M := Continuous.if_le kc (by fun_prop) continuous_id continuous_const fun t ht => by rw [show t = 4 / 9 from ht, k4]; ring
    have ML : ∀ t ≤ 4 / 9, M t = κ t := fun t ht => ite_eq_left ht
    have MR : ∀ t, 4 / 9 ≤ t → M t = p' + (-e - p') * (9 * t - 4) := fun t ht => by
      rcases ht.eq_or_lt with h | h
      · rw [← h, ML _ le_rfl, k4]; ring
      · exact ite_eq_right (not_le.2 h)
    have Mm : ∀ t, s < t → t < 5 / 9 → M t ∈ Ioo x' (-e) := fun t h h' => by
      rcases le_total t (4 / 9) with h2 | h2
      · rw [ML t h2]
        have := km.monotone h2
        rw [k4] at this
        exact ⟨s2 ▸ km h, this.trans_lt p2⟩
      · rw [MR t h2]; exact ⟨by nlinarith [v2.1], by nlinarith⟩
    have hj : ∀ t ∈ Ioo (0 : ℝ) 1, s < j t ∧ j t < 5 / 9 := fun t ht => ⟨by simp only [j]; nlinarith [ht.1], by simp only [j]; nlinarith [ht.2]⟩
    set τ := (4 / 9 - s) / (5 / 9 - s)
    have τ0 : 0 < τ := div_pos (by linarith) hs9
    have τ1 : τ < 1 := (div_lt_one hs9).2 (by linarith)
    have jτ : ∀ t, (t ≤ τ ↔ j t ≤ 4 / 9) ∧ (τ ≤ t ↔ 4 / 9 ≤ j t) := fun t => by
      constructor
      · rw [le_div_iff₀ hs9]; constructor <;> intro h <;> [simp only [j]; simp only [j] at h] <;> linarith
      · rw [div_le_iff₀ hs9]; constructor <;> intro h <;> [simp only [j]; simp only [j] at h] <;> linarith
    have j0 : j 0 = s := by simp [j]
    have j1 : j 1 = 5 / 9 := by simp [j]
    have hgap : ∀ t ∈ Ioo (0 : ℝ) 1, ((M (j t) : ℝ) : ℂ) ∈ X₁ \ F₁ := fun t ht => ⟨hgX _ (Mm _ (hj t ht).1 (hj t ht).2), v1.2.2.2 _ (Mm _ (hj t ht).1 (hj t ht).2)⟩
    have T := tail_hom E P.yF (fun z h h' => ⟨(hA' z h h').1.2, (hA' z h h').2⟩) τ0 τ1 (γ := fun t => δ (j t)) (γ' := fun t => ((M (j t) : ℝ) : ℂ)) (δc.comp jc).continuousOn (continuous_ofReal.comp (Mc.comp jc)).continuousOn
      (fun t ht => by have h := (jτ t).1.1 ht.2; rw [dL _ h, ML _ h])
      (fun t ht => by have h := (jτ t).1.1 ht.2; rw [dL _ h, ← ML _ h]; exact hgap t ⟨ht.1, ht.2.trans_lt τ1⟩)
      (fun O hO hF => cont_zero (δc.comp jc) hO (hF (by rw [comp, j0, dL _ s1.2, s2]; exact v1.2.1)))
      (fun t ht => by
        have h := (jτ t).2.1 ht.1
        have h' := (hj t ⟨τ0.trans_le ht.1, ht.2⟩).2
        rw [hδ, bump_m m1 (by linarith) (by linarith)]; exact hG _ (mring _ h h').1)
      (fun t ht => by
        have h := (jτ t).2.1 ht.1
        have h' := (hj t ⟨τ0.trans_le ht.1, ht.2⟩).2
        rw [MR _ h]; exact hG _ (hlr _ ⟨by nlinarith, by nlinarith⟩))
      (fun O hO hF => cont_one (δc.comp jc) hO (hF (by rw [comp, j1, dR _ le_rfl, k5]; exact hY2)))
      (fun O hO hF => cont_one (continuous_ofReal.comp (Mc.comp jc)) hO (hF (by
        have : M (5 / 9) = -e := by rw [MR _ (by norm_num)]; ring
        simp only [comp]; rw [j1, this]; exact hY1)))
    refine OHomV.trans T (seg_hom v1 hgX (κ := fun t => M (j t)) (Mc.comp jc).continuousOn (fun t ht => Mm _ (hj t ht).1 (hj t ht).2) ?_ ?_)
    · have h := (Mc.comp jc).tendsto 0
      simp only [comp] at h; rw [j0, ML _ s1.2, s2] at h; exact h.mono_left nhdsWithin_le_nhds
    · have h := (Mc.comp jc).tendsto 1
      have h' : M (5 / 9) = -e := by rw [MR _ (by norm_num)]; ring
      simp only [comp] at h; rw [j1, h'] at h; exact h.mono_left nhdsWithin_le_nhds
  have D2 : Dec X₁ F₁ δ s (5 / 9) := ⟨{(s, 5 / 9)}, finite_singleton _, by rintro _ rfl; exact ⟨le_rfl, by dsimp only; linarith, le_rfl, x', -e, v1, hgX, .inl key⟩,
    by rintro _ rfl _ rfl h; exact absurd rfl h, fun t ht h => absurd ht (h _ rfl)⟩
  exact (D1.trans D2 s1.1 (by linarith) fun _ _ => by rw [dL _ s1.2, s2]; exact v1.2.1).trans D3 (by linarith [s1.1]) (by norm_num) fun _ _ => by rw [dR _ le_rfl, k5]; exact P.yF hY2

end MLC.Lm

end PieceJ

/-! # The other side, by reflection -/

noncomputable section PieceM
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM MLC.Annul

namespace MLC.Lm
local notation "σ" => starRingEnd ℂ
variable {X F X₁ F₁ Y : Set ℂ} {xa e p q xb : ℝ}

/-! ## The mirror image -/

/-- the reflection in the imaginary axis -/
def mir (z : ℂ) : ℂ := -σ z
lemma mir_mir (z : ℂ) : mir (mir z) = z := by simp [mir]
lemma mir_cont : Continuous mir := by unfold mir; fun_prop
lemma mir_real (x : ℝ) : mir (x : ℂ) = ((-x : ℝ) : ℂ) := by simp [mir]
lemma mir_im (z : ℂ) : (mir z).im = z.im := by simp [mir]
lemma mir_pre (S : Set ℂ) : mir ⁻¹' S = mir '' S := by
  ext z; exact ⟨fun h => ⟨_, h, mir_mir z⟩, by rintro ⟨w, hw, rfl⟩; rwa [mem_preimage, mir_mir]⟩
lemma mir_gap {x y : ℝ} (h : RGap (mir ⁻¹' F) x y) : RGap F (-y) (-x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [mem_preimage, mir_real] at h2 h3
  refine ⟨by linarith, h3, h2, fun z hz hz' => h4 (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩ ?_⟩
  rw [mem_preimage, mir_real, neg_neg]; exact hz'

lemma mir_hom {γ δ : ℝ → ℂ} (h : OHomV (mir ⁻¹' X) (mir ⁻¹' F) γ δ) : OHomV X F (fun t => mir (AlignM.flip γ t)) fun t => mir (AlignM.flip δ t) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := h.flip
  exact ⟨fun q => mir (H q), ⟨mir_cont.comp_continuousOn h1.cont, h1.avoid, fun O hO hF => h1.src _ (hO.preimage mir_cont) (preimage_mono hF), fun O hO hF => h1.tgt _ (hO.preimage mir_cont) (preimage_mono hF)⟩,
    h2, fun t ht => congrArg mir (h3 t ht), fun t ht => congrArg mir (h4 t ht)⟩

lemma mir_seg (x y t : ℝ) : mir (AlignM.flip (seg x y) t) = seg (-y) (-x) t := by rw [seg_flip, seg, mir_real, seg]; congr 1; ring

lemma mir_dec {δ : ℝ → ℂ} (h : Dec (mir ⁻¹' X₁) (mir ⁻¹' F₁) δ 0 1) : Dec X₁ F₁ (fun t => mir (δ (1 - t))) 0 1 := by
  obtain ⟨T, t1, t2, t3, t4⟩ := h
  have hio : ∀ {a b t : ℝ}, t ∈ Ioo (1 - b) (1 - a) ↔ 1 - t ∈ Ioo a b := fun {a b t} => ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  refine ⟨(fun q : ℝ × ℝ => (1 - q.2, 1 - q.1)) '' T, t1.image _, ?_, ?_, fun t ht h => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨a1, a2, a3, x, y, a4, a5, a6⟩ := t2 q hq
    refine ⟨by dsimp only; linarith, by dsimp only; linarith, by dsimp only; linarith, -y, -x, mir_gap a4, fun z hz => ?_, ?_⟩
    · have := a5 (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rwa [mem_preimage, mir_real, neg_neg] at this
    · have e1 : ∀ t ∈ Ioo (0 : ℝ) 1, mir (AlignM.flip (piece δ q) t) = piece (fun t => mir (δ (1 - t))) (1 - q.2, 1 - q.1) t := fun t _ => by
        simp only [AlignM.flip, piece]; congr 2; ring
      refine a6.imp (fun h => (mir_hom h).congr e1 fun t _ => mir_seg x y t) fun h => (mir_hom h).congr e1 fun t _ => ?_
      rw [show AlignM.flip (AlignM.flip (seg x y)) = seg x y by rw [seg_flip, seg_flip], seg_flip, seg, mir_real, seg]; congr 1; ring
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    have := t3 q hq q' hq' (by rintro rfl; exact hne rfl)
    exact disjoint_left.2 fun t h1 h2 => disjoint_left.1 this (hio.1 h1) (hio.1 h2)
  · exact t4 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ fun q hq h' => h _ ⟨q, hq, rfl⟩ (hio.2 h')

lemma Pic.mir (P : Pic X F X₁ F₁ Y xa e p q xb) : Pic (mir ⁻¹' X) (mir ⁻¹' F) (mir ⁻¹' X₁) (mir ⁻¹' F₁) (mir ⁻¹' Y) (-xb) e (-q) (-p) (-xa) where
  cl := P.cl.preimage mir_cont
  fin := by
    refine (P.fin.image fun q : ℝ × ℝ => (-q.2, -q.1)).subset fun q hq => ⟨(-q.2, -q.1), mir_gap hq, by simp⟩
  cpt := by rw [mir_pre]; exact P.cpt.image mir_cont
  conn := by rw [mir_pre]; exact P.conn.image _ mir_cont.continuousOn
  full := by rw [← preimage_compl, mir_pre]; exact P.full.image _ mir_cont.continuousOn
  ntr := by rw [mir_pre]; exact P.ntr.image (HasLeftInverse.injective ⟨Lm.mir, mir_mir⟩)
  symm := fun z hz => by have := P.symm _ hz; simpa [Lm.mir] using this
  pos := P.pos
  re := fun x => by rw [mem_preimage, mir_real, P.re, abs_neg]
  yF := preimage_mono P.yF
  rest := P.rest.preimage mir_cont
  sub := preimage_mono P.sub
  opn := P.opn.preimage mir_cont
  opn₁ := P.opn₁.preimage mir_cont
  yX := preimage_mono P.yX
  yX₁ := preimage_mono P.yX₁
  dom := fun x hx => by simp only [mem_preimage, mir_real]; exact P.dom _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  ha := by rw [mem_preimage, mir_real, neg_neg]; exact P.hb
  hb := by rw [mem_preimage, mir_real, neg_neg]; exact P.ha
  hp := ⟨by linarith [P.hq.2], by linarith [P.hq.1]⟩
  hq := ⟨by linarith [P.hp.2], by linarith [P.hp.1]⟩
  gl := fun x hx => by rw [mem_preimage, mir_real]; exact P.gr _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  gr := fun x hx => by rw [mem_preimage, mir_real]; exact P.gl _ ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- **the arc that passes below `B_0` is a chain of lifts** -/
theorem Pic.pass' (P : Pic X F X₁ F₁ Y xa e p q xb) (he : (e : ℂ) ∉ F ∨ ((-e : ℝ) : ℂ) ∉ F) :
    ∃ m : ℝ → ℂ, ContinuousOn m (Icc (1 / 3) (2 / 3)) ∧ m (1 / 3) = p ∧ m (2 / 3) = q ∧ (∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), m t ∈ X \ F ∧ (m t).im ≤ 0) ∧ Dec X₁ F₁ (bump xa p q xb m) 0 1 := by
  rcases he with he | he
  · exact P.pass he
  obtain ⟨m, m1, m2, m3, m4, m5⟩ := P.mir.pass (by rwa [mem_preimage, mir_real])
  have hi : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), 1 - t ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have a1 : Lm.mir (m (1 - 1 / 3)) = p := by rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, m3, mir_real, neg_neg]
  have a2 : Lm.mir (m (1 - 2 / 3)) = q := by rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, m2, mir_real, neg_neg]
  refine ⟨fun t => Lm.mir (m (1 - t)), mir_cont.comp_continuousOn (m1.comp (by fun_prop) hi), a1, a2, fun t ht => ?_, ?_⟩
  · obtain ⟨b1, b2⟩ := m4 _ (hi t ht)
    exact ⟨b1, by rw [mir_im]; exact b2⟩
  · have h := mir_dec m5
    convert h using 1
    funext t
    rcases le_total t (1 / 3) with h1 | h1
    · rw [bump_l h1, bump_r m3 (by linarith), mir_real]; congr 1; ring
    rcases le_total t (2 / 3) with h2 | h2
    · rw [bump_m (m := fun t => Lm.mir (m (1 - t))) a1 h1 h2, bump_m m2 (by linarith) (by linarith)]
    · rw [bump_r (m := fun t => Lm.mir (m (1 - t))) a2 h2, bump_l (by linarith), mir_real]; congr 1; ring

end MLC.Lm

end PieceM

/-! # Cycles of obstacles -/

noncomputable section PieceE
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM MLC.Annul

namespace MLC.Lm
local notation "σ" => starRingEnd ℂ

/-! ## Cycles of real continua -/

/-- **a cycle of `P` obstacles** for the real polynomial `f z = z² + c`: disjoint full continua, symmetric to the real line, permuted by `f`, with `0 ∈ B 0`. The last field says that `B 0 ∩ ℝ` is not symmetric to `0`. -/
structure Cy (c : ℝ) (P : ℕ) [NeZero P] (B : ZMod P → Set ℂ) : Prop where
  cpt : ∀ i, IsCompact (B i)
  conn : ∀ i, IsConnected (B i)
  full : ∀ i, IsPreconnected (B i)ᶜ
  ntr : ∀ i, (B i).Nontrivial
  img : ∀ i, f (c : ℂ) '' B i = B (i + 1)
  zero : (0 : ℂ) ∈ B 0
  disj : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  symm : ∀ i, ∀ z ∈ B i, σ z ∈ B i
  asym : ∃ x : ℝ, (x : ℂ) ∈ B 0 ∧ ((-x : ℝ) : ℂ) ∉ B 0

lemma f_real (c x : ℝ) : f (c : ℂ) x = ((x ^ 2 + c : ℝ) : ℂ) := by simp [f]
lemma f_conj (c : ℝ) (z : ℂ) : f (c : ℂ) (σ z) = σ (f c z) := by simp [f]
lemma f_ct (c : ℂ) : Continuous (f c) := by unfold f; fun_prop

namespace Cy
variable {c : ℝ} {P : ℕ} [NeZero P] {B : ZMod P → Set ℂ} (H : Cy c P B)
include H

lemma ord (i : ZMod P) : OrdConnected {x : ℝ | (x : ℂ) ∈ B i} := real_ord (H.cpt i) (H.conn i).isPreconnected (H.full i) (H.conn i).nonempty (H.symm i)
lemma cptF : IsCompact (⋃ i, B i) := isCompact_iUnion H.cpt
lemma clF : IsClosed (⋃ i, B i) := H.cptF.isClosed
lemma eq_of {i j : ZMod P} {z : ℂ} (h : z ∈ B i) (h' : z ∈ B j) : i = j := by_contra fun hn => disjoint_left.1 (H.disj i j hn) h h'
lemma diff_cl (i : ZMod P) : IsClosed ((⋃ j, B j) \ B i) := by
  have : (⋃ j, B j) \ B i = ⋃ j ∈ {j : ZMod P | j ≠ i}, B j := by
    ext z; simp only [Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop]; constructor
    · rintro ⟨⟨j, hj⟩, h⟩; exact ⟨j, by rintro rfl; exact h hj, hj⟩
    · rintro ⟨j, hj, hz⟩; exact ⟨⟨j, hz⟩, fun h => hj (H.eq_of hz h)⟩
  rw [this]; exact (toFinite _).isClosed_biUnion fun j _ => (H.cpt j).isClosed
lemma pre {i : ZMod P} {z : ℂ} (h : f c z ∈ B (i + 1)) : z ∈ B i ∨ -z ∈ B i := by
  rw [← H.img] at h
  obtain ⟨w, hw, e⟩ := h
  rcases Rg.f_sq.1 e with rfl | h
  · exact .inl hw
  · exact .inr (h ▸ hw)
lemma maps {i : ZMod P} {z : ℂ} (h : z ∈ B i) : f c z ∈ B (i + 1) := H.img i ▸ mem_image_of_mem _ h
lemma subF : (⋃ i, B i) ⊆ f c ⁻¹' ⋃ i, B i := fun z hz => by obtain ⟨i, hi⟩ := mem_iUnion.1 hz; exact mem_iUnion.2 ⟨_, H.maps hi⟩
lemma symmF : ∀ z ∈ ⋃ i, B i, σ z ∈ ⋃ i, B i := fun z hz => by obtain ⟨i, hi⟩ := mem_iUnion.1 hz; exact mem_iUnion.2 ⟨i, H.symm i z hi⟩

/-- the component of `f⁻¹(⋃ B)` that contains `B 0` -/
lemma y_eq : f c ⁻¹' B (0 + 1) = B 0 ∪ (fun z => -z) '' B 0 := by
  ext z; constructor
  · intro h; exact (H.pre h).imp id fun h => ⟨-z, h, neg_neg z⟩
  · rintro (h | ⟨w, hw, rfl⟩)
    · exact H.maps h
    · have := H.maps hw
      rwa [show f c w = f c (-w) by simp [f]] at this

lemma y_inter {z : ℂ} (h : f c z ∈ B (0 + 1)) (h' : z ∈ ⋃ i, B i) : z ∈ B 0 := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h'
  have := add_right_cancel (H.eq_of (H.maps hj) h)
  exact this ▸ hj

/-- the orbit of `0` -/
lemma orb (n : ℕ) : ((((fun x : ℝ => x ^ 2 + c)^[n] 0 : ℝ) : ℝ) : ℂ) ∈ B n := by
  induction n with
  | zero => simpa using H.zero
  | succ n ih => rw [iterate_succ_apply', ← f_real, Nat.cast_succ]; exact H.maps ih

lemma ypack : IsCompact (f c ⁻¹' B (0 + 1)) ∧ IsConnected (f c ⁻¹' B (0 + 1)) ∧ IsPreconnected (f c ⁻¹' B (0 + 1))ᶜ ∧ (f c ⁻¹' B (0 + 1)).Nontrivial ∧ (∀ z ∈ f c ⁻¹' B (0 + 1), σ z ∈ f c ⁻¹' B (0 + 1)) := by
  refine ⟨?_, ?_, by simpa using Wv.pre_full' (c : ℂ) (H.cpt (0 + 1)) (H.full (0 + 1)) 1, ?_, fun z hz => ?_⟩
  · rw [H.y_eq]; exact (H.cpt 0).union ((H.cpt 0).image continuous_neg)
  · rw [H.y_eq]; exact (H.conn 0).union ⟨0, H.zero, 0, H.zero, neg_zero⟩ ((H.conn 0).image _ continuous_neg.continuousOn)
  · rw [H.y_eq]; exact (H.ntr 0).mono subset_union_left
  · rw [mem_preimage, f_conj]; exact H.symm _ _ hz

/-- **`Y ∩ ℝ = [-e, e]`, and one end is not in the obstacles** -/
lemma exists_e : ∃ e > 0, (∀ x : ℝ, (x : ℂ) ∈ f c ⁻¹' B (0 + 1) ↔ |x| ≤ e) ∧ ((e : ℂ) ∉ ⋃ i, B i ∨ ((-e : ℝ) : ℂ) ∉ ⋃ i, B i) := by
  obtain ⟨y1, y2, y3, -, y5⟩ := H.ypack
  have ho := real_ord y1 y2.isPreconnected y3 y2.nonempty y5
  have hn : ∀ x : ℝ, (x : ℂ) ∈ f c ⁻¹' B (0 + 1) → ((-x : ℝ) : ℂ) ∈ f c ⁻¹' B (0 + 1) := fun x hx => by
    rw [mem_preimage, f_real] at hx ⊢; rwa [neg_sq]
  have hc : IsCompact {x : ℝ | (x : ℂ) ∈ f c ⁻¹' B (0 + 1)} := by
    refine Metric.isCompact_of_isClosed_isBounded (y1.isClosed.preimage continuous_ofReal) ?_
    obtain ⟨R, hR⟩ := y1.isBounded.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx => ?_
    have := hR hx
    rwa [mem_closedBall_zero_iff, Complex.norm_real, ← mem_closedBall_zero_iff] at this
  obtain ⟨e, e1, e2⟩ := hc.exists_isGreatest ⟨0, by simpa using H.maps H.zero⟩
  have hiff : ∀ x : ℝ, (x : ℂ) ∈ f c ⁻¹' B (0 + 1) ↔ |x| ≤ e := fun x => by
    constructor
    · exact fun hx => abs_le.2 ⟨by linarith [e2 (hn x hx)], e2 hx⟩
    · exact fun hx => ho.out (hn e e1) e1 (abs_le.1 hx)
  obtain ⟨x, x1, x2⟩ := H.asym
  have hx : |x| ≤ e := (hiff x).1 (H.maps x1)
  refine ⟨e, ?_, hiff, ?_⟩
  · refine (abs_nonneg x).trans hx |>.lt_of_ne fun h => x2 ?_
    have : x = 0 := abs_eq_zero.1 (le_antisymm (h ▸ hx) (abs_nonneg x))
    subst this; simpa using x1
  · by_contra! h
    have h1 := H.y_inter e1 h.1
    have h2 := H.y_inter (hn e e1) h.2
    exact x2 ((H.ord 0).out h2 h1 ⟨by linarith [(abs_le.1 hx).2], by linarith [(abs_le.1 hx).1]⟩)

/-- **`B 1` is to the left of `Y`, and `B 2` to the right** -/
lemma sides (hP : 3 ≤ P) {e : ℝ} (hY : ∀ x : ℝ, (x : ℂ) ∈ f c ⁻¹' B (0 + 1) ↔ |x| ≤ e) : c < -e ∧ e < c ^ 2 + c := by
  have hz : ∀ n : ℕ, 0 < n → n < P → (n : ZMod P) ≠ 0 := fun n h1 h2 h => by
    rw [ZMod.natCast_eq_zero_iff] at h; exact absurd (Nat.le_of_dvd h1 h) (not_le.2 h2)
  have hout : ∀ (x : ℝ) (i : ZMod P), i ≠ 0 → (x : ℂ) ∈ B i → e < |x| := fun x i hi hx => by
    by_contra! h
    exact hi (H.eq_of hx (H.y_inter ((hY x).2 h) (mem_iUnion.2 ⟨i, hx⟩)))
  have h1 := hout c 1 (by simpa using hz 1 (by norm_num) (by omega)) (by simpa using H.orb 1)
  have h2 := hout (c ^ 2 + c) 2 (by simpa using hz 2 (by norm_num) (by omega)) (by have := H.orb 2; simpa using this)
  have h3 : |(fun x : ℝ => x ^ 2 + c)^[P] 0| ≤ e := (hY _).1 (H.maps (by have := H.orb P; rwa [ZMod.natCast_self] at this))
  have hP1 : P = (P - 1) + 1 := by omega
  have hc : c < 0 := by
    by_contra! h
    rw [abs_of_nonneg h] at h1
    rw [hP1, iterate_succ_apply'] at h3
    have := (abs_le.1 h3).2
    nlinarith [sq_nonneg ((fun x : ℝ => x ^ 2 + c)^[P - 1] 0)]
  rw [abs_of_neg hc] at h1
  refine ⟨by linarith, ?_⟩
  by_contra! h
  have h4 : c ^ 2 + c < -e := by
    rcases lt_abs.1 h2 with h' | h' <;> linarith
  have h5 : ∀ n, (fun x : ℝ => x ^ 2 + c)^[n + 1] 0 ∈ Icc c (c ^ 2 + c) := fun n => by
    induction n with
    | zero => simp [sq_nonneg]
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ⟨by nlinarith [sq_nonneg ((fun x : ℝ => x ^ 2 + c)^[n + 1] 0)], by nlinarith [ih.1, ih.2]⟩
  have h6 := h5 (P - 1)
  rw [← hP1] at h6
  linarith [h6.2, (abs_le.1 h3).1]

/-- the next obstacles to the left and to the right of `Y` -/
lemma nbrs (hP : 3 ≤ P) {e : ℝ} (he : 0 < e) (hY : ∀ x : ℝ, (x : ℂ) ∈ f c ⁻¹' B (0 + 1) ↔ |x| ≤ e) :
    ∃ xa xb : ℝ, xa < -e ∧ e < xb ∧ (xa : ℂ) ∈ ⋃ i, B i ∧ (xb : ℂ) ∈ ⋃ i, B i ∧ (∀ x ∈ Ioo xa (-e), (x : ℂ) ∉ ⋃ i, B i) ∧ ∀ x ∈ Ioo e xb, (x : ℂ) ∉ ⋃ i, B i := by
  obtain ⟨h1, h2⟩ := H.sides hP hY
  have hK : IsClosed {x : ℝ | (x : ℂ) ∈ (⋃ i, B i) \ B 0} := (H.diff_cl 0).preimage continuous_ofReal
  have hm : ∀ (x : ℝ) (n : ℕ), (x : ℂ) ∈ B n → e < |x| → (x : ℂ) ∈ (⋃ i, B i) \ B 0 := fun x n h h' => ⟨mem_iUnion.2 ⟨_, h⟩, fun h0 => absurd ((hY x).1 (H.maps h0)) (not_le.2 h')⟩
  have h0 : ∀ x : ℝ, (x : ℂ) ∈ (⋃ i, B i) \ B 0 → e < |x| := fun x hx => by
    by_contra! h; exact hx.2 (H.y_inter ((hY x).2 h) hx.1)
  obtain ⟨xa, ⟨a1, a2⟩, a3⟩ := (isCompact_Icc.inter_right hK : IsCompact (Icc c (-e) ∩ _)).exists_isGreatest ⟨c, ⟨le_rfl, h1.le⟩, hm c 1 (by simpa using H.orb 1) (by rw [abs_of_neg (by linarith)]; linarith)⟩
  obtain ⟨xb, ⟨b1, b2⟩, b3⟩ := (isCompact_Icc.inter_right hK : IsCompact (Icc e (c ^ 2 + c) ∩ _)).exists_isLeast ⟨c ^ 2 + c, ⟨h2.le, le_rfl⟩, hm _ 2 (by have := H.orb 2; simpa using this) (by rw [abs_of_pos (by linarith)]; linarith)⟩
  have a4 : xa < -e := a1.2.lt_of_ne fun h => by have := h0 _ a2; rw [h, abs_neg, abs_of_pos he] at this; exact lt_irrefl _ this
  have b4 : e < xb := b1.1.lt_of_ne fun h => by have := h0 _ b2; rw [← h, abs_of_pos he] at this; exact lt_irrefl _ this
  have key : ∀ x : ℝ, e < |x| → (x : ℂ) ∈ ⋃ i, B i → (x : ℂ) ∈ (⋃ i, B i) \ B 0 := fun x h h' => ⟨h', fun h0 => absurd ((hY x).1 (H.maps h0)) (not_le.2 h)⟩
  exact ⟨xa, xb, a4, b4, a2.1, b2.1, fun x hx h => absurd (a3 ⟨⟨a1.1.trans hx.1.le, hx.2.le⟩, key x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2]) h⟩) (not_le.2 hx.1),
    fun x hx h => absurd (b3 ⟨⟨hx.1.le, hx.2.le.trans b1.2⟩, key x (by rw [abs_of_pos (by linarith [hx.1])]; exact hx.1) h⟩) (not_le.2 hx.2)⟩

/-- the real points between the obstacles are mapped to such points -/
lemma hull {p q x : ℝ} (hp : (p : ℂ) ∈ ⋃ i, B i) (hq : (q : ℂ) ∈ ⋃ i, B i) (hx : x ∈ Icc p q) : ∃ p' q' : ℝ, (p' : ℂ) ∈ ⋃ i, B i ∧ (q' : ℂ) ∈ ⋃ i, B i ∧ x ^ 2 + c ∈ Icc p' q' := by
  have h1 : (c : ℂ) ∈ ⋃ i, B i := mem_iUnion.2 ⟨_, by simpa using H.orb 1⟩
  have hp' := H.subF hp
  have hq' := H.subF hq
  rw [mem_preimage, f_real] at hp' hq'
  have h2 : x ^ 2 ≤ max (p ^ 2) (q ^ 2) := by
    rcases le_total 0 x with h | h
    · exact le_max_of_le_right (by nlinarith [hx.2])
    · exact le_max_of_le_left (by nlinarith [hx.1])
  rcases le_total (p ^ 2) (q ^ 2) with h | h
  · rw [max_eq_right h] at h2; exact ⟨c, _, h1, hq', by linarith [sq_nonneg x], by linarith⟩
  · rw [max_eq_left h] at h2; exact ⟨c, _, h1, hp', by linarith [sq_nonneg x], by linarith⟩

lemma hullX {X : Set ℂ} (hX : ∀ x y z : ℝ, (x : ℂ) ∈ ⋃ i, B i → (y : ℂ) ∈ ⋃ i, B i → z ∈ Icc x y → (z : ℂ) ∈ X) {p q x : ℝ} (hp : (p : ℂ) ∈ ⋃ i, B i) (hq : (q : ℂ) ∈ ⋃ i, B i) (hx : x ∈ Icc p q) : (x : ℂ) ∈ X ∧ (x : ℂ) ∈ f c ⁻¹' X := by
  obtain ⟨p', q', h1, h2, h3⟩ := H.hull hp hq hx
  exact ⟨hX _ _ _ hp hq hx, by rw [mem_preimage, f_real]; exact hX _ _ _ h1 h2 h3⟩

/-- the gaps of the preimage -/
lemma fin₁ : {q : ℝ × ℝ | RGap (f c ⁻¹' ⋃ i, B i) q.1 q.2}.Finite := by
  refine gaps_fin (ι := ZMod P × Bool) (C := fun j => if j.2 then B j.1 else (fun z => -z) ⁻¹' B j.1) ?_ fun ⟨i, b⟩ => ?_
  · ext z; rw [mem_iUnion]; constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases H.pre (i := j - 1) (by rwa [sub_add_cancel]) with h | h
      · exact ⟨(j - 1, true), by simpa using h⟩
      · exact ⟨(j - 1, false), by simpa using h⟩
    · rintro ⟨⟨i, b⟩, h⟩
      cases b
      · have h' : -z ∈ B i := by simpa using h
        have := H.maps h'
        rw [show f c (-z) = f c z by simp [f]] at this; exact mem_iUnion.2 ⟨_, this⟩
      · exact mem_iUnion.2 ⟨_, H.maps (by simpa using h)⟩
  · cases b
    · refine ⟨fun x hx y hy z hz => ?_⟩
      have hx' : ((-x : ℝ) : ℂ) ∈ B i := by simpa using hx
      have hy' : ((-y : ℝ) : ℂ) ∈ B i := by simpa using hy
      have := (H.ord i).out hy' hx' (show -z ∈ Icc (-y) (-x) from ⟨by linarith [hz.2], by linarith [hz.1]⟩)
      simpa using this
    · simpa using H.ord i

/-- `X \ ⋃ B` is connected -/
lemma compl_conn {X : Set ℂ} (hX : IsOpen X) (hXc : IsPreconnected X) (hF : (⋃ i, B i) ⊆ X) : IsPreconnected (X \ ⋃ i, B i) := by
  classical
  have key : ∀ s : Finset (ZMod P), IsPreconnected (X \ ⋃ i ∈ s, B i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using hXc
    | insert j s hj ih =>
      obtain ⟨φ, Θ, E⟩ := extRiemann Sd.riemannMapping _ (H.cpt j) (H.conn j) (H.full j) (H.ntr j)
      have h1 := CoverFacts.conn_sdiff E (H.cpt j).isClosed (hX.sdiff (isClosed_biUnion_finset fun i _ => (H.cpt i).isClosed)) ih fun x hx => ⟨hF (mem_iUnion.2 ⟨j, hx⟩), fun h => by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
        exact hj (H.eq_of hx hxi ▸ hi)⟩
      convert h1 using 1
      rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff_left]
  simpa using key Finset.univ

end Cy
end MLC.Lm

end PieceE

/-! # The statement and the abstract theorem -/

noncomputable section PieceN
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM

namespace MLC.Lm
local notation "σ" => starRingEnd ℂ

/-! ## The statement -/

/-- **a horizontal arc diagram** on `X \ ⋃ B`: finitely many simple arcs that connect obstacles `B i`, are pairwise disjoint, not trivial, and pairwise not homotopic (with either orientation) -/
structure Diagram {ι : Type*} (X : Set ℂ) (B : ι → Set ℂ) (A : Set (ℝ → ℂ)) : Prop where
  fin : A.Finite
  joins : ∀ γ ∈ A, ∃ i j, Joins (X \ ⋃ i, B i) (B i) (B j) γ
  simple : ∀ γ ∈ A, InjOn γ (Ioo 0 1)
  disj : ∀ γ ∈ A, ∀ δ ∈ A, γ ≠ δ → Disjoint (γ '' Ioo 0 1) (δ '' Ioo 0 1)
  nontriv : ∀ γ ∈ A, ¬ Triv (X \ ⋃ i, B i) γ
  distinct : ∀ γ ∈ A, ∀ δ ∈ A, γ ≠ δ → ¬ PHom (X \ ⋃ i, B i) γ δ ∧ ¬ PHom (X \ ⋃ i, B i) γ (AlignM.flip δ)

/-- **invariant, first form**: every arc has a representative in every neighbourhood of `f⁻¹(F ∪ Γ)`, `Γ` the union of the arcs -/
def Inv₁ (c : ℂ) (X F : Set ℂ) (A : Set (ℝ → ℂ)) : Prop :=
  ∀ γ ∈ A, ∀ N, IsOpen N → f c ⁻¹' (F ∪ ⋃ δ ∈ A, δ '' Ioo 0 1) ⊆ N → ∃ δ, PHom (X \ F) γ δ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ N

/-- **invariant, second form** (2.10): every arc has a representative `δ` that is in `f⁻¹(F)` outside finitely many disjoint intervals, and over each of these it is homotopic in `f⁻¹(X \ F)` to a lift of an arc of the diagram.
(In the paper the connecting pieces may also have parts outside `f⁻¹(F)` if these are trivial there. Here there are no such parts.) -/
def Inv₂ (c : ℂ) (X F : Set ℂ) (A : Set (ℝ → ℂ)) : Prop :=
  ∀ γ ∈ A, ∃ δ, PHom (X \ F) γ δ ∧ ∃ T : Set (ℝ × ℝ), T.Finite ∧
    (∀ q ∈ T, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ ∃ α ∈ A, ∃ ℓ, (IsLift c ℓ α ∨ IsLift c ℓ (AlignM.flip α)) ∧ PHom (f c ⁻¹' X \ f c ⁻¹' F) (piece δ q) ℓ) ∧
    (∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → Disjoint (Ioo q.1 q.2) (Ioo q'.1 q'.2)) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (∀ q ∈ T, t ∉ Ioo q.1 q.2) → δ t ∈ f c ⁻¹' F

/-- **the domain** `X` of the diagrams: open, connected, symmetric to the real line, without holes, with `f⁻¹(X) ⊆ X`; it contains the obstacles `F` and the real points between them -/
structure Dom (c : ℝ) (X F : Set ℂ) : Prop where
  opn : IsOpen X
  conn : IsPreconnected X
  symm : ∀ z ∈ X, σ z ∈ X
  hole : ∀ K ⊆ X, IsCompact K → ∀ x ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ x) → x ∈ X
  pre : f c ⁻¹' X ⊆ X
  sub : F ⊆ X
  real : ∀ x y z : ℝ, (x : ℂ) ∈ F → (y : ℂ) ∈ F → z ∈ Icc x y → (z : ℂ) ∈ X

/-! ## Ends of arcs -/

lemma phom_symm {V : Set ℂ} {γ δ : ℝ → ℂ} (h : PHom V γ δ) : PHom V δ γ := by
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := h
  have hm : MapsTo (fun s : ℝ => 1 - s) (Icc 0 1) (Icc 0 1) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨fun q => H (1 - q.1, q.2), h1.comp (by fun_prop) fun q hq => ⟨hm hq.1, hq.2⟩, fun s hs t ht => h2 _ (hm hs) t ht, fun K hK hKc => ?_, fun t ht => by simp [h5 t ht], fun t ht => by simp [h4 t ht]⟩
  obtain ⟨e, e1, e2⟩ := h3 K hK hKc
  exact ⟨e, e1, fun s hs t ht h => e2 _ (hm hs) t ht h⟩

lemma joins_flip {V C C' : Set ℂ} {γ : ℝ → ℂ} (h : Joins V C C' γ) : Joins V C' C (AlignM.flip γ) := by
  have hm : MapsTo (fun s : ℝ => 1 - s) (Ioo 0 1) (Ioo 0 1) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨h.cont.comp (by fun_prop) hm, fun t ht => h.mem _ (hm ht), h.tgt, ?_⟩
  have : AlignM.flip (AlignM.flip γ) = γ := by funext t; simp [AlignM.flip]
  rw [this]; exact h.src

lemma opath_joins {X F C C' : Set ℂ} {γ : ℝ → ℂ} (hc : Continuous γ) (hm : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ X \ F) (h0 : γ 0 ∈ C) (h1 : γ 1 ∈ C') : Joins (X \ F) C C' γ :=
  ⟨hc.continuousOn, hm, fun _ hO hC => cont_zero hc hO (hC h0), fun _ hO hC => cont_zero (γ := AlignM.flip γ) (hc.comp (by fun_prop : Continuous fun t : ℝ => 1 - t)) hO (hC (by simpa [AlignM.flip] using h1))⟩

lemma phom_rfl {X F C C' : Set ℂ} {γ : ℝ → ℂ} (h : Joins (X \ F) C C' γ) (hC : C ⊆ F) (hC' : C' ⊆ F) : PHom (X \ F) γ γ := by
  refine ⟨fun q => γ q.2, h.cont.comp continuousOn_snd fun q hq => hq.2, fun _ _ t ht => h.mem t ht, fun K hK hKc => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  have hF : F ⊆ Kᶜ := fun z hz h => (hK h).2 hz
  obtain ⟨a, a1, a2⟩ := h.src _ hKc.isClosed.isOpen_compl (hC.trans hF)
  obtain ⟨b, b1, b2⟩ := h.tgt _ hKc.isClosed.isOpen_compl (hC'.trans hF)
  refine ⟨min a b, lt_min a1 b1, fun _ _ t ht h => h.elim (fun h => a2 t ht (h.trans_le (min_le_left _ _))) fun h => ?_⟩
  have := b2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (h.trans_le (min_le_right _ _))
  simpa [AlignM.flip] using this

namespace Cy
variable {c : ℝ} {P : ℕ} [NeZero P] {B : ZMod P → Set ℂ} (H : Cy c P B) {X : Set ℂ}
include H

/-- **the ends are determined by the class** -/
lemma ends_eq (hX : IsOpen X) (hF : (⋃ i, B i) ⊆ X) {i j i' j' : ZMod P} {γ δ : ℝ → ℂ} (h : Joins (X \ ⋃ i, B i) (B i) (B j) γ) (h' : Joins (X \ ⋃ i, B i) (B i') (B j') δ) (hp : PHom (X \ ⋃ i, B i) γ δ) : i = i' ∧ j = j' := by
  constructor <;> by_contra hn
  · exact not_phom hX (H.cpt i) (subset_iUnion B i) hF (H.diff_cl i) (H.cpt i') (H.disj _ _ hn) h.src h'.src hp
  · exact not_phom hX (H.cpt j) (subset_iUnion B j) hF (H.diff_cl j) (H.cpt j') (H.disj _ _ hn) h.tgt h'.tgt (phom_flip hp)

lemma seg_joins (hXo : ∀ x y z : ℝ, (x : ℂ) ∈ ⋃ i, B i → (y : ℂ) ∈ ⋃ i, B i → z ∈ Icc x y → (z : ℂ) ∈ X) {x y : ℝ} (h : RGap (⋃ i, B i) x y) : ∃ i j, (x : ℂ) ∈ B i ∧ (y : ℂ) ∈ B j ∧ i ≠ j ∧ Joins (X \ ⋃ i, B i) (B i) (B j) (seg x y) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h.2.1
  obtain ⟨j, hj⟩ := mem_iUnion.1 h.2.2.1
  refine ⟨i, j, hi, hj, ?_, opath_joins (seg_cont x y) (fun t ht => ⟨(hXo _ _ _ h.2.1 h.2.2.1 (Ioo_subset_Icc_self (aff_mem h.1 ht)) : ((x + (y - x) * t : ℝ) : ℂ) ∈ X), h.2.2.2 _ (aff_mem h.1 ht)⟩) (by simpa [seg] using hi) (by simpa [seg] using hj)⟩
  rintro rfl
  have hm : (x + y) / 2 ∈ Ioo x y := ⟨by linarith [h.1], by linarith [h.1]⟩
  exact h.2.2.2 _ hm (mem_iUnion.2 ⟨i, (H.ord i).out hi hj (Ioo_subset_Icc_self hm)⟩)

/-- two gaps between the same obstacles are equal -/
lemma gap_eq {x y x' y' : ℝ} (h : RGap (⋃ i, B i) x y) (h' : RGap (⋃ i, B i) x' y') {i : ZMod P} (hx : (x : ℂ) ∈ B i) (hx' : (x' : ℂ) ∈ B i) : x = x' ∧ y = y' := by
  have key : ∀ {x y x' y' : ℝ}, RGap (⋃ i, B i) x y → RGap (⋃ i, B i) x' y' → (x : ℂ) ∈ B i → (x' : ℂ) ∈ B i → x' ≤ x := fun {x y x' y'} h h' hx hx' => by
    by_contra! hl
    have h1 : y ≤ x' := by by_contra! h2; exact h.2.2.2 _ ⟨hl, h2⟩ h'.2.1
    have hm : (x + y) / 2 ∈ Ioo x y := ⟨by linarith [h.1], by linarith [h.1]⟩
    exact h.2.2.2 _ hm (mem_iUnion.2 ⟨i, (H.ord i).out hx hx' ⟨hm.1.le, hm.2.le.trans h1⟩⟩)
  have e : x = x' := le_antisymm (key h' h hx' hx) (key h h' hx hx')
  refine ⟨e, ?_⟩
  rcases lt_trichotomy y y' with hl | hl | hl
  · exact absurd h.2.2.1 (h'.2.2.2 _ ⟨e ▸ h.1, hl⟩)
  · exact hl
  · exact absurd h'.2.2.1 (h.2.2.2 _ ⟨e ▸ h'.1, hl⟩)

/-- a gap and the same gap in the opposite direction do not occur together -/
lemma gap_flip {x y x' y' : ℝ} (h : RGap (⋃ i, B i) x y) (h' : RGap (⋃ i, B i) x' y') {i j : ZMod P} (hx : (x : ℂ) ∈ B i) (hy : (y : ℂ) ∈ B j) (hx' : (x' : ℂ) ∈ B j) (hy' : (y' : ℂ) ∈ B i) : False := by
  have hm : (x + y) / 2 ∈ Ioo x y := ⟨by linarith [h.1], by linarith [h.1]⟩
  have h1 : y' ≤ x := by
    by_contra! hl
    have : y ≤ y' := by by_contra! h2; exact h.2.2.2 _ ⟨hl, h2⟩ h'.2.2.1
    exact h.2.2.2 _ hm (mem_iUnion.2 ⟨i, (H.ord i).out hx hy' ⟨hm.1.le, hm.2.le.trans this⟩⟩)
  exact h.2.2.2 _ hm (mem_iUnion.2 ⟨j, (H.ord j).out hx' hy ⟨by linarith [h'.1, hm.1], hm.2.le⟩⟩)

/-- **Lemma 2.2 does not hold for the obstacles `B i`.** Let `P ≥ 3`. There is a horizontal arc diagram on `X \ ⋃ B` that is invariant in both forms, and contains an arc that is not aligned with the real line, hence not with any subset of it. -/
theorem counterexample (hP : 3 ≤ P) (D : Dom c X (⋃ i, B i)) :
    ∃ A : Set (ℝ → ℂ), Diagram X B A ∧ Inv₁ c X (⋃ i, B i) A ∧ Inv₂ c X (⋃ i, B i) A ∧ ∃ u ∈ A, ¬ AlignedWith X (⋃ i, B i) {z | z.im = 0} u := by
  have hF := D.sub
  have hXX := D.pre
  set F := ⋃ i, B i with hFd
  obtain ⟨e, he, hY, hend⟩ := H.exists_e
  obtain ⟨xa, xb, a1, b1, a2, b2, gl, gr⟩ := H.nbrs hP he hY
  obtain ⟨y1, y2, y3, y4, y5⟩ := H.ypack
  set Y := f (c : ℂ) ⁻¹' B (0 + 1) with hYd
  have hYF : Y ⊆ f c ⁻¹' F := preimage_mono (subset_iUnion B _)
  have hYX : Y ⊆ X := (hYF.trans (preimage_mono hF)).trans hXX
  have h0F : (0 : ℂ) ∈ F := mem_iUnion.2 ⟨0, H.zero⟩
  have hXo : IsOpen (X \ F) := D.opn.sdiff H.clF
  have hne : (X \ F)ᶜ.Nonempty := ⟨0, fun h => h.2 h0F⟩
  have hsym : ∀ z ∈ X \ F, σ z ∈ X \ F := fun z hz => ⟨D.symm z hz.1, fun h => hz.2 (by have := H.symmF _ h; rwa [Complex.conj_conj] at this)⟩
  have Hf : Half X F := ⟨D.opn, H.cptF, ⟨0, h0F⟩, low_conn hXo (H.compl_conn D.opn D.conn hF) hsym hne, low_hull D.hole fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    refine ⟨B i, subset_iUnion B i, hi, (H.conn i).isPreconnected, _, (by have := H.orb i.val; rwa [ZMod.natCast_zmod_val] at this), ofReal_im _⟩⟩
  have hdom : ∀ x ∈ Icc xa xb, (x : ℂ) ∈ X ∧ (x : ℂ) ∈ f c ⁻¹' X := fun x hx => H.hullX D.real a2 b2 hx
  -- the arc `u`
  have la : ∀ x ∈ Ioo xa (-e), (x : ℂ) ∈ X \ F := fun x hx => ⟨(hdom x ⟨hx.1.le, by linarith [hx.2]⟩).1, gl x hx⟩
  have rb : ∀ x ∈ Ioo e xb, (x : ℂ) ∈ X \ F := fun x hx => ⟨(hdom x ⟨by linarith [hx.1], hx.2.le⟩).1, gr x hx⟩
  obtain ⟨s₁, s1, s1'⟩ := exists_between a1
  obtain ⟨s₂, s2, s2'⟩ := exists_between b1
  obtain ⟨p, q, u, hp, hq, uc, ui, uW, ul, ur⟩ := Hf.exists_u a2 b2 s1 (by linarith) s2' (fun x hx => la x ⟨hx.1, by linarith [hx.2]⟩) fun x hx => rb x ⟨by linarith [hx.1], hx.2⟩
  have hp' : p ∈ Ioo xa (-e) := ⟨hp.1, by linarith [hp.2]⟩
  have hq' : q ∈ Ioo e xb := ⟨by linarith [hq.1], hq.2⟩
  have hom := fun {m : ℝ → ℂ} => Hf.hom_u (m := m) a2 b2 hp'.1 hq'.2 (fun x hx => la x ⟨hx.1, by linarith [hx.2, hp'.2]⟩) (fun x hx => rb x ⟨by linarith [hx.1, hq'.1], hx.2⟩) uc uW ul ur
  obtain ⟨a, ha⟩ := mem_iUnion.1 a2
  obtain ⟨b, hb⟩ := mem_iUnion.1 b2
  have ha0 : a ≠ 0 := fun h => by
    have := (hY xa).1 (H.maps (h ▸ ha)); rw [abs_of_neg (by linarith)] at this; linarith
  have hb0 : b ≠ 0 := fun h => by
    have := (hY xb).1 (H.maps (h ▸ hb)); rw [abs_of_pos (by linarith)] at this; linarith
  have hab : a ≠ b := fun h => ha0 (H.eq_of ((H.ord a).out ha (h ▸ hb) (show (0 : ℝ) ∈ Icc xa xb from ⟨by linarith, by linarith⟩) : ((0 : ℝ) : ℂ) ∈ B a) (by simpa using H.zero))
  have hneg : ∀ x : ℝ, (x : ℂ) ∈ B a → x < 0 := fun x hx => by
    by_contra! h
    exact ha0 (H.eq_of ((H.ord a).out ha hx (show (0 : ℝ) ∈ Icc xa x from ⟨by linarith, h⟩) : ((0 : ℝ) : ℂ) ∈ B a) (by simpa using H.zero))
  have hpos : ∀ x : ℝ, (x : ℂ) ∈ B b → 0 < x := fun x hx => by
    by_contra! h
    exact hb0 (H.eq_of ((H.ord b).out hx hb (show (0 : ℝ) ∈ Icc x xb from ⟨h, by linarith⟩) : ((0 : ℝ) : ℂ) ∈ B b) (by simpa using H.zero))
  have uJ : Joins (X \ F) (B a) (B b) u := by
    refine ⟨uc, fun t ht => (uW t ht).1, fun O hO hB => ?_, fun O hO hB => ?_⟩
    · have k : Continuous fun t : ℝ => low (X \ F) ((xa + (p - xa) * (3 * t) : ℝ) : ℂ) := (low_cont _).comp (by fun_prop)
      obtain ⟨d, d1, d2⟩ := cont_zero k hO (hB (by simp only [mul_zero, add_zero]; rw [Half.low_F a2]; exact ha))
      refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun t ht h => ?_⟩
      rw [ul t ⟨ht.1, (h.trans_le (min_le_right _ _)).le⟩]; exact d2 t ht (h.trans_le (min_le_left _ _))
    · have k : Continuous fun t : ℝ => low (X \ F) ((q + (xb - q) * (3 * (1 - t) - 2) : ℝ) : ℂ) := (low_cont _).comp (by fun_prop)
      obtain ⟨d, d1, d2⟩ := cont_zero k hO (hB (by
        rw [show q + (xb - q) * (3 * (1 - 0) - 2) = xb by ring, Half.low_F b2]; exact hb))
      refine ⟨min d (1 / 3), lt_min d1 (by norm_num), fun t ht h => ?_⟩
      have h3 := h.trans_le (min_le_right _ _)
      rw [AlignM.flip, ur (1 - t) ⟨by linarith, by linarith [ht.1]⟩]; exact d2 t ht (h.trans_le (min_le_left _ _))
  -- the diagram
  set S : Set (ℝ → ℂ) := (fun q : ℝ × ℝ => seg q.1 q.2) '' {q : ℝ × ℝ | RGap F q.1 q.2} with hS
  have hSJ : ∀ {x y : ℝ}, RGap F x y → ∃ i j, (x : ℂ) ∈ B i ∧ (y : ℂ) ∈ B j ∧ i ≠ j ∧ Joins (X \ F) (B i) (B j) (seg x y) := fun h => H.seg_joins D.real h
  have hSA : ∀ {x y : ℝ}, RGap F x y → seg x y ∈ insert u S := fun {x y} h => .inr ⟨(x, y), h, rfl⟩
  have huS : ∀ {x y : ℝ}, RGap F x y → Disjoint (u '' Ioo 0 1) (seg x y '' Ioo 0 1) := fun {x y} _ => disjoint_left.2 (by
    rintro _ ⟨t, ht, rfl⟩ ⟨s, -, e⟩
    have h1 : (u t).im < 0 := (uW t ht).2
    rw [← e, seg, ofReal_im] at h1; exact lt_irrefl _ h1)
  have huD : ∀ {x y : ℝ}, RGap F x y → ¬ PHom (X \ F) u (seg x y) ∧ ¬ PHom (X \ F) u (AlignM.flip (seg x y)) := fun {x y} h => by
    obtain ⟨i, j, h1, h2, -, h4⟩ := hSJ h
    constructor <;> intro hh
    · obtain ⟨rfl, rfl⟩ := H.ends_eq D.opn hF uJ h4 hh
      exact h.2.2.2 0 ⟨hneg x h1, hpos y h2⟩ (by simpa using h0F)
    · obtain ⟨rfl, rfl⟩ := H.ends_eq D.opn hF uJ (joins_flip h4) hh
      linarith [h.1, hpos x h1, hneg y h2]
  have ff : ∀ γ : ℝ → ℂ, AlignM.flip (AlignM.flip γ) = γ := fun γ => by funext t; simp [AlignM.flip]
  have htriv : ∀ {i j : ZMod P} {γ : ℝ → ℂ}, i ≠ j → Joins (X \ F) (B i) (B j) γ → ¬ Triv (X \ F) γ := fun {i j γ} h J =>
    not_triv D.opn (H.cpt i) (subset_iUnion B i) hF (H.diff_cl i) (H.cpt j) (subset_iUnion B j) (H.diff_cl j) (H.disj i j h) J.src J.tgt
  have hfin : {q : ℝ × ℝ | RGap F q.1 q.2}.Finite := gaps_fin hFd H.ord
  have hdiag : Diagram X B (insert u S) := by
    refine ⟨(hfin.image _).insert u, ?_, ?_, ?_, ?_, ?_⟩
    · rintro γ (rfl | ⟨⟨x, y⟩, h, rfl⟩)
      · exact ⟨a, b, uJ⟩
      · obtain ⟨i, j, -, -, -, h4⟩ := hSJ h; exact ⟨i, j, h4⟩
    · rintro γ (rfl | ⟨⟨x, y⟩, h, rfl⟩)
      · exact ui
      · exact (seg_inj h.1).injOn
    · rintro γ (rfl | ⟨⟨x, y⟩, h, rfl⟩) δ (rfl | ⟨⟨x', y'⟩, h', rfl⟩) hn
      · exact absurd rfl hn
      · exact huS h'
      · exact (huS h).symm
      · dsimp only
        rw [seg_img h.1, seg_img h'.1]
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
        obtain rfl : w = z := ofReal_injective e
        have key : ∀ {x y x' y' : ℝ}, RGap F x y → RGap F x' y' → w ∈ Ioo x y → w ∈ Ioo x' y' → x' ≤ x ∧ y ≤ y' := fun h h' hz hw =>
          ⟨not_lt.1 fun hl => h.2.2.2 _ ⟨hl, hw.1.trans hz.2⟩ h'.2.1, not_lt.1 fun hl => h.2.2.2 _ ⟨hz.1.trans hw.2, hl⟩ h'.2.2.1⟩
        obtain ⟨k1, k2⟩ := key h h' hz hw
        obtain ⟨k3, k4⟩ := key h' h hw hz
        have e1 : x = x' := le_antisymm k3 k1
        have e2 : y = y' := le_antisymm k2 k4
        exact hn (by rw [e1, e2])
    · rintro γ (rfl | ⟨⟨x, y⟩, h, rfl⟩)
      · exact htriv hab uJ
      · obtain ⟨i, j, -, -, h3, h4⟩ := hSJ h; exact htriv h3 h4
    · rintro γ (rfl | ⟨⟨x, y⟩, h, rfl⟩) δ (rfl | ⟨⟨x', y'⟩, h', rfl⟩) hn
      · exact absurd rfl hn
      · exact huD h'
      · exact ⟨fun hh => (huD h).1 (phom_symm hh), fun hh => (huD h).2 (by have := phom_flip (phom_symm hh); rwa [ff] at this)⟩
      · obtain ⟨i, j, h1, h2, -, h4⟩ := hSJ h
        obtain ⟨i', j', h1', h2', -, h4'⟩ := hSJ h'
        constructor <;> intro hh
        · obtain ⟨rfl, rfl⟩ := H.ends_eq D.opn hF h4 h4' hh
          obtain ⟨k1, k2⟩ := H.gap_eq h h' h1 h1'
          dsimp only at k1 k2 hn; exact hn (by rw [k1, k2])
        · obtain ⟨rfl, rfl⟩ := H.ends_eq D.opn hF h4 (joins_flip h4') hh
          exact H.gap_flip h h' h1 h2 h1' h2'
  -- real points between obstacles are in the preimage of the obstacles and the gap arcs
  have hreal : ∀ {x y z : ℝ}, (x : ℂ) ∈ F → (y : ℂ) ∈ F → z ∈ Icc x y → (z : ℂ) ∈ f c ⁻¹' (F ∪ ⋃ δ ∈ insert u S, δ '' Ioo 0 1) := fun {x y z} hx hy hz => by
    obtain ⟨p', q', h1, h2, h3⟩ := H.hull hx hy hz
    rw [mem_preimage, f_real]
    by_cases h : ((z ^ 2 + c : ℝ) : ℂ) ∈ F
    · exact .inl h
    · obtain ⟨v, w, k1, k2, -, -⟩ := gap_of H.clF h1 h2 h3 h
      refine .inr (mem_iUnion₂.2 ⟨seg v w, hSA k1, ?_⟩)
      rw [seg_img k1.1]; exact ⟨_, k2, rfl⟩
  refine ⟨insert u S, hdiag, ?_, ?_, u, .inl rfl, not_aligned D.opn hF (H.cpt a) (subset_iUnion B a) (H.diff_cl a) (H.cpt b) (subset_iUnion B b) (H.diff_cl b) h0F hneg hpos uJ.src uJ.tgt⟩
  · -- first form
    rintro γ (rfl | ⟨⟨x, y⟩, h, rfl⟩) N hN hsub
    · have hYN : Y ⊆ N := fun z hz => hsub (.inl (mem_iUnion.2 ⟨_, hz⟩))
      obtain ⟨ε, e1, e2, e3⟩ := ring_path y1 y2 y3 y4 y5 he hY (hN.inter (D.opn.inter (((H.diff_cl (0 + 1)).preimage (f_ct c)).isOpen_compl)))
        fun z hz => ⟨hYN hz, hYX hz, fun h => h.2 hz⟩
      set Q : Set ℂ := (N ∩ (X \ F)) ∩ {z | z.im ≤ 0}
      have hGQ : ((N ∩ (X ∩ (f c ⁻¹' (F \ B (0 + 1)))ᶜ)) \ Y) ∩ {z | z.im ≤ 0} ⊆ Q := fun z hz => ⟨⟨hz.1.1.1, hz.1.1.2.1, fun h => hz.1.1.2.2 ⟨H.subF h, hz.1.2⟩⟩, hz.2⟩
      have hrQ : ∀ x : ℝ, x ∈ Ioo xa (-e) ∨ x ∈ Ioo e xb → (x : ℂ) ∈ Q := fun x hx => by
        refine ⟨⟨hsub (hreal a2 b2 (by rcases hx with h | h <;> constructor <;> linarith [h.1, h.2])), hx.elim (la x) (rb x)⟩, ?_⟩
        rw [mem_ofPred_eq, ofReal_im]
      have hj : ∀ x y : ℝ, (∀ z ∈ uIcc x y, (z : ℂ) ∈ Q) → JoinedIn Q (x : ℂ) (y : ℂ) := fun x y h => by
        refine JoinedIn.ofLine (f := fun t : ℝ => ((x + (y - x) * t : ℝ) : ℂ)) (by fun_prop) (by simp) (by simp) ?_
        rintro _ ⟨t, ht, rfl⟩
        refine h _ ?_
        rcases le_total x y with hxy | hxy
        · rw [uIcc_of_le hxy]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        · rw [uIcc_of_ge hxy]; exact ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
      obtain ⟨p', p1, p2⟩ : ∃ p', max xa (-e - ε) < p' ∧ p' < -e := exists_between (max_lt a1 (by linarith))
      obtain ⟨q', q1, q2⟩ : ∃ q', e < q' ∧ q' < min xb (e + ε) := exists_between (lt_min b1 (by linarith))
      have hpp : p' ∈ Ioo xa (-e) := ⟨(le_max_left _ _).trans_lt p1, p2⟩
      have hqq : q' ∈ Ioo e xb := ⟨q1, q2.trans_le (min_le_left _ _)⟩
      obtain ⟨g, hg⟩ := ((hj p p' fun z hz => hrQ z (.inl (ordConnected_Ioo.uIcc_subset hp' hpp hz))).trans ((e3 p' ⟨(le_max_right _ _).trans_lt p1, p2⟩ q' ⟨q1, q2.trans_le (min_le_right _ _)⟩).mono hGQ)).trans
        (hj q' q fun z hz => hrQ z (.inr (ordConnected_Ioo.uIcc_subset hqq hq' hz)))
      have m1 : ContinuousOn (fun t : ℝ => g.extend (3 * t - 1)) (Icc (1 / 3) (2 / 3)) := (g.continuous_extend.comp (by fun_prop)).continuousOn
      have m2 : g.extend (3 * (1 / 3) - 1) = p := by norm_num
      have m3 : g.extend (3 * (2 / 3) - 1) = q := by norm_num
      have m4 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), g.extend (3 * t - 1) ∈ Q := fun t ht => by
        rw [g.extend_apply ⟨by linarith [ht.1], by linarith [ht.2]⟩]; exact hg _
      exact ⟨_, phom_of (hom m1 m2 m3 fun t ht => ⟨(m4 t ht).1.2, (m4 t ht).2⟩), bump_all (Q := (· ∈ N)) hp'.1 hq'.2 m2 m3 (fun x hx => (hrQ x (.inl ⟨hx.1, hx.2.trans_lt hp'.2⟩)).1.1)
        (fun x hx => (hrQ x (.inr ⟨hq'.1.trans_le hx.1, hx.2⟩)).1.1) fun t ht => (m4 t ht).1.1⟩
    · obtain ⟨i, j, -, -, -, h4⟩ := hSJ h
      refine ⟨_, phom_rfl h4 (subset_iUnion B i) (subset_iUnion B j), fun t ht => hsub (hreal h.2.1 h.2.2.1 (Ioo_subset_Icc_self (aff_mem h.1 ht)))⟩
  · -- second form
    have conv : ∀ {γ δ : ℝ → ℂ}, PHom (X \ F) γ δ → Dec (f c ⁻¹' X) (f c ⁻¹' F) δ 0 1 → ∃ δ, PHom (X \ F) γ δ ∧ ∃ T : Set (ℝ × ℝ), T.Finite ∧
        (∀ q ∈ T, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ ∃ α ∈ insert u S, ∃ ℓ, (IsLift c ℓ α ∨ IsLift c ℓ (AlignM.flip α)) ∧ PHom (f c ⁻¹' X \ f c ⁻¹' F) (piece δ q) ℓ) ∧
        (∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → Disjoint (Ioo q.1 q.2) (Ioo q'.1 q'.2)) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, (∀ q ∈ T, t ∉ Ioo q.1 q.2) → δ t ∈ f c ⁻¹' F := fun {γ δ} h ⟨T, t1, t2, t3, t4⟩ => by
      refine ⟨δ, h, T, t1, fun q hq => ?_, t3, t4⟩
      obtain ⟨k1, k2, k3, x, y, k4, k5, k6⟩ := t2 q hq
      obtain ⟨v, w, g1, ℓ, g2, g3⟩ := gap_lift rfl k4 (H.subF h0F) k5
      refine ⟨k1, k2, k3, seg v w, hSA g1, ?_⟩
      rcases k6 with k6 | k6
      · exact ⟨ℓ, g3, phom_of (k6.trans g2)⟩
      · refine ⟨AlignM.flip ℓ, ?_, phom_of (k6.trans g2.flip)⟩
        have hl : ∀ {ℓ α : ℝ → ℂ}, IsLift c ℓ α → IsLift c (AlignM.flip ℓ) (AlignM.flip α) := fun {ℓ α} h => by
          have hm : MapsTo (fun s : ℝ => 1 - s) (Ioo 0 1) (Ioo 0 1) := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
          exact ⟨h.1.comp (by fun_prop) hm, fun t ht => h.2 _ (hm ht)⟩
        exact g3.elim (fun h => .inr (hl h)) fun h => .inl (by have := hl h; rwa [ff] at this)
    rintro γ (rfl | ⟨⟨x, y⟩, h, rfl⟩)
    · have hP' : Pic X F (f c ⁻¹' X) (f c ⁻¹' F) Y xa e p q xb := {
        cl := H.clF.preimage (f_ct c), fin := H.fin₁, cpt := y1, conn := y2, full := y3, ntr := y4, symm := y5, pos := he, re := hY, yF := hYF
        rest := by rw [hYd, ← preimage_sdiff]; exact (H.diff_cl _).preimage (f_ct c)
        sub := H.subF, opn := D.opn, opn₁ := D.opn.preimage (f_ct c), yX := hYX, yX₁ := hYF.trans (preimage_mono hF), dom := hdom, ha := a2, hb := b2, hp := hp', hq := hq', gl := gl, gr := gr }
      obtain ⟨m, m1, m2, m3, m4, m5⟩ := hP'.pass' hend
      exact conv (phom_of (hom m1 m2 m3 m4)) m5
    · obtain ⟨i, j, -, -, -, h4⟩ := hSJ h
      refine conv (phom_rfl h4 (subset_iUnion B i) (subset_iUnion B j)) (trav (H.clF.preimage (f_ct c)) H.fin₁ zero_le_one (κ := fun t => x + (y - x) * t) (by fun_prop) (fun s _ t _ hst => ?_) ?_ ?_ (fun z hz => ?_) fun t _ => rfl)
      · have := sub_pos.2 h.1; dsimp only at this ⊢; nlinarith
      · simpa using H.subF h.2.1
      · simpa using H.subF h.2.2.1
      · exact (H.hullX D.real h.2.1 h.2.2.1 (by simpa using hz)).2

end Cy
end MLC.Lm

end PieceN

/-! # Bushes of real polynomials; period doubling -/

noncomputable section PieceI
open Set Filter Topology Metric Complex Function
open MLC.HC MLC.AlignM MLC.Rg MLC.FinOrb
open MLC.Tun (Kn)
open MLC.Nc (Chain)

namespace MLC.Lm
local notation "σ" => starRingEnd ℂ
local notation "𝕋" => Tn.TT Tn.dht

/-! ## The bushes of a real polynomial -/

lemma iter_conj (c : ℝ) (n : ℕ) (z : ℂ) : (f (c : ℂ))^[n] (σ z) = σ ((f c)^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, f_conj]

lemma iter_real (c : ℝ) (n : ℕ) (x : ℝ) : (f (c : ℂ))^[n] x = (((fun u : ℝ => u ^ 2 + c)^[n] x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, f_real]

lemma kn_conj {c : ℝ} {m : ℕ} {z : ℂ} (hz : z ∈ Kn (c : ℂ) m) : σ z ∈ Kn (c : ℂ) m := by
  obtain ⟨U, V, h1, h2, h3, h4⟩ := hz
  have hc : σ (c : ℂ) = c := conj_ofReal c
  have e := Lit.Kf_conj (c : ℂ) m U
  have q := Lit.QL_conj h1
  rw [hc] at e q
  refine ⟨σ ⁻¹' U, σ ⁻¹' V, q, ?_, ?_, ?_⟩
  · rw [e, mem_preimage, map_zero]; exact h2
  · rw [e]
    have : σ ⁻¹' Kf (f (c : ℂ))^[m] U = σ '' Kf (f (c : ℂ))^[m] U := by
      ext w; exact ⟨fun h => ⟨_, h, conj_conj w⟩, by rintro ⟨v, hv, rfl⟩; rwa [mem_preimage, conj_conj]⟩
    rw [this]; exact h3.image _ continuous_conj.continuousOn
  · rw [e, mem_preimage, conj_conj]; exact h4

lemma bsh_conj {c : ℝ} {p m i : ℕ} {z : ℂ} (hz : z ∈ Bsh (c : ℂ) p m i) : σ z ∈ Bsh (c : ℂ) p m i := by
  obtain ⟨k, hk, w, hw, rfl⟩ := mem_bsh.1 hz
  exact mem_bsh.2 ⟨k, hk, σ w, kn_conj hw, iter_conj c k w⟩

variable {c : ℝ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}

/-- **`B_0 ∩ ℝ` is not symmetric to `0`** -/
lemma bsh_asym (C : Chain (c : ℂ) N n t t' ρ y) (hP : 2 ≤ n (N - 1)) : ∃ x : ℝ, (x : ℂ) ∈ Bsh (c : ℂ) (n (N - 1)) (n N) 0 ∧ ((-x : ℝ) : ℂ) ∉ Bsh (c : ℂ) (n (N - 1)) (n N) 0 := by
  by_contra! hcon
  obtain ⟨hp, hd, hm, ⟨K, T⟩, hβ, h0, -⟩ := lvl_facts C
  have hlt : n (N - 1) < n N := by
    have h1 := C.pos
    have := (C.lt (N - 1) (by omega)).1
    rwa [Nat.sub_add_cancel h1] at this
  have : NeZero (n (N - 1)) := ⟨hp.ne'⟩
  obtain ⟨D, G⟩ := Fl.cage_chain C
  set P := n (N - 1)
  set m := n N
  have ho : ∀ i, OrdConnected {x : ℝ | (x : ℂ) ∈ Bsh (c : ℂ) P m i} := fun i => by
    obtain ⟨a1, a2, a3, a4⟩ := bsh_cont C i
    exact real_ord a1 a2.isPreconnected a3 a2.nonempty fun z hz => bsh_conj hz
  have hcp : ∀ i, IsCompact {x : ℝ | (x : ℂ) ∈ Bsh (c : ℂ) P m i} := fun i => by
    obtain ⟨a1, -, -, -⟩ := bsh_cont C i
    refine Metric.isCompact_of_isClosed_isBounded (a1.isClosed.preimage continuous_ofReal) ?_
    obtain ⟨R, hR⟩ := a1.isBounded.subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : ℝ)) (r := R)).subset fun x hx => ?_
    have := hR hx
    rwa [mem_closedBall_zero_iff, Complex.norm_real, ← mem_closedBall_zero_iff] at this
  have hz0 : ((0 : ℝ) : ℂ) ∈ Bsh (c : ℂ) P m 0 := by rw [ofReal_zero]; exact (Rg.bsh_zero C 0).2 (Nat.zero_mod _)
  have himg : ∀ i j, (f (c : ℂ))^[j] '' Bsh (c : ℂ) P m i = Bsh (c : ℂ) P m (i + j) := fun i j => Pt.bsh_iter C i j
  obtain ⟨e, e1, e2⟩ := (hcp 0).exists_isGreatest ⟨0, hz0⟩
  have he0 : 0 ≤ e := e2 hz0
  have hB0 : ∀ x : ℝ, (x : ℂ) ∈ Bsh (c : ℂ) P m 0 ↔ |x| ≤ e := fun x =>
    ⟨fun hx => abs_le.2 ⟨by linarith [e2 (hcon x hx)], e2 hx⟩, fun hx => (ho 0).out (hcon e e1) e1 (abs_le.1 hx)⟩
  have hf1 : ∀ x : ℝ, (x : ℂ) ∈ Bsh (c : ℂ) P m 0 → ((x ^ 2 + c : ℝ) : ℂ) ∈ Bsh (c : ℂ) P m 1 := fun x hx => by
    rw [← f_real, ← show (f (c : ℂ))^[1] '' Bsh (c : ℂ) P m 0 = Bsh (c : ℂ) P m 1 from himg 0 1]; exact ⟨_, hx, rfl⟩
  -- the right end of `B_1 ∩ ℝ`
  have hr1 : ∀ x : ℝ, (x : ℂ) ∈ Bsh (c : ℂ) P m 1 → x ≤ e ^ 2 + c := fun x hx => by
    by_contra! h
    rw [← show (f (c : ℂ))^[1] '' Bsh (c : ℂ) P m 0 = Bsh (c : ℂ) P m 1 from himg 0 1] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    have h1 : 0 < x - c := by nlinarith [sq_nonneg e]
    have h2 : w ^ 2 = ((√(x - c) : ℝ) : ℂ) ^ 2 := by
      rw [← ofReal_pow, Real.sq_sqrt h1.le]
      have : w ^ 2 + c = x := hwx
      push_cast; linear_combination this
    have h3 : ((√(x - c) : ℝ) : ℂ) ∈ Bsh (c : ℂ) P m 0 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
      · exact h ▸ hw
      · have := hcon (-√(x - c)) (by rw [ofReal_neg, ← h]; exact hw)
        rwa [neg_neg] at this
    have h4 := (Real.sqrt_le_left he0).1 (e2 h3)
    linarith
  have hr1' : ((e ^ 2 + c : ℝ) : ℂ) ∈ Bsh (c : ℂ) P m 1 := hf1 e e1
  have hc1 : (c : ℂ) ∈ Bsh (c : ℂ) P m 1 := by simpa using hf1 0 hz0
  obtain ⟨l, l1, l2⟩ := (hcp 1).exists_isLeast ⟨c, hc1⟩
  have hJ : ∀ x : ℝ, x ∈ Icc l (e ^ 2 + c) ↔ (x : ℂ) ∈ Bsh (c : ℂ) P m 1 := fun x => ⟨fun h => (ho 1).out l1 hr1' h, fun h => ⟨l2 h, hr1 x h⟩⟩
  -- the homeomorphism of `B_1 ∩ ℝ` to `B_0 ∩ ℝ`
  set g : ℝ → ℝ := (fun u : ℝ => u ^ 2 + c)^[P - 1]
  have hP1 : 1 + (P - 1) = P := by omega
  have hB : Bsh (c : ℂ) P m (1 + (P - 1)) = Bsh (c : ℂ) P m 0 := by rw [hP1]; exact Pt.bsh_congr (by rw [Nat.mod_self, Nat.zero_mod])
  have hmaps : ∀ x ∈ Icc l (e ^ 2 + c), |g x| ≤ e := fun x hx => by
    rw [← hB0, ← hB, ← himg 1 (P - 1), ← iter_real]; exact ⟨_, (hJ x).1 hx, rfl⟩
  have hinjC : InjOn (f (c : ℂ))^[P - 1] (Bsh (c : ℂ) P m 1) := by
    have h1 := (G.inj_iter (P - 1) 0 1 fun k hk h => by
      have h2 : ((1 + k : ℕ) : ZMod P) = 0 := by push_cast; exact h
      rw [ZMod.natCast_eq_zero_iff] at h2
      exact absurd (Nat.le_of_dvd (by omega) h2) (by omega)).1
    have h2 := h1.mono (G.b_sub _ 1)
    have h3 : (1 : ZMod P).val = 1 % P := by rw [← Nat.cast_one, ZMod.val_natCast]
    simp only [h3] at h2
    rw [show Bsh (c : ℂ) P m 1 = Bsh (c : ℂ) P m (1 % P) from (bsh_mod _ _ _ _).symm]
    exact h2
  have hinj : InjOn g (Icc l (e ^ 2 + c)) := fun x hx x' hx' h => by
    have := hinjC ((hJ x).1 hx) ((hJ x').1 hx') (by rw [iter_real, iter_real]; exact congrArg _ h)
    exact ofReal_injective this
  have hsurj : ∀ v : ℝ, |v| ≤ e → ∃ x ∈ Icc l (e ^ 2 + c), g x = v := fun v hv => by
    have h1 := (hB0 v).2 hv
    rw [← hB, ← himg 1 (P - 1)] at h1
    obtain ⟨w, hw, hwv⟩ := h1
    have h2 : σ w = w := hinjC (bsh_conj hw) hw (by rw [iter_conj, hwv, conj_ofReal])
    obtain ⟨x, rfl⟩ := conj_eq_iff_real.1 h2
    refine ⟨x, (hJ x).2 hw, ?_⟩
    rw [iter_real] at hwv; exact ofReal_injective hwv
  have hle : l ≤ e ^ 2 + c := l2 hr1'
  have hg : Continuous g := Continuous.iterate (by fun_prop) _
  have hend : g (e ^ 2 + c) = e ∨ g (e ^ 2 + c) = -e := by
    have hre : e ^ 2 + c ∈ Icc l (e ^ 2 + c) := ⟨hle, le_rfl⟩
    have hb := abs_le.1 (hmaps _ hre)
    rcases hg.continuousOn.strictMonoOn_of_injOn_Icc' hle hinj with h | h
    · obtain ⟨x, hx, hx'⟩ := hsurj e (abs_of_nonneg he0).le
      have := h.monotoneOn hx hre hx.2
      exact .inl (by linarith [hb.2])
    · obtain ⟨x, hx, hx'⟩ := hsurj (-e) (by rw [abs_neg, abs_of_nonneg he0])
      have := h.antitoneOn hx hre hx.2
      exact .inr (by linarith [hb.1])
  set s := g (e ^ 2 + c)
  have hs2 : s ^ 2 = e ^ 2 := by rcases hend with h | h <;> rw [h]; ring
  have hPit : ∀ x : ℝ, (f (c : ℂ))^[P] x = ((g (x ^ 2 + c) : ℝ) : ℂ) := fun x => by
    conv_lhs => rw [show P = (P - 1) + 1 by omega]
    rw [iterate_add_apply, iterate_one, f_real, iter_real]
  have hfix : (f (c : ℂ))^[P] s = s := by rw [hPit, hs2]
  -- the fixed point is in all petals of the flower
  have hsB : (s : ℂ) ∈ Bsh (c : ℂ) P m 0 := (hB0 s).2 (by rcases hend with h | h <;> rw [h]; exacts [(abs_of_nonneg he0).le, by rw [abs_neg, abs_of_nonneg he0]])
  obtain ⟨k, ⟨hk, hk'⟩, w, hw, hws⟩ := mem_bsh.1 hsB
  have hall : ∀ j, (s : ℂ) ∈ (f (c : ℂ))^[k + P * j] '' Kn (c : ℂ) m := fun j => ⟨w, hw, by
    rw [Nat.add_comm, iterate_add_apply, hws, iterate_mul]; exact iterate_fixed hfix j⟩
  obtain ⟨a, ha⟩ : P ∣ k := Nat.dvd_of_mod_eq_zero (by rw [hk', Nat.zero_mod])
  obtain ⟨b, hb⟩ := hd
  have hab : a ≤ b := by
    by_contra! h
    have := Nat.mul_le_mul_left P h.le
    rw [← ha, ← hb] at this; omega
  have e3 : k + P * (b - a) = m := by rw [ha, hb, ← Nat.mul_add, Nat.add_sub_cancel' hab]
  have sK : (s : ℂ) ∈ (f (c : ℂ))^[0] '' Kn (c : ℂ) m := by
    have := hall (b - a); rwa [e3, image_mod T.cyc, Nat.mod_self] at this
  have sK' : (s : ℂ) ∈ (f (c : ℂ))^[P] '' Kn (c : ℂ) m := by
    have := hall (b - a + 1); rwa [Nat.mul_add, ← Nat.add_assoc, e3, mul_one, image_mod T.cyc, Nat.add_mod_left, Nat.mod_eq_of_lt hlt] at this
  have hcusp := (lit_meet C hm hlt hp.ne sK sK').2
  have hepos : 0 < e := he0.lt_of_ne fun h => by
    have : s = 0 := by rcases hend with h' | h' <;> rw [h', ← h]; simp
    rw [this] at hcusp
    exact h0 _ (by simpa using hcusp.symm)
  -- so the petal at `0` contains `B_0 ∩ ℝ`
  have hKo : OrdConnected {x : ℝ | (x : ℂ) ∈ Kn (c : ℂ) m} := real_ord T.cpt T.conn.isPreconnected (by simpa using T.full_i (i := 0) hm) T.conn.nonempty fun z hz => kn_conj hz
  have sK0 : (s : ℂ) ∈ Kn (c : ℂ) m := by simpa using sK
  have sKn : ((-s : ℝ) : ℂ) ∈ Kn (c : ℂ) m := by
    rw [T.pre, mem_preimage] at sK0 ⊢
    rwa [f_real, neg_sq, ← f_real]
  have hv : |g c| ≤ e := hmaps c ((hJ c).2 hc1)
  have hvK : ((g c : ℝ) : ℂ) ∈ Kn (c : ℂ) m := by
    rcases hend with h | h
    · exact hKo.out sKn sK0 (by rw [h]; exact abs_le.1 hv)
    · exact hKo.out sK0 sKn (by rw [h, neg_neg]; exact abs_le.1 hv)
  have hvP : ((g c : ℝ) : ℂ) ∈ (f (c : ℂ))^[P] '' Kn (c : ℂ) m := ⟨0, T.zero, by have := hPit 0; simpa using this⟩
  have hcusp' := (lit_meet C hm hlt hp.ne (by simpa using hvK) hvP).2
  have h5 : g c = g (e ^ 2 + c) := ofReal_injective (hcusp'.trans hcusp.symm)
  have h6 := hinj ((hJ c).2 hc1) ⟨hle, le_rfl⟩ h5
  nlinarith

/-- **the bushes of a satellite level form a cycle of real obstacles** -/
theorem cy_bush (C : Chain (c : ℂ) N n t t' ρ y) (hP : 2 ≤ n (N - 1)) [NeZero (n (N - 1))] : Cy c (n (N - 1)) fun i => Bsh (c : ℂ) (n (N - 1)) (n N) i.val := by
  obtain ⟨D, G⟩ := Fl.cage_chain C
  refine ⟨G.cpt, G.conn, G.full, G.nontriv, G.img, G.zero, fun i j h => (G.off i j h).mono_right (G.sub j), fun i z hz => bsh_conj hz, ?_⟩
  rw [ZMod.val_zero]; exact bsh_asym C hP

/-! ## The domain `{G_c < 1}` -/

lemma gr_conj (c : ℝ) (z : ℂ) : Gr (c : ℂ) (σ z) = Gr c z := by
  unfold Gr; congr 1; funext j; rw [iter_conj, Lp, Lp, Complex.norm_conj]

/-- the domain `{G_c < 1}`, on which `f` is a quadratic-like map, contains the bushes and satisfies the hypotheses -/
theorem dom_gr {P : ℕ} [NeZero P] {B : ZMod P → Set ℂ} (H : Cy c P B) (hc : (c : ℂ) ∈ M) (hB : ∀ i, ∀ z ∈ B i, Gr (c : ℂ) z = 0) : Dom c {z | Gr (c : ℂ) z < 1} (⋃ i, B i) := by
  have e : {z | Gr (c : ℂ) z < 1} = Delay.Om (c : ℂ) 0 := by ext z; exact Wr5.om_iff.symm
  refine ⟨isOpen_lt (Delay.Gr_continuous _) continuous_const, e ▸ (Wr5.om_conn hc).isPreconnected, fun z hz => by rw [mem_ofPred_eq, gr_conj]; exact hz, e ▸ Wr5.om_hull (c : ℂ), fun z hz => ?_, fun z hz => ?_, fun x y z hx hy hz => ?_⟩
  · have h1 : Gr (c : ℂ) (f c z) < 1 := hz
    rw [FinOrb.Gr_f] at h1
    rw [mem_ofPred_eq]; have := Gr_nonneg (c : ℂ) z; linarith
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [mem_ofPred_eq, hB i z hi]; exact one_pos
  · -- the orbit stays between the obstacles
    obtain ⟨R, hR⟩ := H.cptF.isBounded.subset_closedBall 0
    have h1 : ∀ k, ∃ p q : ℝ, (p : ℂ) ∈ ⋃ i, B i ∧ (q : ℂ) ∈ ⋃ i, B i ∧ (fun u : ℝ => u ^ 2 + c)^[k] z ∈ Icc p q := fun k => by
      induction k with
      | zero => exact ⟨x, y, hx, hy, hz⟩
      | succ k ih => obtain ⟨p, q, h1, h2, h3⟩ := ih; rw [iterate_succ_apply']; exact H.hull h1 h2 h3
    have h2 : (z : ℂ) ∈ Prim.fill (c : ℂ) := by
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset ?_
      rintro _ ⟨k, rfl⟩
      obtain ⟨p, q, h1, h2, h3⟩ := h1 k
      have h4 := hR h1; have h5 := hR h2
      rw [mem_closedBall_zero_iff, Complex.norm_real] at h4 h5
      dsimp only
      rw [iter_real, mem_closedBall_zero_iff, Complex.norm_real]
      exact abs_le.2 ⟨by linarith [(abs_le.1 h4).1, h3.1], by linarith [(abs_le.1 h5).2, h3.2]⟩
    rw [Tn.fill_eq] at h2
    rw [mem_ofPred_eq, show Gr (c : ℂ) z = 0 from h2]; exact one_pos

/-- **Lemma 2.2 does not hold for the bushes of a real polynomial**: every level of period at least `3` that is followed by a satellite level -/
theorem bush_counterexample (C : Chain (c : ℂ) N n t t' ρ y) (hP : 3 ≤ n (N - 1)) [NeZero (n (N - 1))] :
    ∃ A : Set (ℝ → ℂ), Diagram {z | Gr (c : ℂ) z < 1} (fun i : ZMod (n (N - 1)) => Bsh (c : ℂ) (n (N - 1)) (n N) i.val) A ∧
      Inv₁ c {z | Gr (c : ℂ) z < 1} (⋃ i : ZMod (n (N - 1)), Bsh (c : ℂ) (n (N - 1)) (n N) i.val) A ∧ Inv₂ c {z | Gr (c : ℂ) z < 1} (⋃ i : ZMod (n (N - 1)), Bsh (c : ℂ) (n (N - 1)) (n N) i.val) A ∧
      ∃ u ∈ A, ¬ AlignedWith {z | Gr (c : ℂ) z < 1} (⋃ i : ZMod (n (N - 1)), Bsh (c : ℂ) (n (N - 1)) (n N) i.val) {z | z.im = 0} u :=
  (cy_bush C (by omega)).counterexample hP (dom_gr (cy_bush C (by omega)) (Btt.mem_M_of_Gr (Pt.lit_gr C (Pt.bsh_lit C 0 ((Rg.bsh_zero C 0).2 (Nat.zero_mod _))))) fun i _ hz => Pt.lit_gr C (Pt.bsh_lit C i.val hz))

/-- **Period doubling.** There is a real parameter `c`, infinitely renormalizable with the periods `2, 4, 8, …`, such that at every level `n ≥ 2` the bushes `B_0, …, B_(2 ^ n - 1)`, unions of the two little Julia sets of period `2 ^ (n + 1)` that touch, have an invariant arc diagram that is not aligned with the real line. -/
theorem feigenbaum_counterexample : ∃ c : ℝ, (c : ℂ) ∈ M ∧ renPeriods (c : ℂ) = range (fun k => 2 ^ (k + 1)) ∧ ∀ n, 2 ≤ n →
    ∃ A : Set (ℝ → ℂ), Diagram {z | Gr (c : ℂ) z < 1} (fun i : ZMod (2 ^ n) => Bsh (c : ℂ) (2 ^ n) (2 ^ (n + 1)) i.val) A ∧
      Inv₁ c {z | Gr (c : ℂ) z < 1} (⋃ i : ZMod (2 ^ n), Bsh (c : ℂ) (2 ^ n) (2 ^ (n + 1)) i.val) A ∧ Inv₂ c {z | Gr (c : ℂ) z < 1} (⋃ i : ZMod (2 ^ n), Bsh (c : ℂ) (2 ^ n) (2 ^ (n + 1)) i.val) A ∧
      ∃ u ∈ A, ¬ AlignedWith {z | Gr (c : ℂ) z < 1} (⋃ i : ZMod (2 ^ n), Bsh (c : ℂ) (2 ^ n) (2 ^ (n + 1)) i.val) {z | z.im = 0} u := by
  obtain ⟨i, hi, hr, hu⟩ := Ar.doubling
  have Sy := Tn.sys Tn.dht
  -- the letter of period doubling is a satellite letter
  have hsat : (𝕋).satellite i := by
    obtain ⟨j, hj, hjr⟩ := (Sy.angleTuning Tn.dht TnI.tuneRay).all 2 le_rfl
    obtain ⟨h1, -⟩ := Sy.rot j hj
    have h3 : Chart.e (1 / (2 : ℕ)) = -1 := by
      rw [Chart.e, ← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
    rw [hjr, h3] at h1
    exact hu j (h1.unique (IsPrimitiveRoot.neg_one 0 (by norm_num))) ▸ hj
  have hv := List.cons_ne_nil i []
  obtain ⟨x, hx, hit, huq⟩ := Ar.exists_fix hv
  have hxr : (x : ℂ).im = 0 := by
    have h1 := Ar.tau_conj hi hr hu x
    rw [show (𝕋).τ i x = x from hx] at h1
    exact Complex.conj_eq_iff_im.1 (congrArg Subtype.val (huq _ h1))
  have hxt : (((x : ℂ).re : ℝ) : ℂ) = x := Complex.ext (by simp) (by simp [hxr])
  have hl : ∀ k, Ar.pseq [i] hv k = i := fun k => by simp [Ar.pseq]
  have hper : ∀ k, (𝕋).lvlPeriod (Ar.pseq [i] hv) k = 2 ^ k := fun k => by simp [TuningData.lvlPeriod, hl, hi]
  have hP := Ck.periods_eq hit
  simp only [hper] at hP
  have hinf : (renPeriods (x : ℂ)).Infinite := by
    rw [hP]; exact infinite_range_of_injective fun a b h => by simpa using Nat.pow_right_injective le_rfl h
  obtain ⟨n, t, t', ρ, y, n1, n2, n3⟩ := exists_chain hinf (Wr.satFrom_zero Sy Tn.dht Ck.out.ren hit fun k => by rw [hl]; exact hsat)
  have hn : ∀ k, n k = 2 ^ k := fun k => by
    rcases k with _ | k
    · simpa using (n3 1 le_rfl).zero
    · have h1 : StrictMono fun k => n (k + 1) := fun a b h => n1 (by omega)
      have h2 : StrictMono fun k => 2 ^ (k + 1) := fun a b h => Nat.pow_lt_pow_right one_lt_two (by omega)
      exact congrFun ((h1.range_inj_of_wellFoundedLT h2).1 (n2.symm.trans hP)) k
  obtain rfl : n = fun k => 2 ^ k := funext hn
  refine ⟨(x : ℂ).re, by rw [hxt]; exact x.2, by rw [hxt]; exact hP, fun k hk => ?_⟩
  have C := n3 (k + 1) (by omega)
  rw [← hxt] at C
  have : NeZero ((fun k => 2 ^ k) (k + 1 - 1)) := ⟨by simp⟩
  exact bush_counterexample C (show 3 ≤ 2 ^ k from (by norm_num : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right two_pos hk))

end MLC.Lm

end PieceI

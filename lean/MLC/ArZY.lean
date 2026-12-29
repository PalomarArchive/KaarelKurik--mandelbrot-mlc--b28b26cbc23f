module

public import MLC.Funnel

@[expose] public section

/-! # Area and moduli: exponential decay

`area_ring`: if `mod (V ∖ K) ≥ k + 1`, then `(5/4)^k |K| ≤ |V|`. No regularity of `V` or `K`: `K` is connected, `V` is bounded.

Proof: the circles `lvl E y` bound domains `Rg E y a ⊇ K`, which are nested (`rg_nest`); a layer of height 1 between two of them has area at least `1/π` times the area of the inner one (`layer`): each circle in the layer
goes around the inner domain, so its length `L` satisfies `π L² ≥ |inner|`. -/

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real ENNReal

noncomputable section
namespace MLC.Funnel

/-- the domain of `a` inside a curve -/
def Rg (E : ℂ → ℂ) (y : ℝ) (a : ℂ) : Set ℂ := connectedComponentIn (lvl E y)ᶜ a

lemma clos_comp {γ : Set ℂ} (hγ : IsClosed γ) {a x : ℂ} (hx : x ∈ closure (connectedComponentIn γᶜ a)) (hxγ : x ∉ γ) : x ∈ connectedComponentIn γᶜ a := by
  have ho : IsOpen (connectedComponentIn γᶜ x) := hγ.isOpen_compl.connectedComponentIn
  obtain ⟨w, w1, w2⟩ := mem_closure_iff.1 hx _ ho (mem_connectedComponentIn hxγ)
  rw [connectedComponentIn_eq w2, ← connectedComponentIn_eq w1]
  exact mem_connectedComponentIn hxγ

section
variable {E : ℂ → ℂ} {m : ℝ} {A V K : Set ℂ} {a : ℂ}

lemma lvl_cpt (h : Emb E m A) {y : ℝ} (hy : y ∈ Ioo 0 m) : IsCompact (lvl E y) := by
  have := compact_band h.diff.continuousOn h.period (a := y) (b := y) hy.1 hy.2
  rwa [show {z : ℂ | y ≤ z.im ∧ z.im ≤ y} = {z | z.im = y} from ext fun z => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩] at this

lemma band_disj (h : Emb E m A) {J : Set ℝ} (hJ : J ⊆ Ioo 0 m) {y : ℝ} (hy : y ∈ Ioo 0 m) (hyJ : y ∉ J) : Disjoint (E '' {z | z.im ∈ J}) (lvl E y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
  obtain ⟨n, hn⟩ := h.inj w (show w.im ∈ _ from by rw [show w.im = y from hw]; exact hy) z (hJ hz) hwz
  have := congrArg Complex.im hn
  simp only [add_im, intCast_im, add_zero] at this
  exact hyJ (by rw [← show w.im = y from hw, ← this]; exact hz)

lemma sub_rg (γ : Set ℂ) {T : Set ℂ} (hT : IsPreconnected T) (hd : Disjoint T γ) {x : ℂ} (h1 : x ∈ T) (h2 : x ∈ connectedComponentIn γᶜ a) : T ⊆ connectedComponentIn γᶜ a := by
  rw [connectedComponentIn_eq h2]
  exact hT.subset_connectedComponentIn h1 (subset_compl_iff_disjoint_right.2 hd)

variable (h : Emb E m A) (hin : ∀ y ∈ Ioo 0 m, a ∉ lvl E y ∧ Bornology.IsBounded (Rg E y a))
include h hin

omit h in
lemma rg_sub {y y' : ℝ} (hy : y ∈ Ioo 0 m) (hd : Disjoint (lvl E y') (Rg E y a)) : Rg E y a ⊆ Rg E y' a :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn (hin y hy).1) (subset_compl_iff_disjoint_right.2 hd.symm)

/-- the domains are nested -/
lemma rg_nest {y y' : ℝ} (hy : y ∈ Ioo 0 m) (hy' : y' ∈ Ioo 0 m) (hne : y ≠ y') : Rg E y a ⊆ Rg E y' a ∨ Rg E y' a ⊆ Rg E y a := by
  by_contra! hcon
  have hd : Disjoint (lvl E y) (lvl E y') := by
    have := band_disj h (J := {y}) (singleton_subset_iff.2 hy) hy' (by simpa using hne.symm)
    exact this
  have key : ∀ {u v : ℝ}, u ∈ Ioo 0 m → v ∈ Ioo 0 m → Disjoint (lvl E v) (lvl E u) → ¬ Rg E u a ⊆ Rg E v a → lvl E v ⊆ Rg E u a := fun {u v} hu hv huv hn => by
    obtain ⟨x, x1, x2⟩ := not_disjoint_iff.1 fun hh => hn (rg_sub hin hu hh)
    exact sub_rg _ (isPreconnected_lvl h.diff.continuousOn hv) huv x1 x2
  have h1 := key hy hy' hd.symm hcon.1
  have h2 := key hy' hy hd hcon.2
  have c1 := (lvl_cpt h hy).isClosed
  have c2 := (lvl_cpt h hy').isClosed
  have hclo : IsClosed (Rg E y a ∪ Rg E y' a) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    rw [closure_union] at hx
    rcases hx with hx | hx
    · by_cases hxy : x ∈ lvl E y
      · exact .inr (h2 hxy)
      · exact .inl (clos_comp c1 hx hxy)
    · by_cases hxy : x ∈ lvl E y'
      · exact .inl (h1 hxy)
      · exact .inr (clos_comp c2 hx hxy)
  have hop : IsOpen (Rg E y a ∪ Rg E y' a) := c1.isOpen_compl.connectedComponentIn.union c2.isOpen_compl.connectedComponentIn
  have := IsClopen.eq_univ ⟨hclo, hop⟩ ⟨a, .inl (mem_connectedComponentIn (hin y hy).1)⟩
  exact NormedSpace.unbounded_univ ℝ ℂ (this ▸ (hin y hy).2.union (hin y' hy').2)

/-- the band between two circles lies between the domains -/
lemma rg_band {i j : ℝ} (hi : i ∈ Ioo 0 m) (hj : j ∈ Ioo 0 m) {J : Set ℝ} (hJ : J ⊆ Ioo 0 m) (hJi : Convex ℝ (insert i J)) (hJj : Convex ℝ (insert j J)) (hiJ : i ∉ J) (hjJ : j ∉ J) (hij : i ≠ j)
    (hs : Rg E i a ⊆ Rg E j a) : (∀ y ∈ J, Rg E i a ⊆ Rg E y a) ∧ E '' {z | z.im ∈ J} ⊆ Rg E j a \ Rg E i a := by
  have hc := h.diff.continuousOn
  have c1 := (lvl_cpt h hi).isClosed
  have c2 := (lvl_cpt h hj).isClosed
  have hband : ∀ {t}, t ∈ insert j J → lvl E t ⊆ E '' {z | z.im ∈ insert j J} := fun {t} ht => image_mono fun z hz => by rw [mem_ofPred_eq, show z.im = t from hz]; exact ht
  have h1 : Disjoint (E '' {z | z.im ∈ insert j J}) (Rg E i a) := by
    by_contra hh
    obtain ⟨x, x1, x2⟩ := not_disjoint_iff.1 hh
    have h2 := sub_rg _ (isPreconnected_band hc hJj (insert_subset hj hJ)) (band_disj h (insert_subset hj hJ) hi (by simp [hij, hiJ])) x1 x2
    have h3 : E (j * I) ∈ lvl E j := ⟨j * I, by simp, rfl⟩
    exact connectedComponentIn_subset _ _ (hs (h2 (hband (mem_insert _ _) h3))) h3
  refine ⟨fun y hy => rg_sub hin hi (h1.mono_left (hband (mem_insert_of_mem _ hy))), fun x hx => ⟨?_, fun hx' => Set.disjoint_left.1 h1 (image_mono (t := {z | z.im ∈ insert j J}) (fun z hz => mem_insert_of_mem _ hz) hx) hx'⟩⟩
  -- a point of the circle `i` in the outer domain
  obtain ⟨p, hp⟩ : (frontier (Rg E i a)).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨a, mem_connectedComponentIn (hin i hi).1⟩, fun hu => ?_⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (hu ▸ (hin i hi).2)
  have hpi : p ∈ lvl E i := by
    by_contra hpi
    exact hp.2 (by rw [Rg, (c1.isOpen_compl.connectedComponentIn).interior_eq]; exact clos_comp c1 hp.1 hpi)
  have hpj : p ∈ Rg E j a := by
    refine clos_comp c2 (closure_mono hs hp.1) fun hpj => ?_
    have := band_disj h (J := {i}) (singleton_subset_iff.2 hi) hj (by simpa using hij.symm)
    exact Set.disjoint_left.1 this hpi hpj
  have hpb : p ∈ E '' {z | z.im ∈ insert i J} := image_mono (fun z hz => by rw [mem_ofPred_eq, show z.im = i from hz]; exact mem_insert _ _) hpi
  exact sub_rg _ (isPreconnected_band hc hJi (insert_subset hi hJ)) (band_disj h (insert_subset hi hJ) hj (by simp [hij.symm, hjJ])) hpb hpj (image_mono (t := {z | z.im ∈ insert i J}) (fun z hz => mem_insert_of_mem _ hz) hx)

omit hin in
/-- **length and area**: a curve around a domain -/
lemma len_area {y : ℝ} (hy : y ∈ Ioo 0 m) (hb : Bornology.IsBounded (Rg E y a)) : volume (Rg E y a) ≤ ENNReal.ofReal π * ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖deriv E (x + y * I)‖) ^ 2 := by
  have hS : ∀ x : ℝ, (x + y * I : ℂ) ∈ S m := fun x => by simp [S]; exact hy
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => E (x + y * I)) (deriv E (x + y * I)) x := fun x => hasDerivAt_hor h.diff hy.1 hy.2
  have hcd : Continuous fun x : ℝ => deriv E (x + y * I) :=
    ((h.diff.deriv (isOpen_S m)).continuousOn).comp_continuous (by fun_prop) hS
  set L : ℝ := ∫ x in (0 : ℝ)..1, ‖deriv E (x + y * I)‖ with hL
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, ‖E (x + y * I) - E ((0 : ℝ) + y * I)‖ ≤ L := fun x hx => by
    have e : E (x + y * I) - E ((0 : ℝ) + y * I) = ∫ t in (0 : ℝ)..x, deriv E (t + y * I) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcd.intervalIntegrable _ _)).symm
    rw [e]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (.of_forall fun _ => norm_nonneg _) (hcd.norm.intervalIntegrable _ _)
  set p := E ((0 : ℝ) + y * I)
  have h2 : lvl E y ⊆ closedBall p L := by
    rintro _ ⟨z, hz, rfl⟩
    have hzS : z ∈ S m := by rw [S, mem_ofPred_eq, show z.im = y from hz]; exact hy
    obtain ⟨n, n1, n2⟩ := exists_rect (z := z)
    rw [← per_eq h.period hzS n, mem_closedBall, dist_eq_norm]
    have := h1 _ n1
    rwa [show (((z + n).re : ℝ) : ℂ) + y * I = z + n by rw [← show z.im = y from hz, ← n2]; exact re_add_im _] at this
  have h3 : Rg E y a ⊆ closedBall p L := fun w hw => by
    by_contra hwb
    have hconn : IsPreconnected (closedBall p L)ᶜ := (Sides.compl_closedBall p L).isPreconnected
    have h4 := sub_rg (a := a) _ hconn (disjoint_compl_left_iff_subset.2 h2) hwb hw
    refine NormedSpace.unbounded_univ ℝ ℂ ((hb.union isBounded_closedBall).subset (t := Rg E y a ∪ closedBall p L) fun u _ => ?_)
    by_cases hu : u ∈ closedBall p L
    exacts [.inr hu, .inl (h4 hu)]
  have h5 : ENNReal.ofReal (L ^ 2) ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖deriv E (x + y * I)‖) ^ 2 := by
    have h6 := sq_le_lintegral (f := fun x : ℝ => ENNReal.ofReal ‖deriv E (x + y * I)‖) (hcd.norm.measurable.ennreal_ofReal) (I := Ioo (0 : ℝ) 1) (ℓ := 1) one_pos hL0 (by simp) (by
      rw [hL, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal ((hcd.norm.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self) (.of_forall fun _ => norm_nonneg _)])
    simpa using h6
  calc volume (Rg E y a) ≤ volume (closedBall p L) := measure_mono h3
    _ = ENNReal.ofReal π * ENNReal.ofReal (L ^ 2) := by
        rw [Complex.volume_closedBall, ENNReal.ofReal_pow hL0, mul_comm]; congr 1
        rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by gcongr

/-- **a layer of height 1** -/
lemma layer {i j : ℝ} (hi : i ∈ Ioo 0 m) (hj : j ∈ Ioo 0 m) (hij : 1 ≤ |i - j|) (hs : Rg E i a ⊆ Rg E j a) : ENNReal.ofReal (5 / 4) * volume (Rg E i a) ≤ volume (Rg E j a) := by
  set u := min i j; set v := max i j
  have huv : u + 1 ≤ v := by rw [← max_sub_min_eq_abs'] at hij; simp only [u, v]; linarith
  have hu : u ∈ Ioo 0 m := by rcases min_choice i j with e | e <;> simp only [u, e] <;> assumption
  have hv : v ∈ Ioo 0 m := by rcases max_choice i j with e | e <;> simp only [v, e] <;> assumption
  have hJ : Ioo u v ⊆ Ioo 0 m := Ioo_subset_Ioo hu.1.le hv.2.le
  have hij' : i ≠ j := fun e => by rw [e, sub_self, abs_zero] at hij; linarith
  have hins : ∀ t, t = u ∨ t = v → Convex ℝ (insert t (Ioo u v)) ∧ t ∉ Ioo u v := by
    rintro t (rfl | rfl)
    · rw [insert_left_Ioo (by linarith)]; exact ⟨convex_Ico _ _, fun h => lt_irrefl _ h.1⟩
    · rw [insert_right_Ioo (by linarith)]; exact ⟨convex_Ioc _ _, fun h => lt_irrefl _ h.2⟩
  have hiu : i = u ∨ i = v := by rcases le_total i j with e | e <;> simp [u, v, e]
  have hju : j = u ∨ j = v := by rcases le_total i j with e | e <;> simp [u, v, e]
  obtain ⟨k1, k2⟩ := rg_band h hin hi hj hJ (hins i hiu).1 (hins j hju).1 (hins i hiu).2 (hins j hju).2 hij' hs
  -- the area of the band
  set D : Set ℂ := Rc m ∩ {z | z.im ∈ Ioo u v} with hD
  have hDm : MeasurableSet D := ((isOpen_Ioo.reProdIm isOpen_Ioo).inter (isOpen_Ioo.preimage continuous_im)).measurableSet
  have hfm : Measurable fun z : ℂ => {z : ℂ | z.im ∈ Ioo u v}.indicator (fun z => ENNReal.ofReal ‖deriv E z‖ ^ 2) z :=
    ((measurable_deriv E).norm.ennreal_ofReal.pow_const 2).indicator (isOpen_Ioo.preimage continuous_im).measurableSet
  have h1 : volume (E '' D) = ∫⁻ z in D, ENNReal.ofReal ‖deriv E z‖ ^ 2 := by
    have h2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hDm (f := E) (f' := fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv E s)).restrictScalars ℝ)
      (fun s hs => (((h.diff.differentiableAt ((isOpen_S m).mem_nhds hs.1.2)).hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt) (h.injOn.mono inter_subset_left) 1
    simp only [Pi.one_apply, mul_one, lintegral_one, Measure.restrict_apply_univ] at h2
    rw [h2]
    exact lintegral_congr fun z => by rw [Cyl.abs_det_smulRight, ENNReal.ofReal_pow (norm_nonneg _)]
  have h3 : ENNReal.ofReal (1 / 4) * volume (Rg E i a) ≤ volume (E '' D) := by
    have hπ : ENNReal.ofReal (1 / 4) * ENNReal.ofReal π ≤ 1 := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_one.2 (by linarith [Real.pi_lt_four])
    have h4 : ∀ y ∈ Ioo u v, ENNReal.ofReal (1 / 4) * volume (Rg E i a) ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖deriv E (x + y * I)‖) ^ 2 := fun y hy => by
      calc _ ≤ ENNReal.ofReal (1 / 4) * (ENNReal.ofReal π * ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (‖deriv E (x + y * I)‖) ^ 2) := by
            gcongr; exact (measure_mono (k1 y hy)).trans (len_area h (hJ hy) (hin y (hJ hy)).2)
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by positivity) hπ
    rw [h1, hD, inter_comm, ← setLIntegral_indicator (s := {z : ℂ | z.im ∈ Ioo u v}) (isOpen_Ioo.preimage continuous_im).measurableSet, fubini_x hfm]
    calc _ ≤ ∫⁻ _ in Ioo u v, ENNReal.ofReal (1 / 4) * volume (Rg E i a) := by
          rw [setLIntegral_const, Real.volume_Ioo]
          exact le_mul_of_one_le_right (by positivity) (ENNReal.one_le_ofReal.2 (by linarith))
      _ ≤ ∫⁻ y in Ioo u v, ∫⁻ x in Ioo (0 : ℝ) 1, {z : ℂ | z.im ∈ Ioo u v}.indicator (fun z => ENNReal.ofReal ‖deriv E z‖ ^ 2) (x + y * I) := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy => (h4 y hy).trans (le_of_eq (lintegral_congr fun x => ?_))
          rw [indicator_of_mem]; simpa using hy
      _ ≤ _ := lintegral_mono_set hJ
  have h5 : Disjoint (E '' D) (Rg E i a) := (disjoint_sdiff_left.mono_left (((image_mono inter_subset_right).trans k2)))
  have h6 : MeasurableSet (Rg E i a) := ((lvl_cpt h hi).isClosed.isOpen_compl.connectedComponentIn).measurableSet
  calc _ = ENNReal.ofReal (1 / 4) * volume (Rg E i a) + volume (Rg E i a) := by
        rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
    _ ≤ volume (E '' D) + volume (Rg E i a) := by gcongr
    _ = volume (E '' D ∪ Rg E i a) := (measure_union h5 h6).symm
    _ ≤ _ := measure_mono (union_subset (((image_mono inter_subset_right).trans k2).trans sdiff_subset) hs)

lemma layers {X : ℝ≥0∞} (hX : ∀ y ∈ Ioo 0 m, X ≤ volume (Rg E y a)) : ∀ (k : ℕ) (s : Finset ℝ), s.card = k + 1 → (∀ y ∈ s, y ∈ Ioo 0 m) → (∀ y ∈ s, ∀ y' ∈ s, y ≠ y' → 1 ≤ |y - y'|) →
    ∃ y ∈ s, ENNReal.ofReal (5 / 4) ^ k * X ≤ volume (Rg E y a)
  | 0, s, hs, h1, _ => by
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
    exact ⟨y, hy, by simpa using hX y (h1 y hy)⟩
  | k + 1, s, hs, h1, h2 => by
    classical
    obtain ⟨y, hy, hmax⟩ := s.exists_max_image (fun y => volume (Rg E y a)) (Finset.card_pos.1 (by omega))
    obtain ⟨z, hz, hz'⟩ := layers hX k (s.erase y) (by rw [Finset.card_erase_of_mem hy]; omega) (fun w hw => h1 w (Finset.mem_of_mem_erase hw)) fun w hw w' hw' => h2 w (Finset.mem_of_mem_erase hw) w' (Finset.mem_of_mem_erase hw')
    have hzs := Finset.mem_of_mem_erase hz
    have hzy : z ≠ y := Finset.ne_of_mem_erase hz
    refine ⟨y, hy, ?_⟩
    rw [pow_succ', mul_assoc]
    refine (mul_le_mul_right hz' _).trans ?_
    rcases rg_nest h hin (h1 z hzs) (h1 y hy) hzy with h3 | h3
    · exact layer h hin (h1 z hzs) (h1 y hy) (h2 z hzs y hy hzy) h3
    · refine (mul_le_mul_right (hmax z hzs) _).trans ((layer h hin (h1 y hy) (h1 z hzs) (h2 y hy z hzs hzy.symm) h3).trans (hmax z hzs))

end

/-- **exponential decay of the area in terms of the modulus** -/
theorem area_ring {V K : Set ℂ} (hV : Bornology.IsBounded V) (hK : IsPreconnected K) {μ : ℝ} (h : ModGE V K μ) {k : ℕ} (hk : (k : ℝ) + 1 ≤ μ) : ENNReal.ofReal (5 / 4) ^ k * volume K ≤ volume V := by
  obtain ⟨E, hE, hsep⟩ := h
  rcases K.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  have hsub : ∀ y ∈ Ioo 0 μ, Rg E y a ⊆ V := fun y hy b hb => by
    by_contra hbV; exact hsep y hy a ha b hbV hb
  have hKd : ∀ y ∈ Ioo 0 μ, Disjoint K (lvl E y) := fun y hy => by
    rw [Set.disjoint_right]
    rintro _ ⟨z, hz, rfl⟩
    exact (hE.maps (show z.im ∈ _ by rw [show z.im = y from hz]; exact hy)).2
  have hin : ∀ y ∈ Ioo 0 μ, a ∉ lvl E y ∧ Bornology.IsBounded (Rg E y a) := fun y hy => ⟨Set.disjoint_left.1 (hKd y hy) ha, hV.subset (hsub y hy)⟩
  have hX : ∀ y ∈ Ioo 0 μ, volume K ≤ volume (Rg E y a) := fun y hy => measure_mono (hK.subset_connectedComponentIn ha (subset_compl_iff_disjoint_right.2 (hKd y hy)))
  have hinj : Function.Injective fun j : ℕ => (j : ℝ) + 1 / 2 := fun i j hij => by simpa using hij
  obtain ⟨y, hy, h1⟩ := layers hE hin hX k ((Finset.range (k + 1)).map ⟨_, hinj⟩) (by simp) (fun y hy => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hy
    have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact ⟨by simp only [Function.Embedding.coeFn_mk]; positivity, by simp only [Function.Embedding.coeFn_mk]; linarith⟩) (fun y hy y' hy' hne => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hy'
    have hij : (i : ℤ) - j ≠ 0 := fun e => hne (by rw [show i = j by omega])
    have := Int.one_le_abs hij
    simp only [Function.Embedding.coeFn_mk, add_sub_add_right_eq_sub]
    exact_mod_cast this)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hy
  have : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact h1.trans (measure_mono (hsub _ ⟨by simp only [Function.Embedding.coeFn_mk]; positivity, by simp only [Function.Embedding.coeFn_mk]; linarith⟩))

end MLC.Funnel

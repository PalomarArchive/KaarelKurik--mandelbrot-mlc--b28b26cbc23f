module

public import MLC.WalksB
public import MLC.CtC

@[expose] public section

/-!
# The hypotheses of the count are satisfiable

A model of `Ct.Base` and `Ct.Cover` for all `p`, `τ ≥ 1`, `d ≥ 1`, `w > 0`, in which ALL leaves escape, with mass 1 at each island. The arcs `K_i → K_{i+1}` have the weight `w / 2`. It checks
consistency only: no leaf reaches a second disk, so `topo` and `crossing` are not tested.
-/

open Set MeasureTheory ENNReal
open scoped Classical Finset
open MLC.Walks hiding Arcs Base Cover C310

noncomputable section
namespace MLC.Ct

/-- some of the arcs at one end -/
lemma Arcs.sum_le {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (S : Arcs p κ w Wout Cerr) {i : ZMod p} {F : Finset S.Arc} (hF : ∀ α ∈ F, S.asrc α = i) : ∑ α ∈ F, S.X α ≤ S.lw i := by
  have h1 := S.inc_le i
  have h2 := S.V_nonneg i
  have h3 : ∑ α ∈ F, S.X α ≤ ∑ α with S.asrc α = i, S.X α :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _, hF α hα⟩) fun α _ _ => S.X_nonneg α
  linarith

namespace Model
variable (p : ℕ) [NeZero p] (τ d : ℕ) [NeZero τ] [NeZero d] (w : ℝ)

/-- the sheets -/
def Sh (d : ℕ) := ZMod d
instance : MeasurableSpace (Sh d) := ⊤
instance : DiscreteMeasurableSpace (Sh d) := ⟨fun _ => trivial⟩
instance : Fintype (Sh d) := inferInstanceAs (Fintype (ZMod d))
instance : AddCommGroupWithOne (Sh d) := inferInstanceAs (AddCommGroupWithOne (ZMod d))

/-- the loops: translation by 1 -/
def lp (_ : ℕ) : Equiv.Perm (Sh d) := Equiv.addRight 1

instance : MeasurableSpace (ZMod p) := ⊤
instance : DiscreteMeasurableSpace (ZMod p) := ⟨fun _ => trivial⟩

/-- the leaves -/
abbrev Lf := ZMod p × ℝ

/-- mass 1 at each island -/
def mu : Measure (Lf p) := (Measure.count : Measure (ZMod p)).prod (volume.restrict (Icc 0 1))
instance : IsFiniteMeasure (mu p) := by unfold mu; infer_instance

omit [NeZero p] in
lemma mu_fst (S : Set (ZMod p)) : mu p (S ×ˢ univ) = S.encard := by
  rw [mu, Measure.prod_prod, Measure.count_apply (MeasurableSet.of_discrete)]; simp

omit [NeZero p] in
lemma mu_singleton (ℓ : Lf p) : mu p {ℓ} = 0 := by
  have : ({ℓ} : Set (Lf p)) = {ℓ.1} ×ˢ {ℓ.2} := by ext x; simp [Prod.ext_iff]
  rw [this, mu, Measure.prod_prod]; simp

/-- the area -/
def area : Measure (Lf p × ℝ) := (mu p).prod (volume.restrict (Ioo 0 1))

omit [NeZero p] in
lemma strip_metric (i : ZMod p) : ∃ ρ : Lf p × ℝ → ℝ≥0∞, Measurable ρ ∧ ∫⁻ y, ρ y ^ 2 ∂(area p) = 1 ∧ ∀ ℓ : Lf p, ℓ.1 = i → ∀ y, ρ (ℓ, y) = 1 := by
  have hm : MeasurableSet {z : Lf p × ℝ | z.1.1 = i} := (measurable_fst.comp measurable_fst) (MeasurableSet.of_discrete (s := {i}))
  refine ⟨{z : Lf p × ℝ | z.1.1 = i}.indicator 1, measurable_one.indicator hm, ?_, fun ℓ h y => ?_⟩
  · have h1 : area p {z | z.1.1 = i} = 1 := by
      have : {z : Lf p × ℝ | z.1.1 = i} = ({i} ×ˢ univ) ×ˢ univ := by ext z; simp
      rw [this, area, Measure.prod_prod, mu_fst]; simp
    rw [← h1, ← lintegral_indicator_one hm]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ {z : Lf p × ℝ | z.1.1 = i} <;> simp [hz]
  · rw [indicator_of_mem (by exact h)]; rfl

omit [NeZero p] in
lemma closure_smul_mem {S : Set ℕ} (hS : S.Nonempty) (x y : Sh d) : ∃ h ∈ Subgroup.closure (lp d '' S), h x = y := by
  obtain ⟨k, hk⟩ := hS
  have e : ∀ n : ℕ, (lp d k ^ n) x = x + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [lp, add_assoc]
  refine ⟨lp d k ^ (show ZMod d from y - x).val, Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem _ hk)) _, ?_⟩
  rw [e]
  have : (((show ZMod d from y - x).val : ℕ) : Sh d) = y - x := ZMod.natCast_zmod_val (show ZMod d from y - x)
  rw [this]; exact add_sub_cancel x y

lemma nonempty_times (i : ZMod p) : {k | k < τ * p ∧ ((k : ℕ) + 1 : ZMod p) = i}.Nonempty := by
  refine ⟨(i - 1).val, (ZMod.val_lt (i - 1)).trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos τ)), ?_⟩
  rw [ZMod.natCast_zmod_val]; ring

lemma nonempty_all : {k | k < τ * p}.Nonempty := ⟨0, Nat.mul_pos (NeZero.pos τ) (NeZero.pos p)⟩

lemma orbit_univ (i : ZMod p) (x : Sh d) : MulAction.orbit (Subgroup.closure (lp d '' {k | k < τ * p ∧ ((k : ℕ) + 1 : ZMod p) = i})) x = univ :=
  eq_univ_of_forall fun y => by
    obtain ⟨h, hh, hy⟩ := closure_smul_mem d (nonempty_times p τ i) x y
    exact ⟨⟨h, hh⟩, hy⟩

/-- the leaves are vertical segments -/
def fl : Flow (mu p) (area p) (ENNReal.ofReal 1) where
  pos := id
  speed := fun _ => 1
  pos_meas := measurable_id
  speed_meas := measurable_const
  area_le := fun S hS => by simp [area]

/-- the model, downstairs -/
def base (hw : 0 < w) : Base p τ d 1 w 0 0 where
  toArcs := (Walks.Model.arcs p w hw).toArcs₀
  Sheet := Sh d
  nc := τ * p
  idx k := k + 1
  card_idx i := (card_critical p τ i).le
  loop := lp d
  trans := closure_smul_mem d (nonempty_all p τ)
  Disk := ZMod p
  ov := id
  dk i _ := i
  over_dk _ _ := rfl
  dk_surj _ := ⟨(0 : ZMod d), rfl⟩
  dk_eq i x y := by rw [orbit_univ]; simp
  deg _ := d
  deg_le _ := le_rfl
  comp_deg i x := by rw [orbit_univ, Set.ncard_univ, Nat.card_eq_fintype_card]; exact ZMod.card d
  prim := id
  over_prim _ := rfl
  Seg := ZMod p
  sSrc := id
  sTgt _ := none
  proj _ := none
  proj_src := by rintro s α h; simp at h
  proj_tgt := by rintro s α h; simp at h
  lift_card Y α := by simp
  Leaf := Lf p
  μ := mu p
  noatom := mu_singleton p
  start := Prod.fst
  slen _ := 1
  slen_pos _ := one_pos
  seg ℓ _ := ℓ.1
  seg_start _ := rfl
  chain _ n h := by omega
  trim _ n h h' := by omega
  piece _ _ := Ioo 0 1
  piece_meas _ _ := measurableSet_Ioo
  piece_sub _ _ := subset_rfl
  piece_disj _ n n' h h' hne := absurd (by omega) hne
  UN := Lf p × ℝ
  AN := area p
  flow := fl p
  end_metric Y F hF := by
    obtain ⟨ρ, h1, h2, h3⟩ := strip_metric p Y
    refine ⟨ρ, h1, ?_, fun ℓ n _ h _ => by simp [Flow.len, fl, h3 ℓ h]⟩
    have hX := (Walks.Model.arcs p w hw).toArcs₀.sum_le hF
    rw [h2, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h7 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    have h8 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
    refine le_trans h7 (le_mul_of_one_le_right (by linarith) ?_)
    change _ ≤ (Walks.Model.arcs p w hw).toArcs₀.lw Y at hX
    change (1 : ℝ) ≤ (Walks.Model.arcs p w hw).toArcs₀.lw Y - _ + _ + 2
    linarith

variable (hw : 0 < w)

/-! ## Upstairs -/

/-- an element of the monodromy group as a permutation -/
def toP {p : ℕ} [NeZero p] {τ d : ℕ} [NeZero τ] [NeZero d] {w : ℝ} {hw : 0 < w} (g : (base p τ d w hw).Mon) : Equiv.Perm (Sh d) := g.1

omit [NeZero d] in
lemma translation_eq {S : Set ℕ} {g : Equiv.Perm (Sh d)} (hg : g ∈ Subgroup.closure (lp d '' S)) : ∀ x : Sh d, g x = x + g 0 := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => obtain ⟨k, -, rfl⟩ := hg; intro x; simp [lp]
  | one => intro x; simp
  | mul g h _ _ h1 h2 => intro x; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2 x, h1, h1 (h 0), add_assoc]
  | inv g _ h1 =>
    intro x
    rw [Equiv.Perm.inv_eq_iff_eq, h1]
    have := h1 (g⁻¹ 0)
    rw [show g (g⁻¹ 0) = 0 from g.apply_symm_apply 0] at this
    rw [add_assoc, ← this, add_zero]

lemma mon_eq (g : (base p τ d w hw).Mon) (x : Sh d) : toP g x = x + toP g 0 := translation_eq d g.2 x

lemma mon_trans (x y : Sh d) : ∃ g : (base p τ d w hw).Mon, (toP g) x = y := by
  obtain ⟨h, hh, hy⟩ := closure_smul_mem d (nonempty_all p τ) x y
  exact ⟨⟨h, hh⟩, hy⟩

lemma card_mon : Nat.card (base p τ d w hw).Mon = Nat.card (Sh d) := by
  refine Nat.card_eq_of_bijective (fun g => (toP g) 0) ⟨fun g g' h => ?_, fun y => mon_trans p τ d w hw 0 y⟩
  refine Subtype.ext (Equiv.ext fun (x : Sh d) => ?_)
  change toP g x = toP g' x
  rw [mon_eq p τ d w hw g, mon_eq p τ d w hw g']; exact congrArg _ h

/-- no leaf meets a second disk -/
lemma long_zero {m : ℕ} {a : ℕ → ℝ} {ℓ : Lf p} (h : ℓ ∈ (base p τ d w hw).Long m a) : m = 0 := by
  obtain ⟨n, hn, hc⟩ := h.2
  change n ≤ 1 at hn
  have h2 := card_met_zero ((base p τ d w hw).dvis ℓ)
  have h3 := Finset.card_le_card (met_mono ((base p τ d w hw).dvis ℓ) hn)
  rcases met_succ ((base p τ d w hw).dvis ℓ) 0 with ⟨-, h4⟩ | ⟨x, h4, -⟩
  · rw [zero_add] at h4; rw [h4] at h3; omega
  · exact absurd (show (none : Option (ZMod p)) = some x from h4) (by simp)

lemma long_univ (a : ℕ → ℝ) (ℓ : Lf p) : ℓ ∈ (base p τ d w hw).Long 0 a := by
  refine ⟨?_, ⟨0, Nat.zero_le _, ?_⟩⟩
  · rintro ⟨n, -, h1, -⟩
    have := one_le_card_met ((base p τ d w hw).dvis_zero ℓ) n; omega
  · exact one_le_card_met ((base p τ d w hw).dvis_zero ℓ) 0

/-- the lifts of the leaves -/
abbrev Up' := Lf p × Fin 1

/-- the mass upstairs -/
def mu' : Measure (Up' p) := (mu p).prod Measure.count
instance : IsFiniteMeasure (mu' p) := by unfold mu'; infer_instance

omit [NeZero p] in
lemma mu'_singleton (ℓ : Up' p) : mu' p {ℓ} = 0 := by
  have : ({ℓ} : Set (Up' p)) = {ℓ.1} ×ˢ {ℓ.2} := by ext x; simp [Prod.ext_iff]
  rw [this, mu', Measure.prod_prod, mu_singleton, zero_mul]

/-- the leaves upstairs, on the sheet 0 -/
def ufl : Flow (mu' p) ((area p).prod (Measure.count : Measure (Sh d))) (ENNReal.ofReal 1) where
  pos := fun z => ((z.1.1, z.2), 0)
  speed := fun _ => 1
  pos_meas := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk measurable_const
  speed_meas := measurable_const
  area_le := fun S hS => by
    have hpos : Measurable fun z : Up' p × ℝ => (((z.1.1, z.2), 0) : (Lf p × ℝ) × Sh d) :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk measurable_const
    have hs : Measurable fun z : Lf p × ℝ => ((z, 0) : (Lf p × ℝ) × Sh d) := measurable_id.prodMk measurable_const
    set S₀ : Set (Lf p × ℝ) := (fun z => ((z, 0) : (Lf p × ℝ) × Sh d)) ⁻¹' S
    have hS₀ : MeasurableSet S₀ := hs hS
    have h1 : ((mu' p).prod (volume.restrict (Ioo (0:ℝ) 1))) ((fun z : Up' p × ℝ => (((z.1.1, z.2), 0) : (Lf p × ℝ) × Sh d)) ⁻¹' S) = area p S₀ := by
      rw [Measure.prod_apply (hpos hS), area, Measure.prod_apply hS₀, mu', lintegral_prod _ (measurable_measure_prodMk_left (hpos hS)).aemeasurable]
      refine lintegral_congr fun ℓ => ?_
      rw [lintegral_count]; simp; rfl
    have h2 : area p S₀ ≤ ((area p).prod (Measure.count : Measure (Sh d))) S := by
      calc area p S₀ = ((area p).prod (Measure.count : Measure (Sh d))) (S₀ ×ˢ ({0} : Set (Sh d))) := by
            rw [Measure.prod_prod]; exact ((congrArg _ (Measure.count_singleton (α := Sh d) _)).trans (mul_one _)).symm
        _ ≤ _ := measure_mono (by rintro ⟨z, x⟩ ⟨h, rfl⟩; exact h)
    simp only [one_pow, lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.ofReal_one, one_mul]
    exact h1.le.trans h2

/-- the model, upstairs -/
def cover (T : ℕ → ℕ → ℕ → ℕ) : Cover (base p τ d w hw) T where
  x₀ := (0 : Sh d)
  e := 1
  e_eq := by rw [one_mul, card_mon]; rfl
  Isl := ZMod p
  isl := fun i _ => i
  isl_eq := fun i g g' => by
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨h, hh, hy⟩ := closure_smul_mem d (nonempty_times p τ i) ((toP g) 0) ((toP g') 0)
    refine ⟨h, hh, Equiv.ext fun (x : Sh d) => ?_⟩
    have h1 := translation_eq d hh
    change toP g' x = h (toP g x)
    rw [mon_eq p τ d w hw g', mon_eq p τ d w hw g x, ← hy, h1 (toP g 0), h1 (x + toP g 0), add_assoc]
  isl_surj := fun I => ⟨I, 1, rfl⟩
  actIsl := { smul := fun _ i => i, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  smul_isl := fun _ _ _ => rfl
  down := id
  down_isl := fun _ _ => rfl
  USeg := ZMod p
  actUSeg := { smul := fun _ i => i, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  rev := id
  smul_rev := fun _ _ => rfl
  uSrc := id
  uTgt := fun _ => none
  sdown := id
  uSrc_down := fun _ => rfl
  uTgt_down := fun _ => rfl
  lift_card_up := fun I α => by
    have h : {s : ZMod p | id s = I ∧ (base p τ d w hw).proj (id s) = some α} = ∅ := eq_empty_of_forall_notMem fun s hs => by
      have := hs.2; change none = _ at this; simp at this
    exact (congrArg Set.encard h).le.trans (by simp)
  useg := fun ℓ _ => ℓ.1.1
  useg_down := fun _ _ _ => rfl
  uchain := fun _ n h => by change n + 1 < 1 at h; omega
  borelLeaf := inferInstanceAs (StandardBorelSpace (ZMod p × ℝ))
  Sg := (Lf p × ℝ) × Sh d
  csSg := inferInstance
  actSg := { smul := fun g z => (z.1, (toP g) z.2), one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  smul_meas := fun g => measurable_fst.prodMk ((measurable_from_top (f := fun x : Sh d => ((toP g) x : Sh d))).comp measurable_snd)
  AS := (area p).prod Measure.count
  Us := Lf p × ℝ
  AU := area p
  G := Prod.fst
  G_meas := measurable_fst
  G_smul := fun _ _ => rfl
  G_trans := by
    rintro ⟨z, x⟩ ⟨z', x'⟩ h
    obtain ⟨g, hg⟩ := mon_trans p τ d w hw x x'
    exact ⟨g, Prod.ext h hg⟩
  area_eq := fun S hS => by
    rw [Measure.prod_apply hS]
    refine lintegral_congr fun y => ?_
    rw [Measure.count_apply (MeasurableSet.of_discrete)]
    congr 1
    rw [← (show Function.Injective (Prod.mk y : Sh d → (Lf p × ℝ) × Sh d) from fun a b h => (Prod.ext_iff.1 h).2).encard_image]
    congr 1
    ext ⟨z, x⟩; constructor
    · rintro ⟨x', hx, h⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h; exact ⟨hx, rfl⟩
    · rintro ⟨h, h'⟩; obtain rfl : z = y := h'; exact ⟨x, h, rfl⟩
  uflow := ufl p d
  udom := fun _ => Ioo 0 1
  piece_udom := fun _ _ _ => subset_rfl
  uinj := by
    rintro ⟨⟨ℓ, a⟩, y⟩ - ⟨⟨ℓ', a'⟩, y'⟩ - h
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (Prod.ext_iff.1 h).1
    exact Prod.ext (Prod.ext h2 (Subsingleton.elim _ _)) h3
  utest := fun α => ⟨0, measurable_const, by simp, fun ℓ n _ h => by change none = _ at h; simp at h⟩
  grad := fun _ _ => 0
  grad_meas := fun _ _ => measurable_const
  grad_energy := fun _ _ => by simp
  coarea := fun L L' _ _ γ => by
    refine le_of_eq_of_le (b := 0) ?_ bot_le
    have hdiag : ((mu' p).prod (mu' p)) (diagonal (Up' p)) = 0 := by
      rw [Measure.prod_apply measurableSet_diagonal]
      have : ∀ x : Up' p, mu' p (Prod.mk x ⁻¹' diagonal (Up' p)) = 0 := fun x => by
        have : Prod.mk x ⁻¹' diagonal (Up' p) = {x} := by ext y; simp [eq_comm]
        rw [this, mu'_singleton]
      simp [this]
    refine measure_mono_null ?_ hdiag
    rintro ⟨⟨ℓ, a⟩, ⟨ℓ', a'⟩⟩ ⟨-, -, y, -, y', -, h⟩
    exact Prod.ext (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1 (Subsingleton.elim _ _)
  Cls := Unit
  pcls := fun _ _ => ()
  lcls := fun _ _ => ()
  coord := fun ℓ => ℓ.1.2
  coord_meas := measurable_snd.comp measurable_fst
  coord_inj := fun m a ℓ ℓ' h _ h1 => by have := long_zero p τ d w hw h; omega
  meas_label := fun m a I₀ h c c' => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h1 : MeasurableSet {ℓ : Up' p | (some ℓ.1.1 : Option (ZMod p)) = I₀} :=
        (measurable_fst.comp measurable_fst : Measurable fun ℓ : Up' p => ℓ.1.1) (MeasurableSet.of_discrete (s := {i | some i = I₀}))
      refine (congrArg MeasurableSet (Set.ext fun ℓ => ?_)).mp h1
      constructor
      · intro h2; exact ⟨long_univ p τ d w hw a ℓ.1, h2, fun j => j.elim0⟩
      · intro h2; exact h2.2.1
    · exact (congrArg MeasurableSet (eq_empty_of_forall_notMem fun ℓ h2 => by have := long_zero p τ d w hw h2.1; omega)).mpr MeasurableSet.empty
  meas_term := fun m a k h1 h2 =>
    (congrArg MeasurableSet (eq_empty_of_forall_notMem fun ℓ h3 => by have := long_zero p τ d w hw h3.1; omega)).mpr MeasurableSet.empty
  topo := fun m a I₀ h P V E D _ h1 j h2 h3 => by
    have : P = ∅ := Finset.eq_empty_of_forall_notMem fun ℓ h4 => by have := long_zero p τ d w hw (h1 ℓ h4).1; omega
    subst this; simp
  crossing := by
    intro m a k γ f g₁ g₂ f' g₁' g₂' hk hkm hl
    have := long_zero p τ d w hw (hl f (by simp)); omega

end Model

end MLC.Ct

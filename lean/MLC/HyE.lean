module

public import MLC.HyC

@[expose] public section

/-! # Hyperbolic sets, the space of sequences, and slices as one Banach space

* `HypSet`: a compact hyperbolic set of a holomorphic map of a complex Banach space, with one unstable direction, on which the map is conjugate to a homeomorphism;
* `Seqz b`: the compact space of the two-sided sequences of letters of period `≤ b`, with the shifts `Seqz.sft n`;
* `Slc b U`: domains `U ω` that depend on the letters of `ω` in a window only; so finitely many occur, and the product `Sp b U` of the slices `Tan (U ω)` is one Banach space;
* `Rsy b U F`: maps `F ω` in these slices that depend continuously on `ω` and determine it. `jn` embeds `Seqz b` in `Sp b U`; near its image one renormalization is one map `Rf` of `Sp b U` (`Rsy.rf_eq`). -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ}

/-! ## 1. Hyperbolic sets -/

/-- **A hyperbolic set with one unstable direction.** `f` is holomorphic on the open set `O` of the Banach space `E`; `h` embeds the space `X` in `O` and conjugates the homeomorphism `S` of `X` to `f`. The splitting of `E` at `h x` is the closed hyperplane `ker (ℓ x)` and the line of `e x`. The derivative of `f^k` maps the splitting at `h x` to that at `h (S^k x)`; it contracts the hyperplanes by `C r^k` and expands the lines by at least `1 / (C r^k)`. -/
structure HypSet {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] (O : Set E) (f : E → E) (S : X ≃ₜ X) (h : X → E) (ℓ : X → E →L[ℂ] ℂ) (e : X → E) (C r : ℝ) : Prop where
  opn : IsOpen O
  dif : DifferentiableOn ℂ f O
  emb : IsClosedEmbedding h
  mem : ∀ x, h x ∈ O
  conj : ∀ x, f (h x) = h (S x)
  pos : 0 < C ∧ 0 < r ∧ r < 1
  ang : ∀ x, ℓ x (e x) = 1 ∧ ‖ℓ x‖ ≤ C ∧ ‖e x‖ ≤ C
  st : ∀ (k : ℕ) x v, ℓ x v = 0 → ℓ (S^[k] x) (fderiv ℂ f^[k] (h x) v) = 0 ∧ ‖fderiv ℂ f^[k] (h x) v‖ ≤ C * r ^ k * ‖v‖
  un : ∀ (k : ℕ) x, ∃ m : ℂ, fderiv ℂ f^[k] (h x) (e x) = m • e (S^[k] x) ∧ 1 ≤ C * r ^ k * ‖m‖

/-- the form of `HypSet` for an iterate: contraction by `1 / 2` and expansion by `2` in one step -/
structure HypBlk {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] (O : Set E) (f : E → E) (S : X → X) (h : X → E) (ℓ : X → E →L[ℂ] ℂ) (e : X → E) (C : ℝ) : Prop where
  opn : IsOpen O
  dif : DifferentiableOn ℂ f O
  emb : IsClosedEmbedding h
  mem : ∀ x, h x ∈ O
  conj : ∀ x, f (h x) = h (S x)
  ang : ∀ x, ℓ x (e x) = 1 ∧ ‖ℓ x‖ ≤ C ∧ ‖e x‖ ≤ C
  st : ∀ x v, ℓ x v = 0 → ℓ (S x) (fderiv ℂ f (h x) v) = 0 ∧ ‖fderiv ℂ f (h x) v‖ ≤ 1 / 2 * ‖v‖
  un : ∀ x, ∃ m : ℂ, 2 ≤ ‖m‖ ∧ fderiv ℂ f (h x) (e x) = m • e (S x)

/-! ## 2. The space of sequences -/

/-- the two-sided sequences of letters of period `≤ b` -/
def Seqz (b : ℕ) : Type := {ω : ℤ → (𝕋).P // Bd b ω}

/-- the product topology, of the discrete topology on the letters -/
instance : TopologicalSpace (Seqz b) := letI : TopologicalSpace (𝕋).P := ⊥; instTopologicalSpaceSubtype

instance : CompactSpace (Seqz b) := by
  letI : TopologicalSpace (𝕋).P := ⊥
  haveI : DiscreteTopology (𝕋).P := ⟨rfl⟩
  have h1 : IsCompact {ω : ℤ → (𝕋).P | Bd b ω} := by
    have := isCompact_univ_pi fun _ : ℤ => (fin_letters b).isCompact
    refine (iff_of_eq (congrArg IsCompact ?_)).1 this
    ext ω; simp [Bd]
  exact isCompact_iff_compactSpace.1 h1

/-- the windows are neighborhoods -/
lemma Seqz.win (ω : Seqz b) (m : ℕ) : ∀ᶠ ω' in 𝓝 ω, Ws ω.1 m ω'.1 := by
  letI : TopologicalSpace (𝕋).P := ⊥
  haveI : DiscreteTopology (𝕋).P := ⟨rfl⟩
  have h3 : IsOpen (⋂ i ∈ Finset.Icc (-(m : ℤ)) m, (fun ω' : Seqz b => ω'.1 i) ⁻¹' {ω.1 i}) := isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage ((continuous_apply i).comp continuous_subtype_val)
  refine mem_of_superset (h3.mem_nhds (by simp)) fun ω' hω i hi => ?_
  exact mem_iInter₂.1 hω i (Finset.mem_Icc.2 (abs_le.1 hi))

/-- the shift by `n`, as a function -/
def Seqz.sh (n : ℤ) (ω : Seqz b) : Seqz b := ⟨fun i => ω.1 (i + n), fun _ => ω.2 _⟩

lemma Seqz.sh_cont (n : ℤ) : Continuous (Seqz.sh n : Seqz b → Seqz b) := by
  letI : TopologicalSpace (𝕋).P := ⊥
  have h : Continuous fun ω : Seqz b => fun i => ω.1 (i + n) := continuous_pi fun i => (continuous_apply (i + n)).comp continuous_subtype_val
  exact continuous_induced_rng.2 h

/-- **the shift by `n`** -/
def Seqz.sft (n : ℤ) : Seqz b ≃ₜ Seqz b where
  toFun := Seqz.sh n
  invFun := Seqz.sh (-n)
  left_inv ω := Subtype.ext (funext fun i => congrArg ω.1 (by omega))
  right_inv ω := Subtype.ext (funext fun i => congrArg ω.1 (by omega))
  continuous_toFun := Seqz.sh_cont n
  continuous_invFun := Seqz.sh_cont (-n)

lemma Seqz.sft_apply (n : ℤ) (ω : Seqz b) (i : ℤ) : (Seqz.sft n ω).1 i = ω.1 (i + n) := rfl

/-- **a separation**: points with different windows have images at a definite distance -/
lemma Seqz.sep {E : Type*} [MetricSpace E] {h : Seqz b → E} (hc : Continuous h) (hi : Injective h) (m : ℕ) : ∃ ε > 0, ∀ ω ω', dist (h ω) (h ω') < ε → Ws ω.1 m ω'.1 := by
  set K : Set (Seqz b × Seqz b) := {p | ¬ Ws p.1.1 m p.2.1} with hK
  have hcl : IsClosed K := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun p hp => ?_)
    have hp : Ws p.1.1 m p.2.1 := not_not.1 hp
    rw [nhds_prod_eq]
    filter_upwards [(p.1.win m).prod_mk (p.2.win m)] with q ⟨q1, q2⟩
    exact not_not.2 fun i hi => (q2 i hi).trans ((hp i hi).trans (q1 i hi).symm)
  rcases K.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun ω ω' _ => ?_⟩
    by_contra h1
    exact (h0.subset (show (ω, ω') ∈ K from h1)).elim
  · have hd : Continuous fun p : Seqz b × Seqz b => dist (h p.1) (h p.2) := (hc.comp continuous_fst).dist (hc.comp continuous_snd)
    obtain ⟨p, hp, hmin⟩ := hcl.isCompact.exists_isMinOn h0 hd.continuousOn
    refine ⟨dist (h p.1) (h p.2), dist_pos.2 fun e => hp (by rw [hi e]; exact ws_self _ _), fun ω ω' hlt => ?_⟩
    by_contra h1
    exact absurd (hmin (show (ω, ω') ∈ K from h1)) (not_le.2 hlt)

/-! ## 3. The periods -/

/-- the period of `n` renormalizations of the map of `ω` -/
def bq (n : ℕ) (ω : ℤ → (𝕋).P) : ℕ := (𝕋).lvlPeriod (fun k : ℕ => ω (1 + k)) n

lemma bq_pos (n : ℕ) (ω : ℤ → (𝕋).P) : 0 < bq n ω := by
  rw [bq, TuningData.lvlPeriod]
  exact Finset.prod_pos fun _ _ => zero_lt_two.trans_le ((𝕋).two_le_period _)

lemma bq_loc {n : ℕ} {ω ω' : ℤ → (𝕋).P} (h : Ws ω n ω') : bq n ω' = bq n ω := by
  rw [bq, bq, TuningData.lvlPeriod, TuningData.lvlPeriod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [h _ (by rw [abs_of_nonneg (by omega)]; omega)]

/-! ## 4. The product of the slices -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Set ℂ}

lemma single_near {i j : ι} (hij : i = j) (a : Tan (U i)) (b : Tan (U j)) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ z ∈ closure (U j), ‖fn a z - fn b z‖ ≤ ε) : ‖(Pi.single i a - Pi.single j b : ∀ i, Tan (U i))‖ ≤ ε := by
  subst hij
  rw [← Pi.single_sub, Pi.norm_single]
  exact tan_dist_le hε h

omit [Fintype ι] in
lemma single_fn {i j : ι} (hij : i = j) {a : Tan (U i)} {b : Tan (U j)} (h : (Pi.single i a : ∀ i, Tan (U i)) = Pi.single j b) (z : ℂ) : fn a z = fn b z := by
  subst hij
  rw [Pi.single_injective _ h]

/-- **the renormalization of period `q` from the slot `i` to the slot `j`** -/
def Rsl (i j : ι) (q : ℕ) (g : ∀ i, Tan (U i)) : ∀ i, Tan (U i) := Pi.single j (Rop q (U j) (g i))

lemma rsl_der {i j : ι} {q : ℕ} {g : ∀ i, Tan (U i)} (h : DifferentiableAt ℂ (Rop q (U j) : Tan (U i) → Tan (U j)) (g i)) :
    HasFDerivAt (Rsl i j q) ((ContinuousLinearMap.single ℂ (fun i => Tan (U i)) j).comp ((fderiv ℂ (Rop q (U j) : Tan (U i) → Tan (U j)) (g i)).comp (ContinuousLinearMap.proj i))) g :=
by
  have h1 : HasFDerivAt (fun g : ∀ i, Tan (U i) => g i) (ContinuousLinearMap.proj (R := ℂ) (φ := fun i => Tan (U i)) i) g := (ContinuousLinearMap.proj (R := ℂ) (φ := fun i => Tan (U i)) i).hasFDerivAt
  have h2 : HasFDerivAt (fun g : ∀ i, Tan (U i) => (Rop q (U j) (g i) : Tan (U j))) _ g := HasFDerivAt.comp (g := (Rop q (U j) : Tan (U i) → Tan (U j))) g h.hasFDerivAt h1
  exact HasFDerivAt.comp g (ContinuousLinearMap.single ℂ (fun i => Tan (U i)) j).hasFDerivAt h2

end

/-! ## 5. Slices for all sequences -/

/-- **domains that depend on a window of letters only** -/
class Slc (b : ℕ) (U : (ℤ → (𝕋).P) → Set ℂ) : Prop where
  loc : ∃ w, ∀ ω ω', Ws ω w ω' → U ω' = U ω
  op : ∀ ω, Bd b ω → IsOpen (U ω) ∧ Bornology.IsBounded (U ω) ∧ (0 : ℂ) ∈ U ω

/-- the domains that occur -/
abbrev Sl (b : ℕ) (U : (ℤ → (𝕋).P) → Set ℂ) : Type := {V : Set ℂ // ∃ ω, Bd b ω ∧ U ω = V}

section
variable {U : (ℤ → (𝕋).P) → Set ℂ}

/-- **there are finitely many** -/
instance [H : Slc b U] : Finite (Sl b U) := by
  obtain ⟨w, hw⟩ := H.loc
  obtain ⟨Ω, hΩ⟩ := cover (b := b) fun _ => w
  have h : {V : Set ℂ | ∃ ω, Bd b ω ∧ U ω = V} ⊆ (fun ω : {ω // Bd b ω} => U ω.1) '' (Ω : Set {ω // Bd b ω}) := by
    rintro _ ⟨ω, hω, rfl⟩
    obtain ⟨ω₀, h1, h2⟩ := hΩ ω hω
    exact ⟨ω₀, h1, (hw _ _ h2).symm⟩
  exact ((Ω.finite_toSet.image _).subset h).to_subtype

instance [Slc b U] : Fintype (Sl b U) := Fintype.ofFinite _
instance : DecidableEq (Sl b U) := Classical.decEq _

/-- **the Banach space** -/
abbrev Sp (b : ℕ) (U : (ℤ → (𝕋).P) → Set ℂ) : Type := ∀ i : Sl b U, Tan i.1

lemma sl_op [H : Slc b U] (i : Sl b U) : IsOpen i.1 ∧ Bornology.IsBounded i.1 ∧ (0 : ℂ) ∈ i.1 := by
  obtain ⟨_, ω, hω, rfl⟩ := i
  exact H.op ω hω

lemma sp_complete [Slc b U] : CompleteSpace (Sp b U) := by
  have : ∀ i : Sl b U, CompleteSpace (Tan i.1) := fun i => complete (sl_op i).1 (sl_op i).2.2
  infer_instance

/-- the slot of a sequence -/
def slot (U : (ℤ → (𝕋).P) → Set ℂ) (ω : Seqz b) : Sl b U := ⟨U ω.1, ω.1, ω.2, rfl⟩

lemma slot_loc [H : Slc b U] : ∃ w, ∀ ω ω' : Seqz b, Ws ω.1 w ω'.1 → slot U ω' = slot U ω := by
  obtain ⟨w, hw⟩ := H.loc
  exact ⟨w, fun ω ω' h => Subtype.ext (hw _ _ h)⟩

/-- **the maps `F` as points of the Banach space** -/
def jn (b : ℕ) (F : ∀ ω, Tan (U ω)) (ω : Seqz b) : Sp b U := Pi.single (slot U ω) (F ω.1)

variable {F : ∀ ω, Tan (U ω)}

lemma jn_same (ω : Seqz b) : jn b F ω (slot U ω) = F ω.1 := Pi.single_eq_same _ _

lemma jn_ne {ω : Seqz b} {i : Sl b U} (h : i ≠ slot U ω) : jn b F ω i = 0 := Pi.single_eq_of_ne h _

/-- **maps in the slices that depend continuously on the sequence and determine it** -/
structure Rsy (b : ℕ) (U : (ℤ → (𝕋).P) → Set ℂ) (F : ∀ ω, Tan (U ω)) : Prop where
  cts : ∀ (ω : Seqz b) (ε : ℝ), 0 < ε → ∀ᶠ ω' in 𝓝 ω, ∀ z ∈ closure (U ω.1), ‖fn (F ω'.1) z - fn (F ω.1) z‖ ≤ ε
  inj : ∀ ω ω' : Seqz b, fn (F ω.1) =ᶠ[𝓝 0] fn (F ω'.1) → ω = ω'

variable [hU : Slc b U]

lemma Rsy.cont (H : Rsy b U F) : Continuous (jn b F) := by
  refine continuous_iff_continuousAt.2 fun ω => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨w, hw⟩ := slot_loc (b := b) (U := U)
  filter_upwards [H.cts ω _ (half_pos hε), ω.win w] with ω' h1 h2
  rw [dist_eq_norm]
  exact (single_near (hw _ _ h2) _ _ (half_pos hε).le h1).trans_lt (half_lt_self hε)

lemma Rsy.injv (H : Rsy b U F) : Injective (jn b F) := fun ω ω' h => by
  obtain ⟨o1, -, o3⟩ := hU.op _ ω.2
  obtain ⟨o1', -, o3'⟩ := hU.op _ ω'.2
  refine H.inj _ _ ?_
  filter_upwards [o1.mem_nhds o3, o1'.mem_nhds o3'] with z hz hz'
  have hz := subset_closure hz
  have hz' := subset_closure hz'
  by_cases hk : slot U ω = slot U ω'
  · exact single_fn hk h z
  · have h1 : F ω.1 = 0 := (jn_same ω).symm.trans ((congrFun h _).trans (jn_ne hk))
    have h2 : F ω'.1 = 0 := (jn_same ω').symm.trans ((congrFun h _).symm.trans (jn_ne (Ne.symm hk)))
    rw [fn_of _ hz, fn_of _ hz', h1, h2]; rfl

/-- **one renormalization**, on the balls with radius `ε` around the points of the horseshoe -/
def Rf (b : ℕ) [Slc b U] (F : ∀ ω, Tan (U ω)) (ε : ℝ) (g : Sp b U) : Sp b U := open Classical in
  if h : ∃ ω : Seqz b, g ∈ ball (jn b F ω) ε then Rsl (slot U h.choose) (slot U (Seqz.sft 1 h.choose)) (bq 1 h.choose.1) g else 0

/-- the domain of `Rf` -/
def Od (b : ℕ) [Slc b U] (F : ∀ ω, Tan (U ω)) (ε : ℝ) : Set (Sp b U) := {g | ∃ ω : Seqz b, g ∈ ball (jn b F ω) ε ∧ Dop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (g (slot U ω))}

/-- **the map is well defined**: near a point of the horseshoe it is the renormalization of its slot -/
lemma Rsy.rf_eq (H : Rsy b U F) : ∃ ε > 0, (∀ ω : Seqz b, ∀ g ∈ ball (jn b F ω) ε, Rf b F ε g = Rsl (slot U ω) (slot U (Seqz.sft 1 ω)) (bq 1 ω.1) g) ∧
    ∀ ω : Seqz b, ∀ g ∈ ball (jn b F ω) ε, g ∈ Od b F ε → Dop (bq 1 ω.1) (U (Seqz.sft 1 ω).1) (g (slot U ω)) := by
  obtain ⟨w, hw⟩ := slot_loc (b := b) (U := U)
  obtain ⟨ε, hε, h⟩ := Seqz.sep H.cont H.injv (w + 1)
  have key : ∀ ω ω' : Seqz b, ∀ g ∈ ball (jn b F ω) (ε / 2), g ∈ ball (jn b F ω') (ε / 2) → slot U ω' = slot U ω ∧ slot U (Seqz.sft 1 ω') = slot U (Seqz.sft 1 ω) ∧ bq 1 ω'.1 = bq 1 ω.1 := fun ω ω' g hg hg' => by
    have h1 := h ω ω' (by linarith [mem_ball.1 hg, mem_ball.1 hg', dist_triangle_left (jn b F ω) (jn b F ω') g])
    have h2 : Ws (Seqz.sft 1 ω).1 w (Seqz.sft 1 ω').1 := fun i hi => by
      rw [Seqz.sft_apply, Seqz.sft_apply]
      exact h1 _ (by have := abs_le.1 hi; rw [abs_le]; push_cast; omega)
    exact ⟨hw _ _ (h1.mono (Nat.le_add_right _ _)), hw _ _ h2, bq_loc (h1.mono (Nat.le_add_left _ _))⟩
  refine ⟨ε / 2, half_pos hε, fun ω g hg => ?_, fun ω g hg ⟨ω', h1, h2⟩ => ?_⟩
  · have hex : ∃ ω : Seqz b, g ∈ ball (jn b F ω) (ε / 2) := ⟨ω, hg⟩
    obtain ⟨a1, a2, a3⟩ := key ω hex.choose g hg hex.choose_spec
    rw [Rf, dite_eq_left hex, a1, a2, a3]
  · obtain ⟨a1, a2, a3⟩ := key ω ω' g hg h1
    have h3 : Dop (bq 1 ω'.1) (slot U (Seqz.sft 1 ω')).1 (g (slot U ω')) := h2
    rw [a1, a2, a3] at h3
    exact h3

end

/-! ## 6. The slices of `Core` -/

instance (E : Core b) : Slc b E.V := ⟨⟨E.w, fun ω ω' h => congrArg Dat.U (E.loc ω ω' h)⟩, fun _ => E.op⟩

lemma Core.rsy (E : Core b) : Rsy b E.V E.F where
  cts ω ε hε := by
    obtain ⟨m, hm⟩ := ws_ev ω.2 (P := fun _ ω' => Nh E.ρ ε (E.s ω.1 0) (E.s ω' 0)) fun ω' a1 a2 => (tow_cv E.K (fun k => E.hs _ (a1 k)) (E.hs _ ω.2) a2 hε).exists
    filter_upwards [ω.win m, ω.win E.w] with ω' h1 h2 z hz
    have hz' : z ∈ closure (E.V ω'.1) := by rw [V, E.loc _ _ h2]; exact hz
    rw [(E.hG _ ω'.2).at'.1 z hz', (E.hG _ ω.2).at'.1 z hz]
    exact (hm _ ω'.2 h1).2.2 z (cthickening_mono (by linarith [E.K.hρ]) _ ((E.hG _ ω.2).at'.2.1 hz))
  inj ω ω' h := by
    obtain ⟨o1, -, o3⟩ := E.op ω.2
    obtain ⟨o1', -, o3'⟩ := E.op ω'.2
    refine Subtype.ext (tow_inj E.K (E.hs _ ω.2) (E.hs _ ω'.2) ?_)
    filter_upwards [o1.mem_nhds o3, o1'.mem_nhds o3', h] with z hz hz' h
    rwa [(E.hG _ ω.2).at'.1 z (subset_closure hz), (E.hG _ ω'.2).at'.1 z (subset_closure hz')] at h

end MLC.Ar

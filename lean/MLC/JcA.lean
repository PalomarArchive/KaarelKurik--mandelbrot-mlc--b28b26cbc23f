module

public import Mathlib

@[expose] public section

/-! # Fibres by finite cuts

`notes-review/Julia-lc-plan.md`, section 1. `X` is compact, Hausdorff and connected.
* `Sep x y`: a finite set separates `x` and `y`; `fib x`: the points that are not separated from `x`;
* `fin_nhd`: if all points of the boundary of `U` are separated from `x`, there is a smaller neighborhood with finite boundary;
* `comp_nhd`: in the closure of an open set with finite boundary the components are neighborhoods of their inner points;
* **`lc_of_fib`: if all fibres are points, `X` is locally connected**;
* `fib_comp`: if a fibre is not a point, its component at `x` is not a point. -/

open Set Filter Topology

namespace MLC.Jc

variable {X : Type*} [TopologicalSpace X]

/-- a finite set separates `x` and `y` -/
def Sep (x y : X) : Prop := ∃ (F A B : Set X), F.Finite ∧ IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = Fᶜ ∧ x ∈ A ∧ y ∈ B

/-- the points that no finite set separates from `x` -/
def fib (x : X) : Set X := {y | ¬ Sep x y}

lemma Sep.symm {x y : X} : Sep x y → Sep y x := fun ⟨F, A, B, h1, h2, h3, h4, h5, h6, h7⟩ => ⟨F, B, A, h1, h3, h2, h4.symm, by rw [union_comm, h5], h7, h6⟩

lemma Sep.ne {x y : X} (h : Sep x y) : x ≠ y := by
  obtain ⟨F, A, B, -, -, -, h4, -, h6, h7⟩ := h
  exact fun e => disjoint_left.1 h4 h6 (e ▸ h7)

lemma mem_fib_self (x : X) : x ∈ fib x := fun h => h.ne rfl

lemma fib_symm {x y : X} (h : y ∈ fib x) : x ∈ fib y := fun h' => h h'.symm

lemma sep_open : IsOpen {p : X × X | Sep p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ ⟨F, A, B, h1, h2, h3, h4, h5, h6, h7⟩
  exact mem_of_superset (prod_mem_nhds (h2.mem_nhds h6) (h3.mem_nhds h7)) fun p hp => ⟨F, A, B, h1, h2, h3, h4, h5, hp.1, hp.2⟩

lemma fib_closed (x : X) : IsClosed (fib x) := by
  have : IsOpen {y | Sep x y} := sep_open.preimage (Continuous.prodMk_right x)
  exact isOpen_compl_iff.1 (by convert this using 1; ext y; simp [fib])

/-- the relation is closed in both variables -/
lemma fib_lim {ι : Type*} {l : Filter ι} [l.NeBot] {u v : ι → X} {x y : X} (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) (h : ∀ᶠ i in l, v i ∈ fib (u i)) : y ∈ fib x := fun hs => by
  have h1 : ∀ᶠ i in l, Sep (u i) (v i) := (hu.prodMk_nhds hv).eventually (sep_open.mem_nhds hs)
  obtain ⟨i, h2, h3⟩ := (h.and h1).exists
  exact h2 h3

/-- fibres are carried to fibres by maps with finite preimages -/
lemma fib_map {f : X → X} (hf : Continuous f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) {x y : X} (h : y ∈ fib x) : f y ∈ fib (f x) := by
  rintro ⟨F, A, B, h1, h2, h3, h4, h5, h6, h7⟩
  refine h ⟨f ⁻¹' F, f ⁻¹' A, f ⁻¹' B, h1.preimage' fun b _ => hfin b, h2.preimage hf, h3.preimage hf, h4.preimage f, ?_, h6, h7⟩
  rw [← preimage_union, h5, preimage_compl]

/-! ## Neighborhoods with finite boundary -/

lemma closed_comp {Z : Set X} (hZ : IsClosed Z) {x : X} : IsClosed (connectedComponentIn Z x) := by
  by_cases hx : x ∈ Z
  · rw [connectedComponentIn_eq_image hx]
    exact hZ.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

/-- a neighborhood in `U` with finite boundary -/
theorem fin_nhd [CompactSpace X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (h : ∀ y ∈ frontier U, Sep x y) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ (frontier W).Finite ∧ ∀ y ∉ closure U, y ∉ closure W := by
  choose! F A B h1 h2 h3 h4 h5 h6 h7 using h
  obtain ⟨t, ht, hc⟩ := (isClosed_frontier (s := U)).isCompact.elim_nhds_subcover B fun y hy => (h3 y hy).mem_nhds (h7 y hy)
  have hWo : IsOpen (U ∩ ⋂ y ∈ t, A y) := hU.inter (isOpen_biInter_finset fun y hy => h2 y (ht y hy))
  refine ⟨U ∩ ⋂ y ∈ t, A y, hWo, ⟨hx, mem_iInter₂.2 fun y hy => h6 y (ht y hy)⟩, inter_subset_left, ?_, fun y hy h => hy (closure_mono inter_subset_left h)⟩
  refine (t.finite_toSet.biUnion fun y hy => h1 y (ht y hy)).subset fun p hp => ?_
  by_contra hF
  simp only [mem_iUnion, not_exists] at hF
  have hpc : p ∈ closure (U ∩ ⋂ y ∈ t, A y) := hp.1
  have hA : ∀ y ∈ t, p ∈ A y := fun y hy => by
    have h8 : p ∈ A y ∪ B y := by rw [h5 y (ht y hy)]; exact fun h => hF y hy h
    refine h8.resolve_right fun hB => ?_
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hpc _ (h3 y (ht y hy)) hB
    exact disjoint_left.1 (h4 y (ht y hy)) (mem_iInter₂.1 hq'.2 y hy) hq
  have hpU : p ∉ U := fun h => hp.2 (by rw [hWo.interior_eq]; exact ⟨h, mem_iInter₂.2 hA⟩)
  have hpf : p ∈ frontier U := ⟨closure_mono inter_subset_left hpc, by rwa [hU.interior_eq]⟩
  obtain ⟨y, hy, hB⟩ := mem_iUnion₂.1 (hc hpf)
  exact disjoint_left.1 (h4 y (ht y hy)) (hA y hy) hB

/-- a neighborhood with finite boundary whose closure misses a compact set -/
theorem fin_nhd_off {P : Set X} (hP : IsCompact P) {x : X} (h : ∀ y ∈ P, Sep x y) : ∃ W, IsOpen W ∧ x ∈ W ∧ (frontier W).Finite ∧ Disjoint (closure W) P := by
  choose! F A B h1 h2 h3 h4 h5 h6 h7 using h
  obtain ⟨t, ht, hc⟩ := hP.elim_nhds_subcover B fun y hy => (h3 y hy).mem_nhds (h7 y hy)
  have hWo : IsOpen (⋂ y ∈ t, A y) := isOpen_biInter_finset fun y hy => h2 y (ht y hy)
  have hB : ∀ y ∈ t, ∀ p ∈ closure (⋂ y ∈ t, A y), p ∉ B y := fun y hy p hp hpB => by
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 hp _ (h3 y (ht y hy)) hpB
    exact disjoint_left.1 (h4 y (ht y hy)) (mem_iInter₂.1 hq' y hy) hq
  refine ⟨⋂ y ∈ t, A y, hWo, mem_iInter₂.2 fun y hy => h6 y (ht y hy), (t.finite_toSet.biUnion fun y hy => h1 y (ht y hy)).subset fun p hp => ?_, disjoint_left.2 fun p hp hpP => ?_⟩
  · by_contra hF
    simp only [mem_iUnion, not_exists] at hF
    have h9 : p ∈ ⋂ y ∈ t, A y := mem_iInter₂.2 fun y hy => by
      have h8 : p ∈ A y ∪ B y := by rw [h5 y (ht y hy)]; exact fun h => hF y hy h
      exact h8.resolve_right (hB y hy p hp.1)
    exact hp.2 (by rwa [hWo.interior_eq])
  · obtain ⟨y, hy, hyB⟩ := mem_iUnion₂.1 (hc hpP)
    exact hB y hy p hp hyB

/-- a finite boundary is a cut -/
lemma fib_sub {W : Set X} (hW : IsOpen W) (hF : (frontier W).Finite) {x : X} (hx : x ∈ W) : fib x ⊆ closure W := fun y hy => by
  by_contra hcon
  refine hy ⟨frontier W, W, (closure W)ᶜ, hF, hW, isClosed_closure.isOpen_compl, disjoint_left.2 fun z hz hz' => hz' (subset_closure hz), ?_, hx, hcon⟩
  ext z
  rw [frontier, hW.interior_eq]
  constructor
  · rintro (h | h) hz
    · exact hz.2 h
    · exact h hz.1
  · intro h
    by_cases hz : z ∈ closure W
    · exact .inl (by_contra fun h' => h ⟨hz, h'⟩)
    · exact .inr hz

/-- **boundary bumping**: a component of the closure of an open set meets the boundary -/
theorem bump [CompactSpace X] [T2Space X] [PreconnectedSpace X] {W : Set X} (hW : IsOpen W) (hne : (frontier W).Nonempty) {x : X} (hx : x ∈ closure W) : (connectedComponentIn (closure W) x ∩ frontier W).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have hcW : IsClosed (closure W) := isClosed_closure
  have : CompactSpace (closure W) := isCompact_iff_compactSpace.1 hcW.isCompact
  set x' : closure W := ⟨x, hx⟩
  have hO : IsOpen (Subtype.val ⁻¹' W : Set (closure W)) := hW.preimage continuous_subtype_val
  have hsub : connectedComponent x' ⊆ Subtype.val ⁻¹' W := fun z hz => by
    have h1 : (z : X) ∈ connectedComponentIn (closure W) x := by rw [connectedComponentIn_eq_image hx]; exact ⟨z, hz, rfl⟩
    by_contra h2
    exact (eq_empty_iff_forall_notMem.1 hcon z) ⟨h1, z.2, by rwa [hW.interior_eq]⟩
  obtain ⟨D, hD, hxD, hDW⟩ : ∃ D : Set (closure W), IsClopen D ∧ x' ∈ D ∧ D ⊆ Subtype.val ⁻¹' W := by
    rw [connectedComponent_eq_iInter_isClopen] at hsub
    have : Nonempty {s : Set (closure W) // IsClopen s ∧ x' ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    obtain ⟨⟨D, h1, h2⟩, h3⟩ := exists_subset_nhds_of_compactSpace (V := fun s : {s : Set (closure W) // IsClopen s ∧ x' ∈ s} => (s : Set (closure W)))
      (fun s t => ⟨⟨s ∩ t, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩) (fun s => s.2.1.isClosed) (U := Subtype.val ⁻¹' W) (hO.mem_nhdsSet.2 hsub)
    exact ⟨D, h1, h2, h3⟩
  have hDc : IsClosed (Subtype.val '' D : Set X) := (hcW.isClosedEmbedding_subtypeVal.isClosedMap) _ hD.isClosed
  have hDo : IsOpen (Subtype.val '' D : Set X) := by
    obtain ⟨O, hOo, hOD⟩ := isOpen_induced_iff.1 hD.isOpen
    have : (Subtype.val '' D : Set X) = O ∩ W := by
      ext z
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact ⟨by rw [← hOD] at hz'; exact hz', hDW hz'⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨z, subset_closure h2⟩, by rw [← hOD]; exact h1, rfl⟩
    rw [this]; exact hOo.inter hW
  have huniv : (Subtype.val '' D : Set X) = univ := IsClopen.eq_univ ⟨hDc, hDo⟩ ⟨x, x', hxD, rfl⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, rfl⟩ : y ∈ (Subtype.val '' D : Set X) := huniv ▸ mem_univ y
  exact hy.2 (by rw [hW.interior_eq]; exact hDW hz)

/-- **the component of `x ∈ W` in `closure W` is a neighborhood of `x`**, if the boundary of `W` is finite -/
theorem comp_nhd [CompactSpace X] [T2Space X] [PreconnectedSpace X] {W : Set X} (hW : IsOpen W) (hF : (frontier W).Finite) {x : X} (hx : x ∈ W) : connectedComponentIn (closure W) x ∈ 𝓝 x := by
  rcases (frontier W).eq_empty_or_nonempty with h0 | hne
  · have : W = univ := IsClopen.eq_univ (isClopen_iff_frontier_eq_empty.2 h0) ⟨x, hx⟩
    rw [this, closure_univ, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    exact univ_mem
  set C : X → Set X := connectedComponentIn (closure W)
  have hcl : ∀ p, IsClosed (C p) := fun p => closed_comp isClosed_closure
  set T := {p ∈ frontier W | C p ≠ C x}
  have hT : T.Finite := hF.subset (sep_subset _ _)
  have ho : IsOpen (W ∩ (⋃ p ∈ T, C p)ᶜ) := hW.inter (hT.isClosed_biUnion fun p _ => hcl p).isOpen_compl
  refine mem_of_superset (ho.mem_nhds ⟨hx, ?_⟩) ?_
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun p hp h => hp.2 (connectedComponentIn_eq h)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨p, hp, hpF⟩ := bump hW hne (subset_closure hz)
    have e : C z = C p := connectedComponentIn_eq hp
    have hzp : z ∈ C p := e ▸ mem_connectedComponentIn (subset_closure hz)
    by_contra hcon
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hz'
    exact hz' p ⟨hpF, fun h => hcon (h ▸ hzp)⟩ hzp

/-- **if all fibres are points, the space is locally connected** -/
theorem lc_of_fib [CompactSpace X] [T2Space X] [PreconnectedSpace X] (h : ∀ x y : X, x ≠ y → Sep x y) : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  obtain ⟨V, hVo, hxV, hVU⟩ : ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
    obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset hU
    exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.2 hV, (closure_minimal interior_subset hVc).trans hVU⟩
  obtain ⟨W, h1, h2, h3, h4, -⟩ := fin_nhd hVo hxV fun y hy => h x y fun e => hy.2 (by rw [hVo.interior_eq]; exact e ▸ hxV)
  exact ⟨_, comp_nhd h1 h4 h2, isPreconnected_connectedComponentIn, (connectedComponentIn_subset _ _).trans ((closure_mono h3).trans hVU)⟩

/-- **if a fibre is not a point, neither is its component** -/
theorem fib_comp [CompactSpace X] [T2Space X] {x y : X} (hy : y ∈ fib x) (hne : y ≠ x) : ∃ z ∈ connectedComponentIn (fib x) x, z ≠ x := by
  by_contra! hcon
  have hc := fib_closed x
  have : CompactSpace (fib x) := isCompact_iff_compactSpace.1 hc.isCompact
  set x' : fib x := ⟨x, mem_fib_self x⟩
  obtain ⟨V, V', hVo, hVo', hxV, hyV, hd⟩ := t2_separation hne.symm
  have hsub : connectedComponent x' ⊆ Subtype.val ⁻¹' V := fun z hz => by
    have h1 : (z : X) ∈ connectedComponentIn (fib x) x := by rw [connectedComponentIn_eq_image (mem_fib_self x)]; exact ⟨z, hz, rfl⟩
    show (z : X) ∈ V
    rw [hcon z h1]; exact hxV
  obtain ⟨D, hD, hxD, hDV⟩ : ∃ D : Set (fib x), IsClopen D ∧ x' ∈ D ∧ D ⊆ Subtype.val ⁻¹' V := by
    rw [connectedComponent_eq_iInter_isClopen] at hsub
    have : Nonempty {s : Set (fib x) // IsClopen s ∧ x' ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    obtain ⟨⟨D, h1, h2⟩, h3⟩ := exists_subset_nhds_of_compactSpace (V := fun s : {s : Set (fib x) // IsClopen s ∧ x' ∈ s} => (s : Set (fib x)))
      (fun s t => ⟨⟨s ∩ t, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩) (fun s => s.2.1.isClosed) (U := Subtype.val ⁻¹' V) ((hVo.preimage continuous_subtype_val).mem_nhdsSet.2 hsub)
    exact ⟨D, h1, h2, h3⟩
  -- the two closed parts of the fibre have disjoint neighborhoods
  have c1 : IsClosed (Subtype.val '' D : Set X) := hc.isClosedEmbedding_subtypeVal.isClosedMap _ hD.isClosed
  have c2 : IsClosed (Subtype.val '' Dᶜ : Set X) := hc.isClosedEmbedding_subtypeVal.isClosedMap _ hD.compl.isClosed
  have hdis : Disjoint (Subtype.val '' D : Set X) (Subtype.val '' Dᶜ) := (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right
  obtain ⟨O, O', hO, hO', h1, h2, h3⟩ := normal_separation c1 c2 hdis
  have hyD : (⟨y, hy⟩ : fib x) ∉ D := fun h => disjoint_left.1 hd (hDV h) hyV
  have hcl : closure O ⊆ O'ᶜ := closure_minimal (fun z hz hz' => disjoint_left.1 h3 hz hz') hO'.isClosed_compl
  have hy' : y ∉ closure O := fun h => hcl h (h2 ⟨_, hyD, rfl⟩)
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := fin_nhd hO (h1 ⟨x', hxD, rfl⟩) fun z hz => by
    by_contra hs
    by_cases hzD : (⟨z, hs⟩ : fib x) ∈ D
    · exact hz.2 (by rw [hO.interior_eq]; exact h1 ⟨_, hzD, rfl⟩)
    · exact hcl hz.1 (h2 ⟨_, hzD, rfl⟩)
  exact w5 y hy' (fib_sub w1 w4 w2 hy)

end MLC.Jc

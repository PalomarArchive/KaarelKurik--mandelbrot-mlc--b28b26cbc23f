module

public import MLC.MxU
public import MLC.WdC
public import MLC.FlM

@[expose] public section

/-! # The lifted petal in the filled disk

Step L4 of `notes-review/DL-mixed-short.md`, `notes-review/DL-ql-short.md`, 3.5 (b), first part.

`Filled` fills the annular cover at a hole `B`: a disk `D` with a locally injective map `φ : D → V`, and a copy `K'` of `B`; `E : S h → D ∖ K'` is the ring. A petal `Q ⊇ B` has a lift `Qt = K' ∪ E(A)`, where `A` is the set of the points of the strip that are in the lifted petal.

* `Pet`: the data;
* `Pet.injQ`, `Pet.imgQ`: `φ` maps `Qt` one-to-one onto `Q`;
* `Pet.cont`: **`Qt` is a full continuum**. The complement is connected if no other lift of a point of `Q` is enclosed (`Pet.Free`). -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Pt MLC.Bus MLC.Wd

noncomputable section
namespace MLC.Mx

/-- the strip chart of `D ∖ K'` as an annular cover -/
lemma fl_ac {V 𝔅 B : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {φ E : ℂ → ℂ} (F : Fl.Filled V 𝔅 B h P D K' φ E) : AC K' (D \ K') E h where
  h_pos := F.ac.h_pos
  diff := F.e_holo
  maps _ hz := F.e_maps hz
  deriv_ne _ hz := F.e_deriv hz
  period := F.e_per
  surj y hy := F.e_onto' hy.1 hy.2
  low := F.e_low
  inj := ⟨h, F.ac.h_pos, fun z hz w hw _ _ e => F.e_inj z hz w hw e⟩
  onto t ht := by
    obtain ⟨O, o1, o2, o3⟩ := F.e_near ht
    exact ⟨O, o1, o2, o3⟩
  lift C hC g hg hgm y₀ hy a ha e := by
    have hρ : ∀ x ∈ C, φ (g x) ∈ V \ 𝔅 := fun x hx => ⟨F.maps (hgm hx).1, fun h1 => (hgm hx).2 (F.pre ▸ ⟨(hgm hx).1, h1⟩)⟩
    obtain ⟨G, g1, g2, g3, g4⟩ := F.ac.lift C hC (fun x => φ (g x)) (F.holo.continuousOn.comp hg fun x hx => (hgm hx).1) hρ y₀ hy a ha (by rw [← F.e_lift a ha, e])
    refine ⟨G, g1, g2, Fl.lift_uniq F.d_open hC.isPreconnected F.holo F.imm (F.e_holo.continuousOn.comp g1 g2) hg (fun x hx => (F.e_maps (g2 hx)).1) (fun x hx => ?_) hy ?_, g4⟩
    · rw [F.e_lift _ (g2 hx), g3 x hx]
    · rw [g4, e]

/-- the points `A` of the strip in the lifted petal of `Q`, over the hole `B` -/
structure Pet (V 𝔅 B : Set ℂ) (h : ℝ) (P : ℂ → ℂ) (D K' : Set ℂ) (φ E : ℂ → ℂ) (Q A : Set ℂ) (c : ℝ) : Prop where
  F : Fl.Filled V 𝔅 B h P D K' φ E
  hull : Unif.Hull D
  cQ : Cont Q
  BQ : B ⊆ Q
  QV : Q ⊆ V
  Vb : Bornology.IsBounded V
  c0 : 0 < c
  ch : c < h
  sub : ∀ ζ ∈ A, ζ ∈ S h ∧ ζ.im ≤ c ∧ P ζ ∈ Q
  clo : ∀ ζ ∈ S h, ζ ∈ closure A → ζ ∈ A
  per : ∀ ζ ∈ A, ∀ n : ℤ, ζ + n ∈ A
  inj : ∀ ζ ∈ A, ∀ ζ' ∈ A, P ζ = P ζ' → ∃ n : ℤ, ζ' = ζ + n
  surj : ∀ x ∈ Q, x ∉ B → ∃ ζ ∈ A, P ζ = x

namespace Pet
variable {V 𝔅 B : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {φ E : ℂ → ℂ} {Q A : Set ℂ} {c : ℝ} (T : Pet V 𝔅 B h P D K' φ E Q A c)

/-- the lift of the petal -/
def Qt (K' : Set ℂ) (E : ℂ → ℂ) (A : Set ℂ) : Set ℂ := K' ∪ E '' A

/-- the outside: the complement of the closed lower ring -/
def Out (K' : Set ℂ) (E : ℂ → ℂ) (c : ℝ) : Set ℂ := (K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ c})ᶜ

/-- no other lift of a point of the petal is enclosed -/
def Free (P : ℂ → ℂ) (h : ℝ) (K' : Set ℂ) (E : ℂ → ℂ) (Q A : Set ℂ) (c : ℝ) : Prop :=
  ∀ ζ ∈ S h, ζ ∉ A → P ζ ∈ Q → (connectedComponentIn (Qt K' E A)ᶜ (E ζ) ∩ Out K' E c).Nonempty

include T

lemma mem_iff {ζ : ℂ} (hζ : ζ ∈ S h) : E ζ ∈ Qt K' E A ↔ ζ ∈ A := by
  refine ⟨?_, fun h1 => .inr (mem_image_of_mem _ h1)⟩
  rintro (h1 | ⟨w, hw, e⟩)
  · exact absurd h1 (T.F.e_maps hζ).2
  · obtain ⟨n, rfl⟩ := T.F.e_inj w (T.sub w hw).1 ζ hζ e; exact T.per w hw n

lemma sub_low : Qt K' E A ⊆ K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ c} := union_subset_union_right _ (image_mono fun ζ hζ => ⟨(T.sub ζ hζ).1.1, (T.sub ζ hζ).2.1⟩)

lemma low_sub : K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ c} ⊆ D := union_subset T.F.sub (by rintro _ ⟨z, hz, rfl⟩; exact (T.F.e_maps ⟨hz.1, hz.2.trans_lt T.ch⟩).1)

lemma sub_D : Qt K' E A ⊆ D := T.sub_low.trans T.low_sub

/-- a point of the disk outside of the lift -/
lemma out_ex {x : ℂ} (hx : x ∈ D) (h1 : x ∉ Qt K' E A) : ∃ ζ ∈ S h, ζ ∉ A ∧ E ζ = x := by
  obtain ⟨ζ, z1, rfl⟩ := T.F.e_onto' hx fun h2 => h1 (.inl h2)
  exact ⟨ζ, z1, fun h2 => h1 ((T.mem_iff z1).2 h2), rfl⟩

lemma φK {x : ℂ} (hx : x ∈ K') : φ x ∈ B := T.F.img ▸ mem_image_of_mem φ hx
lemma φE {ζ : ℂ} (hζ : ζ ∈ S h) : φ (E ζ) ∉ 𝔅 := by rw [T.F.e_lift ζ hζ]; exact (T.F.ac.maps hζ).2

theorem injQ : InjOn φ (Qt K' E A) := by
  obtain ⟨O, -, o2, -, o4⟩ := T.F.near
  rintro x (hx | ⟨ζ, hζ, rfl⟩) y (hy | ⟨ζ', hζ', rfl⟩) he
  · exact o4 (o2 hx) (o2 hy) he
  · exact absurd (T.F.k_sub (he ▸ T.φK hx)) (T.φE (T.sub ζ' hζ').1)
  · exact absurd (T.F.k_sub (he ▸ T.φK hy)) (T.φE (T.sub ζ hζ).1)
  · have z1 := (T.sub ζ hζ).1
    rw [T.F.e_lift ζ z1, T.F.e_lift ζ' (T.sub ζ' hζ').1] at he
    obtain ⟨n, rfl⟩ := T.inj ζ hζ ζ' hζ' he
    exact (T.F.e_int z1 n).symm

theorem imgQ : φ '' Qt K' E A = Q := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, hy | ⟨ζ, hζ, rfl⟩, rfl⟩
    · exact T.BQ (T.φK hy)
    · rw [T.F.e_lift ζ (T.sub ζ hζ).1]; exact (T.sub ζ hζ).2.2
  · by_cases h1 : x ∈ B
    · rw [← T.F.img] at h1; exact image_mono subset_union_left h1
    · obtain ⟨ζ, z1, z2⟩ := T.surj x hx h1
      exact ⟨E ζ, .inr (mem_image_of_mem _ z1), by rw [T.F.e_lift ζ (T.sub ζ z1).1, z2]⟩

lemma φc : ContinuousOn φ D := T.F.holo.continuousOn

lemma cpt : IsCompact (Qt K' E A) := by
  have ho : IsOpen (S h \ closure A) := (isOpen_S h).sdiff isClosed_closure
  have h1 := e_open T.F ho sdiff_subset
  have e : Qt K' E A = (K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ c}) \ E '' (S h \ closure A) := by
    ext x; constructor
    · refine fun hx => ⟨T.sub_low hx, ?_⟩
      rintro ⟨ζ, hζ, rfl⟩
      exact hζ.2 (subset_closure ((T.mem_iff hζ.1).1 hx))
    · rintro ⟨h2, h3⟩
      by_contra h4
      obtain ⟨ζ, z1, z2, rfl⟩ := T.out_ex (T.low_sub h2) h4
      exact h3 ⟨ζ, ⟨z1, fun h5 => z2 (T.clo ζ z1 h5)⟩, rfl⟩
  rw [e]; exact (dn_cpt T.F T.ch).diff h1

lemma conn : IsConnected (Qt K' E A) := by
  have hc := T.cpt
  refine ⟨T.F.conn.nonempty.mono subset_union_left, isPreconnected_closed_iff.2 fun u v hu hv huv h1 h2 => ?_⟩
  by_contra hne
  have key : ∀ u, IsClosed u → IsClosed (φ '' (Qt K' E A ∩ u)) := fun u hu => ((hc.inter_right hu).image_of_continuousOn (T.φc.mono (inter_subset_left.trans T.sub_D))).isClosed
  obtain ⟨x, x1, x2, x3⟩ := isPreconnected_closed_iff.1 T.cQ.conn.isPreconnected _ _ (key u hu) (key v hv) (by
      rw [← T.imgQ]; rintro _ ⟨x, hx, rfl⟩
      exact (huv hx).imp (fun h => mem_image_of_mem _ ⟨hx, h⟩) fun h => mem_image_of_mem _ ⟨hx, h⟩)
    (by obtain ⟨x, hx⟩ := h1; exact ⟨φ x, T.imgQ ▸ mem_image_of_mem φ hx.1, mem_image_of_mem φ hx⟩)
    (by obtain ⟨x, hx⟩ := h2; exact ⟨φ x, T.imgQ ▸ mem_image_of_mem φ hx.1, mem_image_of_mem φ hx⟩)
  obtain ⟨y, y1, y2⟩ := x2
  obtain ⟨z, z1, z2⟩ := x3
  have := T.injQ y1.1 z1.1 (y2.trans z2.symm)
  exact hne ⟨y, y1.1, y1.2, this ▸ z1.2⟩

lemma out_conn : IsPreconnected (Out K' E c) := Fl.ann_full (fl_ac T.F) disjoint_sdiff_right T.F.cpt le_rfl T.F.e_inj T.c0 T.ch

lemma out_sub : Out K' E c ⊆ (Qt K' E A)ᶜ := compl_subset_compl.2 T.sub_low

/-- the complement of the lift is connected -/
theorem full (hf : Free P h K' E Q A c) : IsPreconnected (Qt K' E A)ᶜ := by
  have hcl := T.cpt.isClosed
  -- every component meets the outside
  have key : ∀ x ∈ (Qt K' E A)ᶜ, (connectedComponentIn (Qt K' E A)ᶜ x ∩ Out K' E c).Nonempty := fun x hx => by
    by_contra hne
    set C := connectedComponentIn (Qt K' E A)ᶜ x with hC
    have CQ : C ⊆ (Qt K' E A)ᶜ := connectedComponentIn_subset _ _
    have CL : C ⊆ K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ c} := fun y hy => by
      by_contra h1; exact hne ⟨y, hy, h1⟩
    have Co : IsOpen C := hcl.isOpen_compl.connectedComponentIn
    have CD := CL.trans T.low_sub
    have cc : closure C ⊆ C ∪ Qt K' E A := fun y hy => by
      by_cases h1 : y ∈ C
      · exact .inl h1
      · exact .inr (frontier_comp_subset hcl x ⟨hy, fun h2 => h1 (interior_subset h2)⟩)
    have cK : IsCompact (closure C) := (dn_cpt T.F T.ch).closure_of_subset CL
    have ccD : closure C ⊆ D := cc.trans (union_subset CD T.sub_D)
    -- the image
    have cQ' : ∀ y ∈ C, φ y ∉ Q := fun y hy h1 => by
      obtain ⟨ζ, z1, z2, rfl⟩ := T.out_ex (CD hy) (CQ hy)
      rw [T.F.e_lift ζ z1] at h1
      have h3 := hf ζ z1 z2 h1
      rw [← connectedComponentIn_eq hy] at h3; exact hne h3
    have i1 : IsOpen (φ '' C) := open_img T.F.d_open T.F.holo T.F.imm Co CD
    have i2 : IsClosed (φ '' closure C) := (cK.image_of_continuousOn (T.φc.mono ccD)).isClosed
    have i3 : φ '' closure C ⊆ φ '' C ∪ Q := by
      rintro _ ⟨y, hy, rfl⟩
      exact (cc hy).imp (mem_image_of_mem _) fun h1 => T.imgQ ▸ mem_image_of_mem φ h1
    have hx' : x ∈ C := mem_connectedComponentIn hx
    have h5 := isPreconnected_iff_subset_of_disjoint.1 T.cQ.full _ _ i1 i2.isOpen_compl (fun y hy => by
        by_cases h1 : y ∈ φ '' closure C
        · exact .inl ((i3 h1).resolve_right hy)
        · exact .inr h1) (by
        ext y; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨-, h1, h2⟩; exact h2 (image_mono subset_closure h1))
    have VC : φ '' C ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact T.F.maps (CD hy)
    rcases h5 with h5 | h5
    · have h6 := (T.Vb.subset (h5.trans VC)).union (T.Vb.subset T.QV)
      rw [compl_union_self] at h6
      exact NormedSpace.unbounded_univ ℝ ℂ h6
    · exact h5 (cQ' x hx') (mem_image_of_mem _ (subset_closure hx'))
  rcases (Qt K' E A)ᶜ.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0]; exact isPreconnected_empty
  obtain ⟨o, o1, o2⟩ := key x₀ hx₀
  have h1 : (Qt K' E A)ᶜ = connectedComponentIn (Qt K' E A)ᶜ o := by
    refine Subset.antisymm (fun x hx => ?_) (connectedComponentIn_subset _ _)
    obtain ⟨o', p1, p2⟩ := key x hx
    have h2 := T.out_conn.subset_connectedComponentIn o2 T.out_sub p2
    rw [connectedComponentIn_eq h2, ← connectedComponentIn_eq p1]
    exact mem_connectedComponentIn hx
  rw [h1]; exact isPreconnected_connectedComponentIn

/-- **the lift of the petal is a full continuum** -/
theorem cont (hf : Free P h K' E Q A c) : Cont (Qt K' E A) := by
  refine ⟨T.cpt, T.conn, T.full hf, ?_⟩
  obtain ⟨x, hx, y, hy, hne⟩ := T.cQ.ntr
  rw [← T.imgQ] at hx hy
  obtain ⟨x', x1, rfl⟩ := hx
  obtain ⟨y', y1, rfl⟩ := hy
  exact ⟨x', x1, y', y1, fun e => hne (by rw [e])⟩

/-- `φ` is one-to-one near the lift -/
lemma nearQ : ∃ O, IsOpen O ∧ Qt K' E A ⊆ O ∧ O ⊆ D ∧ InjOn φ O := by
  obtain ⟨t, t1, t2⟩ := T.injQ.exists_mem_nhdsSet T.cpt (fun x hx => T.φc.continuousAt (T.F.d_open.mem_nhds (T.sub_D hx))) fun x hx => by
    obtain ⟨N, n1, n2, -, n4⟩ := Fl.inj_near T.F.d_open T.F.holo (T.sub_D hx) (T.F.imm x (T.sub_D hx))
    exact ⟨N, n1.mem_nhds n2, n4⟩
  obtain ⟨O, o1, o2, o3⟩ := mem_nhdsSet_iff_exists.1 t1
  exact ⟨O ∩ D, o1.inter T.F.d_open, subset_inter o2 T.sub_D, inter_subset_right, t2.mono (inter_subset_left.trans o3)⟩

end Pet
end MLC.Mx

module

public import MLC.FlN
public import MLC.PtW
public import MLC.TnAD

@[expose] public section

/-! # Levels of any type: the union of the little Julia sets and its components

`notes-review/DL-mixed-short.md`, section 3. `Blk c P m`: the `m` little filled Julia sets of period `m` form `P` disjoint full continua `Bsh c P m i`, `i` mod `P`, that have a cage.
* `blk_chain`: a satellite level, `P` = the period before: the `Bsh c P m i` are the bushes;
* `blk_prim`: a primitive level, `P = m`: the `Bsh c m m i` are the little Julia sets themselves.
What the wave argument uses of the level `l + 2` follows from `Blk`. -/

open Set Filter Topology Complex Metric Function

namespace MLC.Mx
open MLC.HC MLC.LitRen MLC.PBw MLC.Rg MLC.FinOrb MLC.Fl

structure Blk (c : ℂ) (P m : ℕ) : Prop where
  pos : 0 < P
  dvd : P ∣ m
  pos' : 0 < m
  cage : ∀ [NeZero P], ∃ D, Cage c P (fun i : ZMod P => Bsh c P m i.val) D
  gr : ∀ z ∈ Lit c m, Gr c z = 0

/-- **a satellite level** -/
theorem blk_chain {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (C : Nc.Chain c N n t t' ρ y) : Blk c (n (N - 1)) (n N) :=
  ⟨(lvl_facts C).1, (lvl_facts C).2.1, (lvl_facts C).2.2.1, cage_chain C, fun _ hz => Pt.lit_gr C hz⟩

section prim
variable {c y y' r : ℂ} {m : ℕ} {t t' : ℝ} {K : Set ℂ}

lemma bsh_self (c : ℂ) {m i : ℕ} (hi : i < m) : Bsh c m m i = (f c)^[i] '' Tun.Kn c m := by
  ext z; rw [mem_bsh]; constructor
  · rintro ⟨k, ⟨hk, h⟩, hz⟩
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hi] at h; exact h ▸ hz
  · exact fun hz => ⟨i, ⟨hi, rfl⟩, hz⟩

/-- **a primitive level** -/
theorem blk_prim (P : Tun.Po m t t' r) (hc : c ∈ Tun.Co m t t' r) (hr : c ≠ r) (hs : ¬ SameOrb t t') (L : Lv c m t t' y y' K) : Blk c m m := by
  have T := exists_pet P hc hr L
  have hm : 0 < m := by have := L.two; omega
  obtain ⟨U, V, -, -, -, hK, -, -, -, -, hD, -⟩ := Tn.resOff_beta P hc hr L.A.C.land rfl
  have hdis : ∀ i k, i < k → k < m → Disjoint ((f c)^[i] '' Tun.Kn c m) ((f c)^[k] '' Tun.Kn c m) := fun i k h1 h2 => by rw [hK]; exact hD hs i k h1 h2
  have hne : ∀ i k, i < m → k < m → i ≠ k → Disjoint ((f c)^[i] '' Tun.Kn c m) ((f c)^[k] '' Tun.Kn c m) := fun i k h1 h2 h => by
    rcases lt_or_gt_of_ne h with h | h
    · exact hdis i k h h2
    · exact (hdis k i h h1).symm
  refine ⟨hm, dvd_rfl, hm, fun {_} => ?_, fun z hz => ?_⟩
  · have hB : ∀ i : ZMod m, Bsh c m m i.val = (f c)^[i.val] '' Tun.Kn c m := fun i => bsh_self c i.val_lt
    have himg : ∀ i : ZMod m, f c '' Bsh c m m i.val = Bsh c m m (i + 1).val := fun i => by
      have h1 : f c '' ((f c)^[i.val] '' Tun.Kn c m) = (f c)^[i.val + 1] '' Tun.Kn c m := by rw [← image_comp, ← iterate_succ']
      have h2 : (i + 1).val = (i.val + 1) % m := by
        rw [← ZMod.val_natCast, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hB, hB, h1, h2, ← image_mod T.cyc]
    have hz : (0 : ℂ) ∈ Bsh c m m (0 : ZMod m).val := by rw [hB, ZMod.val_zero]; simpa using T.zero
    have hdj : ∀ i j : ZMod m, i ≠ j → Disjoint (Bsh c m m i.val) (Bsh c m m j.val) := fun i j h => by
      rw [hB, hB]; exact hne _ _ i.val_lt j.val_lt fun e => h (ZMod.val_injective _ e)
    have hnt : (Tun.Kn c m).Nontrivial := ⟨0, T.zero, (f c)^[m - 1] y, by rw [L.kn]; exact mem_image_of_mem _ L.I.ymem, (L.A.O.ne _).symm⟩
    refine ⟨fun i => Bsh c m m i.val, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, himg, hz, fun _ => Subset.rfl, hdj, fun i => ?_, fun z hz' => ?_, fun i _ z hz' => ?_, fun i h0 z h1 h2 => ?_⟩
    · rw [hB]; exact T.cpt_i _
    · rw [hB]; exact T.conn_i _
    · rw [hB]; exact T.full_i i.val_lt
    · rw [hB]
      by_contra h
      rw [not_nontrivial_iff] at h
      have h3 := h.image (f c)^[m - i.val]
      rw [← image_comp, ← iterate_add, Nat.sub_add_cancel i.val_lt.le, T.cyc] at h3
      exact not_nontrivial_iff.2 h3 hnt
    · rw [hB]; exact (T.cpt_i _).isClosed
    · rw [mem_preimage, ← himg] at hz'
      obtain ⟨w, hw, e⟩ := hz'
      have e0 : Bsh c m m (0 : ZMod m).val = Tun.Kn c m := by rw [hB, ZMod.val_zero]; simp
      rw [e0, T.pre] at hw ⊢
      rw [mem_preimage] at hw ⊢; rwa [← e]
    · rw [← himg] at hz'
      obtain ⟨w, hw, e⟩ := hz'
      rcases Rg.f_sq.1 e with h | h
      · exact .inl (h ▸ hw)
      · exact .inr (h ▸ hw)
    · have h3 : 0 < i.val := Nat.pos_of_ne_zero fun h => h0 ((ZMod.val_eq_zero i).1 h)
      have h4 : z = -z := by
        rw [hB] at h1 h2
        exact T.inj_f h3 i.val_lt h1 h2 (by simp [f])
      have h5 : z = 0 := by linear_combination h4 / 2
      exact disjoint_left.1 (hdj i 0 h0) (h5 ▸ h1) hz
  · obtain ⟨i, -, a, ha, rfl⟩ : ∃ i, i < m ∧ z ∈ (f c)^[i] '' Tun.Kn c m := by simpa [Lit] using hz
    rw [FinOrb.Gr_iter, ArmWire.Gr_zero_of_inv hm T.cpt (fun w hw => T.cyc ▸ mem_image_of_mem _ hw) a ha, mul_zero]
end prim

/-! ## Consequences -/

section
variable {c : ℂ} {P m : ℕ} (B : Blk c P m)
include B

omit B in
lemma lit_union (c : ℂ) (P m : ℕ) [NeZero P] : Lit c m = ⋃ i : ZMod P, Bsh c P m i.val := by
  ext z; simp only [Lit, mem_iUnion, exists_prop, Finset.mem_range, mem_bsh]; constructor
  · rintro ⟨k, hk, hz⟩; exact ⟨(k : ZMod P), k, ⟨hk, by rw [ZMod.val_natCast, Nat.mod_mod]⟩, hz⟩
  · rintro ⟨-, k, ⟨hk, -⟩, hz⟩; exact ⟨k, hk, hz⟩

lemma Blk.lit_iff {z : ℂ} : z ∈ Lit c m ↔ ∃ i < P, z ∈ Bsh c P m i := by
  have : NeZero P := ⟨B.pos.ne'⟩
  rw [lit_union c P m, mem_iUnion]
  exact ⟨fun ⟨i, h⟩ => ⟨i.val, i.val_lt, h⟩, fun ⟨i, h, hz⟩ => ⟨(i : ZMod P), by rwa [ZMod.val_natCast_of_lt h]⟩⟩

lemma Blk.bsh_lit (i : ℕ) : Bsh c P m i ⊆ Lit c m := fun _ hz => B.lit_iff.2 ⟨i % P, Nat.mod_lt _ B.pos, by rwa [bsh_mod]⟩

/-- the bushes are full continua with more than one point -/
lemma Blk.cont (i : ℕ) : Pt.Cont (Bsh c P m i) := by
  have : NeZero P := ⟨B.pos.ne'⟩
  obtain ⟨D, G⟩ := B.cage
  have e : Bsh c P m (i : ZMod P).val = Bsh c P m i := by rw [ZMod.val_natCast, bsh_mod]
  exact e ▸ ⟨G.cpt _, G.conn _, G.full _, G.nontriv _⟩

lemma Blk.disj {i j : ℕ} (h : i % P ≠ j % P) : Disjoint (Bsh c P m i) (Bsh c P m j) := by
  have : NeZero P := ⟨B.pos.ne'⟩
  obtain ⟨D, G⟩ := B.cage
  have h1 := (G.off (i : ZMod P) (j : ZMod P) fun e => h ((ZMod.natCast_eq_natCast_iff' _ _ _).1 e)).mono_right (G.sub _)
  simpa only [ZMod.val_natCast, bsh_mod] using h1

lemma Blk.img (i : ℕ) : f c '' Bsh c P m i = Bsh c P m (i + 1) := by
  have : NeZero P := ⟨B.pos.ne'⟩
  obtain ⟨D, G⟩ := B.cage
  have h1 := G.img (i : ZMod P)
  rwa [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, bsh_mod, bsh_mod] at h1

lemma Blk.iter (i j : ℕ) : (f c)^[j] '' Bsh c P m i = Bsh c P m (i + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ', image_comp, ih, B.img, add_assoc]

lemma Blk.lit_inv (j : ℕ) {z : ℂ} (hz : z ∈ Lit c m) : (f c)^[j] z ∈ Lit c m := by
  obtain ⟨i, -, h⟩ := B.lit_iff.1 hz
  exact B.bsh_lit (i + j) (B.iter i j ▸ mem_image_of_mem _ h)

lemma Blk.zero_mem : (0 : ℂ) ∈ Bsh c P m 0 := by
  have : NeZero P := ⟨B.pos.ne'⟩
  obtain ⟨D, G⟩ := B.cage
  have h := G.zero
  rwa [ZMod.val_zero] at h

lemma Blk.lit_cpt : IsCompact (Lit c m) := by
  have : NeZero P := ⟨B.pos.ne'⟩
  rw [lit_union c P m]; exact isCompact_iUnion fun i => (B.cont _).cpt

/-- **the bushes are the components** -/
lemma Blk.comp {i : ℕ} {x : ℂ} (hx : x ∈ Bsh c P m i) : connectedComponentIn (Lit c m) x = Bsh c P m i := by
  have : NeZero P := ⟨B.pos.ne'⟩
  refine Subset.antisymm ?_ ((B.cont i).conn.isPreconnected.subset_connectedComponentIn hx (B.bsh_lit i))
  have hxL := B.bsh_lit i hx
  have h1 : IsClosed (⋃ j ∈ {j : ZMod P | j ≠ (i : ZMod P)}, Bsh c P m j.val) := (toFinite _).isClosed_biUnion fun j _ => (B.cont _).cpt.isClosed
  have h2 : Lit c m ⊆ Bsh c P m i ∪ ⋃ j ∈ {j : ZMod P | j ≠ (i : ZMod P)}, Bsh c P m j.val := by
    rw [lit_union c P m]; refine iUnion_subset fun j => ?_
    by_cases h : j = (i : ZMod P)
    · refine subset_union_of_subset_left ?_ _; rw [h, ZMod.val_natCast, bsh_mod]
    · exact subset_union_of_subset_right (subset_biUnion_of_mem (u := fun j : ZMod P => Bsh c P m j.val) h) _
  have h3 : Disjoint (Bsh c P m i) (⋃ j ∈ {j : ZMod P | j ≠ (i : ZMod P)}, Bsh c P m j.val) := ?_
  · rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _ (B.cont i).cpt.isClosed h1 ((connectedComponentIn_subset _ _).trans h2) (by rw [h3.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn hxL)) (disjoint_left.1 h3 hx)
  refine disjoint_iUnion₂_right.2 fun j hj => B.disj fun e => hj ?_
  rw [Nat.mod_eq_of_lt j.val_lt] at e
  exact ZMod.val_injective _ (by rw [ZMod.val_natCast, e])

lemma Blk.bu : Bu c m = Bsh c P m 0 := B.comp B.zero_mem
end

end MLC.Mx

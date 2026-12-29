module

public import MLC.ArW
public import MLC.PlanarPairs

@[expose] public section

/-! # The cycle of little sets inside one level

`H : Lw …`, level `L` with map `g = G (s L)` of class `y L`; `K₁ = {u | u * a L ∈ Kf (level L + 1)}`.
* `conn_sub`: a bounded domain without a full compact subset is connected;
* `Stay g U n`: the points that stay `n` steps; `stay_ql`;
* `Lw.off`: **`g^j` of the little set of level `L + 2` meets `K₁` only if the period divides `j`**;
* `Lw.neg_ne`: **`-g(0)` is not in the cycle of `K₁`**;
* `Lw.cyc_conn`: **a stay set without the cycle is connected**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Plane sets -/

theorem conn_sub {E K : Set ℂ} (hE : IsOpen E) (hc : IsPreconnected E) (hb : Bornology.IsBounded E) (hK : IsCompact K) (hKE : K ⊆ E) (hf : IsPreconnected Kᶜ) : IsPreconnected (E \ K) := by
  obtain ⟨r, hr⟩ := hb.subset_ball 0
  set P : Set ℂ := closedBall 0 r \ E
  have hP : IsClosed P := isClosed_closedBall.sdiff hE
  have hPb : Bornology.IsBounded P := isBounded_closedBall.subset sdiff_subset
  have hKP : K ∩ P = ∅ := by ext z; exact ⟨fun h => h.2.2 (hKE h.1), fun h => h.elim⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hEP : E ⊆ Pᶜ := fun z hz h => h.2 hz
  have h1 : y ∈ connectedComponentIn (K ∪ P)ᶜ x := TauCeti.janiszewski hK.isClosed hP hK.isBounded hPb (by rw [hKP]; exact isPreconnected_empty)
    (hf.subset_connectedComponentIn hx.2 subset_rfl hy.2) (hc.subset_connectedComponentIn hx.1 hEP hy.1)
  have hxm : x ∈ (K ∪ P)ᶜ := fun h => h.elim hx.2 fun h => h.2 hx.1
  refine ⟨_, ?_, mem_connectedComponentIn hxm, h1, isPreconnected_connectedComponentIn⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hE.sdiff hK.isClosed) (isClosed_closedBall (x := (0 : ℂ)) (ε := r)).isOpen_compl
    (disjoint_left.2 fun z hz h => h (ball_subset_closedBall (hr hz.1))) (fun z hz => ?_) ⟨x, mem_connectedComponentIn hxm, hx⟩
  have h2 := connectedComponentIn_subset _ _ hz
  by_cases h3 : z ∈ closedBall (0 : ℂ) r
  · exact .inl ⟨by_contra fun h4 => h2 (.inr ⟨h3, h4⟩), fun h4 => h2 (.inl h4)⟩
  · exact .inr h3

/-- the points that stay `n` steps -/
def Stay (g : ℂ → ℂ) (U : Set ℂ) (n : ℕ) : Set ℂ := {z | ∀ k ≤ n, g^[k] z ∈ U}

section
variable {g : ℂ → ℂ} {U V : Set ℂ}

lemma stay_succ (n : ℕ) : Stay g U (n + 1) = Stay g U n ∩ g ⁻¹' Stay g U n := by
  ext z; constructor
  · exact fun h => ⟨fun k hk => h k (by omega), fun k hk => by rw [← iterate_succ_apply]; exact h (k + 1) (by omega)⟩
  · rintro ⟨h1, h2⟩ k hk
    rcases k with _ | k
    · exact h1 0 (Nat.zero_le _)
    · rw [iterate_succ_apply]; exact h2 k (by omega)

lemma kf_stay (n : ℕ) : Kf g U ⊆ Stay g U n := fun _ hz k _ => hz k

lemma stay_ql (h : QL g U V) (h0 : 0 ∈ Kf g U) (n : ℕ) : QL g (Stay g U (n + 1)) (Stay g U n) := by
  induction n with
  | zero =>
    have e : Stay g U 0 = U := Subset.antisymm (fun z h => h 0 le_rfl) fun z h k hk => by
      rw [Nat.le_zero.1 hk]; exact h
    rw [stay_succ, e]; exact h.pull (h0 1)
  | succ n ih => rw [stay_succ (n + 1)]; exact ih.pull (kf_stay _ (Kf_maps h0))

lemma stay_dom (h : QL g U V) (h0 : 0 ∈ Kf g U) (n : ℕ) : IsOpen (Stay g U n) ∧ IsPreconnected (Stay g U n) ∧ Bornology.IsBounded (Stay g U n) := by
  have h1 : QE g (Stay g U (n + 1)) (Stay g U n) 0 := stay_ql h h0 n
  exact ⟨McL.QE.opV h1, (McL.QE.scV h1).isPathConnected.isConnected.isPreconnected, (h.2.1.isBounded.subset subset_closure).subset fun z hz => hz 0 (Nat.zero_le _)⟩

lemma stay_small (h : QL g U V) {O : Set ℂ} (hO : IsOpen O) (hK : Kf g U ⊆ O) : ∃ n₀, ∀ n, n₀ ≤ n → Stay g U n ⊆ O := by
  obtain ⟨n₀, h1⟩ := McM.nest h hO hK
  exact ⟨n₀ + 1, fun n hn z hz => h1 n (by omega) z fun k hk => hz k hk.le⟩

end

/-! ## 2. One level -/

variable {b N : ℕ} {B δ θ : ℝ} {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P}

/-- the cycle of the little set of level `L + 1` inside level `L` -/
def Cyc (s : ℕ → Co) (a : ℕ → ℂ) (L : ℕ) : Set ℂ := {w | ∃ j u, u * a L ∈ Kf (G (s (L + 1))) (src (s (L + 1))) ∧ w = (G (s L))^[j] u}

namespace Lw
variable (H : Lw b B δ θ N s a y ι)
include H

lemma cnj (hθ : θ < 1) (L : ℕ) : ∃ (O D : Set ℂ) (h : ℂ → ℂ), IsOpen O ∧ Kf (G (s L)) (src (s L)) ⊆ O ∧ Cnj (G (s L)) O D ∅ (y L) h := by
  obtain ⟨σ, O, D, h, h₀, -, o1, o2, -, c0, -⟩ := conj_lim (g := fun _ => G (s L)) (z := fun _ => y L) (fun _ => ql_G hθ (H.box L)) (fun _ => H.cls L) (ql_G hθ (H.box L)) (H.cls L).1 tendsto_const_nhds
    fun C h1 _ => ⟨.of_forall fun _ => h1, fun u hu => .of_forall fun _ z _ => refl_mem_uniformity hu⟩
  exact ⟨O, D, h₀, o1, o2, c0⟩

lemma lvm (L : ℕ) : ∃ t t' ρ v, Wd.Lvm b (y L) 0 ((𝕋).lvlPeriod fun k => ι (L + k)) t t' ρ v := by
  obtain ⟨t, t', ρ, v, h, -⟩ := Mx.lvm_run (H.itin L) fun k => H.per _
  exact ⟨t, t', ρ, v, h⟩

lemma sub₁ {L : ℕ} {u : ℂ} (h : u * a L ∈ Kf (G (s (L + 1))) (src (s (L + 1)))) : u ∈ Kf (G (s L)) (src (s L)) := by
  have := H.nest L h; rwa [mul_div_cancel_right₀ _ (H.ne L)] at this

lemma cyc_sub (L : ℕ) : Cyc s a L ⊆ Kf (G (s L)) (src (s L)) := by
  rintro _ ⟨j, u, hu, rfl⟩; exact kf_iter (H.sub₁ hu) j

theorem off (hθ : θ < 1) {L j : ℕ} {u : ℂ} (hu : u * sca a L 2 ∈ Kf (G (s (L + 2))) (src (s (L + 2)))) (hj : (G (s L))^[j] u * a L ∈ Kf (G (s (L + 1))) (src (s (L + 1)))) : j % (𝕋).period (ι L) = 0 := by
  obtain ⟨O, D, h, o1, o2, C⟩ := H.cnj hθ L
  obtain ⟨t, t', ρ, v, T⟩ := H.lvm L
  have e1 := H.push hθ o1 o2 C 1
  have e2 := H.push hθ o1 o2 C 2
  have s1 : sca a L 1 = a L := by simp [sca]
  have s2 : sca a L 2 = a L * a (L + 1) := by simp [sca, Finset.prod_range_succ]
  have hu1 : u * a L ∈ Kf (G (s (L + 1))) (src (s (L + 1))) := H.sub₁ (L := L + 1) (by rw [mul_assoc, ← s2]; exact hu)
  have huK := H.sub₁ hu1
  have n1 : (𝕋).lvlPeriod (fun k => ι (L + k)) 1 = (𝕋).period (ι L) := by simp [TuningData.lvlPeriod]
  have hit : h ((G (s L))^[j] u) = (f (y L : ℂ))^[j] (h u) := push_iter C.dyn j fun i _ => o2 (kf_iter huK i)
  by_contra hne
  refine no_touch T 0 (i := 0) (j := j) (z := h ((G (s L))^[j] u)) ?_ ?_ ?_ j ?_
  · rw [zero_add, n1, Nat.zero_mod]; exact fun h => hne h.symm
  · rw [iterate_zero, image_id, zero_add, e1]; exact mem_image_of_mem h (by rw [mem_ofPred_eq, s1]; exact hj)
  · rw [hit, zero_add, e1]; exact mem_image_of_mem _ (mem_image_of_mem h (by rw [mem_ofPred_eq, s1]; exact hu1))
  · rw [hit, zero_add, e2]; exact mem_image_of_mem _ (mem_image_of_mem h hu)

theorem neg_ne (hθ : θ < 1) (L : ℕ) : -(G (s L) 0) ∉ Cyc s a L := by
  rintro ⟨j, u, hu, e⟩
  obtain ⟨O, D, h, o1, o2, C⟩ := H.cnj hθ L
  obtain ⟨t, t', ρ, v, T⟩ := H.lvm L
  have e1 := H.push hθ o1 o2 C 1
  have s1 : sca a L 1 = a L := by simp [sca]
  have h0 := (H.cls L).1
  obtain ⟨n1, n2⟩ := H.neg L
  have hv : h (G (s L) 0) = y L := by rw [C.dyn _ (o2 h0), C.zero]; change (0 : ℂ) ^ 2 + (y L : ℂ) = _; ring
  have h2 : h (-(G (s L) 0)) = -(y L : ℂ) := by
    have h3 : f (y L : ℂ) (h (-(G (s L) 0))) = f (y L : ℂ) (h (G (s L) 0)) := by rw [← C.dyn _ (o2 n1), n2, C.dyn _ (o2 (Kf_maps h0))]
    have h4 : h (-(G (s L) 0)) ^ 2 = (y L : ℂ) ^ 2 := by rw [← hv]; exact add_right_cancel h3
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · have h6 := C.inj (C.sub (o2 n1)) (C.sub (o2 (Kf_maps h0))) (h5.trans hv.symm)
      have h7 : G (s L) 0 = 0 := by linear_combination (-1 / 2 : ℂ) * h6
      rw [h7, C.zero] at hv
      rw [h5, ← hv, neg_zero]
    · exact h5
  refine neg_out T 0 j ?_
  rw [← h2, e, push_iter C.dyn j fun i _ => o2 (kf_iter (H.sub₁ hu) i), zero_add, e1]
  exact mem_image_of_mem _ (mem_image_of_mem h (by rw [mem_ofPred_eq, s1]; exact hu))

/-- the cycle is compact and full -/
theorem cyc_full (hθ : θ < 1) (L : ℕ) : IsCompact (Cyc s a L) ∧ IsPreconnected (Cyc s a L)ᶜ := by
  obtain ⟨O, D, h, o1, o2, C⟩ := H.cnj hθ L
  obtain ⟨t, t', ρ, v, T⟩ := H.lvm L
  have hQ := ql_G hθ (H.box L)
  have h0 := (H.cls L).1
  have e1 := H.push hθ o1 o2 C 1
  have s1 : sca a L 1 = a L := by simp [sca]
  obtain ⟨c1, c2⟩ := lit_ful T 0
  have hKO : Kf (G (s L)) (src (s L)) ⊆ D := o2.trans C.sub
  -- the image of the cycle
  have him : h '' Cyc s a L = PBw.Lit (y L) ((𝕋).lvlPeriod (fun k => ι (L + k)) (0 + 1)) := by
    obtain ⟨w', K', -, X⟩ := pet T 0
    ext w; constructor
    · rintro ⟨_, ⟨j, u, hu, rfl⟩, rfl⟩
      have hp := T.pos (0 + 1)
      refine mem_iUnion₂.2 ⟨j % _, Finset.mem_range.2 (Nat.mod_lt _ hp), ?_⟩
      rw [lit_mod X, push_iter C.dyn j fun i _ => o2 (kf_iter (H.sub₁ hu) i), zero_add, e1]
      exact mem_image_of_mem _ (mem_image_of_mem h (by rw [mem_ofPred_eq, s1]; exact hu))
    · intro hw
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hw
      rw [zero_add, e1] at hj
      obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hj
      rw [mem_ofPred_eq, s1] at hu
      exact ⟨_, ⟨j, u, hu, rfl⟩, push_iter C.dyn j fun i _ => o2 (kf_iter (H.sub₁ hu) i)⟩
  have hcD : Cyc s a L ⊆ D := (H.cyc_sub L).trans hKO
  have hemb := (emb C.isOpen C.cont C.inj).isEmbedding
  have himg : ∀ A ⊆ D, D.domRestrict h '' (((↑) : D → ℂ) ⁻¹' A) = h '' A := fun A hA => by
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hA]
  have hco : ∀ A ⊆ D, ((↑) : D → ℂ) '' (((↑) : D → ℂ) ⁻¹' A) = A := fun A hA => by rw [Subtype.image_preimage_coe, inter_eq_right.2 hA]
  have hcpt : IsCompact (Cyc s a L) := by
    have h1 : IsCompact (((↑) : D → ℂ) ⁻¹' Cyc s a L) := hemb.isCompact_iff.2 (by rw [himg _ hcD, him]; exact c1)
    rw [← hco _ hcD]; exact h1.image continuous_subtype_val
  refine ⟨hcpt, ?_⟩
  -- a small neighborhood
  obtain ⟨m, hm⟩ := stay_small hQ o1 o2
  set E := Stay (G (s L)) (src (s L)) (m + 1)
  have hED : E ⊆ D := (hm _ (Nat.le_succ m)).trans C.sub
  obtain ⟨d1, d2, -⟩ := stay_dom hQ h0 (m + 1)
  have hE := stay_ql hQ h0 m
  have hEc : closure E ⊆ D := hE.2.2.trans ((hm _ le_rfl).trans C.sub)
  have h1 : IsPreconnected (h '' E \ PBw.Lit (y L) ((𝕋).lvlPeriod (fun k => ι (L + k)) (0 + 1))) :=
    conn_sub (img_op C.cont C.inj hED d1) (d2.image h (C.cont.mono hED)) ((hE.2.1.image_of_continuousOn (C.cont.mono hEc)).isBounded.subset (image_mono subset_closure)) c1
      (by rw [← him]; exact image_mono ((H.cyc_sub L).trans (kf_stay _))) c2
  have h2 : IsPreconnected (E \ Cyc s a L) := by
    have h3 : h '' (E \ Cyc s a L) = h '' E \ h '' Cyc s a L := by
      refine Subset.antisymm ?_ (subset_image_sdiff _ _ _)
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨mem_image_of_mem h hz.1, fun ⟨w, hw, e⟩ => hz.2 (C.inj (hcD hw) (hED hz.1) e ▸ hw)⟩
    rw [← him, ← h3, ← himg _ (sdiff_subset.trans hED)] at h1
    have h4 := hemb.isInducing.isPreconnected_image.1 h1
    rw [← hco _ (sdiff_subset.trans hED)]; exact h4.image _ continuous_subtype_val.continuousOn
  have hKc : IsCompact (Kf (G (s L)) (src (s L))) := hQ.isCompact_Kf
  have h3 : IsPreconnected (Kf (G (s L)) (src (s L)))ᶜ := Sides.full_iff hKc (ql_full hQ h0 (G_diff (H.box L)))
  have hKE : Kf (G (s L)) (src (s L)) ⊆ E := kf_stay _
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ E, p ∉ Kf (G (s L)) (src (s L)) := by
    by_contra! hcon
    have e : Kf (G (s L)) (src (s L)) = E := hKE.antisymm hcon
    rcases isClopen_iff.1 (⟨hKc.isClosed, e ▸ d1⟩ : IsClopen (Kf (G (s L)) (src (s L)))) with h4 | h4
    · exact (h4 ▸ h0 : (0 : ℂ) ∈ (∅ : Set ℂ))
    · exact NormedSpace.unbounded_univ ℝ ℂ (h4 ▸ hKc.isBounded)
  have h5 : (Cyc s a L)ᶜ = (Kf (G (s L)) (src (s L)))ᶜ ∪ (E \ Cyc s a L) := by
    ext z; constructor
    · intro hz
      by_cases hzK : z ∈ Kf (G (s L)) (src (s L))
      exacts [.inr ⟨hKE hzK, hz⟩, .inl hzK]
    · rintro (hz | hz)
      exacts [fun h => hz (H.cyc_sub L h), hz.2]
  rw [h5]
  exact h3.union p p2 ⟨p1, fun h => p2 (H.cyc_sub L h)⟩ h2

theorem cyc_conn (hθ : θ < 1) (L n : ℕ) : IsPreconnected (Stay (G (s L)) (src (s L)) n \ Cyc s a L) := by
  obtain ⟨h1, h2, h3⟩ := stay_dom (ql_G hθ (H.box L)) (H.cls L).1 n
  obtain ⟨h4, h5⟩ := H.cyc_full hθ L
  exact conn_sub h1 h2 h3 h4 ((H.cyc_sub L).trans (kf_stay n)) h5

end Lw
end MLC.Ar

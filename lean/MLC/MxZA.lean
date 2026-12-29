module

public import MLC.MxY
public import MLC.MxZ

@[expose] public section

/-! # Bounded widths give quadratic-like restrictions in a satellite run

Step L4 of `notes-review/DL-mixed-short.md`: [DL, Theorem A] at the levels `N + 1` of a chain with the satellite levels `1, …, N + 2`.

* `rt_of`: the return data `Rt` of the little Julia set of level `N + 1`, with the bushes of level `N + 2`;
* `ring_of`: the ring at it has a height `≥ s(b, K)`, from `petal_height` by the filled cover `σ` of a bush;
* `ring_deep`: in the domain `{G < 2^(-k-1)}` the height is at least half of the height in `{G < 2^(-k)}`;
* `ql_sat`: **a quadratic-like restriction in `{G < 2^(-k)}` with a modulus that depends on `b`, `K`, `M₁`, `k` only**. -/

open Set Filter Topology Metric Complex Function
open scoped Real

noncomputable section
namespace MLC.Mx
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts MLC.HC MLC.Pt
open MLC.Delay (Om mem_Om isOpen_Om)
open MLC.Rg (Bsh lvl_facts bsh_disj bsh_sub)
open MLC.Tun (Kn)
open MLC.Nc (Chain)
open MLC.PBw (Lit)
open MLC.FinOrb (Gr Gr_nonneg Gr_f Gr_iter)

lemma om_of_gr {c z : ℂ} (h : Gr c z = 0) (s : ℝ) : z ∈ Om c s := by rw [mem_Om, h]; positivity

section
variable {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (C : Chain c (N + 2) n t t' ρ y)
include C

/-- **the return data of a level of a chain**, in the domain `{G < 2^(-k)}` -/
theorem rt_of (k : ℕ) : ∃ K₁, Rt c (n (N + 1)) (Om c k) (Lit c (n (N + 2))) (Bsh c (n (N + 1)) (n (N + 2)) 0) (Kn c (n (N + 1))) K₁ := by
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨-, -, hm, ⟨K₁, T⟩, -, hne, -⟩ := lvl_facts C'
  have hsub : ∀ i, Bsh c (n (N + 1)) (n (N + 2)) i ⊆ (f c)^[i % n (N + 1)] '' Kn c (n (N + 1)) := bsh_sub C (by omega)
  have cK : Cont (Kn c (n (N + 1))) := by have h := T.full_i (i := 0) hm; rw [iterate_zero, image_id] at h; exact ⟨T.cpt, T.conn, h, (bsh_c C 0).ntr.mono (by have := hsub 0; rwa [Nat.zero_mod, iterate_zero, image_id] at this)⟩
  have hBK : Bsh c (n (N + 1)) (n (N + 2)) 0 ⊆ Kn c (n (N + 1)) := by have := hsub 0; rwa [Nat.zero_mod, iterate_zero, image_id] at this
  have hL : Kn c (n (N + 1)) ⊆ Lit c (n (N + 1)) := fun z hz => mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hm, by simpa using hz⟩
  refine ⟨K₁, hm, isOpen_Om c k, Om_bdd c k, fun z hz => by rw [mem_Om, Gr_f] at hz; rw [mem_Om]; linarith [Gr_nonneg c z], lit_cpt C, fun z hz => lit_inv C 1 hz, bsh_lit C 0 (zero_mem C), lit_sdiff C 0, bsh_lit C 0, hBK, fun z hz => ⟨lit_inv C _ hz.1, fun h => hz.2 ?_⟩,
    cK, fun z hz => om_of_gr (lit_gr C' (hL hz)) _, T.zero, T.pre, T.cyc, T.inj, fun i h1 h2 h => ?_, disjoint_left.2 fun z h1 h2 => ?_⟩
  · obtain ⟨i, -, hi⟩ := (lit_iff C).1 hz.1
    have h1 := bsh_iter C i (n (N + 1)) ▸ mem_image_of_mem (f c)^[n (N + 1)] hi
    have h2 := (bsh_mem C h1).1 h
    exact (bsh_mem C hi).2 (by simpa using h2)
  · have h3 := (T.meet 0 i (by omega) h2 0 (by simpa using T.zero) h).1
    exact hne _ h3.symm
  · obtain ⟨i, -, hi⟩ := (lit_iff C).1 h2.1
    have h3 : 0 < i % n (N + 1) := by
      refine Nat.pos_of_ne_zero fun h0 => h2.2 ?_
      exact (bsh_mem C hi).2 (h0.trans (Nat.zero_mod _).symm)
    have h4 := (T.meet 0 _ h3 (Nat.mod_lt _ hm) z (by simpa using h1) (hsub i hi)).1
    refine cu_off C (by omega) 0 ?_
    rw [cu, ← h4]; exact h2.1

end

/-- **the ring at a little Julia set of a chain has a definite height** -/
theorem ring_of (b : ℕ) {K : ℝ} (K0 : 0 < K) (M₁ : ℝ) : ∃ s > 0, ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Chain c (N + 2) n t t' ρ y → Wb c n K (N + 2) → (∀ k ≤ N, n (k + 1) ≤ b * n k) →
    (∀ P h, AC (Bsh c (n 0) (n 1) 0) (Om c 0 \ Lit c (n 1)) P h → h ≤ M₁) → ∀ P H, AC (Kn c (n (N + 1))) (Om c 0 \ (Kn c (n (N + 1)) ∪ Lit c (n (N + 2)))) P H → s ≤ H := by
  obtain ⟨K', K'0, hB⟩ := exists_bush b K0 M₁
  obtain ⟨s, s0, hs⟩ := petal_height b K' K'0
  refine ⟨s, s0, fun c N n t t' ρ y C hW hb hM P H A => ?_⟩
  have C' : Chain c (N + 1) n t t' ρ y := pred' C (by omega)
  obtain ⟨hp, ⟨q, hq⟩, hm, ⟨K₁, T⟩, -⟩ := lvl_facts C'
  rw [Nat.add_sub_cancel] at hp hq
  have hq0 : q ≠ 0 := by rintro rfl; omega
  have : NeZero q := ⟨hq0⟩
  have hqb : q ≤ b := Nat.le_of_mul_le_mul_left (by rw [← hq, mul_comm]; exact hb N le_rfl) hp
  obtain ⟨X, σ, E, hX, PX, h, P', h₀, P₀, u, v, a, ι, e, W⟩ := hB c N n t t' ρ y C hW hb hM (n N) hp le_rfl q hq
  have F := W.fill
  -- the petal is the little Julia set at `0`
  have hk : kap (n N) (n N) (-1 : ZMod q) ≡ 0 [MOD n (N + 1)] := by have := kap_neg (p := n N) (q := q) (i := n N) le_rfl; rw [Nat.sub_self, add_zero] at this; rw [hq]; exact this
  have eQ : Qp c (n N) (n (N + 1)) (n N) (-1 : ZMod q) = Kn c (n (N + 1)) := by
    have := qp_eq C (by omega) hk; rwa [iterate_zero, image_id] at this
  set Q : ZMod q → Set ℂ := Qtr c (n N) (n (N + 1)) (n N) X σ with hQ
  set Y : ZMod q → Set ℂ := Ytr c (n N) (n (N + 1)) (n (N + 2)) (n N) X σ with hY
  -- a ring at the petal
  have hol := W.wd.bd.holes
  have hd : ∀ i, i ≠ (-1 : ZMod q) → Disjoint (Q (-1)) (Y i) := fun i hi => disjoint_left.2 fun x h1 h2 =>
    Bus.zero_mem W.wd i (by have := W.ptl.meet _ _ hi.symm ⟨h1, W.ptl.hole i h2⟩; rw [mem_singleton_iff] at this; exact this ▸ h2)
  classical
  obtain ⟨g, PH, -, AH⟩ := Pw.exists_annular_family isOpen_ball (isConnected_ball one_pos) isBounded_ball (K := fun i => if i = (-1 : ZMod q) then Q i else Y i)
    (fun i => by split_ifs; exacts [(W.ptl.cont i).cpt, hol.compact i]) (fun i => by split_ifs; exacts [(W.ptl.cont i).conn, hol.conn i])
    (fun i => by split_ifs; exacts [(W.ptl.cont i).full, hol.full i]) (fun i => by split_ifs; exacts [(W.ptl.cont i).ntr, hol.nontriv i])
    (fun i j hij => by
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hij
      · rw [h1]; exact hd j h2
      · rw [h2]; exact (hd i h1).symm
      · exact hol.disj i j hij)
    (fun i => by split_ifs; exacts [(W.ptl.sub i).trans W.wd.sub, hol.sub i]) (-1)
  rw [ite_eq_left rfl] at AH
  have eU : (⋃ i, if i = (-1 : ZMod q) then Q i else Y i) = Q (-1) ∪ ⋃ i ∈ {i | i ≠ (-1 : ZMod q)}, Y i := by
    ext x; simp only [mem_iUnion, mem_union, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h1
      · exact .inl (h1 ▸ hi)
      · exact .inr ⟨i, h1, hi⟩
    · rintro (h1 | ⟨i, h1, hi⟩)
      · exact ⟨-1, by rwa [ite_eq_left rfl]⟩
      · exact ⟨i, by rwa [ite_eq_right h1]⟩
  rw [eU] at AH
  refine (hs q X Y Q h P' h₀ P₀ u hX _ v a (-1) ι e hqb W.wd W.ptl (-1) PH g AH).trans ?_
  -- the map `σ`
  have hsub : Q (-1) ⊆ X := inter_subset_left
  obtain ⟨O, o1, o2, o3, o4⟩ := F.near
  refine push AH A isOpen_ball sdiff_subset F.holo F.imm ⟨O, o1, hsub.trans o2, o3, o4⟩ (by rw [← eQ]; exact W.img' (-1)) AH.h_pos le_rfl (fun z hz => ?_) (disjoint_sdiff_right.mono_left subset_union_left)
  obtain ⟨z1, z2⟩ := AH.maps hz
  have hL' : Kn c (n (N + 1)) ⊆ Lit c (n (N + 1)) := fun z hz => mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hm, by simpa using hz⟩
  have hX' : σ (PH z) ∈ Lit c (n (N + 1)) → PH z ∈ X := fun h1 => by rw [← F.pre]; exact ⟨z1, h1⟩
  refine ⟨F.maps z1, ?_⟩
  rintro (h1 | h1)
  · exact z2 (.inl ⟨hX' (hL' h1), by rw [mem_preimage, eQ]; exact h1⟩)
  · have h2 : σ (PH z) ∈ Lit c (n (N + 1)) := by
      obtain ⟨i, hi, h3⟩ := (lit_iff C).1 h1
      have h4 := bsh_sub C (by omega) i h3
      exact mem_iUnion₂.2 ⟨_, Finset.mem_range.2 (Nat.mod_lt _ hm), h4⟩
    have h3 : PH z ∈ ⋃ j, Y j := by rw [W.union]; exact ⟨hX' h2, h1⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h3
    by_cases h4 : i = -1
    · exact z2 (.inl (W.ptl.hole _ (h4 ▸ hi)))
    · exact z2 (.inr (mem_iUnion₂.2 ⟨i, h4, hi⟩))

/-- the ring at a little Julia set of a chain in the domain `{G < 2^(-k)}` -/
lemma ring_ex {c : ℂ} {N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} (C : Chain c (N + 2) n t t' ρ y) (k : ℕ) : ∃ P H, AC (Kn c (n (N + 1))) (Om c k \ (Kn c (n (N + 1)) ∪ Lit c (n (N + 2)))) P H := by
  obtain ⟨K₁, T⟩ := rt_of C k
  classical
  have dB : ∀ i j : Fin (n (N + 1)), i ≠ j → Disjoint (Bsh c (n (N + 1)) (n (N + 2)) i) (Bsh c (n (N + 1)) (n (N + 2)) j) := fun i j hij => bsh_disj C (by
    show (i : ℕ) % n (N + 1) ≠ j % n (N + 1)
    rw [Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]; exact fun h => hij (Fin.ext h))
  have hd : ∀ i : Fin (n (N + 1)), (i : ℕ) ≠ 0 → Disjoint (Kn c (n (N + 1))) (Bsh c (n (N + 1)) (n (N + 2)) i) := fun i hi => T.off.mono_right (subset_sdiff.2 ⟨bsh_lit C i, bsh_disj C (by
    show (i : ℕ) % n (N + 1) ≠ 0 % n (N + 1)
    rwa [Nat.mod_eq_of_lt i.2, Nat.zero_mod])⟩)
  obtain ⟨H, P, -, A⟩ := Pw.exists_annular_family T.opn ⟨⟨0, T.sub T.zK⟩, Om_conn (zero_gr C) k⟩ T.bdd (K := fun i : Fin (n (N + 1)) => if (i : ℕ) = 0 then Kn c (n (N + 1)) else Bsh c (n (N + 1)) (n (N + 2)) i)
    (fun i => by split_ifs; exacts [T.cK.cpt, (bsh_c C _).cpt]) (fun i => by split_ifs; exacts [T.cK.conn, (bsh_c C _).conn])
    (fun i => by split_ifs; exacts [T.cK.full, (bsh_c C _).full]) (fun i => by split_ifs; exacts [T.cK.ntr, (bsh_c C _).ntr])
    (fun i j hij => by
      split_ifs with h1 h2 h2
      · exact absurd (Fin.ext (h1.trans h2.symm)) hij
      · exact hd j h2
      · exact (hd i h1).symm
      · exact dB i j hij)
    (fun i => by split_ifs; exacts [T.sub, fun z hz => om_of_gr (lit_gr C (bsh_lit C _ hz)) _]) ⟨0, T.pos⟩
  rw [ite_eq_left rfl] at A
  have eU : (⋃ i : Fin (n (N + 1)), if (i : ℕ) = 0 then Kn c (n (N + 1)) else Bsh c (n (N + 1)) (n (N + 2)) i) = Kn c (n (N + 1)) ∪ Lit c (n (N + 2)) := by
    ext x; simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi
      · exact .inl hi
      · exact .inr (bsh_lit C _ hi)
    · rintro (h1 | h1)
      · exact ⟨⟨0, T.pos⟩, by rwa [ite_eq_left rfl]⟩
      · obtain ⟨i, hi, h2⟩ := (lit_iff C).1 h1
        by_cases h3 : i = 0
        · exact ⟨⟨0, T.pos⟩, by rw [ite_eq_left rfl]; exact T.BK (h3 ▸ h2)⟩
        · exact ⟨⟨i, hi⟩, by rw [ite_eq_right h3]; exact h2⟩
  rw [eU] at A
  exact ⟨P, H, A⟩

/-- **a deeper domain costs a factor `2`**: the lift by the return map ends in the deeper domain -/
theorem ring_deep {c : ℂ} {m k : ℕ} {L B K₀ K₁ : Set ℂ} (T : Rt c m (Om c k) L B K₀ K₁) {P P' : ℂ → ℂ} {H H' : ℝ} (A : AC K₀ (Om c k \ (K₀ ∪ L)) P H) (A' : AC K₀ (Om c (k + 1 : ℕ) \ (K₀ ∪ L)) P' H') : H / 2 ≤ H' := by
  obtain ⟨E, X, h1, h2⟩ := T.lift A
  have hH := A.h_pos
  have hm : MapsTo E (S (H / 2)) (Om c (k + 1 : ℕ) \ (K₀ ∪ L)) := fun z hz => by
    refine ⟨?_, (X.maps hz).2⟩
    have h3 : (2 * z).im = 2 * z.im := by simp
    have h4 := (A.maps (x := 2 * z) ⟨by rw [h3]; linarith [hz.1], by rw [h3]; linarith [hz.2]⟩).1
    rw [← h1 z hz, mem_Om, Gr_iter, Real.rpow_neg two_pos.le, Real.rpow_natCast] at h4
    rw [mem_Om, Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have h5 : (2 : ℝ) ≤ 2 ^ m := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) T.pos
    have h6 := mul_le_mul_of_nonneg_right h5 (Gr_nonneg c (E z))
    rw [pow_succ, mul_inv]; linarith
  have hd : Disjoint K₀ (Om c (k + 1 : ℕ) \ (K₀ ∪ L)) := disjoint_sdiff_right.mono_left subset_union_left
  obtain ⟨J, J1, J2⟩ := A'.lift_LM hd (half_pos hH) X.cont hm X.period X.low X.inj X.onto ⟨1, one_pos, h2.mono inter_subset_left⟩
  exact Pt.equi_le (half_pos hH) A'.h_pos (holo_lift A' h2 J1.cont J1.maps J2) J1.maps J1.period

/-- **bounded widths give a quadratic-like restriction** at the level `N + 1` of a chain with `N + 2` satellite levels, with range in `{G < 2^(-k)}` -/
theorem ql_sat (b : ℕ) {K : ℝ} (K0 : 0 < K) (M₁ : ℝ) (k : ℕ) : ∃ μ > 0, ∀ (c : ℂ) (N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y : ℕ → ℂ), Chain c (N + 2) n t t' ρ y → Wb c n K (N + 2) → (∀ k ≤ N, n (k + 1) ≤ b * n k) →
    (∀ P h, AC (Bsh c (n 0) (n 1) 0) (Om c 0 \ Lit c (n 1)) P h → h ≤ M₁) → QLIn c (n (N + 1)) μ (Om c k) := by
  obtain ⟨s, s0, hs⟩ := ring_of b K0 M₁
  obtain ⟨μ, m0, hμ⟩ := ql_of_ring (s / 2 ^ k) (by positivity)
  refine ⟨μ, m0, fun c N n t t' ρ y C hW hb hM => ?_⟩
  have low : ∀ j : ℕ, ∀ P H, AC (Kn c (n (N + 1))) (Om c j \ (Kn c (n (N + 1)) ∪ Lit c (n (N + 2)))) P H → s / 2 ^ j ≤ H := fun j => by
    induction j with
    | zero => intro P H A; rw [pow_zero, div_one]; exact hs c N n t t' ρ y C hW hb hM P H (by simpa using A)
    | succ j ih =>
      intro P H A
      obtain ⟨K₁, T⟩ := rt_of C j
      obtain ⟨P', H', A'⟩ := ring_ex C j
      refine le_trans ?_ (ring_deep T A' A)
      rw [pow_succ, ← div_div]; linarith [ih P' H' A']
  obtain ⟨K₁, T⟩ := rt_of C k
  obtain ⟨P, H, A⟩ := ring_ex C k
  exact hμ T A (low k P H A)

end MLC.Mx

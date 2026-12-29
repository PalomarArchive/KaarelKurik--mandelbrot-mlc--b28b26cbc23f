module

public import MLC.QbB

@[expose] public section

/-! # Levels of quadratic-like maps, III: limits of the levels

* `Cv.nr`, `Cv.ren`, `box_cv'`: converging maps and their normalized iterates;
* `kf_same`: two quadratic-like restrictions of one map have the same filled set, if one filled set is in the domain of the other;
* `hist_pr`: the levels `n k, n k - 1, …` of chains in a compact box have limits that are a history;
* `Hi.twice`, `Hi.ren_eq`: **the map of level 0 is the normalized iterate of the map of level `j`**, on a neighborhood of the filled set that does not depend on `j`;
* `stay_unif`: one depth for two histories with equal maps. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b N : ℕ}

/-! ## 1. Converging maps -/

section
variable {F : ℕ → ℂ → ℂ} {g g' : ℂ → ℂ} {W W₁ : Set ℂ}

lemma Cv.eqg (C : Cv F g W) (h : EqOn g g' W) : Cv F g' W :=
  ⟨C.op, C.hol.congr fun z hz => (h hz).symm, C.ev, fun w hw => by have := C.lim w hw; rwa [Ly.Jt, h hw] at this⟩

/-- uniformly near on a compact set, and holomorphic there -/
lemma Cv.nr (C : Cv F g W) {E : Set ℂ} (hE : IsCompact E) (hEW : E ⊆ W) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, ∀ z ∈ E, DifferentiableAt ℂ (F k) z ∧ ‖F k z - g z‖ ≤ ε := by
  have h1 := Metric.tendstoUniformlyOn_iff.1 (C.unif hE hEW) ε hε
  have h2 : ∀ᶠ k in atTop, ∀ z ∈ E, DifferentiableAt ℂ (F k) z := by
    by_contra hcon
    obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    push Not at hne
    choose z hz hzd using hne
    obtain ⟨w, hw, ψ, hψ, hl⟩ := hE.tendsto_subseq hz
    obtain ⟨k, hk⟩ := ((C.sub (hφ.comp hψ).tendsto_atTop).dfe hl (hEW hw)).exists
    exact hzd _ hk
  filter_upwards [h1, h2] with k k1 k2 z hz
  refine ⟨k2 z hz, ?_⟩
  have := k1 z hz
  rw [dist_comm, dist_eq_norm] at this; exact this.le

/-- **normalized iterates converge** -/
theorem Cv.ren (C : Cv F g W) {P : ℕ} (hP : 0 < P) (h0 : ∀ j < P, g^[j] 0 ∈ W) (ha : Ar.ar P g ≠ 0) (hW₁ : IsOpen W₁) (h : ∀ z ∈ W₁, ∀ j < P, g^[j] (z / Ar.ar P g) ∈ W) : Cv (fun k => Ar.ren P (F k)) (Ar.ren P g) W₁ := by
  have e : ∀ (f : ℂ → ℂ) (z : ℂ), Ar.ren P f z = Ar.ar P f * f^[P] (z / Ar.ar P f) := fun f z => by rw [Ar.ren, sc, inv_inv, div_eq_inv_mul]
  have hA := C.ar h0 hP
  -- along sequences
  have key : ∀ w ∈ W₁, ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 w, DifferentiableAt ℂ (Ar.ren P (F q.1)) q.2 := fun w hw => by
    rw [Filter.eventually_iff_seq_eventually]
    intro q hq
    have q1 : Tendsto (fun i => (q i).1) atTop atTop := tendsto_fst.comp hq
    have q2 : Tendsto (fun i => (q i).2) atTop (𝓝 w) := tendsto_snd.comp hq
    have h1 := ((C.sub q1).dit (q2.div (hA.comp q1) ha) P (h w hw)).2.1
    filter_upwards [h1] with i hi
    have e1 : Ar.ren P (F (q i).1) = fun z => Ar.ar P (F (q i).1) * (F (q i).1)^[P] (z / Ar.ar P (F (q i).1)) := funext (e _)
    rw [e1]
    exact (hi.comp (q i).2 (f := fun z => z / Ar.ar P (F (q i).1)) (by fun_prop)).const_mul _
  refine ⟨hW₁, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 := (C.dit (tendsto_const_nhds (x := w / Ar.ar P g)) P (h w hw)).1
    rw [show Ar.ren P g = fun z => Ar.ar P g * g^[P] (z / Ar.ar P g) from funext (e g)]
    exact ((h1.comp w (f := fun z => z / Ar.ar P g) (by fun_prop)).const_mul _).differentiableWithinAt
  · obtain ⟨p, hp, q, hq, h1⟩ := eventually_prod_iff.1 (key w hw)
    obtain ⟨ρ, h2, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem (show {x | q x} ∈ 𝓝 w from hq) (hW₁.mem_nhds hw))
    exact ⟨ρ, h2, fun z hz => (h3 hz).2, hp.mono fun k hk z hz => (h1 hk (h3 hz).1).differentiableWithinAt⟩
  · rw [Ly.Jt, tendsto_iff_seq_tendsto]
    intro q hq
    have q1 : Tendsto (fun i => (q i).1) atTop atTop := tendsto_fst.comp hq
    have q2 : Tendsto (fun i => (q i).2) atTop (𝓝 w) := tendsto_snd.comp hq
    have h1 := (hA.comp q1).mul ((C.sub q1).orb (q2.div (hA.comp q1) ha) P (h w hw))
    rw [e g w]
    exact h1.congr fun i => (e _ _).symm

end

/-- maps that agree with converging maps of a box on their sources -/
lemma box_cv' (hδ : 0 < δ) {S : ℕ → Co} {s : Co} (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {F : ℕ → ℂ → ℂ} (hF : ∀ k, EqOn (G (S k)) (F k) (src (S k))) : Cv F (G s) (src s) := by
  have C := box_cv hδ hS hs hl
  have hin : ∀ w ∈ src s, ∃ r > 0, ball w r ⊆ src s ∧ ∀ᶠ k in atTop, ball w r ⊆ src (S k) := fun w hw => by
    obtain ⟨r, h1, h2⟩ := nhds_basis_closedBall.mem_iff.1 (C.op.mem_nhds hw)
    exact ⟨r, h1, ball_subset_closedBall.trans h2, (box_cpt hδ hS hs hl _ h2 (isCompact_closedBall _ _)).1.mono fun k hk => ball_subset_closedBall.trans hk⟩
  refine ⟨C.op, C.hol, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨r, h1, h2, h3⟩ := hin w hw
    exact ⟨r, h1, h2, h3.mono fun k hk => ((G_diff (hS k)).mono hk).congr fun z hz => (hF k (hk hz)).symm⟩
  · obtain ⟨r, h1, -, h3⟩ := hin w hw
    refine (C.lim w hw).congr' ?_
    filter_upwards [h3.prod_mk (ball_mem_nhds w h1)] with q hq using hF _ (hq.1 hq.2)

/-! ## 2. Filled sets -/

/-- **two quadratic-like restrictions of one map have the same filled set**, if one filled set is in the domain of the other -/
theorem kf_same {g : ℂ → ℂ} {U V U' V' : Set ℂ} (h : QL g U V) (h' : QL g U' V') (h0 : 0 ∈ Kf g U') (hK : Kf g U' ⊆ U) : Kf g U = Kf g U' := by
  obtain ⟨n, hn⟩ := stay_small h' h.isOpen hK
  have h1 := stay_ql h' h0 n
  have h2 : Stay g U' (n + 1) ⊆ U := (stay_mono (Nat.le_succ n)).trans (hn n le_rfl)
  rw [← McM.mcm511 _ _ _ _ _ h h1 h2, ← McM.mcm511 _ _ _ _ _ h' h1 (show Stay g U' (n + 1) ⊆ U' from fun z hz => hz 0 (Nat.zero_le _))]

lemma stay_clos {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) (h0 : 0 ∈ Kf g U) (n : ℕ) : IsCompact (closure (Stay g U (n + 1))) ∧ closure (Stay g U (n + 1)) ⊆ Stay g U n := (stay_ql h h0 n).2

/-- maps with one germ agree on a domain -/
lemma germ_stay (hθ : θ < 1) {s s' : Co} (hs : s ∈ Box B δ θ) (hs' : s' ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) (he : ∀ᶠ z in 𝓝 0, G s z = G s' z) {n : ℕ} (hn : Stay (G s) (src s) n ⊆ src s') : EqOn (G s) (G s') (Stay (G s) (src s) n) := by
  obtain ⟨h1, h2, -⟩ := stay_dom (ql_G hθ hs) h0 n
  have h3 : Stay (G s) (src s) n ⊆ src s := fun z hz => hz 0 (Nat.zero_le _)
  exact (((G_diff hs).mono h3).analyticOnNhd h1).eqOn_of_preconnected_of_eventuallyEq (((G_diff hs').mono hn).analyticOnNhd h1) h2 (kf_stay n h0) he

/-- **one depth for a sequence of pairs with nested filled sets** -/
theorem stay_unif (hδ : 0 < δ) (hθ : θ < 1) {σ σ' : ℕ → Co} {y : ℕ → M} (hs : ∀ m, σ m ∈ Box B δ θ) (hs' : ∀ m, σ' m ∈ Box B δ θ) (hc : ∀ m, Cls (y m) (G (σ m)) (src (σ m))) (hb : ∀ m, Bty b (y m))
    (hK : ∀ m, Kf (G (σ m)) (src (σ m)) ⊆ Kf (G (σ' m)) (src (σ' m))) : ∃ n, ∀ m, Stay (G (σ m)) (src (σ m)) n ⊆ src (σ' m) := by
  by_contra! hcon
  choose m hm using hcon
  choose z hz hz' using fun k => not_subset.1 (hm k)
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hBc : IsCompact (Box B δ θ) := box_compact hδ hθ
  obtain ⟨⟨⟨⟨s₀, s₁⟩, y₀⟩, w⟩, hp, φ, hφ, hl⟩ := (((hBc.prod hBc).prod (isCompact_univ (X := M))).prod (isCompact_closedBall (0 : ℂ) B)).tendsto_subseq (x := fun k => (((σ (m k), σ' (m k)), y (m k)), z k))
    fun k => ⟨⟨⟨hs _, hs' _⟩, mem_univ _⟩, mem_closedBall_zero_iff.2 (src_bdd hθ (hs _) (hz k 0 (Nat.zero_le _)))⟩
  have l1 : Tendsto (fun k => σ (m (φ k))) atTop (𝓝 s₀) := (((continuous_fst.comp continuous_fst).comp continuous_fst).tendsto _).comp hl
  have l2 : Tendsto (fun k => σ' (m (φ k))) atTop (𝓝 s₁) := (((continuous_snd.comp continuous_fst).comp continuous_fst).tendsto _).comp hl
  have l3 : Tendsto (fun k => y (m (φ k))) atTop (𝓝 y₀) := ((continuous_snd.comp continuous_fst).tendsto _).comp hl
  have l4 : Tendsto (fun k => z (φ k)) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hl
  have hc₀ : Cls y₀ (G s₀) (src s₀) := limclass TnE.lyu413 hδ hθ (fun _ => hs _) hp.1.1.1 l1 l3 fun _ => hc _
  have hcp := (ql_G hθ hp.1.1.1).isCompact_Kf
  -- the point stays forever
  have hw : w ∈ Kf (G s₀) (src s₀) := fun j => orb_bwd hδ hθ (fun _ => hs _) hp.1.1.1 l1 l4 j (by
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop (j + 1)] with k hk i hi using hz _ i (hi.trans hk)) j le_rfl
  have hwf : w ∈ frontier (Kf (G s₀) (src s₀)) := by
    rw [frontier, kf_int (bty_lim (fun _ => hb _) l3) hc₀, sdiff_empty]; exact subset_closure hw
  obtain ⟨ψ, v, hψ, v1, v2⟩ := box_ql_lsc hδ hθ (fun k => hs (m (φ k))) hp.1.1.1 l1 l3 (fun _ => hc _) hwf
  have hw' : w ∈ src s₁ := kf_lim hδ hθ (fun k => hs' (m (φ (ψ k)))) hp.1.1.2 (l2.comp hψ.tendsto_atTop) v1 (.of_forall fun k => hK _ (v2 k)) 0
  obtain ⟨k, hk⟩ := (src_ev hδ (fun k => hs' (m (φ k))) hp.1.1.2 l2 l4 hw').exists
  exact hz' _ hk

/-! ## 3. Histories -/

section
variable {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P}

lemma Hi.shift (H : Hi b B δ θ N s a y ι) (m : ℕ) : Hi b B δ θ N (fun j => s (m + j)) (fun j => a (m + j)) (fun j => y (m + j)) fun j => ι (m + j) :=
  ⟨fun _ => H.box _, fun _ => H.cls _, fun _ => H.bty _, fun _ => H.per _, fun _ => H.ne _, fun _ => H.stay _, fun _ => H.link _⟩

lemma Lm.shift {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} {n : ℕ → ℕ} (Λ : Lm b B δ θ s a x l S d n) (m : ℕ) : Lm b B δ θ (fun j => s (m + j)) (fun j => a (m + j)) x l S d fun k => n k - m :=
  ⟨Λ.tw, (tendsto_sub_atTop_nat m).comp Λ.top, fun j => by simpa only [Nat.sub_sub] using Λ.lim (m + j), fun j => by simpa only [Nat.sub_sub] using Λ.lima (m + j)⟩

/-- **two periods of the level `j`** in one neighborhood of the filled set of level 0 -/
lemma Hi.twice (H : Hi b B δ θ N s a y ι) (j : ℕ) {z : ℂ} (hz : z ∈ Stay (G (s 0)) (src (s 0)) (2 * N + 2)) :
    (∀ i < prd ι 0 j, (G (s j))^[i] (z / scl a 0 j) ∈ Stay (G (s j)) (src (s j)) (prd ι 0 j)) ∧ (G (s j))^[prd ι 0 j] (z / scl a 0 j) = G (s 0) z / scl a 0 j := by
  obtain ⟨h1, h2⟩ := H.up 0 (n := 2 * N) le_rfl (z := z) (stay_mono (by omega) hz) j
  have h3 := (H.up 0 (n := 2 * N) le_rfl (z := G (s 0) z) (fun k hk => by rw [← iterate_succ_apply]; exact hz _ (by omega)) j).1
  rw [Nat.zero_add] at h1 h2 h3
  refine ⟨fun i hi k hk => ?_, h2⟩
  rw [← iterate_add_apply]
  rcases Nat.lt_or_ge (k + i) (prd ι 0 j) with h | h
  · exact h1 _ (by omega)
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    rw [he, Nat.add_comm, iterate_add_apply, h2]; exact h3 e (by omega)

/-- **the map of level 0 is the normalized iterate of the map of level `j`** -/
theorem Hi.ren_eq (H : Hi b B δ θ N s a y ι) (hδ : 0 < δ) (hθ : θ < 1) (j : ℕ) : ar (prd ι 0 j) (G (s j)) = scl a 0 j ∧ EqOn (ren (prd ι 0 j) (G (s j))) (G (s 0)) (Stay (G (s 0)) (src (s 0)) (2 * N + 2)) := by
  have hA := H.scl_ne 0 j
  have hP : 1 ≤ prd ι 0 j := (Nat.zero_le _).trans_lt (prd_lt ι 0 j)
  have h0 := (H.cls 0).1
  have h0j := (H.cls j).1
  have hnb : Stay (G (s 0)) (src (s 0)) (2 * N + 2) ∈ 𝓝 (0 : ℂ) := (stay_dom (H.ql hθ 0) h0 _).1.mem_nhds (kf_stay _ h0)
  -- two expansions at `0`
  have e1 : ar (prd ι 0 j) (G (s j)) = scl a 0 j := by
    have t1 : Tendsto (fun z : ℂ => z / scl a 0 j) (𝓝 0) (𝓝 0) := by simpa using (continuous_id.div_const (scl a 0 j)).tendsto (0 : ℂ)
    have h1 := ((iter_exp hδ hθ (H.box j) h0j hP).comp_tendsto t1).const_mul_left (scl a 0 j)
    have h2 : (fun z : ℂ => (z / scl a 0 j) ^ 3) =O[𝓝 0] fun z : ℂ => z ^ 3 := ((Asymptotics.isBigO_refl (fun z : ℂ => z ^ 3) (𝓝 0)).const_mul_left ((scl a 0 j)⁻¹ ^ 3)).congr_left fun z => by ring
    have h3 := (nrm_G hδ (H.box 0)).sub (h1.trans h2)
    have h4 : (fun z : ℂ => (ar (prd ι 0 j) (G (s j)) / scl a 0 j - 1) * z ^ 2) =O[𝓝 0] fun z : ℂ => z ^ 3 := by
      refine h3.congr' ?_ EventuallyEq.rfl
      filter_upwards [hnb] with z hz
      have k1 := (H.twice j hz).2
      have k2 := (H.twice j (mem_of_mem_nhds hnb)).2
      simp only [comp_apply]
      rw [zero_div] at k2
      rw [k1, k2]; field_simp; ring
    have h5 : (fun _ : ℂ => ar (prd ι 0 j) (G (s j)) / scl a 0 j - 1) =O[𝓝[≠] 0] fun z : ℂ => z := by
      obtain ⟨Q, hQ⟩ := h4.bound
      refine Asymptotics.IsBigO.of_bound Q ?_
      filter_upwards [nhdsWithin_le_nhds hQ, self_mem_nhdsWithin] with z hz hz0
      have hz1 : 0 < ‖z‖ := norm_pos_iff.2 hz0
      rw [norm_mul, norm_pow, norm_pow, pow_succ ‖z‖ 2, mul_comm (‖z‖ ^ 2), ← mul_assoc] at hz
      exact le_of_mul_le_mul_right hz (by positivity)
    have h6 : Tendsto (fun _ : ℂ => ar (prd ι 0 j) (G (s j)) / scl a 0 j - 1) (𝓝[≠] 0) (𝓝 0) := h5.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
    have h7 := tendsto_nhds_unique tendsto_const_nhds h6
    rwa [sub_eq_zero, div_eq_one_iff_eq hA] at h7
  refine ⟨e1, fun z hz => ?_⟩
  rw [ren, sc, inv_inv, e1, ← div_eq_inv_mul, (H.twice j hz).2, mul_div_cancel₀ _ hA]

end

/-- **the levels `n k, n k - 1, …` of chains have limits, which are a chain** -/
theorem hist_pr (hδ : 0 < δ) (hθ : θ < 1) {l : ℕ → ℕ → (𝕋).P} (hb : ∀ k j, (𝕋).period (l k j) ≤ b) {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M}
    (hP : ∀ k L, Pr b B δ θ (l k (L + 1)) (S k L) (S k (L + 1)) (d k L) (d k (L + 1)) (ar ((𝕋).period (l k (L + 1))) (G (S k L)))) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ (φ : ℕ → ℕ) (s : ℕ → Co) (y : ℕ → M) (i : ℕ → (𝕋).P), StrictMono φ ∧ (∀ m, Pr b B δ θ (i m) (s (m + 1)) (s m) (y (m + 1)) (y m) (ar ((𝕋).period (i m)) (G (s (m + 1))))) ∧
      ∀ m, Tendsto (fun k => S (φ k) (n (φ k) - m)) atTop (𝓝 (s m)) ∧ Tendsto (fun k => d (φ k) (n (φ k) - m)) atTop (𝓝 (y m)) ∧ ∀ᶠ k in atTop, l (φ k) (n (φ k) - m) = i m := by
  obtain ⟨φ, s, y, i, hφ, h⟩ := hist_lim hδ hθ hb (fun k L => (hP k L).b₀) (fun k L => (hP k L).c₀) (fun k L => (hP k L).dyn) hn
  refine ⟨φ, s, y, i, hφ, fun m => ?_, fun m => ⟨(h m).2.1, (h m).2.2.1, (h m).2.2.2.1⟩⟩
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hn.comp hφ.tendsto_atTop).eventually_ge_atTop (m + 1))
  have e : ∀ k, n (φ (k + k₀)) - (m + 1) + 1 = n (φ (k + k₀)) - m := fun k => by have : m + 1 ≤ n (φ (k + k₀)) := hk₀ _ (Nat.le_add_left _ _); omega
  obtain ⟨ψ, i', s₀, s₁, y₀, y₁, a', hψ, P, p1, l1, l2, l3, l4, -⟩ := pr_lim hδ hθ fun k => hP (φ (k + k₀)) (n (φ (k + k₀)) - (m + 1))
  simp only [e] at p1 l2 l4
  have t : Tendsto (fun k => ψ k + k₀) atTop atTop := (tendsto_add_atTop_nat k₀).comp hψ.tendsto_atTop
  obtain rfl := tendsto_nhds_unique l1 ((h (m + 1)).2.1.comp t)
  obtain rfl := tendsto_nhds_unique l2 ((h m).2.1.comp t)
  obtain rfl := tendsto_nhds_unique l3 ((h (m + 1)).2.2.1.comp t)
  obtain rfl := tendsto_nhds_unique l4 ((h m).2.2.1.comp t)
  obtain ⟨k, hk⟩ := (t.eventually (h m).2.2.2.1).exists
  obtain rfl : i' = i m := (p1 k).symm.trans hk
  rw [← P.ar]; exact P

end MLC.Ar

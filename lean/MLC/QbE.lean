module

public import MLC.QbD
public import MLC.MxTD

@[expose] public section

/-! # The horseshoe of bounded type, I: the towers of two-sided sequences

Let `ω : ℤ → P` be a two-sided sequence of letters of periods `≤ b`. A *tower* of `ω` (`Tow`) is a history whose level `m` has the class with the letters `ω (1 - m), ω (2 - m), …`; it is a limit of levels of polynomials.
* `exists_tow`: every sequence has a tower, in one compact box;
* `kf_cts`, `kf_thick`: filled sets are continuous on a box with classes of type `≤ b`, and have neighborhoods of a definite size;
* `tow_kf`: the filled set of level 0 of the tower depends continuously on the sequence;
* `tow_cv`: **the map of level 0 of the tower depends continuously on the sequence**, uniformly on a neighborhood of definite size;
* `tow_ren`: **the shift of the sequence is the renormalization of the map**;
* `tow_attr`: **the renormalizations of the maps of a compact box converge to the maps of the towers**, uniformly. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b N : ℕ}

/-! ## 1. Itineraries and sequences -/

/-- a two-sided sequence of letters of periods `≤ b` -/
def Bd (b : ℕ) (ω : ℤ → (𝕋).P) : Prop := ∀ j, (𝕋).period (ω j) ≤ b

lemma copy_closed (w : List (𝕋).P) : IsClosed ((𝕋).copy w) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have h : Continuous ((𝕋).comp w) := by
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact ((𝕋).cont i).comp ih
  exact (isCompact_range h).isClosed

lemma itin_lim {y : ℕ → M} {y₀ : M} {l : ℕ → ℕ → (𝕋).P} {l₀ : ℕ → (𝕋).P} (h : ∀ᶠ k in atTop, (𝕋).Itin (y k) (l k)) (hl : ∀ j, ∀ᶠ k in atTop, l k j = l₀ j) (hy : Tendsto y atTop (𝓝 y₀)) : (𝕋).Itin y₀ l₀ := fun n => by
  refine (copy_closed _).mem_of_tendsto hy ?_
  filter_upwards [h, (Finset.eventually_all (Finset.range n)).2 fun j _ => hl j] with k k1 k2
  have e : (𝕋).pre (l k) n = (𝕋).pre l₀ n := List.map_congr_left fun j hj => k2 j (Finset.mem_range.2 (List.mem_range.1 hj))
  rw [← e]; exact k1 n

/-- **sequences of sequences of finitely many letters have convergent subsequences** -/
lemma seq_cpt {ω : ℕ → ℤ → (𝕋).P} (hb : ∀ k j, (𝕋).period (ω k j) ≤ b) : ∃ (φ : ℕ → ℕ) (ω₀ : ℤ → (𝕋).P), StrictMono φ ∧ (∀ j, (𝕋).period (ω₀ j) ≤ b) ∧ ∀ j, ∀ᶠ k in atTop, ω (φ k) j = ω₀ j := by
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  obtain ⟨ω₀, -, φ, hφ, hl⟩ := (isCompact_univ (X := ℤ → {i : (𝕋).P // (𝕋).period i ≤ b})).tendsto_subseq (x := fun k j => ⟨ω k j, hb k j⟩) fun _ => mem_univ _
  refine ⟨φ, fun j => (ω₀ j).1, hφ, fun j => (ω₀ j).2, fun j => ?_⟩
  have h1 := (tendsto_pi_nhds.1 hl j).eventually (isOpen_discrete {ω₀ j} |>.mem_nhds rfl)
  exact h1.mono fun k hk => congrArg Subtype.val hk

/-! ## 2. Towers -/

/-- a tower of the two-sided sequence `ω` -/
structure Tow (b : ℕ) (B δ θ : ℝ) (ω : ℤ → (𝕋).P) (s : ℕ → Co) (y : ℕ → M) : Prop where
  pr : ∀ m : ℕ, Pr b B δ θ (ω (-m)) (s (m + 1)) (s m) (y (m + 1)) (y m) (ar ((𝕋).period (ω (-m))) (G (s (m + 1))))
  it : ∀ m : ℕ, (𝕋).Itin (y m) fun j => ω (1 - m + j)
  lm : ∃ x l S d n, Lm b B δ θ s (fun m => ar ((𝕋).period (ω (-m))) (G (s (m + 1)))) x l S d n

/-- **limits of the levels are towers**: if the letters around the levels `n k` converge to a two-sided sequence, then a subsequence of the levels has a limit that is the lowest map of a tower of this sequence -/
theorem tow_lim (hδ : 0 < δ) (hθ : θ < 1) {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} (T : ∀ k, Tw b B δ θ (x k) (l k) (S k) (d k)) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ω : ℤ → (𝕋).P} (hl : ∀ j : ℤ, ∀ᶠ k in atTop, l k (n k + j).toNat = ω j) :
    ∃ (φ : ℕ → ℕ) (s : ℕ → Co) (y : ℕ → M), StrictMono φ ∧ Tow b B δ θ ω s y ∧ Tendsto (fun k => S (φ k) (n (φ k))) atTop (𝓝 (s 0)) ∧ Tendsto (fun k => d (φ k) (n (φ k))) atTop (𝓝 (y 0)) := by
  obtain ⟨φ, s, y, i, hφ, P, L⟩ := hist_pr hδ hθ (l := l) (fun k j => (T k).bd j) (S := S) (d := d) (fun k L => by have := (T k).pr L; rwa [this.ar] at this) hn
  have ht := hφ.tendsto_atTop
  have hi : ∀ m : ℕ, i m = ω (-m) := fun m => by
    obtain ⟨k, k1, k2⟩ := ((L m).2.2.and (ht.eventually (hl (-m)))).exists
    rw [← k1, ← k2]; congr 1; omega
  obtain rfl : i = fun m : ℕ => ω (-m) := funext hi
  refine ⟨φ, s, y, hφ, ⟨P, fun m => ?_, _, _, _, _, _, lm_lim hδ (fun k => T (φ k)) (n := fun k => n (φ k)) (hn.comp ht) P (fun m => (L m).1) fun m => (L m).2.2⟩, by simpa using (L 0).1, by simpa using (L 0).2.1⟩
  refine itin_lim (l := fun k j => l (φ k) (n (φ k) - m + 1 + j)) (.of_forall fun k => by
    have := (T (φ k)).lv.itin (n (φ k) - m)
    refine (iff_of_eq ?_).1 this
    congr 1; funext j; congr 1; omega) (fun j => ?_) (L m).2.1
  filter_upwards [(hn.comp ht).eventually_ge_atTop m, ht.eventually (hl (1 - m + j))] with k hk k2
  rw [← k2]; congr 1; simp only [comp_apply] at hk; omega

/-- **every sequence has a tower** -/
theorem exists_tow (b : ℕ) : ∃ B δ θ : ℝ, 0 < δ ∧ θ < 1 ∧ ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y := by
  obtain ⟨B, δ, θ, hδ, hθ, hT⟩ := exists_lv b
  refine ⟨B, δ, θ, hδ, hθ, fun ω hω => ?_⟩
  choose x hx _ using fun k : ℕ => Mx.exists_feig (fun j : ℕ => ω (j - k)) fun j => hω _
  choose S d T using fun k => hT (x k) _ (hx k) fun j => hω _
  obtain ⟨φ, s, y, -, h, -⟩ := tow_lim hδ hθ T tendsto_id (ω := ω) fun j => by
    filter_upwards [eventually_ge_atTop (-j).toNat] with k hk
    congr 1; simp only [id]; omega
  exact ⟨s, y, h⟩

/-- the classes of a tower are determined -/
lemma Tow.cls_eq {ω : ℤ → (𝕋).P} {s : ℕ → Co} {y : ℕ → M} (T : Tow b B δ θ ω s y) (m : ℕ) {x : M} (h : (𝕋).Itin x fun j => ω (1 - m + j)) : x = y m := itin_eq (T.it m) h

/-! ## 3. Filled sets -/

/-- **filled sets have neighborhoods of a definite size** in the preimages of the source -/
theorem kf_thick (hδ : 0 < δ) (hθ : θ < 1) (r : ℕ) : ∃ ρ > 0, ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → cthickening ρ (Kf (G s) (src s)) ⊆ Stay (G s) (src s) r := by
  by_contra! hcon
  choose s hs y hc hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  choose z hz hz' using fun k => not_subset.1 (hne k)
  have hcp : ∀ k, IsCompact (Kf (G (s k)) (src (s k))) := fun k => (ql_G hθ (hs k)).isCompact_Kf
  have h1 : ∀ k, ∃ w ∈ Kf (G (s k)) (src (s k)), dist (z k) w ≤ 1 / ((k : ℝ) + 1) := fun k => by
    have := hz k
    rw [(hcp k).cthickening_eq_biUnion_closedBall (by positivity)] at this
    simpa only [mem_iUnion, mem_closedBall, exists_prop] using this
  choose w hw hzw using h1
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨⟨s₀, y₀⟩, w₀⟩, hp, φ, hφ, hl⟩ := (((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).prod (isCompact_closedBall (0 : ℂ) B)).tendsto_subseq (x := fun k => ((s k, y k), w k))
    fun k => ⟨⟨hs _, mem_univ _⟩, mem_closedBall_zero_iff.2 (src_bdd hθ (hs _) (hw k 0))⟩
  have l1 : Tendsto (fun k => s (φ k)) atTop (𝓝 s₀) := ((continuous_fst.comp continuous_fst).tendsto _).comp hl
  have l2 : Tendsto (fun k => y (φ k)) atTop (𝓝 y₀) := ((continuous_snd.comp continuous_fst).tendsto _).comp hl
  have l3 : Tendsto (fun k => w (φ k)) atTop (𝓝 w₀) := (continuous_snd.tendsto _).comp hl
  have l4 : Tendsto (fun k => z (φ k)) atTop (𝓝 w₀) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => (dist_triangle _ (w (φ k)) _).trans (add_le_add (hzw _) le_rfl)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.1 l3)
  have hc₀ : Cls y₀ (G s₀) (src s₀) := limclass TnE.lyu413 hδ hθ (fun _ => hs _) hp.1.1 l1 l2 fun _ => hc _
  have hw₀ : w₀ ∈ Kf (G s₀) (src s₀) := kf_lim hδ hθ (fun k => hs (φ k)) hp.1.1 l1 l3 (.of_forall fun k => hw _)
  obtain ⟨O, o1, o2, o3⟩ := sub_stay hδ hθ (fun k => hs (φ k)) hp.1.1 l1 hc₀.1 r
  obtain ⟨k, k1, k2⟩ := (o3.and (l4.eventually (o1.mem_nhds (o2 hw₀)))).exists
  exact hz' _ (k1 k2)

/-- **filled sets are continuous** at the classes of type `≤ b` -/
theorem kf_cts (hδ : 0 < δ) (hθ : θ < 1) {S : ℕ → Co} {s : Co} {y : ℕ → M} (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (hc : ∀ k, Cls (y k) (G (S k)) (src (S k))) (hb : ∀ k, Bty b (y k)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, Kf (G s) (src s) ⊆ thickening ρ (Kf (G (S k)) (src (S k))) ∧ Kf (G (S k)) (src (S k)) ⊆ thickening ρ (Kf (G s) (src s)) := by
  have hcp := (ql_G hθ hs).isCompact_Kf
  refine Filter.Eventually.and ?_ ?_
  · by_contra hcon
    obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    choose w hw hw' using fun k => not_subset.1 (hne k)
    have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
    obtain ⟨⟨w₀, y₀⟩, hp, ψ, hψ, hl'⟩ := (hcp.prod (isCompact_univ (X := M))).tendsto_subseq (x := fun k => (w k, y (φ k))) fun k => ⟨hw k, mem_univ _⟩
    have l1 : Tendsto (fun k => w (ψ k)) atTop (𝓝 w₀) := (continuous_fst.tendsto _).comp hl'
    have l2 : Tendsto (fun k => y (φ (ψ k))) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hl'
    have l3 : Tendsto (fun k => S (φ (ψ k))) atTop (𝓝 s) := hl.comp (hφ.comp hψ).tendsto_atTop
    have hc₀ : Cls y₀ (G s) (src s) := limclass TnE.lyu413 hδ hθ (fun _ => hS _) hs l3 l2 fun _ => hc _
    have hwf : w₀ ∈ frontier (Kf (G s) (src s)) := by
      rw [frontier, kf_int (bty_lim (fun _ => hb _) l2) hc₀, sdiff_empty]; exact subset_closure hp.1
    obtain ⟨χ, v, hχ, v1, v2⟩ := box_ql_lsc hδ hθ (fun k => hS (φ (ψ k))) hs l3 l2 (fun _ => hc _) hwf
    have h1 := (l1.comp hχ.tendsto_atTop).dist v1
    rw [dist_self] at h1
    obtain ⟨k, hk⟩ := (h1.eventually_lt_const hρ).exists
    exact hw' _ (mem_thickening_iff.2 ⟨_, v2 k, hk⟩)
  · obtain ⟨n, hn⟩ := stay_sub hδ hθ hS hs hl (O := thickening ρ (Kf (G s) (src s))) isOpen_thickening (self_subset_thickening hρ _)
    exact hn.mono fun k hk => (kf_stay n).trans hk

/-! ## 4. Continuity -/

/-- the constants of the towers -/
structure Tc (b : ℕ) (B δ θ : ℝ) (N : ℕ) (ρ : ℝ) : Prop where
  hδ : 0 < δ
  hθ : θ < 1
  hi : ∀ (s : ℕ → Co) (a : ℕ → ℂ) (y : ℕ → M) (ι : ℕ → (𝕋).P), (∀ m, Pr b B δ θ (ι m) (s (m + 1)) (s m) (y (m + 1)) (y m) (a m)) → Hi b B δ θ N s a y ι
  hρ : 0 < ρ
  th : ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → cthickening (2 * ρ + ρ) (Kf (G s) (src s)) ⊆ Stay (G s) (src s) (2 * N + 2 + 1)

section
variable {ρ : ℝ} {ω : ℕ → ℤ → (𝕋).P} {ω₀ : ℤ → (𝕋).P} {s : ℕ → ℕ → Co} {y : ℕ → ℕ → M} {s₀ : ℕ → Co} {y₀ : ℕ → M}

/-- what `tow_cv` says about one map -/
def Nh (ρ ε : ℝ) (s₀ s : Co) : Prop :=
  Kf (G s) (src s) ⊆ thickening ρ (Kf (G s₀) (src s₀)) ∧ cthickening (2 * ρ) (Kf (G s₀) (src s₀)) ⊆ src s ∧ ∀ z ∈ cthickening (2 * ρ) (Kf (G s₀) (src s₀)), ‖G s z - G s₀ z‖ ≤ ε

/-- **a subsequence of the towers converges to a history of the limit sequence** -/
lemma tow_sub (K : Tc b B δ θ N ρ) (T : ∀ k, Tow b B δ θ (ω k) (s k) (y k)) (T₀ : Tow b B δ θ ω₀ s₀ y₀) (hω : ∀ j, ∀ᶠ k in atTop, ω k j = ω₀ j) : ∃ (φ : ℕ → ℕ) (σ : ℕ → Co) (a : ℕ → ℂ), StrictMono φ ∧ (∀ m, Tendsto (fun k => s (φ k) m) atTop (𝓝 (σ m))) ∧
    ∀ m : ℕ, Pr b B δ θ (ω₀ (-m)) (σ (m + 1)) (σ m) (y₀ (m + 1)) (y₀ m) (a m) := by
  have hδ := K.hδ
  have hθ := K.hθ
  obtain ⟨σ, -, φ, hφ, hl⟩ := (isCompact_univ_pi fun _ : ℕ => (show IsCompact (Box B δ θ) from box_compact hδ hθ)).tendsto_subseq (x := s) fun k m _ => ((T k).pr m).b₁
  have ht := hφ.tendsto_atTop
  have hl' : ∀ m, Tendsto (fun k => s (φ k) m) atTop (𝓝 (σ m)) := fun m => tendsto_pi_nhds.1 hl m
  have P : ∀ m : ℕ, ∃ a, Pr b B δ θ (ω₀ (-m)) (σ (m + 1)) (σ m) (y₀ (m + 1)) (y₀ m) a := fun m => by
    obtain ⟨ψ, i', s₀', s₁', y₀', y₁', a', hψ, P, p1, l1, l2, l3, l4, -⟩ := pr_lim hδ hθ fun k => (T (φ k)).pr m
    have t := hψ.tendsto_atTop
    obtain rfl := tendsto_nhds_unique l1 ((hl' (m + 1)).comp t)
    obtain rfl := tendsto_nhds_unique l2 ((hl' m).comp t)
    obtain ⟨k, hk⟩ := (t.eventually (ht.eventually (hω (-m)))).exists
    obtain rfl : i' = ω₀ (-m) := (p1 k).symm.trans hk
    obtain rfl := T₀.cls_eq (m + 1) (itin_lim (.of_forall fun k => (T (φ (ψ k))).it (m + 1)) (fun j => t.eventually (ht.eventually (hω _))) l3)
    obtain rfl := T₀.cls_eq m (itin_lim (.of_forall fun k => (T (φ (ψ k))).it m) (fun j => t.eventually (ht.eventually (hω _))) l4)
    exact ⟨a', P⟩
  choose a P using P
  exact ⟨φ, σ, a, hφ, hl', P⟩

/-- **the filled set of a tower depends continuously on the sequence** -/
theorem tow_kf (K : Tc b B δ θ N ρ) (T : ∀ k, Tow b B δ θ (ω k) (s k) (y k)) (T₀ : Tow b B δ θ ω₀ s₀ y₀) (hω : ∀ j, ∀ᶠ k in atTop, ω k j = ω₀ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Kf (G (s₀ 0)) (src (s₀ 0)) ⊆ thickening ε (Kf (G (s k 0)) (src (s k 0))) ∧ Kf (G (s k 0)) (src (s k 0)) ⊆ thickening ε (Kf (G (s₀ 0)) (src (s₀ 0))) := by
  by_contra hcon
  obtain ⟨χ, hχ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨φ, σ, a, hφ, hl, P⟩ := tow_sub K (fun k => T (χ k)) T₀ fun j => hχ.tendsto_atTop.eventually (hω j)
  obtain ⟨x, l, S, d, n, Λ⟩ := T₀.lm
  obtain ⟨hK, -, -⟩ := hist_deep K.hδ K.hθ K.hδ K.hθ T₀.pr (K.hi _ _ _ _ T₀.pr) Λ P
  have ev := kf_cts K.hδ K.hθ (fun k => ((T (χ (φ k))).pr 0).b₁) (P 0).b₁ (hl 0) (fun k => ((T (χ (φ k))).pr 0).c₁) (fun k => ((T (χ (φ k))).pr 0).bty) hε
  rw [hK] at ev
  obtain ⟨k, hk⟩ := ev.exists
  exact hne (φ k) hk

lemma tow_cv₀ (K : Tc b B δ θ N ρ) (T : ∀ k, Tow b B δ θ (ω k) (s k) (y k)) (T₀ : Tow b B δ θ ω₀ s₀ y₀) (hω : ∀ j, ∀ᶠ k in atTop, ω k j = ω₀ j) {ε : ℝ} (hε : 0 < ε) : ∃ k, Nh ρ ε (s₀ 0) (s k 0) := by
  have hδ := K.hδ
  have hθ := K.hθ
  obtain ⟨φ, σ, a, hφ, hl', P⟩ := tow_sub K T T₀ hω
  have ht := hφ.tendsto_atTop
  obtain ⟨x, l, S, d, n, Λ⟩ := T₀.lm
  have H₀ := K.hi _ _ _ _ T₀.pr
  obtain ⟨hK, -, j, hD⟩ := hist_deep hδ hθ hδ hθ T₀.pr H₀ Λ P
  obtain ⟨C, -⟩ := hD (fun k => s (φ k) j) (fun k => G (s (φ k) j)) (fun k => ((T _).pr j).b₁) (hl' j) fun k => fun _ _ => rfl
  have hcp := (ql_G hθ (T₀.pr 0).b₁).isCompact_Kf
  have hE : cthickening (2 * ρ) (Kf (G (s₀ 0)) (src (s₀ 0))) ⊆ Stay (G (s₀ 0)) (src (s₀ 0)) (2 * N + 2) :=
    (cthickening_mono (by linarith [K.hρ]) _).trans ((K.th _ (T₀.pr 0).b₁ _ (T₀.pr 0).c₁).trans (stay_mono (Nat.le_succ _)))
  have ev1 := C.nr hcp.cthickening hE hε
  have ev2 := kf_cts hδ hθ (fun k => ((T (φ k)).pr 0).b₁) (P 0).b₁ (hl' 0) (fun k => ((T (φ k)).pr 0).c₁) (fun k => ((T (φ k)).pr 0).bty) K.hρ
  have ev3 := (Finset.eventually_all (Finset.range j)).2 fun m _ => ht.eventually (hω (-m))
  obtain ⟨k, k1, ⟨k2, k3⟩, k4⟩ := (ev1.and (ev2.and ev3)).exists
  rw [hK] at k2 k3
  have hsub : cthickening (2 * ρ) (Kf (G (s₀ 0)) (src (s₀ 0))) ⊆ Stay (G (s (φ k) 0)) (src (s (φ k) 0)) (2 * N + 2 + 1) :=
    (cthickening_subset_of_subset _ k2).trans ((cthickening_thickening_subset (by linarith [K.hρ]) _ _).trans (K.th _ ((T (φ k)).pr 0).b₁ _ ((T (φ k)).pr 0).c₁))
  refine ⟨φ k, k3, fun z hz => hsub hz 0 (Nat.zero_le _), fun z hz => ?_⟩
  have e : prd (fun m : ℕ => ω (φ k) (-m)) 0 j = prd (fun m : ℕ => ω₀ (-m)) 0 j := Finset.prod_congr rfl fun m hm => by simp only [Nat.zero_add]; rw [k4 m hm]
  have h1 := ((K.hi _ _ _ _ (T (φ k)).pr).ren_eq hδ hθ j).2 (stay_mono (Nat.le_succ _) (hsub hz))
  rw [e] at h1
  rw [← h1]; exact (k1 z hz).2

/-- **the map of a tower depends continuously on the sequence** -/
theorem tow_cv (K : Tc b B δ θ N ρ) (T : ∀ k, Tow b B δ θ (ω k) (s k) (y k)) (T₀ : Tow b B δ θ ω₀ s₀ y₀) (hω : ∀ j, ∀ᶠ k in atTop, ω k j = ω₀ j) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, Nh ρ ε (s₀ 0) (s k 0) := by
  by_contra hcon
  obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨k, hk⟩ := tow_cv₀ K (fun k => T (φ k)) T₀ (fun j => hφ.tendsto_atTop.eventually (hω j)) hε
  exact hne k hk

end

/-! ## 5. The shift -/

/-- **the shift of the sequence is the renormalization of the map** -/
theorem tow_ren {ρ : ℝ} (K : Tc b B δ θ N ρ) {ω : ℤ → (𝕋).P} {s s' : ℕ → Co} {y y' : ℕ → M} (T : Tow b B δ θ ω s y) (T' : Tow b B δ θ (fun j => ω (j + 1)) s' y') : ∀ w ∈ Kf (G (s' 0)) (src (s' 0)), ∀ᶠ z in 𝓝 w,
    (∀ i < (𝕋).period (ω 1), (G (s 0))^[i] (z / ar ((𝕋).period (ω 1)) (G (s 0))) ∈ src (s 0)) ∧ G (s' 0) z = ren ((𝕋).period (ω 1)) (G (s 0)) z := by
  have hδ := K.hδ
  have hθ := K.hθ
  have hy : ∀ m, y' (m + 1) = y m := fun m => T.cls_eq m (by
    have := T'.it (m + 1)
    refine (iff_of_eq ?_).1 this
    congr 1; funext j; congr 1; push_cast; ring)
  have P : ∀ m : ℕ, Pr b B δ θ (ω (-m)) (s' (m + 1 + 1)) (s' (m + 1)) (y (m + 1)) (y m) (ar ((𝕋).period (ω (-m))) (G (s' (m + 1 + 1)))) := fun m => by
    have h : Pr b B δ θ (ω (-((m + 1 : ℕ) : ℤ) + 1)) (s' (m + 1 + 1)) (s' (m + 1)) (y' (m + 1 + 1)) (y' (m + 1)) (ar ((𝕋).period (ω (-((m + 1 : ℕ) : ℤ) + 1))) (G (s' (m + 1 + 1)))) := T'.pr (m + 1)
    rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring] at h
    rwa [hy, hy] at h
  obtain ⟨x, l, S, d, n, Λ⟩ := T.lm
  obtain ⟨hK, ⟨O, o1, o2, o3⟩, -⟩ := hist_deep hδ hθ hδ hθ T.pr (K.hi _ _ _ _ T.pr) Λ (σ' := fun m => s' (m + 1)) P
  simp only [Nat.zero_add] at hK o3
  have P₀ := T'.pr 0
  simp only [Nat.cast_zero, neg_zero, zero_add] at P₀
  set q := (𝕋).period (ω 1) with hq
  have hs := (T.pr 0).b₁
  have h0 := (T.pr 0).c₁.1
  have h0' : 0 ∈ Kf (G (s' 1)) (src (s' 1)) := P₀.c₀.1
  have ho := isOpen_unif (unif_src hs)
  have ho' := isOpen_unif (unif_src P₀.b₀)
  -- the scaling factors agree
  have hit : ∀ w ∈ Kf (G (s 0)) (src (s 0)), ∀ i, (G (s' 1))^[i] w = (G (s 0))^[i] w := fun w hw i => iter_eqOn o3 i fun j _ => o2 (kf_iter hw j)
  have hA : ar q (G (s' 1)) = ar q (G (s 0)) := by
    rw [ar_prod P₀.b₀ h0', ar_prod hs h0]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hit 0 h0]
    exact (Filter.EventuallyEq.deriv_eq (by filter_upwards [o1.mem_nhds (o2 (kf_iter h0 (k + 1)))] with z hz using o3 hz)).symm
  intro w hw
  have hw1 := P₀.nest w hw
  have h1 : ∀ᶠ z in 𝓝 w, ∀ i ∈ Finset.range q, (G (s' 1))^[i] (z / ar q (G (s' 1))) ∈ O ∩ src (s 0) ∩ src (s' 1) := by
    refine (Finset.eventually_all _).2 fun i _ => ?_
    have c1 := (deriv_iter_on ho' (G_diff P₀.b₀) i fun k _ => hw1 k).continuousAt
    have c2 : ContinuousAt (fun z => (G (s' 1))^[i] (z / ar q (G (s' 1)))) w := ContinuousAt.comp (f := fun z => z / ar q (G (s' 1))) c1 (by fun_prop)
    refine c2.eventually (((o1.inter ho).inter ho').mem_nhds ⟨⟨?_, ?_⟩, hw1 i⟩)
    · have := kf_iter hw1 i; rw [hK] at this; exact o2 this
    · have := kf_iter hw1 i; rw [hK] at this; exact this 0
  filter_upwards [h1, (isOpen_unif (unif_src P₀.b₁)).mem_nhds (hw 0)] with z z1 z2
  have z1' : ∀ i < q, (G (s' 1))^[i] (z / ar q (G (s' 1))) ∈ O ∩ src (s 0) ∩ src (s' 1) := fun i hi => z1 i (Finset.mem_range.2 hi)
  have e1 : ∀ i ≤ q, (G (s 0))^[i] (z / ar q (G (s' 1))) = (G (s' 1))^[i] (z / ar q (G (s' 1))) := fun i hi => iter_eqOn o3.symm i fun j hj => (z1' j (hj.trans_le hi)).1.1
  rw [← hA]
  refine ⟨fun i hi => by rw [e1 i hi.le]; exact (z1' i hi).1.2, ?_⟩
  rw [P₀.link z z2 fun j hj => (z1' j hj).2, ren, sc, ← hA, inv_inv, ← div_eq_inv_mul, e1 q le_rfl]

/-! ## 6. Attraction -/

/-- the level `n` of `G g` is quadratic-like on a set `S`, with orbits in the source, with the class of the shifted letters, and with a filled set in the `ε`-neighborhood of `K` -/
def Lvl (g : Co) (l : ℕ → (𝕋).P) (n : ℕ) (ε : ℝ) (K : Set ℂ) : Prop :=
  ∃ (S V : Set ℂ) (d : M), QL (ren (lp l n) (G g)) S V ∧ Cls d (ren (lp l n) (G g)) S ∧ (𝕋).Itin d (fun j => l (n + 1 + j)) ∧ Kf (ren (lp l n) (G g)) S ⊆ thickening ε K ∧ ∀ z ∈ S, ∀ i < lp l n, (G g)^[i] ((ar (lp l n) (G g))⁻¹ * z) ∈ src g

/-- **the renormalizations of the maps of a compact box converge to the maps of the towers**, with their filled sets -/
theorem tow_attr {B₀ δ₀ θ₀ ρ : ℝ} (K : Tc b B₀ δ₀ θ₀ N ρ) (hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B₀ δ₀ θ₀ ω s y) (hδ : 0 < δ) (hθ : θ < 1) {ε : ℝ} (hε : 0 < ε) : ∃ n₁ : ℕ, ∀ g ∈ Box B δ θ, ∀ (x : M) (l : ℕ → (𝕋).P), Cls x (G g) (src g) →
    (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁, ar (lp l n) (G g) ≠ 0 ∧ ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → (∀ j : ℕ, ω (j - n) = l j) → ∀ s y, Tow b B₀ δ₀ θ₀ ω s y → Lvl g l n ε (Kf (G (s 0)) (src (s 0))) ∧ ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))),
      (∀ i < lp l n, (G g)^[i] ((ar (lp l n) (G g))⁻¹ * z) ∈ src g) ∧ ‖ren (lp l n) (G g) z - G (s 0) z‖ ≤ ε := by
  have hδ₀ := K.hδ
  have hθ₀ := K.hθ
  have hρ := K.hρ
  obtain ⟨B₁, δ₁, θ₁, n₀, hδ₁, hθ₁, hTg⟩ := exists_tg (B := B) b hδ hθ
  have hA : ∀ g ∈ Box B δ θ, ∀ (x : M) (l : ℕ → (𝕋).P), Cls x (G g) (src g) → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₀, ar (lp l n) (G g) ≠ 0 := fun g hg x l hc hl hb n hn => by
    obtain ⟨S, d, T⟩ := hTg g hg x l hc hl hb
    have := T.ne (n - n₀); rwa [show n₀ + (n - n₀) = n by omega] at this
  by_contra hcon
  have hcon' : ∀ k : ℕ, ∃ g ∈ Box B δ θ, ∃ (x : M) (l : ℕ → (𝕋).P), Cls x (G g) (src g) ∧ (𝕋).Itin x l ∧ (∀ k, (𝕋).period (l k) ≤ b) ∧ ∃ n ≥ k, ∃ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) ∧ (∀ j : ℕ, ω (j - n) = l j) ∧ ∃ s y, Tow b B₀ δ₀ θ₀ ω s y ∧
      ¬ (Lvl g l n ε (Kf (G (s 0)) (src (s 0))) ∧ ∀ z ∈ cthickening ρ (Kf (G (s 0)) (src (s 0))), (∀ i < lp l n, (G g)^[i] ((ar (lp l n) (G g))⁻¹ * z) ∈ src g) ∧ ‖ren (lp l n) (G g) z - G (s 0) z‖ ≤ ε) := fun k => by
    by_contra hk
    refine hcon ⟨max n₀ k, fun g hg x l hc hl hb n hn => ⟨hA g hg x l hc hl hb n ((le_max_left _ _).trans hn), fun ω h1 h2 s y T => ?_⟩⟩
    by_contra h3
    exact hk ⟨g, hg, x, l, hc, hl, hb, n, (le_max_right _ _).trans hn, ω, h1, h2, s, y, T, h3⟩
  choose g hg x l hc hl hb n hn ω hω hωl s y T hne using hcon'
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨φ₀, ω₀, hφ₀, hb₀, hω₀⟩ := seq_cpt hω
  obtain ⟨s₀, y₀, T₀⟩ := hex ω₀ hb₀
  choose S' d' T' using fun k => hTg (g k) (hg k) (x k) (l k) (hc k) (hl k) (hb k)
  obtain ⟨φ, σ, y', ι, hφ, P, L⟩ := hist_pr hδ₁ hθ₁ (l := fun k L => l (φ₀ k) (n₀ + L)) (fun k L => hb _ _) (S := fun k => S' (φ₀ k)) (d := fun k L => d' (φ₀ k) (n₀ + L)) (fun k L => (T' (φ₀ k)).pr L)
    (n := fun k => n (φ₀ k) - n₀) ((tendsto_sub_atTop_nat n₀).comp (hnt.comp hφ₀.tendsto_atTop))
  have hφt := hφ.tendsto_atTop
  have hnψ : Tendsto (fun k => n (φ₀ (φ k))) atTop atTop := hnt.comp (hφ₀.comp hφ).tendsto_atTop
  have hω' : ∀ j, ∀ᶠ k in atTop, ω (φ₀ (φ k)) j = ω₀ j := fun j => hφt.eventually (hω₀ j)
  have hwl : ∀ k (j : ℤ) (i : ℕ), (i : ℤ) - n k = j → l k i = ω k j := fun k j i h => by rw [← h]; exact (hωl k i).symm
  obtain rfl : ι = fun m : ℕ => ω₀ (-m) := funext fun m => by
    obtain ⟨k, k1, k2, k3⟩ := ((L m).2.2.and ((hω' (-m)).and (hnψ.eventually_ge_atTop (n₀ + m)))).exists
    rw [← k1, ← k2]; exact hwl _ _ _ (by omega)
  obtain rfl : y' = y₀ := funext fun m => T₀.cls_eq m (itin_lim (.of_forall fun k => (T' (φ₀ (φ k))).it (n₀ + (n (φ₀ (φ k)) - n₀ - m))) (fun j => by
    filter_upwards [hω' (1 - m + j), hnψ.eventually_ge_atTop (n₀ + m)] with k k1 k2
    rw [← k1]; exact hwl _ _ _ (by omega)) (L m).2.1)
  obtain ⟨x₁, l₁, S₁, d₁, n₁, Λ⟩ := T₀.lm
  obtain ⟨hK, -, j, hD⟩ := hist_deep hδ₀ hθ₀ hδ₁ hθ₁ T₀.pr (K.hi _ _ _ _ T₀.pr) Λ P
  obtain ⟨C, ev2⟩ := hD (fun k => S' (φ₀ (φ k)) (n (φ₀ (φ k)) - n₀ - j)) (fun k => ren (lp (l (φ₀ (φ k))) (n₀ + (n (φ₀ (φ k)) - n₀ - j))) (G (g (φ₀ (φ k))))) (fun k => ((T' _).pr _).b₀) (L j).1 fun k => (T' _).eq _
  have hcp := (ql_G hθ₀ (T₀.pr 0).b₁).isCompact_Kf
  have hE : cthickening (2 * ρ) (Kf (G (s₀ 0)) (src (s₀ 0))) ⊆ Stay (G (s₀ 0)) (src (s₀ 0)) (2 * N + 2 + 1) := (cthickening_mono (by linarith) _).trans (K.th _ (T₀.pr 0).b₁ _ (T₀.pr 0).c₁)
  have ev1 := C.nr hcp.cthickening (hE.trans (stay_mono (Nat.le_succ _))) (half_pos hε)
  have ev3 := (Finset.eventually_all (Finset.range j)).2 fun m _ => (hω' (-m))
  have ev4 := tow_cv K (fun k => T (φ₀ (φ k))) T₀ hω' (half_pos hε)
  have ev5 := kf_cts hδ₁ hθ₁ (fun k => ((T' (φ₀ (φ k))).pr (n (φ₀ (φ k)) - n₀)).b₀) (P 0).b₁ (L 0).1 (fun k => ((T' (φ₀ (φ k))).pr _).c₀) (fun k => ⟨_, (T' (φ₀ (φ k))).it _, fun i => hb _ _⟩) (half_pos hε)
  have ev6 := tow_kf K (fun k => T (φ₀ (φ k))) T₀ hω' (half_pos hε)
  obtain ⟨k, k1, k2, k3, ⟨k4, -, k4'⟩, k5, ⟨-, k6⟩, k7, -⟩ := (ev1.and (ev2.and (ev3.and (ev4.and ((hnψ.eventually_ge_atTop (n₀ + j)).and (ev5.and ev6)))))).exists
  clear ev1 ev2 ev3 ev4 ev5 ev6
  rw [hK] at k6
  set κ := φ₀ (φ k)
  refine hne κ ⟨?_, fun z hz => ?_⟩
  · -- the restriction to the source of the level
    have e0 : n₀ + (n κ - n₀) = n κ := by omega
    have Pn := (T' κ).pr (n κ - n₀)
    have heq := (T' κ).eq (n κ - n₀)
    have hor := (T' κ).orb (n κ - n₀)
    have hit := (T' κ).it (n₀ + (n κ - n₀))
    have hcl := Pn.c₀
    rw [e0] at heq hor hit hcl
    refine ⟨src (S' κ (n κ - n₀)), _, d' κ (n κ), (ql_G hθ₁ Pn.b₀).congr heq, hcl.transfer (Kf_congr heq).symm (isOpen_unif (unif_src Pn.b₀)) Kf_subset heq, ?_, ?_, fun z hz i hi => hor z hz i hi.le⟩
    · refine (iff_of_eq ?_).1 hit
      congr 1; funext i; congr 1; omega
    · rw [← Kf_congr heq]
      refine k6.trans ((thickening_subset_of_subset _ k7).trans ?_)
      have := thickening_thickening_subset (ε / 2) (ε / 2) (Kf (G (s κ 0)) (src (s κ 0)))
      rwa [add_halves] at this
  have hz' : z ∈ cthickening (2 * ρ) (Kf (G (s₀ 0)) (src (s₀ 0))) := by
    have h1 := cthickening_thickening_subset hρ.le ρ _ (cthickening_subset_of_subset ρ k4 hz)
    rwa [← two_mul] at h1
  have hp : lp (l κ) (n κ) = lp (l κ) (n₀ + (n κ - n₀ - j)) * prd (fun m : ℕ => ω₀ (-m)) 0 j := by
    rw [lp_prd (ι := fun m : ℕ => ω₀ (-m)) j (by omega) fun m hm => by rw [← k3 m (Finset.mem_range.2 hm)]; exact hwl _ _ _ (by omega), show n₀ + (n κ - n₀ - j) = n κ - j by omega]
  obtain ⟨hren, horb⟩ := (T' κ).lvl (hg κ) (hc κ).1 ((Nat.zero_le _).trans_lt (prd_lt _ 0 j)) hp (hA _ (hg κ) _ _ (hc κ) (hl κ) (hb κ) _ (by omega))
  refine ⟨horb _ (k2 _ (subset_closure (hE hz'))), ?_⟩
  have h1 := (k1 _ hz').2
  have h2 := k4' _ hz'
  rw [hren]
  rw [norm_sub_rev] at h2
  linarith [norm_sub_le_norm_sub_add_norm_sub (ren (prd (fun m : ℕ => ω₀ (-m)) 0 j) (ren (lp (l κ) (n₀ + (n κ - n₀ - j))) (G (g κ))) z) (G (s₀ 0) z) (G (s κ 0) z)]

end MLC.Ar

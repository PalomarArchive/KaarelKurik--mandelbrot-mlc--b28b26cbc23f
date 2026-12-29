module

public import MLC.ArZP

@[expose] public section

/-! # Near maps with the class of the tower

* `box_mono`, `Pr.up_box`, `Tw.up_box`: larger constants;
* `hi_of_pr`: a chain of pairs is an upward history;
* **`dn_eq`: a chain of near maps through all coarser levels, with the class of the tower at level 0, is the limit of the tower**, by `rig`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ}

lemma box_mono {B' δ' θ' : ℝ} (hB : B ≤ B') (hδ : δ' ≤ δ) (hθ : θ ≤ θ') : Box B δ θ ⊆ Box B' δ' θ' := fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
  ⟨fun n => ⟨(h1 n).1.trans hB, (h1 n).2.trans hB⟩, h2, hδ.trans h3, h4, h5, h6, fun t ht => by obtain ⟨u, k1, k2⟩ := h7 t ht; exact ⟨u, closedBall_subset_closedBall hθ k1, k2⟩, fun t ht => (h8 t ht).trans hB⟩

lemma Pr.up_box {B' δ' θ' : ℝ} (hB : B ≤ B') (hδ : δ' ≤ δ) (hθ : θ ≤ θ') {i : (𝕋).P} {s₀ s₁ : Co} {y₀ y₁ : M} {a : ℂ} (P : Pr b B δ θ i s₀ s₁ y₀ y₁ a) : Pr b B' δ' θ' i s₀ s₁ y₀ y₁ a :=
  { P with b₀ := box_mono hB hδ hθ P.b₀, b₁ := box_mono hB hδ hθ P.b₁ }

lemma Tw.up_box {B' δ' θ' : ℝ} (hB : B ≤ B') (hδ : δ' ≤ δ) (hθ : θ ≤ θ') {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d) : Tw b B' δ' θ' x l S d :=
  { T with lv := { T.lv with box := fun L => box_mono hB hδ hθ (T.lv.box L) } }

/-- a chain of pairs is an upward history, one depth for all chains -/
theorem hi_of_pr (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ N, ∀ (s : ℕ → Co) (a : ℕ → ℂ) (y : ℕ → M) (ι : ℕ → (𝕋).P), (∀ m, Pr b B δ θ (ι m) (s (m + 1)) (s m) (y (m + 1)) (y m) (a m)) → Hi b B δ θ N s a y ι := by
  obtain ⟨N, hN⟩ := pr_deep b B hδ hθ
  exact ⟨N, fun s a y ι H => ⟨fun m => (H m).b₁, fun m => (H m).c₁, fun m => (H m).bty, fun m => (H m).per, fun m => (H m).ne hθ, fun m => hN _ _ _ _ _ _ (H m),
    fun m z hz => (H m).link z (hz 0 (Nat.zero_le _)) fun j hj => hN _ _ _ _ _ _ (H m) z hz j (hj.le.trans (H m).per)⟩⟩

/-- the near maps with their classes, as a pair in the larger box -/
lemma Rn.pr' {r : ℕ} {ε B' δ' θ' : ℝ} {i : (𝕋).P} {σ σ' : Co} {y y' : M} {ρ ρ' : ℂ → ℂ} (H : Rn b B δ θ r ε i σ σ' y y' ρ ρ') (hθ : θ < 1) (C : Cn b B δ θ r ε B' δ' θ') {s s' : Co}
    (hs : s ∈ Box B' δ' θ') (hs' : s' ∈ Box B' δ' θ') (h1' : src s' ⊆ Stay (G σ') (src σ') r) (h2 : EqOn (G s) ρ (src s)) (h2' : EqOn (G s') ρ' (src s'))
    (h3 : Kf (G s) (src s) = Kf ρ (Stay (G σ) (src σ) r)) (h3' : Kf (G s') (src s') = Kf ρ' (Stay (G σ') (src σ') r)) (hc : Cls y ρ (Stay (G σ) (src σ) r)) (hc' : Cls y' ρ' (Stay (G σ') (src σ') r)) :
    Pr b B' δ' θ' i s s' y y' (ar ((𝕋).period i) ρ) := by
  obtain ⟨α, P⟩ := H.pr
  have ho : IsOpen (src s) := isOpen_unif (unif_src hs)
  have ho' : IsOpen (src s') := isOpen_unif (unif_src hs')
  have c : Cls y (G s) (src s) := hc.transfer h3 ho (by rw [← h3]; exact Kf_subset) h2.symm
  have c' : Cls y' (G s') (src s') := hc'.transfer h3' ho' (by rw [← h3']; exact Kf_subset) h2'.symm
  refine ⟨hs, hs', c, c', P.per, P.bty, P.dyn, ?_, fun z hz => ?_, fun z hz hj => ?_⟩
  · rw [ar_eq hs c.1 h2, ar_eq hs c.1 fun _ _ => rfl]
  · rw [h3]; exact H.nest hθ C (by rw [← h3']; exact hz)
  · rw [h2' hz, H.link (h1' hz), iter_eqOn h2 _ hj]

/-- **near maps with the class of the tower are the limit of the tower** -/
theorem dn_eq (hδ : 0 < δ) (hθ : θ < 1) {r : ℕ} {ε B' δ' θ' : ℝ} (C : Cn b B δ θ r ε B' δ' θ') {σ : ℕ → Co} {y : ℕ → M} {ι : ℕ → (𝕋).P} {ρ : ℕ → ℂ → ℂ}
    (H : ∀ m, Rn b B δ θ r ε (ι m) (σ (m + 1)) (σ m) (y (m + 1)) (y m) (ρ (m + 1)) (ρ m)) (h0 : Cls (y 0) (ρ 0) (Stay (G (σ 0)) (src (σ 0)) r)) {a : ℕ → ℂ} {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co}
    {d : ℕ → ℕ → M} {n : ℕ → ℕ} (Λ : Lm b B δ θ σ a x l S d n) (hy : ∀ m, Pr b B δ θ (ι m) (σ (m + 1)) (σ m) (y (m + 1)) (y m) (a m)) : EqOn (ρ 0) (G (σ 0)) (Stay (G (σ 0)) (src (σ 0)) r) := by
  have hc : ∀ m, Cls (y m) (ρ m) (Stay (G (σ m)) (src (σ m)) r) := fun m => by
    induction m with
    | zero => exact h0
    | succ m ih => rw [(hy m).dyn]; exact (H m).dyn hθ C ih
  have h1 : ∀ m, ∃ s' ∈ Box B' δ' θ', src s' ⊆ Stay (G (σ m)) (src (σ m)) r ∧ EqOn (G s') (ρ m) (src s') ∧ Kf (G s') (src s') = Kf (ρ m) (Stay (G (σ m)) (src (σ m)) r) := fun m => by
    obtain ⟨U, V, -, -, -, h2⟩ := C.ql _ (hy m).b₁ _ (hy m).c₁ _ (H m).nr' (H m).nrm'
    exact h2 (hc m).1
  choose s' e1 e2 e3 e4 using h1
  have h2 := fun m => (H m).pr' hθ C (e1 (m + 1)) (e1 m) (e2 _) (e3 _) (e3 _) (e4 _) (e4 _) (hc _) (hc _)
  -- one set of constants
  set β := max B B'
  set δ₁ := min δ δ'
  set θ₁ := max θ θ'
  have hδ₁ : 0 < δ₁ := lt_min hδ C.hδ'
  have hθ₁ : θ₁ < 1 := max_lt hθ C.hθ'
  obtain ⟨N, hN⟩ := hi_of_pr b β hδ₁ hθ₁
  have H₁ := hN σ a y ι fun m => (hy m).up_box (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)
  have H₂ := hN s' _ y ι fun m => (h2 m).up_box (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
  have Λ' : Lm b β δ₁ θ₁ σ a x l S d n := { Λ with tw := fun k => (Λ.tw k).up_box (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) }
  have h3 := rig hδ₁ hθ₁ H₁ Λ' H₂
  have h4 := stay_dom (ql_G hθ (hy 0).b₁) (hy 0).c₁.1 r
  have h5 : 0 ∈ Stay (G (σ 0)) (src (σ 0)) r := kf_stay r (hy 0).c₁.1
  have h6 : src (s' 0) ∈ 𝓝 (0 : ℂ) := (isOpen_unif (unif_src (e1 0))).mem_nhds (by have := (h2 0).c₁.1 0; exact this)
  have h7 : DifferentiableOn ℂ (G (σ 0)) (Stay (G (σ 0)) (src (σ 0)) r) := (G_diff (hy 0).b₁).mono fun z hz => hz 0 (Nat.zero_le _)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (((H 0).nr'.diff).analyticOnNhd h4.1) (h7.analyticOnNhd h4.1) h4.2.1 h5 ?_
  filter_upwards [h3, h6] with z k1 k2
  rw [k1, e3 0 k2]

end MLC.Ar

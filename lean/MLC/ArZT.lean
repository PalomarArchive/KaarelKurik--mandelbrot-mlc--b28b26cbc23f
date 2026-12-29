module

public import MLC.ArZS

@[expose] public section

/-! # Closeness at all levels from the class at the last level

* `Ld.trans_cls`: the class of a limit does not depend on the subsequence;
* `cls_far`: levels far from the last one have limits of the right class; `cls_dn`: so do levels at bounded distance from the last one, if the last one does;
* **`om_half`: if the limits at the last levels `n k` have the right class, then the maps of `c k` at all levels `≤ n k` are `η`-near those of `x`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u u' : ℕ → J} {L : ℕ → ℕ} {c : ℕ → ℂ} {σ σ' : Co} {y y' : M} {ι ι' : (𝕋).P} {ρ ρ' : ℂ → ℂ}

lemma Ld.trans_cls (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) (H : Ld B δ θ r ε l S d u L c σ y ι ρ) (H' : Ld B δ θ r ε l S d u L c σ' y' ι' ρ') (h : Cls y' ρ' (Stay (G σ') (src σ') r)) : Cls y ρ (Stay (G σ) (src σ) r) := by
  obtain rfl : σ' = σ := tendsto_nhds_unique H'.hS H.hS
  obtain rfl : y' = y := tendsto_nhds_unique H'.hd H.hd
  have e : EqOn ρ' ρ (Stay (G σ') (src σ') r) := fun z hz => H'.cv.uniq H.cv hz hz
  exact h.transfer (Kf_congr e).symm (stay_dom (ql_G K.hθ H.mem) H.cls.1 r).1 Kf_subset e

/-- a sequence of numbers tends to infinity or has a constant subsequence -/
lemma top_or_const (D : ℕ → ℕ) : Tendsto D atTop atTop ∨ ∃ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, D (φ k) = m := by
  by_cases h : Tendsto D atTop atTop
  · exact .inl h
  · right
    rw [Filter.tendsto_atTop] at h
    push Not at h
    obtain ⟨A, hA⟩ := h
    have h1 : ∃ᶠ k in atTop, ∃ m ∈ Finset.range A, D k = m := (not_eventually.1 hA).mono fun k hk => ⟨D k, Finset.mem_range.2 (by simpa using hk), rfl⟩
    have h2 : ∃ m ∈ Finset.range A, ∃ᶠ k in atTop, D k = m := by
      by_contra! h3
      have h4 : ∀ᶠ k in atTop, ∀ m ∈ Finset.range A, D k ≠ m := (Finset.eventually_all _).2 fun m hm => h3 m hm
      obtain ⟨k, ⟨m, k1, k2⟩, k3⟩ := (h1.and_eventually h4).exists
      exact k3 m k1 k2
    obtain ⟨m, -, hm⟩ := h2
    obtain ⟨φ, h5, h6⟩ := extraction_of_frequently_atTop hm
    exact ⟨m, φ, h5, h6⟩

/-- **levels far from the last one** -/
theorem cls_far (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) {n : ℕ → ℕ} (hc : ∀ k, c k ∈ On l S r ε x τ (u k) (n k)) (hD : Tendsto (fun k => n k - L k) atTop atTop) (H : Ld B δ θ r ε l S d u L c σ y ι ρ) : Cls y ρ (Stay (G σ) (src σ) r) := by
  obtain ⟨ν, hν, hQ⟩ := diag (Q := fun j ν => ∃ σ y ι ρ, Ld B δ θ r ε l S d (fun k => u (ν k)) (fun k => L (ν k) + j) (fun k => c (ν k)) σ y ι ρ)
    (fun j ν hν => by
      obtain ⟨ψ, σ, y, ι, ρ, h2, h3⟩ := lev_lim K (c := fun k => c (ν k)) (L := fun k => min (L (ν k) + j) (n (ν k))) (n := fun k => n (ν k)) (fun k => hc _) fun k => min_le_right _ _
      refine ⟨ψ, h2, σ, y, ι, ρ, h3.sub tendsto_id (.of_forall fun k => rfl) ?_ (.of_forall fun k => rfl)⟩
      filter_upwards [(hD.comp (hν.comp h2).tendsto_atTop).eventually_ge_atTop (j + 1)] with k hk
      have hk : j + 1 ≤ n (ν (ψ k)) - L (ν (ψ k)) := hk
      have h4 : L (ν (ψ k)) + j ≤ n (ν (ψ k)) := by omega
      exact (min_eq_left h4).symm)
    (fun j ν μ ⟨σ, y, ι, ρ, h2⟩ ⟨ψ, h3, h4⟩ => ⟨σ, y, ι, ρ, h2.sub h3 (h4.mono fun k hk => by rw [hk]) (h4.mono fun k hk => by rw [hk]) (h4.mono fun k hk => by rw [hk])⟩)
  choose σ₁ y₁ ι₁ ρ₁ H₁ using hQ
  have hνt := hν.tendsto_atTop
  have h1 := up_cls K.hθ K.cn (σ := σ₁) (y := y₁) (ι := fun j => ι₁ (j + 1)) (ρ := ρ₁) (fun j => ((H₁ j).pair K (H₁ (j + 1)) (.of_forall fun k => rfl) (by
    filter_upwards [(hD.comp hνt).eventually_ge_atTop (j + 1)] with k hk
    have hk : j + 1 ≤ n (ν k) - L (ν k) := hk
    exact om_mono (by omega) (hc _))).1) 0
  exact (H.sub hνt (.of_forall fun k => rfl) (.of_forall fun k => rfl) (.of_forall fun k => rfl)).trans_cls K (H₁ 0) h1

/-- **parameters in `On j n`, `n → ∞`, tend to the parameters of the towers** -/
theorem om_lim (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hc : ∀ k, c k ∈ On l S r ε x τ (u k) (n k)) : Tendsto (fun k => c k - x (u k)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ν hν => ?_
  obtain ⟨φ, σ, y, ι, ρ, hφ, H⟩ := lev_lim K (u := fun k => u (ν k)) (c := fun k => c (ν k)) (L := fun _ => 0) (fun k => hc _) fun k => Nat.zero_le _
  have hφt := hφ.tendsto_atTop
  have h1 := cls_far K (u := fun k => u (ν (φ k))) (c := fun k => c (ν (φ k))) (n := fun k => n (ν (φ k))) (L := fun _ => 0) (fun k => hc _) (hn.comp (hν.comp hφt)) H
  -- the coarsest level
  obtain ⟨N, hN⟩ := eventually_atTop.1 H.hl
  have hsh := tendsto_add_atTop_nat N
  obtain ⟨x₀, H₀, hx⟩ := bs_lim K.hδ K.hθ (fun k => by have := (K.tw (u (ν (φ (k + N))))).bs; rwa [hN _ (Nat.le_add_left _ _)] at this) (H.hS.comp hsh) (H.hd.comp hsh)
  have hx : Tendsto (fun k => ((x (u (ν (φ (k + N)))) : M) : ℂ)) atTop (𝓝 x₀) := (continuous_subtype_val.tendsto _).comp hx
  obtain ⟨c₀, h2, ψ, hψ, hl⟩ := (isCompact_closedBall (0 : ℂ) τ).tendsto_subseq (x := fun k => c (ν (φ (k + N))) - x (u (ν (φ (k + N))))) fun k => by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 (hc _).1).le
  have hψt := hψ.tendsto_atTop
  have h3 : Tendsto (fun k => c (ν (φ (ψ k + N)))) atTop (𝓝 (c₀ + x₀)) := (hl.add (hx.comp hψt)).congr fun k => by simp
  have h4 : c₀ + x₀ ∈ closedBall (x₀ : ℂ) τ := by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact mem_closedBall_zero_iff.1 h2
  obtain ⟨h5, h6⟩ := K.base _ _ _ _ H₀ _ h4
  have h7 : EqOn ρ (Ret ((𝕋).period ι) (c₀ + x₀)) (Stay (G σ) (src σ) r) := fun z hz => by
    have h8 := (H.cv.at tendsto_const_nhds hz).comp (hsh.comp hψt)
    refine tendsto_nhds_unique h8 ((ret_lim h5 h3 z).congr fun k => ?_)
    simp only [comp_apply]
    rw [lp_zero, hN _ (Nat.le_add_left _ _)]
  have h9 := h6 _ (h1.transfer (Kf_congr h7).symm (stay_dom (ql_G K.hθ H.mem) H.cls.1 r).1 Kf_subset h7)
  rw [← H₀.pt] at h9
  have h10 : c₀ = 0 := by simpa using h9
  exact ⟨fun k => φ (ψ k + N), h10 ▸ hl⟩

/-- **levels at bounded distance from the last one** -/
theorem cls_dn (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) (m : ℕ) : ∀ {u : ℕ → J} {n : ℕ → ℕ} {c : ℕ → ℂ} (_ : ∀ k, c k ∈ On l S r ε x τ (u k) (n k)) (_ : ∀ (φ : ℕ → ℕ) σ y ι ρ, StrictMono φ → Ld B δ θ r ε l S d (fun k => u (φ k)) (fun k => n (φ k)) (fun k => c (φ k)) σ y ι ρ → Cls y ρ (Stay (G σ) (src σ) r))
    {L : ℕ → ℕ} (_ : ∀ k, n k = L k + m) {σ : Co} {y : M} {ι : (𝕋).P} {ρ : ℂ → ℂ}, Ld B δ θ r ε l S d u L c σ y ι ρ → Cls y ρ (Stay (G σ) (src σ) r) := by
  induction m with
  | zero =>
    intro u n c _ ht L hL σ y ι ρ H
    exact ht id σ y ι ρ strictMono_id (H.sub tendsto_id (.of_forall fun k => rfl) (.of_forall fun k => hL _) (.of_forall fun k => rfl))
  | succ m ih =>
    intro u n c hc ht L hL σ y ι ρ H
    obtain ⟨φ, σ₁, y₁, ι₁, ρ₁, hφ, H₁⟩ := lev_lim K (L := fun k => L k + 1) hc fun k => by rw [hL]; omega
    have h1 := ih (n := fun k => n (φ k)) (c := fun k => c (φ k)) (fun k => hc _) (fun ψ σ y ι ρ hψ h => ht (φ ∘ ψ) σ y ι ρ (hφ.comp hψ) h) (L := fun k => L (φ k) + 1) (fun k => by rw [hL]; omega) H₁
    obtain ⟨h2, h3⟩ := (H.sub hφ.tendsto_atTop (u' := fun k => u (φ k)) (L' := fun k => L (φ k)) (c' := fun k => c (φ k)) (.of_forall fun k => rfl) (.of_forall fun k => rfl) (.of_forall fun k => rfl)).pair K H₁ (.of_forall fun k => rfl) (.of_forall fun k => om_mono (by rw [hL]; omega) (hc _))
    rw [h3.dyn]
    exact h2.dyn K.hθ K.cn h1

/-- **closeness at all levels** -/
theorem om_half (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hc : ∀ k, c k ∈ On l S r ε x τ (u k) (n k))
    (ht : ∀ (φ : ℕ → ℕ) σ y ι ρ, StrictMono φ → Ld B δ θ r ε l S d (fun k => u (φ k)) (fun k => n (φ k)) (fun k => c (φ k)) σ y ι ρ → Cls y ρ (Stay (G σ) (src σ) r)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, ∀ L ≤ n k, Nr r η (S (u k) L) (Ret (lp (l (u k)) L) (c k)) := by
  have T := K.tw
  by_contra hcon
  obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  push Not at hne
  choose L hL hLn using hne
  rcases top_or_const L with h | ⟨m, ψ, hψ, hm⟩
  · -- the levels tend to infinity
    have h0 : ∀ (ψ : ℕ → ℕ) σ y ι ρ, StrictMono ψ → Ld B δ θ r ε l S d (fun k => u (φ (ψ k))) (fun k => L (ψ k)) (fun k => c (φ (ψ k))) σ y ι ρ → Cls y ρ (Stay (G σ) (src σ) r) := fun ψ σ y ι ρ hψ H => by
      rcases top_or_const (fun k => n (φ (ψ k)) - L (ψ k)) with h1 | ⟨m, χ, hχ, hm⟩
      · exact cls_far K (u := fun k => u (φ (ψ k))) (c := fun k => c (φ (ψ k))) (n := fun k => n (φ (ψ k))) (fun k => hc _) h1 H
      · refine cls_dn K m (n := fun k => n (φ (ψ (χ k)))) (c := fun k => c (φ (ψ (χ k)))) (fun k => hc _) (fun κ σ y ι ρ hκ H' => ht (fun k => φ (ψ (χ (κ k)))) σ y ι ρ (hφ.comp (hψ.comp (hχ.comp hκ))) H') (u := fun k => u (φ (ψ (χ k)))) (L := fun k => L (ψ (χ k))) (fun k => ?_)
          (H.sub hχ.tendsto_atTop (.of_forall fun k => rfl) (.of_forall fun k => rfl) (.of_forall fun k => rfl))
        have h1 := hm k
        have h2 := hL (ψ (χ k))
        omega
    obtain ⟨k, hk⟩ := (om_unif K (u := fun k => u (φ k)) (c := fun k => c (φ k)) (n := fun k => n (φ k)) (fun k => hc _) hL h h0 hη).exists
    exact hLn k hk
  · -- one level
    have hnt : Tendsto (fun k => n (φ (ψ k))) atTop atTop := hn.comp (hφ.comp hψ).tendsto_atTop
    have hx := om_lim K (u := fun k => u (φ (ψ k))) (c := fun k => c (φ (ψ k))) hnt fun k => hc _
    obtain ⟨χ, x₀, ι, hχ, h1, h2, h3, h4⟩ := itin_cpt (x := fun k => x (u (φ (ψ k)))) (l := fun k => l (u (φ (ψ k)))) (fun k => (T _).it) fun k j => (T _).bd j
    obtain ⟨B₁, δ₁, θ₁, -, -, h5⟩ := exists_lv b
    obtain ⟨S₁, d₁, T₁⟩ := h5 x₀ ι h1 h2
    have h6 : Tendsto (fun k => ((x (u (φ (ψ (χ k)))) : M) : ℂ)) atTop (𝓝 x₀) := (continuous_subtype_val.tendsto _).comp h3
    have h7 : Tendsto (fun k => c (φ (ψ (χ k)))) atTop (𝓝 (x₀ : ℂ)) := by simpa using (hx.comp hχ.tendsto_atTop).add h6
    have h8 := ret_near (T₁.ne m) (isBounded_closedBall (x := (0 : ℂ)) (r := B)) (half_pos hη)
    obtain ⟨k, k1, k2, k3⟩ := ((h6.eventually h8).and ((h7.eventually h8).and (h4 (m + 1)))).exists
    refine hLn (ψ (χ k)) ?_
    rw [hm]
    refine ⟨(Ret_diff _ _).differentiableOn, fun z hz => ?_⟩
    have h9 : z ∈ closedBall (0 : ℂ) B := mem_closedBall_zero_iff.2 (src_bdd K.hθ ((T _).lv.box m) (hz 0 (Nat.zero_le _)))
    have h10 : G (S (u (φ (ψ (χ k)))) m) z = Ret (lp (l (u (φ (ψ (χ k))))) m) (x (u (φ (ψ (χ k))))) z := (T _).lv.eq m (hz 0 (Nat.zero_le _))
    have h11 := k1 z h9
    have h12 := k2 z h9
    rw [h10, lp_congr k3]
    rw [norm_sub_rev] at h11
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Ret (lp ι m) x₀ z) _).trans (by linarith [show ‖Ret (lp ι m) (c (φ (ψ (χ k)))) z - Ret (lp ι m) x₀ z‖ < η / 2 from h12, show ‖Ret (lp ι m) x₀ z - Ret (lp ι m) (x (u (φ (ψ (χ k))))) z‖ < η / 2 from h11])

end MLC.Ar

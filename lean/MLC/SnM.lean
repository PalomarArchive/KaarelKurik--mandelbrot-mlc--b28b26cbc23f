module

public import MLC.SnL

@[expose] public section

/-! # Escaping maps, X: chains, with uniform constants

`WU`: the constants of `exists_wi_uni`, for the indexed parameters `Tr`.

* `WU.setup`: the slice of a sequence of levels whose letters converge, for a subsequence;
* **`WU.deep`: the points of `Idx` in the copy that is `m` levels deeper than the level `n` are in `Nesc n`;**
* **`WU.chain`: a point of `Idx` near `x`, relative to the size of the copy of the level `n`, that is not in the closure of `Nesc n` is joined to a point of `Nesc (n - 1)` by a chain with at most `J` steps that avoids `Nesc n`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg MLC.Ly

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε ε₀ B' δ' θ' τ : ℝ}

/-- the constants of the slices -/
structure WU (b : ℕ) (B δ θ : ℝ) (r : ℕ) (ε₀ B' δ' θ' τ : ℝ) : Prop where
  hε₀ : 0 < ε₀
  hτ : 0 < τ
  ct : Ct b B δ θ r ε₀ B' δ' θ' τ (Tr.X : Tr b B δ θ → M) Tr.L Tr.Z Tr.D
  wi : ∀ (u : ℕ → Tr b B δ θ) {n : ℕ → ℕ}, Tendsto n atTop atTop → ∀ {y₀ : M}, Tendsto (fun k => (u k).d (n k)) atTop (𝓝 y₀) → ∀ {g : ℂ → ℂ} {K : Set ℂ},
    (∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → σ ∈ Box B δ θ → Tendsto (fun j => (u (κ j)).S (n (κ j))) atTop (𝓝 σ) → Kf (G σ) (src σ) = K ∧ G σ =ᶠ[𝓝 0] g) → ∀ {ρ₂ : ℝ}, 0 < ρ₂ →
    ∃ (ε : ℝ) (U Q T : Set ℂ) (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ), ε ≤ ε₀ ∧ closure U ⊆ thickening ρ₂ K ∧ Slice y₀ U Q h₀ ∧ Wi b B δ θ r ε B' δ' θ' τ Tr.X Tr.L Tr.Z Tr.D u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃

theorem exists_wu (b : ℕ) (B : ℝ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ (r : ℕ) (ε₀ B' δ' θ' τ : ℝ), WU b B δ θ r ε₀ B' δ' θ' τ := by
  obtain ⟨r, ε₀, B', δ', θ', τ, h1, h2, h3, h4⟩ := exists_wi_uni (b := b) (B := B) hδ hθ
  exact ⟨r, ε₀, B', δ', θ', τ, h1, h2, h3 (fun j => j.tw) ε₀ h1 le_rfl, h4 fun j => j.tw⟩

lemma nesc_eps {ε ε' : ℝ} (h : ε ≤ ε') (j : Tr b B δ θ) (L : ℕ) : Nesc r ε τ j L ⊆ Nesc r ε' τ j L := fun c hc => by
  refine ⟨⟨hc.1.1, fun L' hL' => ⟨(hc.1.2 L' hL').1, ?_⟩⟩, hc.2⟩
  obtain ⟨-, ε'', e1, e2⟩ := hc.1.2 L' hL'
  exact ⟨ε'', e1.trans_le h, e2⟩

/-- the disks around `x` are in the images of the coordinate disks -/
lemma crd_ball {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ} {U : Set ℂ} {Λ : M → Tan U → ℂ} {κ : ℝ} {ψ : ℂ → ℂ} {k : ℕ} (h : Crd Tr.X Tr.L Tr.Z Tr.D u n r ε τ Λ κ ψ k) {η : ℝ} (hη : 0 < η) (hηκ : η ≤ κ) {z : ℂ}
    (hz : ‖z - (u k).x‖ < η * ‖deriv ψ 0‖ / 4) : ∃ t ∈ ball (0 : ℂ) η, ψ t = z := by
  have hs : ball (0 : ℂ) η ⊆ ball 0 κ := ball_subset_ball hηκ
  have h1 := (Two.koebe_disk hη (h.1.mono hs) (h.2.1.mono hs)).1
  rw [h.2.2.2.1] at h1
  exact h1 (mem_ball_iff_norm.2 hz)

/-- **the slice of a sequence of levels whose letters converge** -/
theorem WU.setup {N : ℕ} {ρ : ℝ} (H : WU b B δ θ r ε₀ B' δ' θ' τ) (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) {ω : ℤ → (𝕋).P} (hω : Bd b ω) {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ} (h : Cvg ω u n) :
    ∃ (φ : ℕ → ℕ) (y₀ y₀' : M) (σ' σ : Co) (i : (𝕋).P) (a : ℂ) (ε : ℝ) (U Q T : Set ℂ) (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ), StrictMono φ ∧ (∀ k, 1 ≤ n (φ k)) ∧ ε ≤ ε₀ ∧ Slice y₀ U Q h₀ ∧
      Wi b B δ θ r ε B' δ' θ' τ Tr.X Tr.L Tr.Z Tr.D (fun k => u (φ k)) (fun k => n (φ k)) y₀ Q T h₀ e ρ₀ r₁ Λ r₃ ∧
      (∀ v, fderiv ℂ (Λ y₀) h₀ v ≠ 0 → ∀ N, IsOpen N → Kf (fn h₀) (cs (fn h₀) U Q) ⊆ N → N ⊆ U → ¬ Fo h₀ v N) ∧
      (∀ k, (u (φ k)).l (n (φ k)) = i) ∧ Tendsto (fun k => (u (φ k)).S (n (φ k) - 1)) atTop (𝓝 σ') ∧ Tendsto (fun k => (u (φ k)).S (n (φ k))) atTop (𝓝 σ) ∧ Pr b B δ θ i σ' σ y₀' y₀ a ∧ Bty b y₀' := by
  have hδ := K.hδ
  have hθ := K.hθ
  obtain ⟨s, y, T₀⟩ := tcv_tow K hT hω
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (h.top.eventually_ge_atTop 1)
  have hP : ∀ k, Pr b B δ θ ((u (k + k₀)).l (n (k + k₀))) ((u (k + k₀)).S (n (k + k₀) - 1)) ((u (k + k₀)).S (n (k + k₀))) ((u (k + k₀)).d (n (k + k₀) - 1)) ((u (k + k₀)).d (n (k + k₀))) _ := fun k => by
    have h1 := (u (k + k₀)).tw.pr (n (k + k₀) - 1)
    rwa [Nat.sub_add_cancel (hk₀ _ (by omega))] at h1
  obtain ⟨φ, i, σ', σ, y₀', y₀, a, hφ, P, p1, p2, p3, p4, p5, -⟩ := pr_lim hδ hθ hP
  have hφ' : StrictMono fun k => φ k + k₀ := fun a b hab => Nat.add_lt_add_right (hφ hab) _
  have ht := hφ'.tendsto_atTop
  have hc := cls_tow hδ hθ T₀ h
  have hy : y₀ = y 0 := tendsto_nhds_unique p5 (hc.comp ht)
  subst hy
  have Q₀ := ql_G hθ (T₀.pr 0).b₁
  have c₀ := (T₀.pr 0).c₁
  have hfr : (y 0 : ℂ) ∈ frontier M := itin_frontier (T₀.it 0)
  have hbx := (T₀.pr 0).b₁
  obtain ⟨N₀, n1, n2, n3⟩ := no_fo hfr Q₀ (nrm_G hδ hbx) c₀
  have hKc : IsCompact (Kf (G (s 0)) (src (s 0))) := Q₀.isCompact_Kf
  obtain ⟨ρ₂, hρ₂, hsub⟩ := hKc.exists_thickening_subset_open (n1.inter Q₀.isOpen) (subset_inter n2 Kf_subset)
  have hρ := K.hρ
  obtain ⟨ε, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, w1, w2, w3, w4⟩ := H.wi (fun k => u (φ k + k₀)) (n := fun k => n (φ k + k₀)) (h.top.comp ht) p5 (g := G (s 0)) (K := Kf (G (s 0)) (src (s 0))) (fun κ σ₁ hκ hσ₁ hl => by
    obtain ⟨h1, h2⟩ := lev_tow K T₀ h (κ := fun j => φ (κ j) + k₀) (ht.comp hκ) hl
    exact ⟨h1, h2.eventuallyEq_of_mem (mem_of_superset (isOpen_thickening.mem_nhds (self_subset_thickening (by positivity) _ c₀.1)) (thickening_subset_cthickening _ _))⟩) (ρ₂ := min ρ₂ ρ) (lt_min hρ₂ hρ)
  refine ⟨fun k => φ k + k₀, y 0, y₀', σ', σ, i, a, ε, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, hφ', fun k => hk₀ _ (Nat.le_add_left _ _), w1, w3, w4, ?_, p1, p2, p3, P, ?_⟩
  · have hEq : EqOn (fn h₀) (G (s 0)) U := fun z hz => by
      have h1 := (w4.us id σ tendsto_id P.b₁ p3).2 z (subset_closure hz)
      have h2 := (lev_tow K T₀ h (κ := fun j => φ j + k₀) ht p3).2
      rw [h1]
      refine h2 (thickening_subset_cthickening _ _ (thickening_mono ?_ _ (w2 (subset_closure hz))))
      exact (min_le_right _ _).trans (by linarith)
    exact n3 U Q T h₀ e ρ₀ r₁ Λ w3 ((subset_closure.trans w2).trans ((thickening_mono (min_le_left _ _) _).trans hsub)) hEq w4.gr
  · exact bty_lim (fun k => ⟨_, (u (φ k + k₀)).tw.lv.itin _, fun _ => (u (φ k + k₀)).tw.bd _⟩) p4

/-- **from sequences to uniform constants** -/
lemma unif_of_seq {P : ℕ → Tr b B δ θ → ℕ → Prop} (hP : ∀ {m m' j n}, m ≤ m' → P m j n → P m' j n) (h : ∀ ω : ℤ → (𝕋).P, Bd b ω → ∀ u n, Cvg ω u n → ∃ k, P k (u k) (n k)) : ∃ m, ∀ j n, m ≤ n → P m j n := by
  choose m hm using fun ω : {ω // Bd b ω} => win_ev (P := P) (h ω.1 ω.2)
  obtain ⟨Ω, hΩ⟩ := cover m
  refine ⟨Ω.sup m, fun j n hn => ?_⟩
  obtain ⟨ω₀, h1, h2⟩ := hΩ (seen j.l n) fun _ => j.tw.bd _
  have h3 : m ω₀ ≤ Ω.sup m := Finset.le_sup h1
  exact hP h3 (hm ω₀ j n ((win_seen (h3.trans hn)).trans h2))

lemma copy_split (l : ℕ → (𝕋).P) {m m' : ℕ} (h : m ≤ m') {y : M} (hy : y ∈ Idx) : ∃ y' ∈ Idx, (𝕋).comp ((𝕋).pre l m') y = (𝕋).comp ((𝕋).pre l m) y' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(𝕋).comp ((𝕋).pre (fun i => l (m + i)) k) y, idx_comp _ hy, by rw [(𝕋).pre_add, (𝕋).comp_append]; rfl⟩

/-- **deep copies do not escape** -/
theorem WU.deep {N : ℕ} {ρ : ℝ} (H : WU b B δ θ r ε₀ B' δ' θ' τ) (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) : ∃ m, ∀ (j : Tr b B δ θ) n, m ≤ n → ∀ y ∈ Idx, (((𝕋).comp ((𝕋).pre j.l (n + 1 + m)) y : M) : ℂ) ∈ Nesc r ε₀ τ j n := by
  refine unif_of_seq (P := fun m j n => ∀ y ∈ Idx, (((𝕋).comp ((𝕋).pre j.l (n + 1 + m)) y : M) : ℂ) ∈ Nesc r ε₀ τ j n) (fun {m m' j n} hm h y hy => ?_) fun ω hω u n h => ?_
  · obtain ⟨y', h1, h2⟩ := copy_split j.l (show n + 1 + m ≤ n + 1 + m' by omega) hy
    rw [h2]; exact h y' h1
  · obtain ⟨φ, y₀, y₀', σ', σ, i, a, ε, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, hφ, -, hε, -, W, -⟩ := H.setup K hT hω h
    obtain ⟨κ, hκ, ψ, hψ⟩ := W.coord
    obtain ⟨m, hm⟩ := W.deep hψ (half_pos hκ) (half_lt_self hκ)
    obtain ⟨k, k1, k2⟩ := (hm.and (hφ.tendsto_atTop.eventually_ge_atTop m)).exists
    refine ⟨φ k, fun y hy => ?_⟩
    obtain ⟨y', h1, h2⟩ := copy_split (u (φ k)).l (show n (φ k) + 1 + m ≤ n (φ k) + 1 + φ k by omega) hy
    obtain ⟨t, -, t1, t2⟩ := k1 y' h1
    rw [h2, ← t1]
    exact nesc_eps hε _ _ t2

/-- the sizes of the copies decrease at most exponentially -/
lemma dsc_pow {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n, diam ((𝕋).copy ((𝕋).pre l n)) ≤ K * diam ((𝕋).copy ((𝕋).pre l (n + 1)))) (j : Tr b B δ θ) (n m : ℕ) : dsc 0 j n ≤ K ^ m * dsc m j n := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK _ _ j.tw.it j.tw.bd _) (by positivity)

/-- **chains from the points near `x` to the level before**, with a uniform number of steps -/
theorem WU.chain {N : ℕ} {ρ : ℝ} (H : WU b B δ θ r ε₀ B' δ' θ' τ) (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) : ∃ J : ℕ, ∀ (j : Tr b B δ θ) n, J ≤ n → ∀ z : M, z ∈ Idx → ‖(z - j.x : ℂ)‖ ≤ dsc 0 j n / (J + 1) → (z : ℂ) ∉ closure (Nesc r ε₀ τ j n) →
    ∃ J' ≤ J, ∃ z', Hops (closure (Nesc r ε₀ τ j n)) J' z z' ∧ z' ∈ Nesc r ε₀ τ j (n - 1) := by
  refine unif_of_seq (P := fun J j n => ∀ z : M, z ∈ Idx → ‖(z - j.x : ℂ)‖ ≤ dsc 0 j n / (J + 1) → (z : ℂ) ∉ closure (Nesc r ε₀ τ j n) →
    ∃ J' ≤ J, ∃ z', Hops (closure (Nesc r ε₀ τ j n)) J' z z' ∧ z' ∈ Nesc r ε₀ τ j (n - 1)) (fun {m m' j n} hm h z z1 z2 z3 => ?_) fun ω hω u n h => ?_
  · obtain ⟨J', h1, h2⟩ := h z z1 (z2.trans (by gcongr; exact diam_nonneg)) z3
    exact ⟨J', h1.trans hm, h2⟩
  · by_contra! hcon
    choose z z1 z2 z3 z4 using hcon
    obtain ⟨φ, y₀, y₀', σ', σ, i, a, ε, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, hφ, hn1, hε, Sl, W, hno, hi, hS', hS, P, hy⟩ := H.setup K hT hω h
    obtain ⟨κ, hκ, ψ, hψ⟩ := W.coord
    -- the size of the coordinate disks
    set η := min (κ / 2) (1 / 8) with hη
    have hη0 : 0 < η := by positivity
    have hη2 : η ≤ κ / 2 := min_le_left _ _
    have hη8 : η ≤ 1 / 8 := min_le_right _ _
    obtain ⟨m, hm⟩ := W.deep hψ hη0 (by linarith)
    obtain ⟨D, hD1, hD⟩ := diam_step b
    have hsz : ∀ᶠ k in atTop, dsc 0 (u (φ k)) (n (φ k)) ≤ D ^ m * ‖deriv (ψ k) 0‖ := by
      filter_upwards [hm, hψ] with k k1 k2
      refine (dsc_pow hD1 hD _ _ m).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h4 := copy_far ((𝕋).pre (u (φ k)).l (n (φ k) + 1 + m)) (a := (u (φ k)).x) (ρ := ‖deriv (ψ k) 0‖ / 2) fun y hy => by
        obtain ⟨t, t1, t2, -⟩ := k1 y (.inr hy)
        have h5 := univ_up hκ k2.1 k2.2.1 ((mem_closedBall_zero_iff.1 t1).trans hη2)
        rw [k2.2.2.2.1, t2] at h5
        rw [dist_eq_norm]
        refine h5.trans ?_
        have := mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.1 t1).trans hη8) (norm_nonneg (deriv (ψ k) 0))
        linarith
      rw [dsc]
      refine diam_le_of_forall_dist_le (norm_nonneg _) ?_
      rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩
      have := dist_triangle_right ((𝕋).comp ((𝕋).pre (u (φ k)).l (n (φ k) + 1 + m)) y : ℂ) ((𝕋).comp ((𝕋).pre (u (φ k)).l (n (φ k) + 1 + m)) y') (u (φ k)).x
      rw [Subtype.dist_eq]
      linarith [h4 y, h4 y']
    -- the positions tend to `0`
    have hpos : ∀ η' > 0, η' ≤ κ → ∀ᶠ k in atTop, ∃ t ∈ ball (0 : ℂ) η', ψ k t = z (φ k) := fun η' h1 h2 => by
      have h3 : Tendsto (fun k => D ^ m * (1 / ((φ k : ℝ) + 1))) atTop (𝓝 (D ^ m * 0)) := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_mul _
      rw [mul_zero] at h3
      filter_upwards [hsz, hψ, h3.eventually (gt_mem_nhds (by positivity : 0 < η' / 4))] with k k1 k2 k3
      refine crd_ball k2 h1 h2 ((z2 (φ k)).trans_lt ?_)
      have hd : 0 < ‖deriv (ψ k) 0‖ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball k2.1 k2.2.1 (mem_ball_self hκ))
      calc dsc 0 (u (φ k)) (n (φ k)) / (φ k + 1) ≤ D ^ m * ‖deriv (ψ k) 0‖ / (φ k + 1) := by gcongr
        _ = D ^ m * (1 / ((φ k : ℝ) + 1)) * ‖deriv (ψ k) 0‖ := by ring
        _ < η' / 4 * ‖deriv (ψ k) 0‖ := by gcongr
        _ = _ := by ring
    have hpos' := fun k (h : ∃ t ∈ ball (0 : ℂ) κ, ψ k t = z (φ k)) => h
    choose! t t1 t2 using hpos'
    have ht : Tendsto t atTop (𝓝 0) := Metric.tendsto_nhds.2 fun η' h1 => by
      filter_upwards [hpos (min η' κ) (lt_min h1 hκ) (min_le_right _ _), hpos κ hκ le_rfl, hψ] with k ⟨t', a1, a2⟩ k2 k3
      have e := k3.2.1 (ball_subset_ball (min_le_right _ _) a1) (t1 k k2) (a2.trans (t2 k k2).symm)
      rw [← e]; exact ball_subset_ball (min_le_left _ _) a1
    have h0 : ∀ᶠ k in atTop, 0 ∉ Kf (fn (hR (lp (u (φ k)).l (n (φ k))) U (ψ k (t k)))) (cs (fn (hR (lp (u (φ k)).l (n (φ k))) U (ψ k (t k)))) U Q) := by
      filter_upwards [hpos κ hκ le_rfl, hψ, W.kf0] with k k1 k2 k3 hcon
      have h1 := k2.2.2.1 (t1 k k1)
      rw [k3 _ h1] at hcon
      refine z3 (φ k) (subset_closure (nesc_eps hε _ _ ⟨?_, ?_, z (φ k), rfl, z1 _⟩))
      · rw [← t2 k k1]; exact h1
      · rw [← t2 k k1]; exact hcon
    obtain ⟨J, hJ⟩ := W.chain Sl hno hκ hψ (L := fun k => n (φ k) - 1) (fun k => (Nat.sub_add_cancel (hn1 k)).symm) hi hS' hS P hy hε ht h0 (𝒰 := hyperfilter ℕ) Nat.hyperfilter_le_atTop
    obtain ⟨k, ⟨z', k1, k2⟩, k3, k4⟩ := (hJ.and ((hφ.tendsto_atTop.eventually_ge_atTop J).and (hpos κ hκ le_rfl) |>.filter_mono Nat.hyperfilter_le_atTop)).exists
    rw [t2 k k4] at k1
    exact z4 (φ k) J k3 z' k1 k2

end MLC.Ar

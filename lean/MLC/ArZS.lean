module

public import MLC.ArZR

@[expose] public section

/-! # Limits along sequences of levels

* `Ct`: a family of towers with constants for near maps, the same for all towers;
* `Ld`: the limits of the maps of `x (u k)` and of `c k` at the levels `L k`; `lev_lim`: they exist for a subsequence; `Ld.pair`: consecutive levels;
* **`om_unif`: if all limits at the levels `L k` have the right class, the maps of `c k` at the levels `L k` are uniformly near those of `x`**, with errors that tend to `0`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ}

/-- the region `Om` for the tower `j` of a family -/
abbrev On {J : Type} (l : J → ℕ → (𝕋).P) (S : J → ℕ → Co) (r : ℕ) (ε : ℝ) (x : J → M) (τ : ℝ) (j : J) (n : ℕ) : Set ℂ := Om (l j) (S j) r ε (x j) τ n

/-- a family of towers with constants for near maps -/
structure Ct {J : Type} (b : ℕ) (B δ θ : ℝ) (r : ℕ) (ε B' δ' θ' τ : ℝ) (x : J → M) (l : J → ℕ → (𝕋).P) (S : J → ℕ → Co) (d : J → ℕ → M) : Prop where
  hδ : 0 < δ
  hθ : θ < 1
  tw : ∀ j, Tw b B δ θ (x j) (l j) (S j) (d j)
  cn : Cn b B δ θ r ε B' δ' θ'
  hτ : 0 < τ
  base : ∀ i s (y x : M), Bs b B δ θ i s y x → ∀ c ∈ closedBall (x : ℂ) τ, A ((𝕋).period i) c ≠ 0 ∧ ∀ w : M, Cls w (Ret ((𝕋).period i) c) (Stay (G s) (src s) r) → c = ((𝕋).τ i w : M)
  deep : ∃ N, (∀ (i : (𝕋).P) (s₀ s₁ : Co) (y₀ y₁ : M) (a : ℂ), Pr b B δ θ i s₀ s₁ y₀ y₁ a → ∀ z ∈ Stay (G s₁) (src s₁) N, ∀ j ≤ b, (G s₀)^[j] (z / a) ∈ src s₀) ∧ 2 * N + 2 + b ≤ r

/-- limits at the levels `L k` -/
structure Ld {J : Type} (B δ θ : ℝ) (r : ℕ) (ε : ℝ) (l : J → ℕ → (𝕋).P) (S : J → ℕ → Co) (d : J → ℕ → M) (u : ℕ → J) (L : ℕ → ℕ) (c : ℕ → ℂ) (σ : Co) (y : M) (ι : (𝕋).P) (ρ : ℂ → ℂ) : Prop where
  mem : σ ∈ Box B δ θ
  hS : Tendsto (fun k => S (u k) (L k)) atTop (𝓝 σ)
  hd : Tendsto (fun k => d (u k) (L k)) atTop (𝓝 y)
  hl : ∀ᶠ k in atTop, l (u k) (L k) = ι
  cls : Cls y (G σ) (src σ)
  cv : Cv (fun k => Ret (lp (l (u k)) (L k)) (c k)) ρ (Stay (G σ) (src σ) r)
  nr : Nr r ε σ ρ
  nrm : Nrm ρ

section
variable {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u u' : ℕ → J} {L L' : ℕ → ℕ} {c : ℕ → ℂ} {σ σ' : Co} {y y' : M} {ι ι' : (𝕋).P} {ρ ρ' : ℂ → ℂ}

lemma Ld.sub (H : Ld B δ θ r ε l S d u L c σ y ι ρ) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {c' : ℕ → ℂ} (h0 : ∀ᶠ k in atTop, u' k = u (ψ k)) (h1 : ∀ᶠ k in atTop, L' k = L (ψ k)) (h2 : ∀ᶠ k in atTop, c' k = c (ψ k)) : Ld B δ θ r ε l S d u' L' c' σ y ι ρ :=
  ⟨H.mem, (H.hS.comp hψ).congr' (by filter_upwards [h0, h1] with k k0 k1; simp only [comp_apply, k0, k1]), (H.hd.comp hψ).congr' (by filter_upwards [h0, h1] with k k0 k1; simp only [comp_apply, k0, k1]), by filter_upwards [h0, h1, hψ.eventually H.hl] with k k0 k1 k2; rw [k0, k1, k2], H.cls,
    (H.cv.sub hψ).congr (by filter_upwards [h0, h1, h2] with k k0 k1 k2; rw [k0, k1, k2]), H.nr, H.nrm⟩

/-- **limits exist** for a subsequence -/
theorem lev_lim (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) {n : ℕ → ℕ} (hc : ∀ k, c k ∈ On l S r ε x τ (u k) (n k)) (hL : ∀ k, L k ≤ n k) :
    ∃ (φ : ℕ → ℕ) (σ : Co) (y : M) (ι : (𝕋).P) (ρ : ℂ → ℂ), StrictMono φ ∧ Ld B δ θ r ε l S d (fun k => u (φ k)) (fun k => L (φ k)) (fun k => c (φ k)) σ y ι ρ := by
  have T := K.tw
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨σ, y, ι⟩, hp, φ, hφ, hl⟩ := ((show IsCompact (Box B δ θ) from box_compact K.hδ K.hθ).prod (isCompact_univ (X := M × {i : (𝕋).P // (𝕋).period i ≤ b}))).tendsto_subseq (x := fun k => (S (u k) (L k), (d (u k) (L k), ⟨l (u k) (L k), (T _).bd _⟩)))
    fun k => ⟨(T _).lv.box _, mem_univ _⟩
  have l1 : Tendsto (fun k => S (u (φ k)) (L (φ k))) atTop (𝓝 σ) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun k => d (u (φ k)) (L (φ k))) atTop (𝓝 y) := ((continuous_fst.comp continuous_snd).tendsto _).comp hl
  have l3 := ((continuous_snd.comp continuous_snd).tendsto _).comp hl
  rw [nhds_discrete, tendsto_pure] at l3
  have hcl : Cls y (G σ) (src σ) := limclass TnE.lyu413 K.hδ K.hθ (fun k => (T _).lv.box _) hp.1 l1 l2 fun k => (T _).lv.cls _
  obtain ⟨ψ, ρ, hψ, h1, h2, h3⟩ := nr_mont K.hδ K.hθ K.cn.one (fun k => (T _).lv.box (L (φ k))) hp.1 l1 hcl.1 (R := fun k => Ret (lp (l (u (φ k))) (L (φ k))) (c (φ k))) (fun k => Ret_diff _ _) (fun k => Om.nr (hc _) (hL _)) fun k => Om.nrm (hc _) (hL _)
  have hψt := hψ.tendsto_atTop
  exact ⟨φ ∘ ψ, σ, y, ι, ρ, hφ.comp hψ, hp.1, l1.comp hψt, l2.comp hψt, hψt.eventually (l3.mono fun k hk => congrArg Subtype.val hk), hcl, h1, h2, h3⟩

/-- **limits at consecutive levels** -/
theorem Ld.pair (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) (H : Ld B δ θ r ε l S d u L c σ y ι ρ) (H' : Ld B δ θ r ε l S d u L' c σ' y' ι' ρ') (hL : ∀ᶠ k in atTop, L' k = L k + 1) (hc : ∀ᶠ k in atTop, c k ∈ On l S r ε x τ (u k) (L' k)) :
    Rn b B δ θ r ε ι' σ σ' y y' ρ ρ' ∧ Pr b B δ θ ι' σ σ' y y' (ar ((𝕋).period ι') (G σ)) := by
  have T := K.tw
  obtain ⟨φ, i, s₀, s₁, y₀, y₁, a, hφ, P, e1, l1, l2, l3, l4, -⟩ := pr_lim K.hδ K.hθ fun k => (T _).pr (L k)
  have hφt := hφ.tendsto_atTop
  have hP : Pr b B δ θ ι' σ σ' y y' a := by
    have h1 : s₀ = σ := tendsto_nhds_unique l1 (H.hS.comp hφt)
    have h2 : s₁ = σ' := tendsto_nhds_unique l2 ((H'.hS.comp hφt).congr' ((hφt.eventually hL).mono fun k hk => by rw [comp_apply, hk]))
    have h3 : y₀ = y := tendsto_nhds_unique l3 (H.hd.comp hφt)
    have h4 : y₁ = y' := tendsto_nhds_unique l4 ((H'.hd.comp hφt).congr' ((hφt.eventually hL).mono fun k hk => by rw [comp_apply, hk]))
    obtain ⟨k, k1, k2⟩ := ((hφt.eventually hL).and (hφt.eventually H'.hl)).exists
    have h5 : i = ι' := by rw [← k2, k1, e1]
    rwa [h1, h2, h3, h4, h5] at P
  refine ⟨⟨⟨a, hP⟩, H.nr, H'.nr, H.nrm, H'.nrm, fun z hz => ?_⟩, by rw [← hP.ar]; exact hP⟩
  obtain ⟨hne, hnear⟩ := K.cn.near _ _ _ _ _ _ hP _ H.nr
  have h0 : ∀ j ≤ b, ρ^[j] 0 ∈ Stay (G σ) (src σ) r := fun j hj => by
    have := hnear 0 (kf_stay r hP.c₁.1) j hj
    rwa [zero_div] at this
  have ha : Tendsto (fun k => ar ((𝕋).period ι') (Ret (lp (l (u k)) (L k)) (c k))) atTop (𝓝 (ar ((𝕋).period ι') ρ)) := H.cv.ar (fun j hj => h0 j (hj.le.trans hP.per)) hP.pos
  have h1 := H.cv.orb ((tendsto_const_nhds (x := z)).div ha hne) ((𝕋).period ι') fun j hj => hnear z hz j (hj.le.trans hP.per)
  refine tendsto_nhds_unique (H'.cv.at tendsto_const_nhds hz) (((ha.mul h1).congr' ?_).trans_eq ?_)
  · filter_upwards [hL, hc, H'.hl] with k k1 k2 k3
    rw [k1] at k2 k3
    have h2 := (ret_ren (k2.2 (L k) (Nat.le_succ _)).1 (k2.2 _ le_rfl).1).2
    rw [k1, h2, k3, ren, sc, inv_inv, ← div_eq_inv_mul]; rfl
  · rw [ren, sc, inv_inv, ← div_eq_inv_mul]

/-- the limits at the levels `L k - m`, for all `m` at once, are a limit of the tower -/
lemma lm_of (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {σ : ℕ → Co} {ι : ℕ → (𝕋).P} {y : ℕ → M} {ρ : ℕ → ℂ → ℂ} (H : ∀ m, Ld B δ θ r ε l S d (fun k => u k) (fun k => n k - m) c (σ m) (y m) (ι m) (ρ m)) :
    Lm b B δ θ σ (fun m => ar ((𝕋).period (ι m)) (G (σ (m + 1)))) (fun k => x (u k)) (fun k => l (u k)) (fun k => S (u k)) (fun k => d (u k)) n := by
  refine ⟨fun k => K.tw (u k), hn, fun m => (H m).hS, fun m => ?_⟩
  have T := K.tw
  have h1 := (box_cv K.hδ (fun k => (T _).lv.box (n k - (m + 1))) (H (m + 1)).mem (H (m + 1)).hS).ar (q := (𝕋).period (ι m)) (fun j _ => (H (m + 1)).cls.1 j) (two_pos.trans_le ((𝕋).two_le_period _))
  refine h1.congr' ?_
  filter_upwards [(H m).hl, hn.eventually_ge_atTop (m + 1)] with k k1 k2
  have e : n k - m = n k - (m + 1) + 1 := by omega
  rw [k1, ar_eq ((T _).lv.box _) ((T _).lv.cls _).1 fun _ _ => rfl, e, ar_eq ((T _).lv.box _) ((T _).lv.cls _).1 ((T _).lv.eq (n k - (m + 1)))]

/-- **limits of the right class force uniform closeness** -/
theorem om_unif (K : Ct b B δ θ r ε B' δ' θ' τ x l S d) {n : ℕ → ℕ} (hc : ∀ k, c k ∈ On l S r ε x τ (u k) (n k)) (hL : ∀ k, L k ≤ n k) (hLt : Tendsto L atTop atTop)
    (hcl : ∀ (φ : ℕ → ℕ) σ y ι ρ, StrictMono φ → Ld B δ θ r ε l S d (fun k => u (φ k)) (fun k => L (φ k)) (fun k => c (φ k)) σ y ι ρ → Cls y ρ (Stay (G σ) (src σ) r)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in atTop, Nr r η (S (u k) (L k)) (Ret (lp (l (u k)) (L k)) (c k)) := by
  have T := K.tw
  by_contra hcon
  obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have h1 : ∀ k, ∃ z ∈ Stay (G (S (u (φ k)) (L (φ k)))) (src (S (u (φ k)) (L (φ k)))) r, η < ‖Ret (lp (l (u (φ k))) (L (φ k))) (c (φ k)) z - G (S (u (φ k)) (L (φ k))) z‖ := fun k => by
    by_contra! h
    exact hne k ⟨(Ret_diff _ _).differentiableOn, h⟩
  choose z hz hzη using h1
  -- limits at all coarser levels
  obtain ⟨ν, hν, hQ⟩ := diag (Q := fun m ν => ∃ σ y ι ρ, Ld B δ θ r ε l S d (fun k => u (φ (ν k))) (fun k => L (φ (ν k)) - m) (fun k => c (φ (ν k))) σ y ι ρ)
    (fun m ν hν => by
      obtain ⟨ψ, σ, y, ι, ρ, h2, h3⟩ := lev_lim K (c := fun k => c (φ (ν k))) (L := fun k => L (φ (ν k)) - m) (n := fun k => n (φ (ν k))) (fun k => hc _) fun k => (Nat.sub_le _ _).trans (hL _)
      exact ⟨ψ, h2, σ, y, ι, ρ, h3⟩)
    (fun m ν μ ⟨σ, y, ι, ρ, h2⟩ ⟨ψ, h3, h4⟩ => ⟨σ, y, ι, ρ, h2.sub h3 (h4.mono fun k hk => by rw [hk]) (h4.mono fun k hk => by rw [hk]) (h4.mono fun k hk => by rw [hk])⟩)
  choose σ y ι ρ H using hQ
  have hνt : Tendsto (fun k => φ (ν k)) atTop atTop := hφ.tendsto_atTop.comp hν.tendsto_atTop
  have hnt : Tendsto (fun k => L (φ (ν k))) atTop atTop := hLt.comp hνt
  have hp := fun m => (H (m + 1)).pair K (H m) (by filter_upwards [hnt.eventually_ge_atTop (m + 1)] with k hk; omega) (.of_forall fun k => om_mono ((Nat.sub_le _ _).trans (hL _)) (hc _))
  have hc0 : Cls (y 0) (ρ 0) (Stay (G (σ 0)) (src (σ 0)) r) := hcl (fun k => φ (ν k)) _ _ _ _ (hφ.comp hν) (H 0)
  have hc1 : Cls (y 1) (ρ 1) (Stay (G (σ 1)) (src (σ 1)) r) := by rw [(hp 0).2.dyn]; exact (hp 0).1.dyn K.hθ K.cn hc0
  have Λ := lm_of K (c := fun k => c (φ (ν k))) (n := fun k => L (φ (ν k)) - 1) ((tendsto_sub_atTop_nat 1).comp hnt) (σ := fun m => σ (m + 1)) (ι := fun m => ι (m + 1)) (y := fun m => y (m + 1)) (ρ := fun m => ρ (m + 1))
    fun m => (H (m + 1)).sub tendsto_id (.of_forall fun k => rfl) (.of_forall fun k => by simp only [id]; omega) (.of_forall fun k => rfl)
  have he := dn_eq K.hδ K.hθ K.cn (σ := fun m => σ (m + 1)) (ι := fun m => ι (m + 1)) (y := fun m => y (m + 1)) (ρ := fun m => ρ (m + 1)) (fun m => (hp (m + 1)).1) hc1 Λ fun m => (hp (m + 1)).2
  -- the points
  have P := (hp 0).2
  have hzB : ∀ k, z (ν k) ∈ closedBall (0 : ℂ) B := fun k => mem_closedBall_zero_iff.2 (src_bdd K.hθ ((T _).lv.box _) (hz _ 0 (Nat.zero_le _)))
  obtain ⟨w, -, ψ, hψ, hw⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq hzB
  have hψt := hψ.tendsto_atTop
  obtain ⟨N, hN, hr⟩ := K.deep
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hwS : w ∈ Stay (G (σ 0)) (src (σ 0)) r' := orb_bwd K.hδ K.hθ (fun k => (T _).lv.box _) (H 0).mem ((H 0).hS.comp hψt) hw r' (.of_forall fun k => hz (ν (ψ k)))
  have hq2 := (𝕋).two_le_period (ι 0)
  have hup := P.up K.hθ (hN _ _ _ _ _ _ P) (by omega) hwS
  have h4 : 2 * (r' - N) ≤ (𝕋).period (ι 0) * (r' - N) := Nat.mul_le_mul_right _ hq2
  have hst : ∀ m ≤ b, (G (σ 1))^[m] (w / ar ((𝕋).period (ι 0)) (G (σ 1))) ∈ Stay (G (σ 1)) (src (σ 1)) (r' + 1) := fun m hm k hk => by rw [← iterate_add_apply]; exact hup _ (by omega)
  have C1 : Cv (fun k => Ret (lp (l (u (φ (ν (ψ k))))) (L (φ (ν (ψ k))) - 1)) (c (φ (ν (ψ k))))) (G (σ 1)) (Stay (G (σ 1)) (src (σ 1)) (r' + 1)) := by
    have h5 := (H 1).cv.sub hψt
    exact ⟨h5.op, h5.hol.congr fun u hu => (he hu).symm, h5.ev, fun u hu => by have := h5.lim u hu; rw [Ly.Jt, he hu] at this; exact this⟩
  have ha := C1.ar (q := (𝕋).period (ι 0)) (fun j _ => kf_stay _ (kf_iter P.c₀.1 j)) P.pos
  have h6 := ha.mul (C1.orb (hw.div ha (P.ne K.hθ)) ((𝕋).period (ι 0)) fun j hj => hst j (hj.le.trans P.per))
  have h7 : ar ((𝕋).period (ι 0)) (G (σ 1)) * (G (σ 1))^[(𝕋).period (ι 0)] (w / ar ((𝕋).period (ι 0)) (G (σ 1))) = G (σ 0) w :=
    (P.link w (hwS 0 (Nat.zero_le _)) fun j hj => hst j (hj.le.trans P.per) 0 (Nat.zero_le _)).symm
  have h8 := (box_cv K.hδ (fun k => (T _).lv.box _) (H 0).mem ((H 0).hS.comp hψt)).at hw (hwS 0 (Nat.zero_le _))
  rw [h7] at h6
  have h9 := (h6.sub h8).norm
  rw [sub_self, norm_zero] at h9
  obtain ⟨k, k1, k2, k3⟩ := ((h9.eventually (gt_mem_nhds hη)).and ((hψt.eventually (H 0).hl).and (hψt.eventually (hnt.eventually_ge_atTop 1)))).exists
  have e : L (φ (ν (ψ k))) = L (φ (ν (ψ k))) - 1 + 1 := by omega
  have hO := hc (φ (ν (ψ k)))
  have h10 := (ret_ren (l := l (u (φ (ν (ψ k))))) (L := L (φ (ν (ψ k))) - 1) (hO.2 _ ((Nat.sub_le _ _).trans (hL _))).1 (hO.2 _ (by rw [← e]; exact hL _)).1).2
  rw [← e] at h10
  have k2 : l (u (φ (ν (ψ k)))) (L (φ (ν (ψ k)))) = ι 0 := k2
  have h11 := hzη (ν (ψ k))
  rw [h10, k2, ren, sc, inv_inv, ← div_eq_inv_mul] at h11
  exact lt_asymm k1 h11

end

end MLC.Ar

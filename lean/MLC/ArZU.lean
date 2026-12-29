module

public import MLC.ArZT
public import MLC.QbE

@[expose] public section

/-! # A slice at a limit of the levels

* `cls_slice`: the class of a map in the slice is the class of the near map;
* `Graph.jc`: the heights are continuous in the class and the map, jointly;
* `Wi`: a family of towers, a sequence of levels, a slice that fits at every limit of the levels, with fitting constants; **`exists_wi`**: it exists for a subsequence; **`exists_wi_all`**: it exists for the whole sequence if all limits have one germ and one filled set;
* `Wi.near`: the maps of the parameters in `Om (n k)` are in a ball of the slice; `Wi.lims`: they are precompact there. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b : ℕ} {r : ℕ} {ε B' δ' θ' τ : ℝ} {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} {u u' : ℕ → J} {n : ℕ → ℕ} {y₀ : M} {U Q T : Set ℂ} {h₀ e : Tan U} {ρ₀ r₁ : ℝ} {Λ : M → Tan U → ℂ} {r₃ : ℕ}

/-- the filled set in the slice -/
theorem kf_slice {s : Co} {R : ℂ → ℂ} {m : Tan U} (hm : ∀ z ∈ closure U, fn m z = R z) (hTQ : T ⊆ Q) (hg : Good U Q T m) (hUs : closure U ⊆ Stay (G s) (src s) r) (hK : Kf R (Stay (G s) (src s) r) ⊆ T) (hQU : Q ⊆ U) :
    Kf (fn m) (cs (fn m) U Q) = Kf R (Stay (G s) (src s) r) := by
  have hcU : cs (fn m) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have e : EqOn (fn m) R (cs (fn m) U Q) := fun z hz => hm z (subset_closure (hcU hz))
  rw [Kf_congr e]
  refine Subset.antisymm (fun z hz k => hUs (subset_closure (hcU (hz k)))) fun z hz k => ?_
  have h1 : R^[k] z ∈ T := hK (kf_iter hz k)
  have h2 : R (R^[k] z) ∈ T := by have := hK (kf_iter hz (k + 1)); rwa [iterate_succ_apply'] at this
  exact hg.full _ h1 (by rw [hm _ (subset_closure (hQU (hTQ h1)))]; exact hTQ h2)

/-- **the class in the slice** -/
theorem cls_slice {s : Co} {R : ℂ → ℂ} {m : Tan U} (hU : IsOpen U) (hm : ∀ z ∈ closure U, fn m z = R z) (hTQ : T ⊆ Q) (hg : Good U Q T m) (hUs : closure U ⊆ Stay (G s) (src s) r) (hK : Kf R (Stay (G s) (src s) r) ⊆ T) (hQU : Q ⊆ U) (w : ℂ) :
    Cls w (fn m) (cs (fn m) U Q) ↔ Cls w R (Stay (G s) (src s) r) := by
  have hKe := kf_slice hm hTQ hg hUs hK hQU
  have hKU : Kf (fn m) (cs (fn m) U Q) ⊆ U := Kf_subset.trans fun z hz => (cs_subset _ _ _ hz).1
  exact ⟨fun h => h.transfer hKe.symm hU hKU fun z hz => hm z (subset_closure hz), fun h => h.transfer hKe hU (by rw [← hKe]; exact hKU) fun z hz => (hm z (subset_closure hz)).symm⟩

/-- the classes with a graph -/
def Gr (Q : Set ℂ) (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) : Set M :=
  {w | AnalyticOnNhd ℂ (Λ w) (ball h₀ ρ₀) ∧ ∀ h ∈ ball h₀ ρ₀, ‖Λ w h‖ < r₁ ∧ ∀ l : ℂ, ‖l‖ ≤ r₁ → (Cls w (fn (h + l • e)) (cs (fn (h + l • e)) U Q) ↔ l = Λ w h)}

/-- **joint continuity of the heights** -/
theorem Graph.jc (Γ : Graph y₀ Q T h₀ e ρ₀ r₁ Λ) (hU : IsOpen U) (hQU : Q ⊆ U) (hT : IsCompact T) (hTQ : T ⊆ Q) {w : ℕ → M} {w₀ : M} (hw : Tendsto w atTop (𝓝 w₀)) (hwG : ∀ᶠ j in atTop, w j ∈ Gr Q h₀ e ρ₀ r₁ Λ) (hw₀ : w₀ ∈ Gr Q h₀ e ρ₀ r₁ Λ)
    {h : ℕ → Tan U} {h' : Tan U} (hh : Tendsto h atTop (𝓝 h')) (hh' : h' ∈ ball h₀ ρ₀) : Tendsto (fun j => Λ (w j) (h j)) atTop (𝓝 (Λ w₀ h')) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hwG.and (hh.eventually (isOpen_ball.mem_nhds hh')))
  refine tendsto_of_subseq_tendsto fun ν hν => ?_
  obtain ⟨N', hN'⟩ := eventually_atTop.1 (hν.eventually_ge_atTop N)
  have hsh := tendsto_add_atTop_nat N'
  have h1 : ∀ j, w (ν (j + N')) ∈ Gr Q h₀ e ρ₀ r₁ Λ ∧ h (ν (j + N')) ∈ ball h₀ ρ₀ := fun j => hN _ (hN' _ (Nat.le_add_left _ _))
  obtain ⟨l₀, hl₀, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) r₁).tendsto_subseq (x := fun j => Λ (w (ν (j + N'))) (h (ν (j + N')))) fun j => mem_closedBall_zero_iff.2 ((h1 j).1.2 _ (h1 j).2).1.le
  have hl₀' := mem_closedBall_zero_iff.1 hl₀
  have hνt : Tendsto (fun j => ν (φ j + N')) atTop atTop := hν.comp (hsh.comp hφ.tendsto_atTop)
  have h2 : Tendsto (fun j => h (ν (φ j + N')) + Λ (w (ν (φ j + N'))) (h (ν (φ j + N'))) • e) atTop (𝓝 (h' + l₀ • e)) := (hh.comp hνt).add (hl.smul_const e)
  have h3 : Cls w₀ (fn (h' + l₀ • e)) (cs (fn (h' + l₀ • e)) U Q) := Good.cls_lim hU hQU hT hTQ (Γ.good _ hh' _ hl₀') (fun j => Γ.good _ (h1 _).2 _ ((h1 _).1.2 _ (h1 _).2).1.le) h2 (hw.comp hνt)
    fun j => ((h1 (φ j)).1.2 _ (h1 _).2).2 _ ((h1 _).1.2 _ (h1 _).2).1.le |>.2 rfl
  have h4 : l₀ = Λ w₀ h' := ((hw₀.2 _ hh').2 _ hl₀').1 h3
  exact ⟨fun j => φ j + N', by rw [← h4]; exact hl⟩

/-- a family of towers, a sequence of levels `n k` in the towers `u k`, and a slice that fits at every limit of the levels -/
structure Wi {J : Type} (b : ℕ) (B δ θ : ℝ) (r : ℕ) (ε B' δ' θ' τ : ℝ) (x : J → M) (l : J → ℕ → (𝕋).P) (S : J → ℕ → Co) (d : J → ℕ → M) (u : ℕ → J) (n : ℕ → ℕ) (y₀ : M) (Q T : Set ℂ) {U : Set ℂ} (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ) : Prop where
  K : Ct b B δ θ r ε B' δ' θ' τ x l S d
  top : Tendsto n atTop atTop
  hd : Tendsto (fun k => d (u k) (n k)) atTop (𝓝 y₀)
  fr : (y₀ : ℂ) ∈ frontier M
  uo : IsOpen U
  con : IsPreconnected U
  z0 : (0 : ℂ) ∈ U
  qu : Q ⊆ U
  tc : IsCompact T
  tq : T ⊆ Q
  uc : IsCompact (closure U)
  us : ∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → σ ∈ Box B δ θ → Tendsto (fun j => S (u (κ j)) (n (κ j))) atTop (𝓝 σ) → closure U ⊆ Stay (G σ) (src σ) r ∧ ∀ z ∈ closure U, fn h₀ z = G σ z
  gr : Graph y₀ Q T h₀ e ρ₀ r₁ Λ
  small : ε < ρ₀ / 2
  dp : ∀ s ∈ Box B δ θ, ∀ y : M, Cls y (G s) (src s) → ∀ R, Nr r ε s R → Nrm R → Kf R (Stay (G s) (src s) r) ⊆ Stay (G s) (src s) r₃
  hte : ∀ᶠ k in atTop, Stay (G (S (u k) (n k))) (src (S (u k) (n k))) r₃ ⊆ T

lemma adisk_conn {U : Set ℂ} (h : ADisk U) : IsPreconnected U := by
  obtain ⟨χ, R, h1, h2, -, rfl⟩ := h
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ (h2.continuousOn.mono (ball_subset_ball h1.le))

/-- a property of the levels `n k` holds for large `k` if each convergent subsequence has a level with it -/
lemma ev_lim (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ j L, S j L ∈ Box B δ θ) {P : ℕ → Prop}
    (h : ∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → σ ∈ Box B δ θ → Tendsto (fun j => S (u (κ j)) (n (κ j))) atTop (𝓝 σ) → ∃ j, P (κ j)) : ∀ᶠ k in atTop, P k := by
  by_contra hcon
  obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨σ, hσ, ψ, hψ, hl⟩ := (show IsCompact (Box B δ θ) from box_compact hδ hθ).tendsto_subseq (x := fun j => S (u (φ j)) (n (φ j))) fun j => hS _ _
  obtain ⟨j, hj⟩ := h (fun j => φ (ψ j)) σ (hφ.tendsto_atTop.comp hψ.tendsto_atTop) hσ hl
  exact hne _ hj

/-- the uniform form of `exists_wi_all`: the constants `r`, `B'`, `δ'`, `θ'`, `τ` do not depend on the towers, and `ε` can be taken small -/
theorem exists_wi_uni (hδ : 0 < δ) (hθ : θ < 1) : ∃ (r : ℕ) (ε₀ B' δ' θ' τ : ℝ), 0 < ε₀ ∧ 0 < τ ∧ (∀ {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M}, (∀ j, Tw b B δ θ (x j) (l j) (S j) (d j)) → ∀ ε, 0 < ε → ε ≤ ε₀ → Ct b B δ θ r ε B' δ' θ' τ x l S d) ∧
    ∀ {J : Type} {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M}, (∀ j, Tw b B δ θ (x j) (l j) (S j) (d j)) → ∀ (u : ℕ → J) {n : ℕ → ℕ}, Tendsto n atTop atTop →
    ∀ {y₀ : M}, Tendsto (fun k => d (u k) (n k)) atTop (𝓝 y₀) → ∀ {g : ℂ → ℂ} {K : Set ℂ},
    (∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → σ ∈ Box B δ θ → Tendsto (fun j => S (u (κ j)) (n (κ j))) atTop (𝓝 σ) → Kf (G σ) (src σ) = K ∧ G σ =ᶠ[𝓝 0] g) → ∀ {ρ₂ : ℝ}, 0 < ρ₂ →
    ∃ (ε : ℝ) (U Q T : Set ℂ) (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ), ε ≤ ε₀ ∧ closure U ⊆ thickening ρ₂ K ∧ Slice y₀ U Q h₀ ∧ Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃ := by
  obtain ⟨r₀, h1⟩ := exists_cn b B hδ hθ
  obtain ⟨N, hN⟩ := pr_deep b B hδ hθ
  set r := max r₀ (2 * N + 2 + b) with hr
  have hr1 : 1 ≤ r := by omega
  obtain ⟨ε₀, e0, B', δ', θ', hC⟩ := h1 r (le_max_left _ _)
  obtain ⟨τ, hτ, hbase⟩ := base_near b B hδ hθ hr1
  refine ⟨r, ε₀, B', δ', θ', τ, e0, hτ, fun {J x l S d} Tw ε h2 h3 => ⟨hδ, hθ, Tw, hC ε h2 h3, hτ, hbase, N, hN, le_max_right _ _⟩, fun {J x l S d} Tw u {n} hn {y₀} hd {g K} hg {ρ₂} hρ₂ => ?_⟩
  have hS : ∀ j L, S j L ∈ Box B δ θ := fun j => (Tw j).lv.box
  -- the limits
  have hlc : ∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → σ ∈ Box B δ θ → Tendsto (fun j => S (u (κ j)) (n (κ j))) atTop (𝓝 σ) → Cls y₀ (G σ) (src σ) := fun κ σ hκ hσ hl =>
    limclass TnE.lyu413 hδ hθ (fun k => hS (u (κ k)) (n (κ k))) hσ hl (hd.comp hκ) fun k => (Tw _).lv.cls _
  obtain ⟨σ, hσ, φ, hφ, l1⟩ := (show IsCompact (Box B δ θ) from box_compact hδ hθ).tendsto_subseq (x := fun k => S (u k) (n k)) fun k => hS _ _
  have hcl := hlc φ σ hφ.tendsto_atTop hσ l1
  obtain ⟨hKσ, hgσ⟩ := hg φ σ hφ.tendsto_atTop hσ l1
  have hfr : (y₀ : ℂ) ∈ frontier M := by
    obtain ⟨l', h2, -⟩ := bty_lim (b := b) (fun k => ⟨_, (Tw (u k)).lv.itin (n k), fun j => (Tw _).lv.per _⟩) hd
    exact itin_frontier h2
  have hQL := ql_G hθ hσ
  -- a neighborhood of the filled set in the sources of all limits
  obtain ⟨ρ, hρ, hth⟩ := kf_thick (B := B) hδ hθ r
  obtain ⟨n₀, hn₀⟩ := stay_small hQL (isOpen_thickening (δ := min ρ ρ₂) (E := Kf (G σ) (src σ))) (self_subset_thickening (lt_min hρ hρ₂) _)
  have hsub : ∀ (κ : ℕ → ℕ) (σ' : Co), Tendsto κ atTop atTop → σ' ∈ Box B δ θ → Tendsto (fun j => S (u (κ j)) (n (κ j))) atTop (𝓝 σ') → Stay (G σ) (src σ) n₀ ⊆ Stay (G σ') (src σ') r := fun κ σ' hκ hσ' hl => by
    refine (hn₀ n₀ le_rfl).trans ((thickening_mono (min_le_left _ _) _).trans ((thickening_subset_cthickening _ _).trans ?_))
    rw [hKσ, ← (hg κ σ' hκ hσ' hl).1]
    exact hth σ' hσ' _ (hlc κ σ' hκ hσ' hl)
  -- the slice
  obtain ⟨N₀, o1, o2, o3⟩ := Lg.graphs_all Ly.matingF Ly.uniqLine hfr hQL (nrm_G hδ hσ) hcl
  obtain ⟨U, Q, h₀, ψ, φ₁, R, Sl, -, b1, b2, b3⟩ := exists_slice hQL (nrm_G hδ hσ) hcl (o1.inter (stay_dom hQL hcl.1 n₀).1) (subset_inter o2 (kf_stay n₀))
  obtain ⟨T, e, ρ₀, r₁, Λ, t1, t2, Γ⟩ := o3 U Q h₀ (fun z hz => ⟨(b1 (subset_closure hz)).1.1, (b1 (subset_closure hz)).2⟩) (fun z hz => b3 z (subset_closure hz)) Sl
  obtain ⟨V, hV⟩ := Sl.src
  have hgood : Good U Q T h₀ := by simpa using Γ.good h₀ (mem_ball_self Γ.hρ) 0 (by simpa using Γ.hr.le)
  have hcs : cs (fn h₀) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hql : QL (G σ) (cs (fn h₀) U Q) Q := Sl.ql.congr fun z hz => b3 z (subset_closure (hcs hz))
  have hKcs : Kf (G σ) (src σ) ⊆ cs (fn h₀) U Q := by
    have := McM.mcm511 _ _ _ _ _ hQL hql fun z hz => (b1 (subset_closure (hcs hz))).2
    rw [← this]; exact Kf_subset
  have hcT : cs (fn h₀) U Q ⊆ T := subset_closure.trans hgood.sub
  obtain ⟨m₁, hm₁⟩ : ∃ m₁, ∀ᶠ k in atTop, Stay (G (S (u k) (n k))) (src (S (u k) (n k))) m₁ ⊆ cs (fn h₀) U Q := by
    by_contra! hcon
    choose κ hκ hne using fun m => (frequently_atTop.1 (hcon m)) m
    obtain ⟨σ', hσ', ψ, hψ, hl⟩ := (show IsCompact (Box B δ θ) from box_compact hδ hθ).tendsto_subseq (x := fun j => S (u (κ j)) (n (κ j))) fun j => hS _ _
    have hκt : Tendsto (fun j => κ (ψ j)) atTop atTop := (tendsto_atTop_mono hκ tendsto_id).comp hψ.tendsto_atTop
    obtain ⟨m, hm⟩ := stay_sub hδ hθ (fun j => hS (u (κ (ψ j))) (n (κ (ψ j)))) hσ' hl hql.isOpen (by rw [(hg _ σ' hκt hσ' hl).1, ← hKσ]; exact hKcs)
    obtain ⟨j, j1, j2⟩ := (hm.and (hψ.tendsto_atTop.eventually_ge_atTop m)).exists
    exact hne (ψ j) ((stay_mono j2).trans j1)
  obtain ⟨ε₁, e1, hdp⟩ := near_deep (B := B) hδ hθ hr1 m₁
  have hρ₀ := Γ.hρ
  set ε := min ε₀ (min ε₁ (ρ₀ / 3)) with hε
  have hε0 : 0 < ε := lt_min e0 (lt_min e1 (by positivity))
  have hε1 : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ρ₀ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨ε, U, Q, T, h₀, e, ρ₀, r₁, Λ, m₁, min_le_left _ _, fun z hz => by rw [← hKσ]; exact thickening_mono (min_le_right _ _) _ (hn₀ n₀ le_rfl (b1 hz).1.2), Sl,
    { K := ⟨hδ, hθ, Tw, hC ε hε0 (min_le_left _ _), hτ, hbase, N, hN, le_max_right _ _⟩
      top := hn, hd := hd, fr := hfr, uo := hV.isOpen, con := adisk_conn Sl.diskU, z0 := hV.zero_mem, qu := subset_closure.trans Sl.subQ, tc := t1, tq := t2, uc := hV.2.1
      us := fun κ σ' hκ hσ' hl => ⟨fun z hz => hsub κ σ' hκ hσ' hl (b1 hz).1.2, fun z hz => by
        rw [b3 z hz]
        exact germ_stay hθ hσ hσ' hcl.1 (hgσ.trans (hg κ σ' hκ hσ' hl).2.symm) (fun w hw => hsub κ σ' hκ hσ' hl hw 0 (Nat.zero_le _)) (b1 hz).1.2⟩
      gr := Γ, small := by linarith
      dp := fun s hs y hc R hR hn => hdp s hs y hc R (hR.le le_rfl hε1) hn
      hte := hm₁.mono fun k hk => hk.trans hcT }⟩

/-- **one slice for all levels** `n k` of the towers `u k`, if the classes of the levels converge and all limits of their maps have one germ at `0` and one filled set -/
theorem exists_wi_all {J : Type} (hδ : 0 < δ) (hθ : θ < 1) {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} (Tw : ∀ j, Tw b B δ θ (x j) (l j) (S j) (d j)) (u : ℕ → J) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {y₀ : M} (hd : Tendsto (fun k => d (u k) (n k)) atTop (𝓝 y₀)) {g : ℂ → ℂ} {K : Set ℂ}
    (hg : ∀ (κ : ℕ → ℕ) (σ : Co), Tendsto κ atTop atTop → σ ∈ Box B δ θ → Tendsto (fun j => S (u (κ j)) (n (κ j))) atTop (𝓝 σ) → Kf (G σ) (src σ) = K ∧ G σ =ᶠ[𝓝 0] g) {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂) :
    ∃ (r : ℕ) (ε B' δ' θ' τ : ℝ) (U Q T : Set ℂ) (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ), closure U ⊆ thickening ρ₂ K ∧ Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃ := by
  obtain ⟨r, ε₀, B', δ', θ', τ, -, -, -, h⟩ := exists_wi_uni (b := b) (B := B) hδ hθ
  obtain ⟨ε, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, -, h1, -, h2⟩ := h Tw u hn hd hg hρ₂
  exact ⟨r, ε, B', δ', θ', τ, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, h1, h2⟩

/-- **such a slice exists**, after passing to a subsequence, for every family of towers and every sequence of levels that tends to infinity -/
theorem exists_wi {J : Type} (hδ : 0 < δ) (hθ : θ < 1) {x : J → M} {l : J → ℕ → (𝕋).P} {S : J → ℕ → Co} {d : J → ℕ → M} (Tw : ∀ j, Tw b B δ θ (x j) (l j) (S j) (d j)) (u : ℕ → J) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ (φ : ℕ → ℕ) (r : ℕ) (ε B' δ' θ' τ : ℝ) (y₀ : M) (U Q T : Set ℂ) (h₀ e : Tan U) (ρ₀ r₁ : ℝ) (Λ : M → Tan U → ℂ) (r₃ : ℕ), StrictMono φ ∧
      Wi b B δ θ r ε B' δ' θ' τ x l S d (fun k => u (φ k)) (fun k => n (φ k)) y₀ Q T h₀ e ρ₀ r₁ Λ r₃ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  obtain ⟨⟨σ, y₀⟩, hp, φ, hφ, hlim⟩ := ((show IsCompact (Box B δ θ) from box_compact hδ hθ).prod (isCompact_univ (X := M))).tendsto_subseq (x := fun k => (S (u k) (n k), d (u k) (n k))) fun k => ⟨(Tw _).lv.box _, mem_univ _⟩
  have l1 : Tendsto (fun k => S (u (φ k)) (n (φ k))) atTop (𝓝 σ) := (continuous_fst.tendsto _).comp hlim
  have l2 : Tendsto (fun k => d (u (φ k)) (n (φ k))) atTop (𝓝 y₀) := (continuous_snd.tendsto _).comp hlim
  obtain ⟨r, ε, B', δ', θ', τ, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, -, W⟩ := exists_wi_all hδ hθ Tw (fun k => u (φ k)) (hn.comp hφ.tendsto_atTop) l2 (g := G σ) (K := Kf (G σ) (src σ)) (fun κ σ' hκ _ hl => by
    obtain rfl : σ' = σ := tendsto_nhds_unique hl (l1.comp hκ)
    exact ⟨rfl, .rfl⟩) one_pos
  exact ⟨φ, r, ε, B', δ', θ', τ, y₀, U, Q, T, h₀, e, ρ₀, r₁, Λ, r₃, hφ, W⟩

section
variable (W : Wi b B δ θ r ε B' δ' θ' τ x l S d u n y₀ Q T h₀ e ρ₀ r₁ Λ r₃)
include W

/-- the map of the parameter `c` in the slice, at the level `n` -/
lemma Wi.fnR {l : ℕ → (𝕋).P} {c : ℂ} {L : ℕ} (hA : A (lp l L) c ≠ 0) {z : ℂ} (hz : z ∈ closure U) : fn (hR (lp l L) U c) z = Ret (lp l L) c z :=
  fn_hR (lp_pos l L) (W.uc.isBounded.subset subset_closure) hA hz

lemma Wi.sub : ∀ᶠ k in atTop, closure U ⊆ Stay (G (S (u k) (n k))) (src (S (u k) (n k))) r :=
  ev_lim W.K.hδ W.K.hθ (fun j => (W.K.tw j).lv.box) fun κ σ hκ hσ hl => by
    obtain ⟨O, -, o2, o3⟩ := joint_cpt W.uc fun z hz => stay_joint W.K.hδ (fun k => (W.K.tw (u (κ k))).lv.box (n (κ k))) hσ hl r ((W.us κ σ hκ hσ hl).1 hz)
    obtain ⟨j, hj⟩ := o3.exists
    exact ⟨j, fun z hz => hj z (o2 hz)⟩

/-- the maps of the levels are near the center of the slice -/
lemma Wi.unc {η : ℝ} (hη : 0 < η) : ∀ᶠ k in atTop, ∀ z ∈ closure U, ‖G (S (u k) (n k)) z - fn h₀ z‖ < η :=
  ev_lim W.K.hδ W.K.hθ (fun j => (W.K.tw j).lv.box) fun κ σ hκ hσ hl => by
    obtain ⟨h1, h2⟩ := W.us κ σ hκ hσ hl
    have hun := (box_cv W.K.hδ (fun k => (W.K.tw (u (κ k))).lv.box (n (κ k))) hσ hl).unif W.uc fun z hz => h1 hz 0 (Nat.zero_le _)
    obtain ⟨j, hj⟩ := (Metric.tendstoUniformlyOn_iff.1 hun η hη).exists
    exact ⟨j, fun z hz => by rw [h2 z hz, ← dist_eq_norm, dist_comm]; exact hj z hz⟩

/-- **the maps of the parameters in `Om (n k)` are in a ball of the slice** -/
theorem Wi.near : ∀ᶠ k in atTop, ∀ c ∈ On l S r ε x τ (u k) (n k), hR (lp (l (u k)) (n k)) U c ∈ closedBall h₀ (ρ₀ / 2) := by
  filter_upwards [W.sub, W.unc (sub_pos.2 W.small)] with k k1 k2 c hc
  rw [mem_closedBall, dist_eq_norm]
  refine tan_dist_le (by have := W.gr.hρ; positivity) fun z hz => ?_
  rw [W.fnR (hc.2 _ le_rfl).1 hz]
  have h1 := (Om.nr hc le_rfl).near z (k1 hz)
  have h2 := k2 z hz
  linarith [norm_sub_le_norm_sub_add_norm_sub (Ret (lp (l (u k)) (n k)) c z) (G (S (u k) (n k)) z) (fn h₀ z)]

/-- the maps of the limits are deep in the slice -/
lemma Wi.stay_lim {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {σ : Co} (hσ : σ ∈ Box B δ θ) (hl : Tendsto (fun j => S (u (κ j)) (n (κ j))) atTop (𝓝 σ)) : Stay (G σ) (src σ) r₃ ⊆ T := fun z hz => by
  have h1 := (stay_joint W.K.hδ (fun k => (W.K.tw (u (κ k))).lv.box (n (κ k))) hσ hl r₃ hz).curry.mono fun k hk => hk.self_of_nhds
  obtain ⟨j, j1, j2⟩ := (h1.and (hκ.eventually W.hte)).exists
  exact j2 j1

/-- **limits of the maps in the slice** -/
theorem Wi.lims {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {c : ℕ → ℂ} (hc : ∀ j, c j ∈ On l S r ε x τ (u (κ j)) (n (κ j))) {σ' : Co} {y : M} {ι : (𝕋).P} {ρ : ℂ → ℂ} (H : Ld B δ θ r ε l S d (fun j => u (κ j)) (fun j => n (κ j)) c σ' y ι ρ) :
    y = y₀ ∧ closure U ⊆ Stay (G σ') (src σ') r ∧ ∃ m ∈ closedBall h₀ (ρ₀ / 2), (∀ z ∈ closure U, fn m z = ρ z) ∧ Tendsto (fun j => hR (lp (l (u (κ j))) (n (κ j))) U (c j)) atTop (𝓝 m) := by
  obtain rfl : y = y₀ := tendsto_nhds_unique H.hd (W.hd.comp hκ)
  have hus := (W.us κ σ' hκ H.mem H.hS).1
  refine ⟨rfl, hus, ?_⟩
  have ho := (stay_dom (ql_G W.K.hθ H.mem) H.cls.1 r).1
  obtain ⟨m, hm⟩ := exists_tan (U := U) (F := fun z => ρ z - z ^ 2) (W.uc.isBounded.subset subset_closure)
    (DifferentiableOn.diffContOnCl fun z hz => ((H.nr.diff.differentiableAt (ho.mem_nhds (hus hz))).sub (by fun_prop)).differentiableWithinAt) (H.nrm.congr_left fun z => by ring)
  have hmG : ∀ z ∈ closure U, fn m z = ρ z := fun z hz => by rw [fn_of m hz, hm ⟨z, hz⟩]; ring
  have hlim : Tendsto (fun j => hR (lp (l (u (κ j))) (n (κ j))) U (c j)) atTop (𝓝 m) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (H.cv.unif W.uc hus) (η / 2) (by positivity)] with j hj
    rw [dist_eq_norm]
    refine (tan_dist_le (C := η / 2) (by positivity) fun z hz => ?_).trans_lt (by linarith)
    rw [W.fnR ((hc j).2 _ le_rfl).1 hz, hmG z hz, ← dist_eq_norm, dist_comm]
    exact (hj z hz).le
  exact ⟨m, isClosed_closedBall.mem_of_tendsto hlim ((hκ.eventually W.near).mono fun j hj => hj _ (hc j)), hmG, hlim⟩

end

end MLC.Ar

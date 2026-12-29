module

public import MLC.CpH

@[expose] public section

/-! # One slice for all two-sided sequences near a given one

The sequences `ω : ℤ → P` have letters of period `≤ b`. `Tr` is the type of all parameters with such letters and their towers of level maps. `Win ω m j n`: around the level `n` the parameter `j` has the letters of `ω` in the window `|i| ≤ m`.

* `win_ev`, `ws_ev`: a property holds in a whole window around `ω` if it holds somewhere along each sequence that converges to `ω`. This is how constants that do not depend on the sequence are found;
* `lev_tow`: the limits of the maps of levels whose letters converge to `ω` have the germ and the filled set of the tower of `ω`; `cls_tow`: the classes converge too;
* `Dat`: the data of a slice, bundled; **`exists_dat`: for each `ω` there is a slice that serves all levels in a window around `ω`**: for every sequence `ω'` in the window and all levels with letters converging to `ω'` we have the structure `Wi`, with the same constants (`Dat.Ok`). -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ ρ : ℝ} {b N : ℕ}

/-! ## 1. Windows -/

/-- a parameter with letters of period `≤ b`, and its tower -/
structure Tr (b : ℕ) (B δ θ : ℝ) where
  x : M
  l : ℕ → (𝕋).P
  S : ℕ → Co
  d : ℕ → M
  tw : Tw b B δ θ x l S d

/-- around the level `n` the letters are those of `ω`, up to the distance `m` -/
def Win (ω : ℤ → (𝕋).P) (m : ℕ) (j : Tr b B δ θ) (n : ℕ) : Prop := m ≤ n ∧ ∀ i : ℤ, |i| ≤ m → j.l (n + i).toNat = ω i

/-- `ω'` has the letters of `ω` up to the distance `m` -/
def Ws (ω : ℤ → (𝕋).P) (m : ℕ) (ω' : ℤ → (𝕋).P) : Prop := ∀ i : ℤ, |i| ≤ m → ω' i = ω i

/-- the letters around the levels `n k` of `u k` converge to `ω` -/
def Cvg (ω : ℤ → (𝕋).P) (u : ℕ → Tr b B δ θ) (n : ℕ → ℕ) : Prop := ∀ m, ∀ᶠ k in atTop, Win ω m (u k) (n k)

variable {ω ω' : ℤ → (𝕋).P} {u : ℕ → Tr b B δ θ} {n : ℕ → ℕ}

lemma Win.mono {m m' : ℕ} (h : m ≤ m') {j : Tr b B δ θ} {n : ℕ} (H : Win ω m' j n) : Win ω m j n := ⟨h.trans H.1, fun i hi => H.2 i (hi.trans (by exact_mod_cast h))⟩

lemma Ws.mono {m m' : ℕ} (h : m ≤ m') (H : Ws ω m' ω') : Ws ω m ω' := fun i hi => H i (hi.trans (by exact_mod_cast h))

lemma ws_self (ω : ℤ → (𝕋).P) (m : ℕ) : Ws ω m ω := fun _ _ => rfl

lemma Win.trans {m : ℕ} {j : Tr b B δ θ} {n : ℕ} (H : Win ω' m j n) (h : Ws ω m ω') : Win ω m j n := ⟨H.1, fun i hi => (H.2 i hi).trans (h i hi)⟩

lemma Cvg.top (h : Cvg ω u n) : Tendsto n atTop atTop := tendsto_atTop.2 fun m => (h m).mono fun _ hk => hk.1

lemma Cvg.let (h : Cvg ω u n) (i : ℤ) : ∀ᶠ k in atTop, (u k).l (n k + i).toNat = ω i :=
  (h i.natAbs).mono fun _ hk => hk.2 i (by rw [Int.abs_eq_natAbs])

lemma Cvg.sub (h : Cvg ω u n) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Cvg ω (fun k => u (φ k)) (fun k => n (φ k)) := fun m => hφ.eventually (h m)

/-- **a property holds in a window** if it holds along each sequence that converges to `ω` -/
lemma win_ev {P : ℕ → Tr b B δ θ → ℕ → Prop} (h : ∀ u n, Cvg ω u n → ∃ k, P k (u k) (n k)) : ∃ m, ∀ j n, Win ω m j n → P m j n := by
  by_contra! hcon
  choose u n h1 h2 using hcon
  obtain ⟨k, hk⟩ := h u n fun m => (eventually_ge_atTop m).mono fun k hk => (h1 k).mono hk
  exact h2 k hk

lemma ws_ev {P : ℕ → (ℤ → (𝕋).P) → Prop} (hω : Bd b ω) (h : ∀ ω' : ℕ → ℤ → (𝕋).P, (∀ k, Bd b (ω' k)) → (∀ i, ∀ᶠ k in atTop, ω' k i = ω i) → ∃ k, P k (ω' k)) : ∃ m, ∀ ω', Bd b ω' → Ws ω m ω' → P m ω' := by
  by_contra! hcon
  choose ω' h1 h2 h3 using hcon
  obtain ⟨k, hk⟩ := h ω' h1 fun i => (eventually_ge_atTop i.natAbs).mono fun k hk => h2 k i (by rw [Int.abs_eq_natAbs]; exact_mod_cast hk)
  exact h3 k hk

/-! ## 2. Limits -/

/-- **the limits of the maps of the levels have the germ and the filled set of the tower** -/
theorem lev_tow (K : Tc b B δ θ N ρ) {s : ℕ → Co} {y : ℕ → M} (T : Tow b B δ θ ω s y) (h : Cvg ω u n) {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop) {σ : Co} (hσ : Tendsto (fun j => (u (κ j)).S (n (κ j))) atTop (𝓝 σ)) :
    Kf (G σ) (src σ) = Kf (G (s 0)) (src (s 0)) ∧ EqOn (G σ) (G (s 0)) (cthickening (2 * ρ) (Kf (G (s 0)) (src (s 0)))) := by
  obtain ⟨φ, s', y', hφ, T', h1, -⟩ := tow_lim K.hδ K.hθ (fun k => (u (κ k)).tw) (h.top.comp hκ) fun j => hκ.eventually (h.let j)
  obtain rfl : σ = s' 0 := tendsto_nhds_unique (hσ.comp hφ.tendsto_atTop) h1
  exact tow_same K T' T

/-- **the classes of the levels converge to the class of the tower** -/
theorem cls_tow (hδ : 0 < δ) (hθ : θ < 1) {s : ℕ → Co} {y : ℕ → M} (T : Tow b B δ θ ω s y) (h : Cvg ω u n) : Tendsto (fun k => (u k).d (n k)) atTop (𝓝 (y 0)) := by
  refine tendsto_of_subseq_tendsto fun κ hκ => ?_
  obtain ⟨φ, s', y', hφ, T', -, h1⟩ := tow_lim hδ hθ (fun k => (u (κ k)).tw) (h.top.comp hκ) fun j => hκ.eventually (h.let j)
  exact ⟨φ, by rw [T'.cls_eq 0 (T.it 0)]; exact h1⟩

/-- the classes of towers depend continuously on the sequence -/
lemma tow_cts {ω' : ℕ → ℤ → (𝕋).P} {s' : ℕ → ℕ → Co} {y' : ℕ → ℕ → M} {s : ℕ → Co} {y : ℕ → M} (hb : ∀ k, Bd b (ω' k)) (T' : ∀ k, Tow b B δ θ (ω' k) (s' k) (y' k)) (T : Tow b B δ θ ω s y) (h : ∀ i, ∀ᶠ k in atTop, ω' k i = ω i) :
    Tendsto (fun k => y' k 0) atTop (𝓝 (y 0)) := by
  refine tendsto_of_subseq_tendsto fun κ hκ => ?_
  obtain ⟨φ, x₀, ι, hφ, -, -, h1, -⟩ := itin_cpt (b := b) (fun k => (T' (κ k)).it 0) fun k j => hb _ _
  have h2 := itin_lim (.of_forall fun k => (T' (κ (φ k))).it 0) (fun j => (hκ.comp hφ.tendsto_atTop).eventually (h _)) h1
  exact ⟨φ, by rw [← T.cls_eq 0 h2]; exact h1⟩

/-! ## 3. The slice -/

/-- the data of a slice: see `Wi` and `Graph` for the meaning -/
structure Dat where
  r : ℕ
  ε : ℝ
  B' : ℝ
  δ' : ℝ
  θ' : ℝ
  τ : ℝ
  U : Set ℂ
  Q : Set ℂ
  T : Set ℂ
  e : Tan U
  ρ₀ : ℝ
  r₁ : ℝ
  Λ : M → Tan U → ℂ
  r₃ : ℕ
  m : ℕ

/-- the structure `Wi` for the slice `D`, with the center `h₁` and the class `y₁` -/
def Dat.W (D : Dat) (u : ℕ → Tr b B δ θ) (n : ℕ → ℕ) (y₁ : M) (h₁ : Tan D.U) : Prop :=
  Wi b B δ θ D.r D.ε D.B' D.δ' D.θ' D.τ (Tr.x : Tr b B δ θ → M) Tr.l Tr.S Tr.d u n y₁ D.Q D.T h₁ D.e D.ρ₀ D.r₁ D.Λ D.r₃

/-- **the slice serves all sequences in the window of `ω`** -/
def Dat.Ok (D : Dat) (b : ℕ) (B δ θ ρ : ℝ) (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M) (ω : ℤ → (𝕋).P) : Prop :=
  ∀ ω', Bd b ω' → Ws ω D.m ω' → ∃ h₁ : Tan D.U, (∀ z ∈ closure D.U, fn h₁ z = G (s ω' 0) z) ∧ closure D.U ⊆ cthickening ρ (Kf (G (s ω' 0)) (src (s ω' 0))) ∧
    ∀ (u : ℕ → Tr b B δ θ) (n : ℕ → ℕ), Cvg ω' u n → D.W u n (y ω' 0) h₁

theorem exists_dat (K : Tc b B δ θ N ρ) {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} (hs : ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω)) (hω : Bd b ω) : ∃ D : Dat, D.Ok b B δ θ ρ s y ω := by
  have hδ := K.hδ
  have hθ := K.hθ
  have hρ := K.hρ
  have T₀ := hs ω hω
  set σ := s ω 0 with hσd
  have hσ : σ ∈ Box B δ θ := (T₀.pr 0).b₁
  have hcl : Cls (y ω 0) (G σ) (src σ) := (T₀.pr 0).c₁
  obtain ⟨r₀, h1⟩ := exists_cn b B hδ hθ
  obtain ⟨N', hN⟩ := pr_deep b B hδ hθ
  set r := max r₀ (2 * N' + 2 + b) with hr
  have hr1 : 1 ≤ r := by omega
  obtain ⟨ε₀, e0, B', δ', θ', hC⟩ := h1 r (le_max_left _ _)
  obtain ⟨τ, hτ, hbase⟩ := base_near b B hδ hθ hr1
  have hfr : ∀ {ω'}, Bd b ω' → (y ω' 0 : ℂ) ∈ frontier M := fun h => itin_frontier ((hs _ h).it 0)
  have hQL := ql_G hθ hσ
  -- a neighborhood of the filled set in the sources of all limits
  obtain ⟨ρ', hρ', hth⟩ := kf_thick (B := B) hδ hθ r
  set ρ'' := min ρ' ρ with hρ''
  have h0ρ : 0 < ρ'' := lt_min hρ' hρ
  obtain ⟨n₀, hn₀⟩ := stay_small hQL (isOpen_thickening (δ := ρ'' / 2) (E := Kf (G σ) (src σ))) (self_subset_thickening (by positivity) _)
  -- the slice
  obtain ⟨N₀, o1, o2, o3⟩ := Lg.graphs_all Ly.matingF Ly.uniqLine (hfr hω) hQL (nrm_G hδ hσ) hcl
  obtain ⟨U, Q, h₀, ψ, φ₁, R, Sl, -, b1, b2, b3⟩ := exists_slice hQL (nrm_G hδ hσ) hcl (o1.inter (stay_dom hQL hcl.1 n₀).1) (subset_inter o2 (kf_stay n₀))
  obtain ⟨T, e, ρ₀, r₁, Λ, t1, t2, Γ⟩ := o3 U Q h₀ (fun z hz => ⟨(b1 (subset_closure hz)).1.1, (b1 (subset_closure hz)).2⟩) (fun z hz => b3 z (subset_closure hz)) Sl
  obtain ⟨V, hV⟩ := Sl.src
  have hUo : IsOpen U := hV.isOpen
  have h0U : (0 : ℂ) ∈ U := hV.zero_mem
  have hUc : IsPreconnected U := adisk_conn Sl.diskU
  have hUth : closure U ⊆ thickening (ρ'' / 2) (Kf (G σ) (src σ)) := fun z hz => hn₀ n₀ le_rfl (b1 hz).1.2
  have hgood : Good U Q T h₀ := by simpa using Γ.good h₀ (mem_ball_self Γ.hρ) 0 (by simpa using Γ.hr.le)
  have hcs : cs (fn h₀) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  have hql : QL (G σ) (cs (fn h₀) U Q) Q := Sl.ql.congr fun z hz => b3 z (subset_closure (hcs hz))
  have hKcs : Kf (G σ) (src σ) ⊆ cs (fn h₀) U Q := by
    have := McM.mcm511 _ _ _ _ _ hQL hql fun z hz => (b1 (subset_closure (hcs hz))).2
    rw [← this]; exact Kf_subset
  have hcT : cs (fn h₀) U Q ⊆ T := subset_closure.trans hgood.sub
  have hQU : Q ⊆ U := subset_closure.trans Sl.subQ
  -- deep preimages, in a window
  obtain ⟨m₁, hm₁⟩ := win_ev (ω := ω) (P := fun m (j : Tr b B δ θ) n => Stay (G (j.S n)) (src (j.S n)) m ⊆ cs (fn h₀) U Q) fun u n h => by
    obtain ⟨σ', hσ', χ, hχ, hl⟩ := (show IsCompact (Box B δ θ) from box_compact hδ hθ).tendsto_subseq (x := fun k => (u k).S (n k)) fun k => (u k).tw.lv.box _
    obtain ⟨m, hm⟩ := stay_sub hδ hθ (fun k => (u (χ k)).tw.lv.box (n (χ k))) hσ' hl hql.isOpen (by rw [(lev_tow K T₀ h hχ.tendsto_atTop hl).1]; exact hKcs)
    obtain ⟨k, k1, k2⟩ := (hm.and (hχ.tendsto_atTop.eventually_ge_atTop m)).exists
    exact ⟨χ k, (stay_mono k2).trans k1⟩
  obtain ⟨ε₁, e1, hdp⟩ := near_deep (B := B) hδ hθ hr1 m₁
  have hρ₀ := Γ.hρ
  set ε := min ε₀ (min ε₁ (ρ₀ / 6)) with hε
  have hε0 : 0 < ε := lt_min e0 (lt_min e1 (by positivity))
  have hε1 : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ρ₀ / 6 := (min_le_right _ _).trans (min_le_right _ _)
  -- sequences near `ω`
  have hgr : {w | w ∈ Idx → w ∈ Gr Q h₀ e ρ₀ r₁ Λ} ∈ 𝓝 (y ω 0) := eventually_nhdsWithin_iff.1 Γ.graph
  obtain ⟨m₂, hm₂⟩ := ws_ev hω (P := fun _ ω' => Kf (G σ) (src σ) ⊆ thickening (ρ'' / 2) (Kf (G (s ω' 0)) (src (s ω' 0))) ∧ Nh ρ (ρ₀ / 4) σ (s ω' 0) ∧ ∀ᶠ w in 𝓝 (y ω' 0), w ∈ Idx → w ∈ Gr Q h₀ e ρ₀ r₁ Λ) fun ω' h1 h2 => by
    have T' := fun k => hs _ (h1 k)
    have h3 := tow_kf K T' T₀ h2 (by positivity : 0 < ρ'' / 2)
    have h4 := tow_cv K T' T₀ h2 (by positivity : 0 < ρ₀ / 4)
    have h5 := (tow_cts h1 T' T₀ h2).eventually (eventually_eventually_nhds.2 hgr)
    obtain ⟨k, k1, k2, k3⟩ := (h3.and (h4.and h5)).exists
    exact ⟨k, k1.1, k2, k3⟩
  refine ⟨⟨r, ε, B', δ', θ', τ, U, Q, T, e, ρ₀ / 2, r₁, Λ, m₁, max m₁ m₂⟩, fun ω' hb hw => ?_⟩
  have T₁ := hs ω' hb
  have hσ₁ : s ω' 0 ∈ Box B δ θ := (T₁.pr 0).b₁
  obtain ⟨q1, ⟨-, q2, q3⟩, q4⟩ := hm₂ ω' hb (hw.mono (le_max_right _ _))
  have hc2 : closure U ⊆ cthickening (2 * ρ) (Kf (G σ) (src σ)) := hUth.trans ((thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith [min_le_right ρ' ρ]) _))
  have hc1 : closure U ⊆ thickening ρ'' (Kf (G (s ω' 0)) (src (s ω' 0))) := hUth.trans ((thickening_subset_of_subset _ q1).trans ((thickening_thickening_subset _ _ _).trans (by rw [add_halves])))
  -- the center for `ω'`
  obtain ⟨h₁, hh₁⟩ := exists_tan (U := U) (hV.2.1.isBounded.subset subset_closure) (F := fun z => G (s ω' 0) z - z ^ 2) (DifferentiableOn.diffContOnCl (((G_diff hσ₁).mono (hc2.trans q2)).sub (by fun_prop))) (by
    refine (nrm_G hδ hσ₁).congr_left fun z => ?_
    ring)
  have hfn : ∀ z ∈ closure U, fn h₁ z = G (s ω' 0) z := fun z hz => by rw [fn_of _ hz, hh₁]; ring
  have hdist : ‖h₁ - h₀‖ ≤ ρ₀ / 4 := tan_dist_le (by positivity) fun z hz => by rw [hfn z hz, b3 z hz]; exact q3 z (hc2 hz)
  have hbs : ball h₁ (ρ₀ / 2) ⊆ ball h₀ ρ₀ := ball_subset_ball' (by rw [dist_eq_norm]; linarith)
  have hsub : ∀ {w : M}, w ∈ Gr Q h₀ e ρ₀ r₁ Λ → w ∈ Gr Q h₁ e (ρ₀ / 2) r₁ Λ := fun hw => ⟨fun h hh => hw.1 h (hbs hh), fun h hh => hw.2 h (hbs hh)⟩
  refine ⟨h₁, hfn, hc1.trans ((thickening_subset_cthickening _ _).trans (cthickening_mono (min_le_right ρ' ρ) _)), fun u n h => ?_⟩
  have hu : ∀ᶠ k in atTop, Win ω m₁ (u k) (n k) := (h m₁).mono fun k hk => hk.trans (hw.mono (le_max_left _ _))
  exact { K := ⟨hδ, hθ, Tr.tw, hC ε hε0 (min_le_left _ _), hτ, hbase, N', hN, le_max_right _ _⟩
          top := h.top, hd := cls_tow hδ hθ T₁ h, fr := hfr hb, uo := hUo, con := hUc, z0 := h0U, qu := hQU, tc := t1, tq := t2, uc := hV.2.1
          us := fun κ σ' hκ hσ' hl => by
            obtain ⟨a1, a2⟩ := lev_tow K T₁ h hκ hl
            have a3 : Cls (y ω' 0) (G σ') (src σ') := limclass TnE.lyu413 hδ hθ (fun k => (u (κ k)).tw.lv.box (n (κ k))) hσ' hl ((cls_tow hδ hθ T₁ h).comp hκ) fun k => (u (κ k)).tw.lv.cls _
            refine ⟨fun z hz => hth σ' hσ' _ a3 ?_, fun z hz => ?_⟩
            · rw [a1]; exact cthickening_mono (min_le_left _ _) _ (thickening_subset_cthickening _ _ (hc1 hz))
            · rw [hfn z hz]
              exact (a2 (cthickening_mono (by linarith [min_le_right ρ' ρ]) _ (thickening_subset_cthickening _ _ (hc1 hz)))).symm
          gr := { hρ := by positivity, hr := Γ.hr, good := fun h hh => Γ.good h (hbs hh)
                  graph := (eventually_nhdsWithin_iff.2 q4).mono fun w hw => hsub hw
                  lim := fun h hh => tendsto_iff_seq_tendsto.2 fun w hw => by
                    have a1 : ∀ᶠ k in atTop, w k ∈ Gr Q h₀ e ρ₀ r₁ Λ := hw.eventually (eventually_nhdsWithin_iff.2 q4)
                    exact Graph.jc Γ hUo hQU t1 t2 (tendsto_nhdsWithin_iff.1 hw).1 a1 (q4.self_of_nhds (.inl (hfr hb))) (tendsto_const_nhds (x := h)) (hbs hh) }
          small := by show ε < ρ₀ / 2 / 2; linarith
          dp := fun s hs y hc R hR hn => hdp s hs y hc R (hR.le le_rfl hε1) hn
          hte := hu.mono fun k hk => (hm₁ _ _ hk).trans hcT }

end MLC.Ar

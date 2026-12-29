module

public import MLC.QbC

@[expose] public section

/-! # Beau bounds for quadratic-like maps

* `beau_box`: **for the maps of any compact box, of type `≤ b`, the deep renormalizations have a modulus that depends on `b` alone.** If not, there are maps `g_k` in the box and levels `n_k → ∞` without the modulus. The levels `n_k, n_k - 1, …` of `g_k`, and those of the polynomials `f_{x_k}` in the same classes, have limits that are two histories with the same classes and letters. By `rig_kf` the two histories have the same maps. So deep in the history of the `g_k` the maps are near those of a history of polynomials, and by `Hi.ren_eq` the map of level `n_k` is an iterate of such a map on a neighborhood of the filled set that depends on `b` alone: the level `n_k` of `g_k` is near a map in the box of the polynomials;
* `exists_nrm`: a quadratic-like map has a normalized multiple;
* `beau`: **beau bounds for all quadratic-like maps.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen
open MLC.Ck (JQL)
open MLC.Mx (ModGe)

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b N : ℕ}

/-- the period of the level `n` from the period of the level `n - j` -/
lemma lp_prd {l ι : ℕ → (𝕋).P} {n : ℕ} : ∀ j ≤ n, (∀ m < j, l (n - m) = ι m) → lp l n = lp l (n - j) * prd ι 0 j := fun j => by
  induction j with
  | zero => intro _ _; simp [prd]
  | succ j ih =>
    intro hj h
    rw [ih (by omega) fun m hm => h m (by omega), show n - j = n - (j + 1) + 1 by omega, lp_succ, show n - (j + 1) + 1 = n - j by omega, h j (by omega), prd_succ, Nat.zero_add]
    ring

/-- orbits near a compact set stay in the sources -/
lemma Cv.orb_src {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {W E : Set ℂ} (C : Cv F g W) (hδ : 0 < δ) {S : ℕ → Co} {s : Co} (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (hW : W ⊆ src s) {a : ℕ → ℂ} {a₀ : ℂ} (ha : Tendsto a atTop (𝓝 a₀))
    (ha₀ : a₀ ≠ 0) (hE : IsCompact E) {P : ℕ} (h : ∀ z ∈ E, ∀ i < P, g^[i] (z / a₀) ∈ W) : ∀ᶠ k in atTop, ∀ z ∈ E, ∀ i < P, (F k)^[i] (z / a k) ∈ src (S k) := by
  have h1 : ∀ i < P, ∀ᶠ k in atTop, ∀ z ∈ E, (F k)^[i] (z / a k) ∈ src (S k) := fun i hi => by
    by_contra hcon
    obtain ⟨φ, hφ, hne⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    push Not at hne
    choose z hz hzd using hne
    obtain ⟨w, hw, ψ, hψ, hl'⟩ := hE.tendsto_subseq hz
    have t := (hφ.comp hψ).tendsto_atTop
    have h2 := (C.sub t).orb (hl'.div (ha.comp t) ha₀) i fun j hj => h w hw j (hj.trans hi)
    obtain ⟨k, hk⟩ := (src_ev hδ (fun k => hS (φ (ψ k))) hs (hl.comp t) h2 (hW (h w hw i hi))).exists
    exact hzd _ hk
  have h2 := (Finset.eventually_all (Finset.range P)).2 fun i hi => h1 i (Finset.mem_range.1 hi)
  filter_upwards [h2] with k hk z hz i hi using hk i (Finset.mem_range.2 hi) z hz

/-- **Two histories with the same classes and letters, the first a limit of levels of polynomials.** They have the same filled set at the level 0; and there is a level `j` such that maps near that of the level `j` of the second have
normalized iterates near the map of level 0 of the first, on a neighborhood of the filled set that depends on `N₀` alone. -/
theorem hist_deep {B₀ δ₀ θ₀ B₁ δ₁ θ₁ : ℝ} {N₀ : ℕ} {σ σ' : ℕ → Co} {a a' : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} {n : ℕ → ℕ} (hδ₀ : 0 < δ₀) (hθ₀ : θ₀ < 1) (hδ₁ : 0 < δ₁) (hθ₁ : θ₁ < 1)
    (P : ∀ m, Pr b B₀ δ₀ θ₀ (ι m) (σ (m + 1)) (σ m) (y (m + 1)) (y m) (a m)) (H₀ : Hi b B₀ δ₀ θ₀ N₀ σ a y ι) (Λ : Lm b B₀ δ₀ θ₀ σ a x l S d n) (P' : ∀ m, Pr b B₁ δ₁ θ₁ (ι m) (σ' (m + 1)) (σ' m) (y (m + 1)) (y m) (a' m)) :
    Kf (G (σ' 0)) (src (σ' 0)) = Kf (G (σ 0)) (src (σ 0)) ∧ (∃ O, IsOpen O ∧ Kf (G (σ 0)) (src (σ 0)) ⊆ O ∧ EqOn (G (σ 0)) (G (σ' 0)) O) ∧ ∃ j, ∀ (S' : ℕ → Co) (F : ℕ → ℂ → ℂ), (∀ k, S' k ∈ Box B₁ δ₁ θ₁) → Tendsto S' atTop (𝓝 (σ' j)) → (∀ k, EqOn (G (S' k)) (F k) (src (S' k))) →
      Cv (fun k => ren (prd ι 0 j) (F k)) (G (σ 0)) (Stay (G (σ 0)) (src (σ 0)) (2 * N₀ + 2)) ∧ ∀ᶠ k in atTop, ∀ z ∈ closure (Stay (G (σ 0)) (src (σ 0)) (2 * N₀ + 2 + 1)), ∀ i < prd ι 0 j, (F k)^[i] (z / ar (prd ι 0 j) (F k)) ∈ src (S' k) := by
  set B₂ := max B₀ B₁
  set δ₂ := min δ₀ δ₁
  set θ₂ := max θ₀ θ₁
  have hδ₂ : 0 < δ₂ := lt_min hδ₀ hδ₁
  have hθ₂ : θ₂ < 1 := max_lt hθ₀ hθ₁
  obtain ⟨N, hN⟩ := hi_of_pr b B₂ hδ₂ hθ₂
  have H := hN _ _ _ _ fun m => (P m).up_box (le_max_left B₀ B₁) (min_le_left δ₀ δ₁) (le_max_left θ₀ θ₁)
  have H' := hN _ _ _ _ fun m => (P' m).up_box (le_max_right B₀ B₁) (min_le_right δ₀ δ₁) (le_max_right θ₀ θ₁)
  have Λ₂ : Lm b B₂ δ₂ θ₂ σ a x l S d n := ⟨fun k => (Λ.tw k).up_box (le_max_left B₀ B₁) (min_le_left δ₀ δ₁) (le_max_left θ₀ θ₁), Λ.top, Λ.lim, Λ.lima⟩
  have R : ∀ m, (∀ᶠ z in 𝓝 0, G (σ m) z = G (σ' m) z) ∧ Kf (G (σ m)) (src (σ m)) ⊆ Kf (G (σ' m)) (src (σ' m)) := fun m => rig_kf hδ₂ hθ₂ (H.shift m) (Λ₂.shift m) (H'.shift m)
  obtain ⟨n', hn'⟩ := stay_unif hδ₂ hθ₂ H.box H'.box H.cls H.bty fun m => (R m).2
  have hge : ∀ m, EqOn (G (σ m)) (G (σ' m)) (Stay (G (σ m)) (src (σ m)) n') := fun m => germ_stay hθ₂ (H.box m) (H'.box m) (H.cls m).1 (R m).1 (hn' m)
  refine ⟨?_, ⟨_, (stay_dom (H.ql hθ₂ 0) (H.cls 0).1 n').1, kf_stay n', hge 0⟩, n', fun S' F hS' hl hF => ?_⟩
  · have h1 := stay_ql (H.ql hθ₂ 0) (H.cls 0).1 n'
    have h2 : EqOn (G (σ 0)) (G (σ' 0)) (Stay (G (σ 0)) (src (σ 0)) (n' + 1)) := (hge 0).mono (stay_mono (Nat.le_succ _))
    have h3 : Kf (G (σ' 0)) (Stay (G (σ 0)) (src (σ 0)) (n' + 1)) = Kf (G (σ 0)) (src (σ 0)) := by
      rw [← Kf_congr h2]; exact Subset.antisymm (fun z hz i => hz i 0 (Nat.zero_le _)) fun z hz i => kf_stay _ (kf_iter hz i)
    rw [kf_same (H'.ql hθ₂ 0) (h1.congr h2) (by rw [h3]; exact (H.cls 0).1) (by rw [h3]; exact (R 0).2.trans Kf_subset), h3]
  have hj : n' < prd ι 0 n' := prd_lt ι 0 n'
  have C0 : Cv F (G (σ' n')) (src (σ' n')) := box_cv' hδ₁ hS' (P' n').b₁ hl hF
  have hWo := (stay_dom (H.ql hθ₂ n') (H.cls n').1 n').1
  have C1 : Cv F (G (σ n')) (Stay (G (σ n')) (src (σ n')) n') := (C0.mono (hn' n') hWo).eqg (hge n').symm
  obtain ⟨r1, r2⟩ := H₀.ren_eq hδ₀ hθ₀ n'
  have hA : ar (prd ι 0 n') (G (σ n')) ≠ 0 := by rw [r1]; exact H₀.scl_ne 0 n'
  have ho : ∀ z ∈ Stay (G (σ 0)) (src (σ 0)) (2 * N₀ + 2), ∀ i < prd ι 0 n', (G (σ n'))^[i] (z / ar (prd ι 0 n') (G (σ n'))) ∈ Stay (G (σ n')) (src (σ n')) n' := fun z hz i hi => by
    rw [r1]; exact stay_mono hj.le ((H₀.twice n' hz).1 i hi)
  have h00 : ∀ i < prd ι 0 n', (G (σ n'))^[i] 0 ∈ Stay (G (σ n')) (src (σ n')) n' := fun i _ => kf_stay n' (kf_iter (H.cls n').1 i)
  have hP1 : 1 ≤ prd ι 0 n' := (Nat.zero_le _).trans_lt hj
  obtain ⟨hE, hEs⟩ := stay_clos (H₀.ql hθ₀ 0) (H₀.cls 0).1 (2 * N₀ + 2)
  exact ⟨(C1.ren hP1 h00 hA (stay_dom (H₀.ql hθ₀ 0) (H₀.cls 0).1 (2 * N₀ + 2)).1 ho).eqg r2, C1.orb_src hδ₁ hS' (P' n').b₁ hl (hn' n') (C1.ar h00 hP1) hA hE fun z hz => ho z (hEs hz)⟩

/-- limits of levels of polynomials -/
lemma lm_lim (hδ : 0 < δ) {x : ℕ → M} {l : ℕ → ℕ → (𝕋).P} {S : ℕ → ℕ → Co} {d : ℕ → ℕ → M} {n : ℕ → ℕ} {σ : ℕ → Co} {y : ℕ → M} {a : ℕ → ℂ} {ι : ℕ → (𝕋).P} (T : ∀ k, Tw b B δ θ (x k) (l k) (S k) (d k)) (hn : Tendsto n atTop atTop)
    (P : ∀ m, Pr b B δ θ (ι m) (σ (m + 1)) (σ m) (y (m + 1)) (y m) (a m)) (hS : ∀ m, Tendsto (fun k => S k (n k - m)) atTop (𝓝 (σ m))) (hl : ∀ m, ∀ᶠ k in atTop, l k (n k - m) = ι m) : Lm b B δ θ σ a x l S d n := by
  refine ⟨T, hn, hS, fun m => ?_⟩
  have h1 := (box_cv hδ (fun k => (T k).lv.box (n k - (m + 1))) (P m).b₀ (hS (m + 1))).ar (q := (𝕋).period (ι m)) (fun j _ => (P m).c₀.1 j) (two_pos.trans_le ((𝕋).two_le_period _))
  rw [(P m).ar]
  refine h1.congr' ?_
  filter_upwards [hl m, hn.eventually_ge_atTop (m + 1)] with k k1 k2
  have e : n k - m = n k - (m + 1) + 1 := by omega
  rw [k1, ar_eq ((T k).lv.box _) ((T k).lv.cls _).1 fun _ _ => rfl, e, ar_eq ((T k).lv.box _) ((T k).lv.cls _).1 ((T k).lv.eq (n k - (m + 1)))]

/-- the level `n` from the level `n₀ + L` of a chain, with the orbits -/
lemma Tg.lvl {s : Co} {U : Set ℂ} {B₁ δ₁ θ₁ : ℝ} {x : M} {l : ℕ → (𝕋).P} {n₀ n L P : ℕ} {S : ℕ → Co} {d : ℕ → M} (T : Tg b B₁ δ₁ θ₁ (G s) U x l n₀ S d) (hs : s ∈ Box B δ θ) (h0 : 0 ∈ Kf (G s) (src s)) (hP : 1 ≤ P) (hp : lp l n = lp l (n₀ + L) * P)
    (hAn : ar (lp l n) (G s) ≠ 0) : ren (lp l n) (G s) = ren P (ren (lp l (n₀ + L)) (G s)) ∧
      ∀ z, (∀ i < P, (ren (lp l (n₀ + L)) (G s))^[i] (z / ar P (ren (lp l (n₀ + L)) (G s))) ∈ src (S L)) → ∀ i < lp l n, (G s)^[i] ((ar (lp l n) (G s))⁻¹ * z) ∈ U := by
  set g := G s with hg
  set p₁ := lp l (n₀ + L) with hp₁
  have hA₁ : ar p₁ g ≠ 0 := T.ne _
  have hmul : ar (lp l n) g = ar p₁ g * ar P (ren p₁ g) := by rw [hp]; exact ar_mul hs h0 (lp_pos _ _) hP hA₁
  refine ⟨by rw [hp]; exact ren_mul hs h0 (lp_pos _ _) hP hA₁, fun z hz i hi => ?_⟩
  have hp0 : 0 < p₁ := lp_pos _ _
  have h1 := hz _ (Nat.div_lt_of_lt_mul (by rwa [← hp]) : i / p₁ < P)
  have hF0 : ar P (ren p₁ g) ≠ 0 := fun h => hAn (by rw [hmul, h, mul_zero])
  have h2 := T.orb _ _ h1 (i % p₁) (Nat.mod_lt _ hp0).le
  have e3 : z / ar P (ren p₁ g) = ar p₁ g * ((ar (lp l n) g)⁻¹ * z) := by rw [hmul]; field_simp
  have e4 : ∀ w, (ren p₁ g)^[i / p₁] (ar p₁ g * w) = ar p₁ g * (g^[p₁])^[i / p₁] w := fun w => by
    have := sc_iterate (inv_ne_zero hA₁) g^[p₁] (i / p₁) (ar p₁ g * w)
    rwa [inv_inv, inv_mul_cancel_left₀ hA₁] at this
  rw [e3, e4, inv_mul_cancel_left₀ hA₁, ← iterate_mul, ← iterate_add_apply, Nat.mod_add_div] at h2
  exact h2

/-- **beau bounds, for the maps of a compact box** -/
theorem beau_box (b : ℕ) : ∃ ν > 0, ∀ {B δ θ : ℝ}, 0 < δ → θ < 1 → ∃ n₁ : ℕ, ∀ s ∈ Box B δ θ, ∀ (x : M) (l : ℕ → (𝕋).P), Cls x (G s) (src s) → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁,
    ∃ (X Y : Set ℂ) (d : M), JQL (G s)^[lp l n] X Y ∧ ModGe X Y ν ∧ (∀ z ∈ Y, ∀ i < lp l n, (G s)^[i] z ∈ src s) ∧ Cls d (G s)^[lp l n] X ∧ (𝕋).comp ((𝕋).pre l (n + 1)) d = x := by
  obtain ⟨B₀, δ₀, θ₀, hδ₀, hθ₀, hT⟩ := exists_lv b
  obtain ⟨N₀, hN₀⟩ := hi_of_pr b B₀ hδ₀ hθ₀
  obtain ⟨ε, hε, r₃, ν, hν, hR⟩ := near_rs (B := B₀) hδ₀ hθ₀ (2 * N₀ + 2 + 1)
  refine ⟨ν, hν, fun {B δ θ} hδ hθ => ?_⟩
  obtain ⟨B₁, δ₁, θ₁, n₀, hδ₁, hθ₁, hTg⟩ := exists_tg (B := B) b hδ hθ
  by_contra! hcon
  choose s hs x l hc hl hb n hn hne using hcon
  choose S d T using fun k => hT (x k) (l k) (hl k) (hb k)
  choose S' d' T' using fun k => hTg (s k) (hs k) (x k) (l k) (hc k) (hl k) (hb k)
  have hd : ∀ k L, d' k L = d k L := fun k L => (𝕋).comp_injective _ (((T' k).comp L).trans ((T k).comp L).symm)
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  -- the limits of the levels
  obtain ⟨φ₁, σ, y, ι, hφ₁, P, L1⟩ := hist_pr hδ₀ hθ₀ hb (S := S) (d := d) (fun k L => by have := (T k).pr L; rwa [this.ar] at this) hnt
  obtain ⟨φ₂, σ', y', ι', hφ₂, P', L2⟩ := hist_pr hδ₁ hθ₁ (l := fun k L => l (φ₁ k) (n₀ + L)) (fun k L => hb _ _) (S := fun k => S' (φ₁ k)) (d := fun k L => d' (φ₁ k) (n₀ + L)) (fun k L => (T' (φ₁ k)).pr L)
    (n := fun k => n (φ₁ k) - n₀) ((tendsto_sub_atTop_nat n₀).comp (hnt.comp hφ₁.tendsto_atTop))
  have hψ : Tendsto (fun k => φ₁ (φ₂ k)) atTop atTop := (hφ₁.comp hφ₂).tendsto_atTop
  have hnψ : Tendsto (fun k => n (φ₁ (φ₂ k))) atTop atTop := hnt.comp hψ
  have hix : ∀ m, ∀ᶠ k in atTop, n₀ + (n (φ₁ (φ₂ k)) - n₀ - m) = n (φ₁ (φ₂ k)) - m := fun m => by filter_upwards [hnψ.eventually_ge_atTop (n₀ + m)] with k hk; omega
  obtain rfl : y' = y := funext fun m => by
    refine tendsto_nhds_unique (L2 m).2.1 (((L1 m).2.1.comp hφ₂.tendsto_atTop).congr' ?_)
    filter_upwards [hix m] with k hk
    simp only [comp_apply]; rw [hk, hd]
  obtain rfl : ι' = ι := funext fun m => by
    obtain ⟨k, k1, k2, k3⟩ := ((hix m).and ((L2 m).2.2.and (hφ₂.tendsto_atTop.eventually (L1 m).2.2))).exists
    rw [← k2, ← k3, k1]
  have Λ := lm_lim hδ₀ (fun k => T (φ₁ (φ₂ k))) hnψ P (fun m => (L1 m).1.comp hφ₂.tendsto_atTop) fun m => hφ₂.tendsto_atTop.eventually (L1 m).2.2
  have H₀ := hN₀ _ _ _ _ P
  obtain ⟨hK, -, n', hD⟩ := hist_deep hδ₀ hθ₀ hδ₁ hθ₁ P H₀ Λ P'
  obtain ⟨C2, ev2⟩ := hD (fun k => S' (φ₁ (φ₂ k)) (n (φ₁ (φ₂ k)) - n₀ - n')) (fun k => ren (lp (l (φ₁ (φ₂ k))) (n₀ + (n (φ₁ (φ₂ k)) - n₀ - n'))) (G (s (φ₁ (φ₂ k))))) (fun k => ((T' _).pr _).b₀) (L2 n').1 fun k => (T' _).eq _
  obtain ⟨hE, hEs⟩ := stay_clos (H₀.ql hθ₀ 0) (H₀.cls 0).1 (2 * N₀ + 2)
  have ev1 := C2.nr hE hEs hε
  have ev3 : ∀ᶠ k in atTop, ∀ m ∈ Finset.range n', l (φ₁ (φ₂ k)) (n (φ₁ (φ₂ k)) - m) = ι' m := (Finset.eventually_all _).2 fun m _ => hφ₂.tendsto_atTop.eventually (L1 m).2.2
  obtain ⟨n₃, ev4⟩ := stay_sub hδ₁ hθ₁ (S := fun k => S' (φ₁ (φ₂ k)) (n (φ₁ (φ₂ k)) - n₀)) (fun k => ((T' _).pr _).b₀) (P' 0).b₁ (L2 0).1 (stay_dom (H₀.ql hθ₀ 0) (H₀.cls 0).1 r₃).1 (by rw [hK]; exact kf_stay r₃)
  obtain ⟨k, k1, k2, k3, k4, k5⟩ := (ev1.and (ev2.and (ev3.and (ev4.and (hnψ.eventually_ge_atTop (n₀ + n')))))).exists
  -- one good level
  clear ev1 ev2 ev3 ev4
  set κ := φ₁ (φ₂ k)
  have e0 : n₀ + (n κ - n₀) = n κ := by omega
  have h0 := (hc κ).1
  have hp : lp (l κ) (n κ) = lp (l κ) (n₀ + (n κ - n₀ - n')) * prd ι' 0 n' := by
    rw [lp_prd n' (by omega) fun m hm => k3 m (Finset.mem_range.2 hm), show n₀ + (n κ - n₀ - n') = n κ - n' by omega]
  have hAn : ar (lp (l κ) (n κ)) (G (s κ)) ≠ 0 := by have := (T' κ).ne (n κ - n₀); rwa [e0] at this
  obtain ⟨hren, horb⟩ := (T' κ).lvl (hs κ) h0 ((Nat.zero_le _).trans_lt (prd_lt ι' 0 n')) hp hAn
  set g := G (s κ) with hg
  have hNr : Nr (2 * N₀ + 2 + 1) ε (σ 0) (ren (lp (l κ) (n κ)) g) := by
    rw [hren]; exact ⟨fun z hz => (k1 z (subset_closure hz)).1.differentiableWithinAt, fun z hz => (k1 z (subset_closure hz)).2⟩
  obtain ⟨U, V, q1, q2, -, q4, X, Y, q5, q6, q7, q8⟩ := hR (σ 0) (P 0).b₁ (y' 0) (P 0).c₁ _ hNr (nrm_ren hδ hθ (hs κ) h0 (lp_pos _ _) hAn)
  have Pn := (T' κ).pr (n κ - n₀)
  have heq := (T' κ).eq (n κ - n₀)
  rw [e0] at heq
  have hK1 := Kf_congr heq
  have hkf : Kf (ren (lp (l κ) (n κ)) g) U = Kf (ren (lp (l κ) (n κ)) g) (src (S' κ (n κ - n₀))) :=
    kf_same q1 ((ql_G hθ₁ Pn.b₀).congr heq) (by rw [← hK1]; exact Pn.c₀.1) (by rw [← hK1]; exact (kf_stay n₃).trans (k4.trans q2))
  have hcl : Cls (d' κ (n₀ + (n κ - n₀))) (ren (lp (l κ) (n κ)) g) X := Pn.c₀.transfer (by rw [q6, hkf, hK1]) (isOpen_unif (unif_src Pn.b₀)) Kf_subset heq
  rw [e0] at hcl
  have hback : sc (ar (lp (l κ) (n κ)) g) (ren (lp (l κ) (n κ)) g) = g^[lp (l κ) (n κ)] := funext fun z => by
    rw [sc, ren, sc, inv_inv, inv_mul_cancel_left₀ hAn, inv_mul_cancel_left₀ hAn]
  have J := jql_sc hAn q5
  have hc' := hcl.sc hAn
  rw [hback] at J hc'
  refine hne κ _ _ _ J (modGe_pre hAn q7) (fun z hz i hi => ?_) hc' ((T' κ).comp _)
  have h1 := horb _ (k2 _ (subset_closure (q4 (q8 hz)))) i hi
  rwa [inv_mul_cancel_left₀ hAn] at h1

/-! ## The normalization -/

/-- a quadratic-like map has a nondegenerate critical point at `0` -/
theorem exists_nrm {g : ℂ → ℂ} {U V : Set ℂ} (h : QL g U V) : ∃ a : ℂ, a ≠ 0 ∧ Nrm (sc a g) := by
  have hg := h.diff
  have hU := h.isOpen.mem_nhds h.zero_mem
  obtain ⟨⟨ψ, φ, u1, u2, u3⟩, -⟩ := h
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ' := Koebe.deriv_ne_zero_of_injOn isOpen_ball u1.diff u1.inj b0
  have hφ' := Koebe.deriv_ne_zero_of_injOn isOpen_ball u2.diff u2.inj b0
  have hgA : AnalyticAt ℂ g 0 := hg.analyticAt hU
  have dψ : ∀ t ∈ ball (0 : ℂ) 1, HasDerivAt ψ (deriv ψ t) t := fun t ht => (u1.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have dφ : ∀ t ∈ ball (0 : ℂ) 1, HasDerivAt φ (deriv φ t) t := fun t ht => (u2.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
  have mU : ∀ t ∈ ball (0 : ℂ) 1, ψ t ∈ U := fun t ht => by rw [← u1.image]; exact mem_image_of_mem _ ht
  have hUo : IsOpen U := by rw [← u1.image]; exact isOpen_unif ⟨u1.diff, u1.inj, rfl, u1.zero⟩
  have key : ∀ t ∈ ball (0 : ℂ) 1, deriv g (ψ t) * deriv ψ t = deriv φ (t ^ 2) * (2 * t) := fun t ht => by
    have h1 := ((hg.differentiableAt (hUo.mem_nhds (mU t ht))).hasDerivAt).comp t (dψ t ht)
    have h2 := HasDerivAt.comp (h₂ := φ) (h := fun t : ℂ => t ^ 2) t (dφ _ (sq_mem_ball ht)) (hasDerivAt_pow 2 t)
    have h3 : (g ∘ ψ) =ᶠ[𝓝 t] φ ∘ fun t => t ^ 2 := by filter_upwards [isOpen_ball.mem_nhds ht] with u hu using u3 u hu
    have := h1.unique (h2.congr_of_eventuallyEq h3)
    simpa using this
  have g1 : deriv g 0 = 0 := by
    have := key 0 b0
    rw [u1.zero, mul_zero, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hψ'
  -- the second derivative
  have a1 : HasDerivAt (fun t => deriv g (ψ t) * deriv ψ t) (deriv (deriv g) 0 * deriv ψ 0 * deriv ψ 0) 0 := by
    have c1 : HasDerivAt (deriv g) (deriv (deriv g) 0) (ψ 0) := by rw [u1.zero]; exact hgA.deriv.differentiableAt.hasDerivAt
    have c2 := (c1.comp 0 (dψ 0 b0)).mul ((u1.diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds b0)).hasDerivAt
    exact c2.congr_deriv (by simp only [comp_apply, u1.zero, g1, zero_mul, add_zero])
  have a2 : HasDerivAt (fun t : ℂ => deriv φ (t ^ 2) * (2 * t)) (2 * deriv φ 0) 0 := by
    have c0 : HasDerivAt (deriv φ) (deriv (deriv φ) 0) ((0 : ℂ) ^ 2) := by
      rw [zero_pow two_ne_zero]; exact ((u2.diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds b0)).hasDerivAt
    have c2 := (HasDerivAt.comp (h₂ := deriv φ) (h := fun t : ℂ => t ^ 2) 0 c0 (hasDerivAt_pow 2 (0 : ℂ))).mul ((hasDerivAt_id (0 : ℂ)).const_mul 2)
    exact c2.congr_deriv (by simp only [comp_apply, id, mul_zero, zero_add, mul_one, zero_pow two_ne_zero]; ring)
  have a3 := a1.unique (a2.congr_of_eventuallyEq (by filter_upwards [isOpen_ball.mem_nhds b0] with t ht using key t ht))
  have hD : deriv (deriv g) 0 ≠ 0 := fun h => by
    rw [h, zero_mul, zero_mul] at a3
    exact mul_ne_zero two_ne_zero hφ' a3.symm
  set a : ℂ := 2 / deriv (deriv g) 0 with ha
  have ha0 : a ≠ 0 := div_ne_zero two_ne_zero hD
  have d1 : deriv (sc a g) = fun z => deriv g (a * z) := funext fun z => by
    rw [show sc a g = fun z => a⁻¹ * g (a * z) from rfl, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, inv_mul_cancel_left₀ ha0]
  refine ⟨a, ha0, Ly.nrm_of ?_ ?_ ?_⟩
  · have : AnalyticAt ℂ g (a * 0) := by rwa [mul_zero]
    exact analyticAt_const.mul (this.comp (analyticAt_const.mul analyticAt_id))
  · rw [d1]; simp only [mul_zero, g1]
  · rw [d1, deriv_comp_mul_left, mul_zero, smul_eq_mul, ha, div_mul_cancel₀ _ hD]

/-! ## The theorem -/

/-- **Beau bounds.** For each `b` there is a modulus `ν > 0`, and for each `μ > 0` a depth `n₁`, such that for every quadratic-like map `g : U → V` with modulus at least `μ`, in the class of a parameter `x` that is infinitely renormalizable with periods at most `b`,
every renormalization of `g` of a level `n ≥ n₁` has a quadratic-like restriction `X → Y` between Jordan disks with modulus at least `ν`. -/
theorem beau (b : ℕ) : ∃ ν > 0, ∀ μ > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (U V : Set ℂ), QL g U V → ModGe U V μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g U → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁,
    ∃ (X Y : Set ℂ) (d : M), JQL g^[lp l n] X Y ∧ ModGe X Y ν ∧ (∀ z ∈ Y, ∀ i < lp l n, g^[i] z ∈ U) ∧ Cls d g^[lp l n] X ∧ (𝕋).comp ((𝕋).pre l (n + 1)) d = x := by
  obtain ⟨ν, hν, H⟩ := beau_box b
  refine ⟨ν, hν, fun μ hμ => ?_⟩
  obtain ⟨B, δ, θ, hδ, hθ, hbox⟩ := box_of hμ
  obtain ⟨n₁, H⟩ := H (B := B) hδ hθ
  refine ⟨n₁, fun g U V hQ hM x l hc hl hb n hn => ?_⟩
  obtain ⟨a, ha, hN⟩ := exists_nrm hQ
  obtain ⟨m, hm, hm'⟩ := modGe_pre ha hM
  have hca := hc.sc ha
  obtain ⟨s, hs, s1, -, s3, s4⟩ := hbox _ _ _ m (hQ.sc ha) hN hm' hm hca.1
  have hcs : Cls x (G s) (src s) := hca.transfer s4 (isOpen_unif (unif_src hs)) (by rw [← s4]; exact Kf_subset) s3.symm
  obtain ⟨X, Y, d, J, j1, j2, j3, j4⟩ := H s hs x l hcs hl hb n hn
  have hi := inv_ne_zero ha
  -- the iterates of `G s` on `Y` are those of the scaled map
  have hit : ∀ z ∈ Y, ∀ i ≤ lp l n, (G s)^[i] z = (sc a g)^[i] z := fun z hz i hi => (iter_eqOn s3 i fun j hj => j2 z hz j (hj.trans_le hi)).symm
  have hsc : ∀ i z, (sc a g)^[i] z = a⁻¹ * g^[i] (a * z) := fun i z => sc_iterate ha g i z
  have hback : sc a⁻¹ (sc a g)^[lp l n] = g^[lp l n] := funext fun z => by rw [sc, hsc, inv_inv, mul_inv_cancel_left₀ ha, mul_inv_cancel_left₀ ha]
  have J' := jql_sc hi (jql_congr J fun z hz => hit z hz _ le_rfl)
  have hXY := J.ql.subset
  have hc' : Cls d (sc a g)^[lp l n] X := j3.transfer (Kf_congr fun z hz => (hit z (hXY hz) _ le_rfl).symm) J.ql.isOpen Kf_subset fun z hz => hit z (hXY hz) _ le_rfl
  have hc'' := hc'.sc hi
  rw [hback] at J' hc''
  refine ⟨_, _, d, J', modGe_pre hi j1, fun z hz i hi' => ?_, hc'', j4⟩
  have h1 := s1 (j2 _ hz i hi')
  rw [hit _ hz i hi'.le, hsc, mul_inv_cancel_left₀ ha] at h1
  have h2 : a * (a⁻¹ * g^[i] z) ∈ U := h1
  rwa [mul_inv_cancel_left₀ ha] at h2

end MLC.Ar

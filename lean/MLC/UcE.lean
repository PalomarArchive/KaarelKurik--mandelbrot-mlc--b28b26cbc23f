module

public import MLC.UcD
public import MLC.CpJ

@[expose] public section

/-! # Limits of the renormalizations along a two-sided word with infinitely many primitive letters

`ω : ℤ → P` is a two-sided word; `wl ω n` is the word that begins with the letter `ω (-n)`, `par ω n` the parameter with these letters, `FF ω n` its normalized renormalization after the letters `ω (-n), …, ω 0`.

* `ff_cmp`: by the contraction, `FF ω m` and `FF ω n` differ by at most `C l ^ pc ω n` on a disk, where `pc ω n` is the number of primitive letters among `ω (-n), …, ω (-1)`;
* `lim_ex`: the limit exists as a normalized quadratic-like map in a compact box, in the class of the parameter with the letters `ω 1, ω 2, …`;
* `attr`: it attracts the renormalizations of all quadratic-like maps with the letters of `ω`.

There is no bound on the periods, and no compactness of the set of words. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.Tun
open MLC.LitRen (SameOrb)
open MLC.Ar (cf nm Wn cf_sc nm_sc box_cv)
open MLC.Mx (ModGe lvl_add)

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Words -/

/-- every sequence of letters has a parameter -/
theorem exists_itin (l : ℕ → (𝕋).P) : ∃ x : M, (𝕋).Itin x l := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : ∀ w : List (𝕋).P, IsCompact ((𝕋).copy w) := fun w => isCompact_range (SatFam.comp_cont (𝕋) w)
  obtain ⟨c, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n => (𝕋).copy ((𝕋).pre l n)) (fun n => by
    rw [(𝕋).pre_add]; exact (𝕋).copy_append_subset _ _) (fun n => ⟨_, ⟨0, zero_mem_M⟩, rfl⟩) (hc _) fun n => (hc _).isClosed
  exact ⟨c, fun n => mem_iInter.1 h n⟩

/-- the renormalization at the level `s ≥ 1` of an itinerary -/
lemma lvl_hres {x : M} {a : ℕ → (𝕋).P} (h : (𝕋).Itin x a) (s : ℕ) : ∃ d : M, HRes x ((𝕋).lvlPeriod a (s + 1)) d ∧ (𝕋).Itin d fun k => a (s + 1 + k) := by
  obtain ⟨d, t, t', r, τ, -, T, h1, h2, h3⟩ := Mx.lvl_tuned h s
  exact ⟨d, by rw [← h1]; exact T.cls d (.inl h2), h3⟩

variable {ω ω' : ℤ → (𝕋).P} {n m : ℕ}

/-- the word that begins with the letter `ω (-n)` -/
def wl (ω : ℤ → (𝕋).P) (n : ℕ) : ℕ → (𝕋).P := fun j => ω (j - n)

/-- the parameter with the letters `ω (-n), ω (1 - n), …` -/
def par (ω : ℤ → (𝕋).P) (n : ℕ) : M := (exists_itin (wl ω n)).choose

lemma par_itin (ω : ℤ → (𝕋).P) (n : ℕ) : (𝕋).Itin (par ω n) (wl ω n) := (exists_itin (wl ω n)).choose_spec

/-- the number of primitive letters among `ω (-n), …, ω (-1)` -/
def pc (ω : ℤ → (𝕋).P) (n : ℕ) : ℕ := pct (wl ω n) n

/-- the period of the letters `ω (-n), …, ω 0` -/
def Np (ω : ℤ → (𝕋).P) (n : ℕ) : ℕ := (𝕋).lvlPeriod (wl ω n) (n + 1)

lemma wl_shift (h : n ≤ m) : (fun k => wl ω m (m - n + k)) = wl ω n := funext fun k => by rw [wl, wl]; congr 1; push_cast [h]; ring

lemma pc_split (h : n ≤ m) : pc ω m = pct (wl ω m) (m - n) + pc ω n := by
  classical
  have e : pc ω m = pct (wl ω m) (m - n + n) := by rw [pc, Nat.sub_add_cancel h]
  rw [e, pct, Nat.count_add, pct, pc, pct]
  congr 1
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  ext k
  simp only [Finset.mem_filter, congrFun (wl_shift (ω := ω) h) k]

lemma pc_mono (h : n ≤ m) : pc ω n ≤ pc ω m := by rw [pc_split h]; exact Nat.le_add_left _ _

lemma pc_le (h : n ≤ m) : pc ω m ≤ m - n + pc ω n := by
  classical
  rw [pc_split h]; exact Nat.add_le_add_right (Nat.count_le (p := fun i => ¬ (𝕋).satellite (wl ω m i))) _

/-- the letter `ω (-n - 1)` is primitive -/
def Gd (ω : ℤ → (𝕋).P) (n : ℕ) : Prop := ¬ (𝕋).satellite (ω (-n - 1))

lemma pc_gd (h : Gd ω n) : pc ω (n + 1) = pc ω n + 1 := by
  classical
  rw [pc_split (Nat.le_succ n), Nat.add_comm]
  congr 1
  have : ¬ (𝕋).satellite (wl ω (n + 1) 0) := by rw [wl]; unfold Gd at h; convert h using 3; push_cast; ring
  rw [show n.succ - n = 1 by omega, pct, Nat.count_succ, Nat.count_zero, ite_eq_left this]

lemma pc_not (h : ¬ Gd ω n) : pc ω (n + 1) = pc ω n := by
  classical
  rw [pc_split (Nat.le_succ n)]
  have : ¬ ¬ (𝕋).satellite (wl ω (n + 1) 0) := by rw [wl]; unfold Gd at h; convert h using 4; push_cast; ring
  rw [show n.succ - n = 1 by omega, pct, Nat.count_succ, Nat.count_zero, ite_eq_right this, Nat.zero_add]

/-- the last primitive letter before a place -/
lemma good_below : ∀ N : ℕ, 0 < pc ω (N + 1) → ∃ n ≤ N, Gd ω n ∧ pc ω n + 1 = pc ω (N + 1)
  | N, h => by
    by_cases hg : Gd ω N
    · exact ⟨N, le_rfl, hg, (pc_gd hg).symm⟩
    · rw [pc_not hg] at h ⊢
      cases N with
      | zero => simp [pc, pct] at h
      | succ N => obtain ⟨n, h1, h2, h3⟩ := good_below N h; exact ⟨n, h1.trans (Nat.le_succ _), h2, h3⟩

/-- **admissible words**: the letter `ω 0` is primitive, and infinitely many letters of the past are primitive -/
structure Adw (ω : ℤ → (𝕋).P) : Prop where
  zero : ¬ (𝕋).satellite (ω 0)
  inf : ∀ k : ℕ, ∃ n ≥ k, Gd ω n

lemma Adw.top (H : Adw ω) : ∀ k : ℕ, ∃ N, k ≤ pc ω N
  | 0 => ⟨0, Nat.zero_le _⟩
  | k + 1 => by
    obtain ⟨N, hN⟩ := H.top k
    obtain ⟨n, h1, h2⟩ := H.inf N
    exact ⟨n + 1, by rw [pc_gd h2]; exact Nat.succ_le_succ (hN.trans (pc_mono h1))⟩

/-- good places with many primitive letters after them -/
lemma Adw.good (H : Adw ω) (k K : ℕ) : ∃ n ≥ K, Gd ω n ∧ k ≤ pc ω n := by
  obtain ⟨N, hN⟩ := H.top k
  obtain ⟨n, h1, h2⟩ := H.inf (max N K)
  exact ⟨n, (le_max_right _ _).trans h1, h2, hN.trans (pc_mono ((le_max_left _ _).trans h1))⟩

/-- the normalized renormalization of the polynomial `par ω n` after the letters `ω (-n), …, ω 0` -/
def FF (ω : ℤ → (𝕋).P) (n : ℕ) : ℂ → ℂ := nm (f (par ω n))^[Np ω n]

/-- the letters of the past and the later ones -/
lemma Np_split (h : n < m) : Np ω m = (𝕋).lvlPeriod (wl ω m) (m - n - 1 + 1) * Np ω n := by
  have e : m + 1 = m - n + (n + 1) := by omega
  rw [Np, e, lvl_add, wl_shift h.le, Np, show m - n - 1 + 1 = m - n by omega]

/-! ## 2. The comparison -/

/-- polynomials have an absolute modulus -/
lemma quad_mod : ∃ μ > 0, ∀ x : M, ∃ A B, QL (f x) A B ∧ ModGe A B μ ∧ Cls x (f x) A :=
  ⟨qm 0 / 2, half_pos (qm_pos _), fun x => by obtain ⟨A, B, J, h1, -, -, h2, -⟩ := quad_jql 0 x; exact ⟨A, B, J.ql, h1, h2⟩⟩

/-- the constants of this file: `ν` for the beau bounds, `l`, `ρ` for the contraction -/
structure Cst (ν l ρ : ℝ) : Prop where
  hν : 0 < ν
  hl : 0 < l ∧ l < 1
  hρ : 0 < ρ
  /-- beau bounds -/
  ren : ∀ μ > 0, ∃ P₀ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ (x : M) (a : ℕ → (𝕋).P), Cls x g X → (𝕋).Itin x a → ∀ s ≥ P₀, ¬ (𝕋).satellite (a s) → ∀ y : M, (𝕋).Itin y (fun k => a (s + 1 + k)) →
    ∃ X' Y', QL g^[(𝕋).lvlPeriod a (s + 1)] X' Y' ∧ ModGe X' Y' ν ∧ Cls y g^[(𝕋).lvlPeriod a (s + 1)] X' ∧ ∀ z ∈ X', ∀ i < (𝕋).lvlPeriod a (s + 1), g^[i] z ∈ X
  /-- contraction -/
  exp : ∀ μ > 0, ∃ (k₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (x : M) (a : ℕ → (𝕋).P), (𝕋).Itin x a → ∀ n, ¬ (𝕋).satellite (a n) → k₀ ≤ pct a n →
    ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y μ → QL g' X' Y' → ModGe X' Y' μ → Cls x g X → Cls x g' X' → Nrb g g' X X' ((𝕋).lvlPeriod a (n + 1)) ρ (C * l ^ pct a n)

theorem exists_cst : ∃ ν l ρ, Cst ν l ρ := by
  obtain ⟨ν, hν, H⟩ := prim_beau
  obtain ⟨l, l0, l1, ρ, hρ, E⟩ := itin_exp
  refine ⟨ν, l, ρ, hν, ⟨l0, l1⟩, hρ, fun μ hμ => ?_, E⟩
  obtain ⟨P₀, H⟩ := H μ hμ
  refine ⟨P₀, fun g X Y hQ hM x a hx ha s hs hp y hy => ?_⟩
  obtain ⟨t, t', r, Q, q, hc⟩ := prim_itin ha hp
  obtain ⟨d, hd, hd'⟩ := lvl_hres ha s
  obtain rfl : d = y := Ar.itin_eq hy hd'
  obtain ⟨X', Y', h1, h2, h3, h4⟩ := H g X Y hQ hM x hx _ t t' r Q q hc (hs.trans ((Nat.le_succ s).trans (Wr.lvl_mono a).le_apply)) d hd
  exact ⟨X', Y', h1.ql, h2, h3, h4⟩

variable {ν l ρ : ℝ}

/-- **two places of one word** -/
theorem ff_cmp (K : Cst ν l ρ) : ∃ (D k₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ ω : ℤ → (𝕋).P, ¬ (𝕋).satellite (ω 0) → ∀ n, Gd ω n → k₀ ≤ pc ω n → ∀ m ≥ n + D, ∀ z, ‖z‖ ≤ ρ → ‖FF ω m z - FF ω n z‖ ≤ C * l ^ pc ω n := by
  obtain ⟨μ₀, hμ₀, hq⟩ := quad_mod
  obtain ⟨P₀, hP⟩ := K.ren μ₀ hμ₀
  obtain ⟨k₀, C, hC, hE⟩ := K.exp (min ν μ₀) (lt_min K.hν hμ₀)
  refine ⟨P₀ + 1, k₀, C, hC, fun ω h0 n hn hk m hm z hz => ?_⟩
  obtain ⟨A, B, a1, a2, a3⟩ := hq (par ω m)
  obtain ⟨A', B', b1, b2, b3⟩ := hq (par ω n)
  have hnm : n ≤ m := by omega
  have e : m - n - 1 + 1 = m - n := by omega
  obtain ⟨X, Y, c1, c2, c3, -⟩ := hP _ A B a1 a2 _ _ a3 (par_itin ω m) (m - n - 1) (by omega) (by
    rw [wl, show (((m - n - 1 : ℕ) : ℤ) - m) = -n - 1 by omega]; exact hn) (par ω n) (by rw [e, wl_shift hnm]; exact par_itin ω n)
  have h := (hE _ _ (par_itin ω n) n (by rw [wl, sub_self]; exact h0) hk _ _ A' B' X Y b1 (b2.mono (min_le_right _ _)) c1 (c2.mono (min_le_left _ _)) b3 c3).le z hz
  rw [← iterate_mul] at h
  rwa [FF, Np_split (by omega : n < m)]

/-! ## 3. The limit -/

/-- **the constants with a box** for the normalized maps of modulus `≥ ν` -/
structure Bcst (ν l ρ B δ θ : ℝ) : Prop extends Cst ν l ρ where
  hδ : 0 < δ
  hθ : θ < 1
  ball : ∀ s ∈ Box B δ θ, closedBall 0 ρ ⊆ src s
  box : ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y ν → 0 ∈ Kf g X → cf g ≠ 0 ∧ ∃ s ∈ Box B δ θ, EqOn (G s) (nm g) (src s) ∧ Kf (G s) (src s) = pre (cf g)⁻¹ (Kf g X) ∧ src s ⊆ pre (cf g)⁻¹ X

lemma ball_src {B δ θ : ℝ} (hδ : 0 < δ) {s : Co} (hs : s ∈ Box B δ θ) : closedBall 0 (δ / 8) ⊆ src s := fun z hz => by
  have hU := unif_src hs
  have h1 := Cusp.quarter hU.diff hU.inj
  rw [hU.zero, (ev_deriv fun n => (hs.1 n).1).deriv] at h1
  rw [← hU.image]
  refine h1 (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt ?_))
  have := hs.2.2.1; linarith

lemma nm_eq_sc {g : ℂ → ℂ} : nm g = sc (cf g)⁻¹ g := funext fun z => by rw [nm, sc, inv_inv, div_eq_inv_mul]

theorem exists_bcst : ∃ ν l ρ B δ θ, Bcst ν l ρ B δ θ := by
  obtain ⟨ν, l, ρ, K⟩ := exists_cst
  obtain ⟨B, δ, θ, hδ, hθ, hbox⟩ := Ar.box_of K.hν
  have hδ8 : 0 < δ / 8 := by positivity
  refine ⟨ν, l, min ρ (δ / 8), B, δ, θ, ⟨K.hν, K.hl, lt_min K.hρ hδ8, K.ren, fun μ hμ => ?_⟩, hδ, hθ, fun s hs => (closedBall_subset_closedBall (min_le_right _ _)).trans (ball_src hδ hs), fun g X Y hQ hM h0 => ?_⟩
  · obtain ⟨k₀, C, hC, H⟩ := K.exp μ hμ
    refine ⟨k₀, C, hC, fun x a hx n hn hk g g' X Y X' Y' h1 h2 h3 h4 h5 h6 => ?_⟩
    have := H x a hx n hn hk g g' X Y X' Y' h1 h2 h3 h4 h5 h6
    exact ⟨this.cf₁, this.cf₂, fun z hz => this.dom₁ z (hz.trans (min_le_left _ _)), fun z hz => this.dom₂ z (hz.trans (min_le_left _ _)), fun z hz => this.le z (hz.trans (min_le_left _ _))⟩
  · obtain ⟨a, ha, hN⟩ := Ar.exists_nrm hQ
    obtain ⟨m, hm, hm'⟩ := Ar.modGe_pre ha hM
    have hQa := hQ.sc ha
    obtain ⟨s, hs, t1, -, t3, t4⟩ := hbox _ _ _ m hQa hN hm' hm (by rw [Kf_sc ha]; simpa [pre] using h0)
    have hcf : a * cf g = 1 := by rw [← cf_sc ha]; exact Ar.cf_one (hQa.diff.analyticAt (hQa.isOpen.mem_nhds hQa.zero_mem)) hN
    have hc0 : cf g ≠ 0 := fun h => by rw [h, mul_zero] at hcf; exact zero_ne_one hcf
    have hae : (cf g)⁻¹ = a := (eq_inv_of_mul_eq_one_left hcf).symm
    refine ⟨hc0, s, hs, ?_, ?_, ?_⟩
    · rw [nm_eq_sc, hae]; exact t3
    · rw [t4, Kf_sc ha, hae]
    · rw [hae]; exact t1

variable {B δ θ : ℝ}

/-- the parameter with the letters `ω 1, ω 2, …` -/
def fut (ω : ℤ → (𝕋).P) : M := (exists_itin fun j => ω (j + 1)).choose
lemma fut_itin (ω : ℤ → (𝕋).P) : (𝕋).Itin (fut ω) fun j => ω (j + 1) := (exists_itin fun j => ω (j + 1)).choose_spec

/-- the places of a word in the box -/
theorem ff_box (K : Bcst ν l ρ B δ θ) : ∃ P₀ : ℕ, ∀ ω : ℤ → (𝕋).P, ¬ (𝕋).satellite (ω 0) → ∀ n ≥ P₀, ∃ s ∈ Box B δ θ, EqOn (G s) (FF ω n) (src s) ∧ Cls (fut ω) (G s) (src s) := by
  obtain ⟨μ₀, hμ₀, hq⟩ := quad_mod
  obtain ⟨P₀, hP⟩ := K.ren μ₀ hμ₀
  refine ⟨P₀, fun ω h0 n hn => ?_⟩
  obtain ⟨A, A', a1, a2, a3⟩ := hq (par ω n)
  obtain ⟨X, Y, c1, c2, c3, -⟩ := hP _ A A' a1 a2 _ _ a3 (par_itin ω n) n hn (by rw [wl, sub_self]; exact h0) (fut ω) (by
    convert fut_itin ω using 2 with j; rw [wl]; congr 1; push_cast; ring)
  obtain ⟨h1, s, hs, h2, h3, h4⟩ := K.box _ X Y c1 c2 c3.1
  refine ⟨s, hs, h2, (c3.sc (inv_ne_zero h1)).transfer (by rw [h3, Kf_sc (inv_ne_zero h1)]) (isOpen_unif (unif_src hs)) (by rw [Kf_sc (inv_ne_zero h1), ← h3]; exact Kf_subset) fun z hz => ?_⟩
  rw [← nm_eq_sc]; exact (h2 hz).symm

/-- `s` is the limit of the renormalizations along the word `ω`, along the good places `u k` -/
structure Lmt (B δ θ : ℝ) (ω : ℤ → (𝕋).P) (s : Co) (u : ℕ → ℕ) (T : ℕ → Co) : Prop where
  mem : s ∈ Box B δ θ
  cls : Cls (fut ω) (G s) (src s)
  top : Tendsto u atTop atTop
  gd : ∀ k, Gd ω (u k)
  T_mem : ∀ k, T k ∈ Box B δ θ
  eq : ∀ k, EqOn (G (T k)) (FF ω (u k)) (src (T k))
  T_cls : ∀ k, Cls (fut ω) (G (T k)) (src (T k))
  lim : Tendsto T atTop (𝓝 s)

/-- **the limit exists** -/
theorem lim_ex (K : Bcst ν l ρ B δ θ) {ω : ℤ → (𝕋).P} (H : Adw ω) : ∃ s u T, Lmt B δ θ ω s u T := by
  obtain ⟨P₀, hP⟩ := ff_box K
  choose v v1 v2 v3 using fun k : ℕ => H.good k (max k P₀)
  choose T t1 t2 t3 using fun k => hP ω H.zero (v k) ((le_max_right _ _).trans (v1 k))
  obtain ⟨s, hs, φ, hφ, hl⟩ := (box_compact (M := B) K.hδ K.hθ).tendsto_subseq t1
  refine ⟨s, v ∘ φ, T ∘ φ, hs, ?_, ?_, fun k => v2 _, fun k => t1 _, fun k => t2 _, fun k => t3 _, hl⟩
  · exact limclass TnE.lyu413 K.hδ K.hθ (fun n => t1 (φ n)) hs hl tendsto_const_nhds fun n => t3 _
  · exact tendsto_atTop_mono (fun k => (hφ.id_le k).trans ((le_max_left _ _).trans (v1 _))) tendsto_id

lemma Lmt.pt (K : Bcst ν l ρ B δ θ) {s : Co} {u : ℕ → ℕ} {T : ℕ → Co} (L : Lmt B δ θ ω s u T) {z : ℂ} (hz : ‖z‖ ≤ ρ) : Tendsto (fun k => FF ω (u k) z) atTop (𝓝 (G s z)) := by
  have hz' : ∀ s ∈ Box B δ θ, z ∈ src s := fun s hs => K.ball s hs (mem_closedBall_zero_iff.2 hz)
  exact ((box_cv K.hδ L.T_mem L.mem L.lim).at tendsto_const_nhds (hz' _ L.mem)).congr fun k => L.eq k (hz' _ (L.T_mem k))

/-- **attraction to the limit**: the rate `l` is absolute -/
theorem attr (K : Bcst ν l ρ B δ θ) : ∀ μ > 0, ∃ (k₁ : ℕ) (C : ℝ), 0 < C ∧ ∀ (ω : ℤ → (𝕋).P) (s : Co) (u : ℕ → ℕ) (T : ℕ → Co), Adw ω → Lmt B δ θ ω s u T → ∀ n, k₁ ≤ pc ω n →
    ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ x : M, Cls x g X → (𝕋).Itin x (wl ω n) → cf g^[Np ω n] ≠ 0 ∧ ∀ z, ‖z‖ ≤ ρ → z / cf g^[Np ω n] ∈ Wn g X (Np ω n) ∧ ‖nm g^[Np ω n] z - G s z‖ ≤ C * l ^ pc ω n := by
  intro μ hμ
  obtain ⟨μ₀, hμ₀, hq⟩ := quad_mod
  obtain ⟨D, k₀, C, hC, hF⟩ := ff_cmp K.toCst
  obtain ⟨k₂, C₂, hC₂, hE⟩ := K.exp (min μ μ₀) (lt_min hμ hμ₀)
  have l0 := K.hl.1
  refine ⟨max k₂ (k₀ + D + 2), C₂ + 2 * C / l ^ (D + 1), by positivity, fun ω s u T H L n hn g X Y hQ hM x hx hi => ?_⟩
  obtain ⟨A, A', a1, a2, a3⟩ := hq (par ω n)
  have e := Ar.itin_eq hi (par_itin ω n)
  rw [e] at a1 a3
  have h := hE x _ hi n (by rw [wl, sub_self]; exact H.zero) ((le_max_left _ _).trans hn) _ _ A A' X Y a1 (a2.mono (min_le_right _ _)) hQ (hM.mono (min_le_left _ _)) a3 hx
  refine ⟨h.cf₂, fun z hz => ⟨h.dom₂ z hz, ?_⟩⟩
  have h1 := h.le z hz
  -- a good place well before
  have hn2 : k₀ + D + 2 ≤ pc ω n := (le_max_right _ _).trans hn
  have hn3 : pc ω n ≤ n := by have := pc_le (ω := ω) (Nat.zero_le n); simpa [pc, pct] using this
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + D := ⟨n - D - 1, by omega⟩
  have h2 : pc ω (N + 1 + D) ≤ D + pc ω (N + 1) := by have := pc_le (ω := ω) (Nat.le_add_right (N + 1) D); rwa [Nat.add_sub_cancel_left] at this
  obtain ⟨n', b1, b2, b3⟩ := good_below (ω := ω) N (by omega)
  have h3 := hF ω H.zero n' b2 (by omega) (N + 1 + D) (by omega) z hz
  have h4 : ‖G s z - FF ω n' z‖ ≤ C * l ^ pc ω n' := le_of_tendsto ((L.pt K hz).sub_const _).norm (by
    filter_upwards [L.top.eventually_ge_atTop (n' + D)] with k hk using hF ω H.zero n' b2 (by omega) _ hk z hz)
  have h5 : l ^ pc ω n' ≤ l ^ pc ω (N + 1 + D) / l ^ (D + 1) := by
    rw [le_div_iff₀ (pow_pos l0 _), ← pow_add]
    exact pow_le_pow_of_le_one l0.le K.hl.2.le (by omega)
  have h6 : C * l ^ pc ω n' ≤ C / l ^ (D + 1) * l ^ pc ω (N + 1 + D) := by
    calc C * l ^ pc ω n' ≤ C * (l ^ pc ω (N + 1 + D) / l ^ (D + 1)) := mul_le_mul_of_nonneg_left h5 hC.le
      _ = _ := by ring
  have hFF : nm (f x)^[(𝕋).lvlPeriod (wl ω (N + 1 + D)) (N + 1 + D + 1)] z = FF ω (N + 1 + D) z := by rw [FF, e]; rfl
  rw [hFF] at h1
  have tri : nm g^[Np ω (N + 1 + D)] z - G s z = (nm g^[Np ω (N + 1 + D)] z - FF ω (N + 1 + D) z) + ((FF ω (N + 1 + D) z - FF ω n' z) - (G s z - FF ω n' z)) := by ring
  rw [tri]
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_sub_le _ _).trans (add_le_add h3 h4))).trans ?_)
  calc _ ≤ C₂ * l ^ pc ω (N + 1 + D) + (C / l ^ (D + 1) * l ^ pc ω (N + 1 + D) + C / l ^ (D + 1) * l ^ pc ω (N + 1 + D)) := add_le_add le_rfl (add_le_add h6 h6)
    _ = _ := by ring

end MLC.Ub

module

public import MLC.AsC

@[expose] public section

/-! # Loss of area at the critical returns

`TA Θ W n r c`: `c ∈ W` has only repelling cycles, an infinite critical orbit, is not renormalizable, and the points of its critical orbit in `P_n(0)` are in pieces of depth `n + r` whose closures are inside `P_n(0)`.
* `tb_iff`: the tableau up to depth `N + 1` is constant on `Q_N`;
* **`loss_one`**: there are `D`, `k₀` such that for `k ≥ k₀` with `f_d^k(d) ∈ P_n(0)`, the pieces `Q_{n+k+r}(c')` of the parameters `c'` of this type in `Q_{n+k}(d)` lie in a set of area at most `|Q_{n+k}(d)| / (1 + 1/(D 2^crt))`. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Prim (fill)

/-- the tableau of the critical orbit -/
def tb (Θ : Finset ℝ) (c : ℂ) (i m : ℕ) : Prop := (f c)^[i] 0 ∈ P Θ m c 0

structure TA (Θ : Finset ℝ) (W : Set ℂ) (n r : ℕ) (c : ℂ) : Prop where
  hd : c ∈ W
  hm : c ∈ Mrep
  hr : ∀ p, ¬ Renorm c p
  ret : ∀ i, (f c)^[i] c ∈ P Θ n c 0 → closure (P Θ (n + r) c ((f c)^[i] c)) ⊆ P Θ n c 0

variable {Θ : Finset ℝ} {W : Set ℂ} {α : ℂ → ℂ} {c d : ℂ} {n r k N : ℕ}

lemma Q_same (h : c ∈ Q Θ W N d) : Q Θ W N c = Q Θ W N d := (connectedComponentIn_eq h).symm

namespace Base
variable (B : Base Θ W α) (hd : d ∈ W) (hm : d ∈ Mrep)
include B hd hm

lemma zero_off {i m : ℕ} (hc : c ∈ Q Θ W N d) (h : i + m ≤ N + 1) : (f c)^[i] 0 ∉ G Θ m c := by
  have e : f c 0 = c := by simp [f]
  rcases i with _ | i
  · rcases m with _ | m
    · intro h1
      have h2 : (0 : ℂ) ∈ E Θ 1 c := B.E_mono (Q_sub hc).1 (Nat.zero_le 1) (G_sub_E h1)
      have h3 : c ∈ E Θ 0 c := by have h2 : (f c)^[1] 0 ∈ E0 Θ c := h2; rwa [Function.iterate_one, e] at h2
      exact B.Q_not hd hm hc (Nat.zero_le _) h3
    · intro h1
      have h2 : f c 0 ∈ G Θ m c := h1
      rw [e] at h2
      exact B.iter_off hd hm (i := 0) hc (by omega) h2
  · rw [Function.iterate_succ_apply, e]
    exact B.iter_off hd hm hc (by omega)

/-- **the tableau is constant on parameter pieces** -/
lemma tb_iff {i m : ℕ} (hc : c ∈ Q Θ W N d) (h : i + m ≤ N + 1) : tb Θ d i m ↔ tb Θ c i m := by
  obtain ⟨ψ, Mo, X⟩ := B.Q_ext hd hm N
  have key : ∀ {c₁ c₂}, c₁ ∈ Q Θ W N d → c₂ ∈ Q Θ W N d → tb Θ c₁ i m → tb Θ c₂ i m := fun h1 h2 h3 =>
    X.trans_P (p := fun c => (f c)^[i] 0) (q := fun _ => 0) B (Q_W _) (by omega) Subset.rfl X.conn (iter_cont' i continuous_const).continuousOn continuousOn_const
      (fun c hc => B.zero_off hd hm hc h) (fun c hc => B.zero_off hd hm (i := 0) hc (by omega)) h1 h2 h3
  exact ⟨key (B.Q_mem hd hm N) hc, key hc (B.Q_mem hd hm N)⟩

lemma crt_eq (hc : c ∈ Q Θ W (n + k) d) : crt (tb Θ d) n k = crt (tb Θ c) n k := crt_congr fun _ _ _ => B.tb_iff hd hm hc (by omega)

lemma deg_le (hk : (f d)^[k] d ∈ P Θ n d 0) (y : ℂ) : {x ∈ P Θ (n + k) d d | (f d)^[k] x = y}.encard ≤ (2 ^ crt (tb Θ d) n k : ℕ) := by
  classical
  have Z := B.pz hd hm.1
  have hdK : d ∈ fill d := by simpa [f] using Prim.fill_iter Z.zero_fill 1
  have ho : ∀ i, (f d)^[i] d ≠ α d := fun i => by rw [Pz.w_succ]; exact B.orb_ne hd hm _
  refine (Z.fib n k hdK ho y).trans ?_
  norm_cast
  refine Nat.pow_le_pow_right two_pos ?_
  refine Finset.card_le_card_of_injOn (fun j => j + 1) (fun j hj => ?_) fun a _ b _ h => Nat.succ_injective h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  have h1 := Finset.mem_range.1 h1
  refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), h1⟩, ?_⟩
  show (f d)^[j + 1] 0 ∈ P Θ (n + k + 1 - (j + 1)) d 0
  rw [← Pz.w_succ, show n + k + 1 - (j + 1) = n + k - j by omega, Pz.P_same h2]
  exact Pz.P_mem (Z.orb_off hdK ho _ _)

lemma inner_fin (n r : ℕ) : ∃ F : Set ℂ, F.Finite ∧ (∀ q ∈ F, Gr d q < (1 / 2) ^ (n + r)) ∧ Kp Θ (n + r) d F ⊆ P Θ n d 0 ∧
    ∀ x, Gr d x < (1 / 2) ^ (n + r) → x ∉ G Θ (n + r) d → closure (P Θ (n + r) d x) ⊆ P Θ n d 0 → ∃ y ∈ F, P Θ (n + r) d x = P Θ (n + r) d y := by
  have Z := B.pz hd hm.1
  set 𝒬 : Set (Set ℂ) := {A | ∃ x, Gr d x < (1 / 2) ^ (n + r) ∧ x ∉ G Θ (n + r) d ∧ A = P Θ (n + r) d x ∧ closure A ⊆ P Θ n d 0} with h𝒬
  have hfin : 𝒬.Finite := (Z.fin_pieces' (n + r)).subset fun _ ⟨x, h1, h2, h3, _⟩ => ⟨x, h1, h2, h3⟩
  have hrep : ∀ A, ∃ x, A ∈ 𝒬 → Gr d x < (1 / 2) ^ (n + r) ∧ x ∉ G Θ (n + r) d ∧ A = P Θ (n + r) d x ∧ closure A ⊆ P Θ n d 0 := fun A => by
    by_cases hA : A ∈ 𝒬
    · obtain ⟨x, hx⟩ := hA; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => (hA h).elim⟩
  choose q hq using hrep
  refine ⟨q '' 𝒬, hfin.image q, by rintro _ ⟨A, hA, rfl⟩; exact (hq A hA).1, fun y hy => ?_, fun x h1 h2 h3 => ?_⟩
  · obtain ⟨_, ⟨A, hA, rfl⟩, hy⟩ := mem_Kp.1 hy
    have h1 := hq A hA
    rw [← h1.2.2.1] at hy; exact h1.2.2.2 hy
  · have hA : P Θ (n + r) d x ∈ 𝒬 := ⟨x, h1, h2, rfl, h3⟩
    exact ⟨_, mem_image_of_mem q hA, (hq _ hA).2.2.1⟩

lemma tame_all (hren : ∀ p, ¬ Renorm d p) (n r : ℕ) : ∃ k₁, ∀ k ≥ k₁, ∀ j, 1 ≤ j → j < r → d ∉ P Θ (n + k - j) d ((f d)^[j] d) := by
  have Z := B.pz hd hm.1
  have ho0 : ∀ i, (f d)^[i] 0 ≠ α d := B.orb_ne hd hm
  have hnp : ∀ j, ∃ m, 1 ≤ j → (f d)^[j] 0 ∉ P Θ m d 0 := fun j => by
    by_cases hj : 1 ≤ j
    · by_contra! h1
      obtain ⟨p, hp⟩ := Z.per_ren ho0 hj fun m => (h1 m).2
      exact hren p hp
    · exact ⟨0, fun h => (hj h).elim⟩
  choose e he using hnp
  refine ⟨r + (Finset.range r).sup e, fun k hke j hj1 hjr h3 => ?_⟩
  have h4 : e j ≤ (Finset.range r).sup e := Finset.le_sup (Finset.mem_range.2 hjr)
  have h5 : (0 : ℂ) ∈ P Θ (n + k - j + 1) d ((f d)^[j] 0) := by
    rw [Z.P_crit (Prim.fill_iter Z.zero_fill j) (Z.orb_off Z.zero_fill ho0 _ _), ← Function.iterate_succ_apply' (f d), ← Pz.w_succ]; exact h3
  have h6 : (f d)^[j] 0 ∈ P Θ (n + k - j + 1) d 0 := by rw [Pz.P_same h5]; exact Pz.P_mem (Z.orb_off Z.zero_fill ho0 _ _)
  exact he j hj1 (Z.P_anti Z.zero_fill (by omega) h6)

omit B hd hm in
lemma lev_E {m : ℕ} {y : ℂ} : (1 / 2) ^ m ≤ Gr c y ↔ 1 ≤ Gr c ((f c)^[m] y) := by
  rw [Gr_iter, div_pow, one_pow, div_le_iff₀' (by positivity)]

omit hd hm in
/-- the motion maps pieces to pieces -/
lemma piece_img {ψ : ℂ → ℂ} {Mo : Transport.Motion} {U : Set ℂ} {s j : ℕ} (X : Ext Θ α U d s ψ Mo) (hUW : U ⊆ W) (hc : c ∈ U) (hj : j ≤ s) {y : ℂ} (hy : y ∉ G Θ j d) (w : ℂ) : Mo.H (ψ c) w ∈ P Θ j c (Mo.H (ψ c) y) ↔ w ∈ P Θ j d y :=
  Ext.comp_iff (A := G Θ j) (c₀ := d) (fun _ => X.G_iff B hUW hc hj) hy

/-- the piece of the transferred return point of another parameter -/
lemma ret_piece {ψ : ℂ → ℂ} {Mo : Transport.Motion} (X : Ext Θ α (Q Θ W (n + r) d) d (n + r + 1) ψ Mo) (hQU : Q Θ W (n + k) d ⊆ Q Θ W (n + r) d) (hkP : (f d)^[k] d ∈ P Θ n d 0) {c' : ℂ} (h' : TA Θ W n r c') (hc' : c' ∈ Q Θ W (n + k) d) :
    Gr d (Zk ψ Mo k c') < (1 / 2) ^ (n + r) ∧ Zk ψ Mo k c' ∉ G Θ (n + r) d ∧ closure (P Θ (n + r) d (Zk ψ Mo k c')) ⊆ P Θ n d 0 ∧ MapsTo (Zk ψ Mo k) (Q Θ W (n + k + r) c') (P Θ (n + r) d (Zk ψ Mo k c')) := by
  have hUW : Q Θ W (n + r) d ⊆ W := Base.Q_W _
  have hPn : P Θ n d ((f d)^[k] d) = P Θ n d 0 := Pz.P_same hkP
  have hsame := Q_same hc'
  have Z' := B.pz h'.hd h'.hm.1
  have hcK : c' ∈ fill c' := by simpa [f] using Prim.fill_iter Z'.zero_fill 1
  have ho' : ∀ i, (f c')^[i] c' ≠ α c' := fun i => by rw [Pz.w_succ]; exact B.orb_ne h'.hd h'.hm _
  have hc'U : c' ∈ Q Θ W (n + r) d := hQU hc'
  have hyH : Mo.H (ψ c') (Zk ψ Mo k c') = (f c')^[k] c' := Zk_eq
  have hyG : ∀ j ≤ n + r, Zk ψ Mo k c' ∉ G Θ j d := fun j hj h3 => Z'.orb_off hcK ho' k j ((Zk_G X B hUW hc'U (by omega)).1 h3)
  -- the level of `y`
  have hyl : Gr d (Zk ψ Mo k c') < (1 / 2) ^ (n + r) := by
    by_contra! h3
    have h4 : Zk ψ Mo k c' ∈ E Θ (n + r) d := Or.inr (lev_E.1 h3)
    rcases (X.E_iff hc'U).2 (B.E_mono hd (Nat.le_succ _) h4) with h5 | h5
    · have h6 : Mo.H (ψ c') (Zk ψ Mo k c') ∈ G Θ (n + r + 1) c' := h5
      rw [hyH] at h6; exact Z'.orb_off hcK ho' k (n + r + 1) h6
    · have h6 : (1 / 2) ^ (n + r + 1) ≤ Gr c' (Mo.H (ψ c') (Zk ψ Mo k c')) := lev_E.2 h5
      rw [hyH, Gr_fill (Prim.fill_iter hcK k)] at h6
      exact absurd h6 (not_le.2 (by positivity))
  -- the return of `c'`
  have hck : (f c')^[k] c' ∈ P Θ n c' 0 := by
    have := (B.tb_iff hd hm hc' (i := k + 1) (m := n) (by omega)).1 (by show (f d)^[k + 1] 0 ∈ _; rw [← Pz.w_succ]; exact hkP)
    have this : (f c')^[k + 1] 0 ∈ P Θ n c' 0 := this
    rwa [← Pz.w_succ] at this
  have hyP : P Θ n d (Zk ψ Mo k c') = P Θ n d 0 := by
    have := Zk_maps B hd hm X hUW hQU (j := n) (k := k) (by omega) le_rfl hc'
    rw [hPn] at this; exact Pz.P_same this
  refine ⟨hyl, hyG _ le_rfl, ?_, ?_⟩
  · intro x hx
    have h3 : Mo.H (ψ c') x ∈ closure (P Θ (n + r) c' ((f c')^[k] c')) := by
      refine closure_mono ?_ (image_closure_subset_closure_image (Mo.H (ψ c')).continuous (mem_image_of_mem _ hx))
      rintro _ ⟨w, hw, rfl⟩
      rw [← hyH]; exact (B.piece_img X hUW hc'U (Nat.le_succ _) (hyG _ le_rfl) w).2 hw
    have h4 := h'.ret k hck h3
    rw [← Pz.P_same hck, ← hyH] at h4
    rw [← hyP]
    exact (B.piece_img X hUW hc'U (by omega) (hyG n (by omega)) x).1 h4
  · intro z hz
    have hsub : Q Θ W (n + k + r) c' ⊆ Q Θ W (n + r) d := fun w hw => hQU (hsame ▸ B.Q_anti h'.hd h'.hm (by omega) hw)
    have h4 : IsPreconnected (Zk ψ Mo k '' Q Θ W (n + k + r) c') := isPreconnected_connectedComponentIn.image _ ((Zk_cont X).mono hsub)
    refine h4.subset_connectedComponentIn (mem_image_of_mem _ (B.Q_mem h'.hd h'.hm _)) ?_ (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩ h5
    exact B.iter_off h'.hd h'.hm hw (by omega) ((Zk_G X B hUW (hsub hw) (by omega)).1 h5)

end Base

/-- **loss of area** -/
theorem loss_one (B : Base Θ W α) (h : TA Θ W n r d) (hr : 1 ≤ r) (hcl : ∀ n, ∃ m, closure (Q Θ W m d) ⊆ Q Θ W n d) :
    ∃ D : ℝ, 0 < D ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, (f d)^[k] d ∈ P Θ n d 0 →
      (1 + ENNReal.ofReal (1 / (D * 2 ^ crt (tb Θ d) n k))) * volume (⋃ c' ∈ {c' | TA Θ W n r c'} ∩ Q Θ W (n + k) d, Q Θ W (n + k + r) c') ≤ volume (Q Θ W (n + k) d) := by
  obtain ⟨hd, hm, hren, hret⟩ := h
  have Z := B.pz hd hm.1
  have hdK : d ∈ fill d := by simpa [f] using Prim.fill_iter Z.zero_fill 1
  have ho0 : ∀ i, (f d)^[i] 0 ≠ α d := B.orb_ne hd hm
  have ho : ∀ i, (f d)^[i] d ≠ α d := fun i => by rw [Pz.w_succ]; exact ho0 _
  have hoff := fun i m => Z.orb_off hdK ho i m
  obtain ⟨m₁, hm₁⟩ := hcl (n + r)
  obtain ⟨ψ, Mo, X⟩ := B.Q_ext hd hm (n + r)
  have hUW : Q Θ W (n + r) d ⊆ W := Base.Q_W _
  have hbd : ∀ m, Bornology.IsBounded (Q Θ W m d) := fun m => B.bdd.subset (Base.Q_W _)
  have hcpt : ∀ m, IsCompact (closure (Q Θ W m d)) := fun m => Metric.isCompact_of_isClosed_isBounded isClosed_closure (hbd m).closure
  obtain ⟨ρ, hρ, hψρ⟩ : ∃ ρ < 1, ∀ c ∈ closure (Q Θ W m₁ d), ‖ψ c‖ < ρ := by
    obtain ⟨c₀, h1, h2⟩ := (hcpt m₁).exists_isMaxOn ⟨d, subset_closure (B.Q_mem hd hm m₁)⟩ (X.diff.continuousOn.mono hm₁).norm
    have h3 : ‖ψ c₀‖ < 1 := mem_ball_zero_iff.1 (X.ball (hm₁ h1))
    exact ⟨(‖ψ c₀‖ + 1) / 2, by linarith, fun c hc => by have : ‖ψ c‖ ≤ ‖ψ c₀‖ := h2 hc; linarith⟩
  obtain ⟨H, hH, hψH⟩ := exists_mqc (Near.schottky Uz.planeUnif) hρ
  obtain ⟨F, hFf, hFl, hKO, hmemF⟩ := B.inner_fin hd hm n r
  have hOb : Bornology.IsBounded (P Θ n d 0) := Z.P_bdd Z.zero_fill
  have hK : IsCompact (Kp Θ (n + r) d F) := Metric.isCompact_of_isClosed_isBounded (Kp_closed hFf) (hOb.subset hKO)
  obtain ⟨D, hD, hstep⟩ := area_step Z.P_open hOb hK hKO (zero_le_one.trans hH)
  obtain ⟨k₁, hk₁⟩ := B.tame_all hd hm hren n r
  refine ⟨D + 1, by linarith, max m₁ k₁, fun k hk hkP => ?_⟩
  have hkm : m₁ ≤ k := (le_max_left _ _).trans hk
  have hke : k₁ ≤ k := (le_max_right _ _).trans hk
  have hPn : P Θ n d ((f d)^[k] d) = P Θ n d 0 := Pz.P_same hkP
  have hle : closure (Q Θ W (n + k) d) ⊆ closure (Q Θ W m₁ d) := closure_mono (B.Q_anti hd hm (by omega))
  have hQU : Q Θ W (n + k) d ⊆ Q Θ W (n + r) d := subset_closure.trans (hle.trans hm₁)
  have T : Stg Θ W α d n r k F ψ Mo := by
    refine ⟨B, hd, hm, hFf, hFl, fun j hj1 hrj hjk h3 => ?_, fun j hj1 hjr hjk h3 => ?_, hle.trans hm₁, X⟩
    · have h4 : (f d)^[k - j] d ∈ P Θ n d 0 := by
        have h5 := Z.img_iter (Prim.fill_iter hdK j) (fun i => by rw [← Function.iterate_add_apply]; exact ho _) (k - j) n
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjk, hPn, show n + (k - j) = n + k - j by omega] at h5
        rw [← h5]; exact mem_image_of_mem _ h3
      have h5 := Prim.fill_iter hdK (k - j)
      obtain ⟨y, hy, h6⟩ := hmemF _ (by rw [Gr_fill h5]; positivity) (hoff _ _) (hret _ h4)
      exact ⟨y, hy, h6 ▸ Pz.P_mem (hoff _ _)⟩
    · exact hk₁ k hke j hj1 hjr h3
  have hR : Rg Θ d n r k F = P Θ n d 0 \ Kp Θ (n + r) d F := by rw [Rg, hPn]
  have hZc : ContinuousOn (Zk ψ Mo k) (closure (Q Θ W (n + k) d)) := (Zk_cont X).mono (hle.trans hm₁)
  set I : Set ℂ := Q Θ W (n + k) d ∩ Zk ψ Mo k ⁻¹' Kp Θ (n + r) d F with hI
  have h1 := hstep (Q Θ W (n + k) d) (Zk ψ Mo k) (2 ^ crt (tb Θ d) n k) (B.Q_open _) (hbd _) hZc
    (fun z hz h => by
      rw [(B.Q_open _).frontier_eq] at hz
      exact connectedComponentIn_subset _ _ h ((Zk_G X B hUW (hm₁ (hle hz.1)) (by omega)).2 (T.bdy hz.1 hz.2)))
    (fun z hz h2 h3 => T.loc_mqc hψH hR (fun c hc => hψρ c (hle (subset_closure hc))) hQU Z.P_open (Kp_closed hFf) hz ⟨h2, h3⟩)
    (fun y hy hy' => (T.loc_count hR ⟨hy, hy'⟩).trans (B.deg_le hd hm hkP y))
  -- the pieces of the other parameters
  have h2 : (⋃ c' ∈ {c' | TA Θ W n r c'} ∩ Q Θ W (n + k) d, Q Θ W (n + k + r) c') ⊆ I := by
    refine iUnion₂_subset fun c' ⟨h', hc'⟩ => fun z hz => ?_
    have hsame := Q_same hc'
    have hzQ : z ∈ Q Θ W (n + k) d := hsame ▸ B.Q_anti h'.hd h'.hm (by omega) hz
    obtain ⟨h4, h5, h6, h7⟩ := B.ret_piece hd hm X hQU hkP h' hc'
    obtain ⟨x, hx, h3⟩ := hmemF _ h4 h5 h6
    exact ⟨hzQ, mem_Kp.2 ⟨x, hx, subset_closure (h3 ▸ h7 hz)⟩⟩
  have hIm : MeasurableSet I := by
    have e1 : I = Q Θ W (n + k) d \ (Q Θ W (n + k) d ∩ Zk ψ Mo k ⁻¹' (Kp Θ (n + r) d F)ᶜ) := by
      ext z; simp only [hI, mem_inter_iff, mem_preimage, Set.mem_sdiff, mem_compl_iff, not_and, not_not]; exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
    rw [e1]; exact (B.Q_open _).measurableSet.diff ((hZc.mono subset_closure).isOpen_inter_preimage (B.Q_open _) hK.isClosed.isOpen_compl).measurableSet
  have h3 : volume I ≤ ENNReal.ofReal ((D + 1) * 2 ^ crt (tb Θ d) n k) * volume (Q Θ W (n + k) d \ I) := by
    refine h1.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (measure_mono fun z hz => ⟨hz.1, fun h => hz.2.2 h.2⟩))
    push_cast; gcongr; linarith
  exact (mul_le_mul_right (measure_mono h2) _).trans (gain hIm inter_subset_left (by positivity) h3)

end MLC.Yoc

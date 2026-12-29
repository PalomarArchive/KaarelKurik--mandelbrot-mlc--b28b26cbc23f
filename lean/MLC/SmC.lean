module

public import MLC.SmB

@[expose] public section

/-! # Conformality along the copies, III: all parameters of bounded type

* `lvl_rate`: the level `L + 1 + n` of a parameter is `C rⁿ`-near the map of the horseshoe with the same letters around it. So the level `j` of `x` and the level `j + 1` of `τ_i x` approach each other at an exponential rate;
* **`copy_var`: for `x` of type `≤ b` and two points `z`, `u` of the copy of depth `n` around `x`, at comparable distances from `x`, the ratios `(z - x) / (u - x)` and `(τ_i z - τ_i x) / (τ_i u - τ_i x)` agree up to a factor `1 + O(rⁿ)`.** -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg
open MLC.Wd (itin_cons pre_succ pro pro_shift)

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ ρ : ℝ} {b N : ℕ}

/-! ## 1. The rate -/

/-- a level, from an earlier level -/
lemma ret_lvl (hθ : θ < 1) (j : Tr b B δ θ) (L n : ℕ) {X : Set ℂ} (hX : IsOpen X) (hXs : X ⊆ src (j.S L)) (h0 : ∀ i, (G (j.S L))^[i] 0 ∈ X) (hd : DifferentiableOn ℂ (G (j.S L)) X) {z : ℂ}
    (hz : ∀ i < lp (tl j L) n, (G (j.S L))^[i] (z / cf (G (j.S L))^[lp (tl j L) n]) ∈ X) : Ret (lp j.l (L + 1 + n)) j.x z = nm (G (j.S L))^[lp (tl j L) n] z := by
  have hp := lp_pos j.l L
  have hq := lp_pos (tl j L) n
  have e1 : EqOn (G (j.S L)) (Ret (lp j.l L) j.x) X := fun w hw => j.tw.lv.eq L (hXs hw)
  have b2 := nm_congr hX hd e1 (q := lp (tl j L) n) (fun i _ => h0 i) (z := z) hz
  have hc : cf (f (j.x : ℂ))^[lp j.l L] ≠ 0 := by
    have h2 : DifferentiableOn ℂ (f (j.x : ℂ)) univ := fun z _ => by unfold f; fun_prop
    rw [cf_ar isOpen_univ h2 ((Asymptotics.isBigO_zero _ _).congr_left fun z => by simp only [f]; ring) hp fun _ _ => mem_univ _, ← A_eq]; exact j.tw.ne L
  have e2 : lp j.l (L + 1 + n) = lp j.l L * lp (tl j L) n := lp_shift _ _ _
  rw [← b2.2, ret_nm hp, nm_iter hc, e2, ret_nm (Nat.mul_pos hp hq), iterate_mul]

/-- **the levels approach the maps of the horseshoe at an exponential rate** -/
theorem lvl_rate (K : Tc b B δ θ N ρ) (hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ C > 0, ∃ n₁ : ℕ, ∀ (j : Tr b B δ θ) (L : ℕ), ∀ n ≥ n₁, ∀ ω, Bd b ω → (∀ k : ℕ, ω (k - n) = tl j L k) →
    ∀ (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M), Tow b B δ θ ω (s ω) (y ω) → ∀ (D : Dat) (h : Tan D.U), Bornology.IsBounded D.U → D.At b B δ θ ρ s y ω h → ‖hR (lp j.l (L + 1 + n)) D.U j.x - h‖ ≤ C * r ^ n := by
  obtain ⟨r, hr0, hr1, H⟩ := tow_rate K hex
  obtain ⟨μ, hμ, hJ⟩ := box_jql (B := B) K.hδ K.hθ
  obtain ⟨C, hC, n₁, H⟩ := H μ hμ
  refine ⟨r, hr0, hr1, C, hC, n₁, fun j L n hn ω hω hl s y T D h hB hD => ?_⟩
  have hbx := j.tw.lv.box L
  obtain ⟨X, Y, h1, h2, h3, h4⟩ := hJ _ hbx _ (j.tw.lv.cls L)
  have hcls : Cls (j.d L) (G (j.S L)) X := Lit.cls_of_eq (j.tw.lv.cls L) h2.symm
  obtain ⟨-, h5⟩ := H _ X Y h1.ql h3 (j.d L) (tl j L) hcls (fun k => tl_cls j L k) (fun k => j.tw.bd _) n hn
  have hXs : X ⊆ src (j.S L) := h1.ql.subset.trans h4
  refine tan_dist_le (by positivity) fun z hz => ?_
  obtain ⟨h6, h7⟩ := h5 ω hω hl _ _ T z (hD.2.1 hz)
  rw [fn_hR (lp_pos _ _) hB (j.tw.ne _) hz, hD.1 z hz, ret_lvl K.hθ j L n h1.ql.isOpen hXs hcls.1 ((G_diff hbx).mono hXs) h6]
  exact h7

/-! ## 2. The positions of the points of deep copies -/

/-- the position of a point of a deep copy is small -/
lemma pos_small {D : Dat} {κ C r : ℝ} {ψ : ℂ → ℂ} {j : Tr b B δ θ} {n m k : ℕ} (h : D.Crd κ ψ j n) (hκ : 0 < κ) (hm : dsc m j n ≤ ‖deriv ψ 0‖) (hr : 0 < r) (hC : 0 < C)
    (hg : ∀ w v : List (𝕋).P, (∀ i ∈ w, (𝕋).period i ≤ b) → (∀ i ∈ v, (𝕋).period i ≤ b) → diam ((𝕋).copy (w ++ v)) ≤ C * r ^ v.length * diam ((𝕋).copy w)) {t : ℂ} (ht : t ∈ ball (0 : ℂ) κ)
    {q : M} (hq : q ∈ (𝕋).copy ((𝕋).pre j.l (n + 1 + m + k))) (hψ : ψ t = (q : ℂ)) : ‖t‖ ≤ 4 * C * r ^ k := by
  have hd : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 (Koebe.deriv_ne_zero_of_injOn isOpen_ball h.1 h.2.1 (mem_ball_self hκ))
  have hpb : ∀ (l : ℕ → (𝕋).P) (a : ℕ), (∀ i, (𝕋).period (l i) ≤ b) → ∀ i ∈ (𝕋).pre l a, (𝕋).period i ≤ b := fun l a hl i hi => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hi; exact hl _
  have h1 := univ_low h.1 h.2.1 ht
  have h2 : ‖ψ t - ψ 0‖ ≤ diam ((𝕋).copy ((𝕋).pre j.l (n + 1 + m + k))) := by
    have e : ψ 0 = j.x := h.2.2.2.1
    rw [hψ, e, ← dist_eq_norm]; exact dist_le_diam_of_mem (copy_bdd _) hq (tr_mem j _)
  have h3 := hg ((𝕋).pre j.l (n + 1 + m)) ((𝕋).pre (fun i => j.l (n + 1 + m + i)) k) (hpb _ _ j.tw.bd) (hpb _ _ fun i => j.tw.bd _)
  rw [← (𝕋).pre_add, TuningData.pre_length] at h3
  have h4 : C * r ^ k * diam ((𝕋).copy ((𝕋).pre j.l (n + 1 + m))) ≤ C * r ^ k * ‖deriv ψ 0‖ := mul_le_mul_of_nonneg_left hm (by positivity)
  refine le_of_mul_le_mul_right ?_ hd
  linarith

/-- the sequence of letters of `l`, seen from the level `n` -/
def seen (l : ℕ → (𝕋).P) (n : ℕ) : ℤ → (𝕋).P := fun p => l (p + n).toNat

lemma win_seen {j : Tr b B δ θ} {n m : ℕ} (h : m ≤ n) : Win (seen j.l n) m j n := ⟨h, fun i _ => by rw [seen]; congr 1; omega⟩

/-- the conclusion of the comparison, for the point `x` with the letters `l`, the letter `i` and the depth `n` -/
def Cmp (x : M) (l : ℕ → (𝕋).P) (i : (𝕋).P) (n : ℕ) (K E : ℝ) : Prop := ∀ w ∈ Idx, ∀ v ∈ Idx, ∀ z u : M, z = (𝕋).comp ((𝕋).pre l n) w → u = (𝕋).comp ((𝕋).pre l n) v → z ≠ x → u ≠ x → ‖(z - x : ℂ)‖ ≤ K * ‖(u - x : ℂ)‖ → ‖(u - x : ℂ)‖ ≤ K * ‖(z - x : ℂ)‖ →
  ‖(((𝕋).τ i z : ℂ) - (𝕋).τ i x) / ((𝕋).τ i u - (𝕋).τ i x) / ((z - x : ℂ) / (u - x)) - 1‖ ≤ E

/-- powers of `s = q^(1/4)` -/
lemma pow_quart {q s : ℝ} (hs : 0 < s) (hs1 : s < 1) (e : s ^ 4 = q) {a c n : ℕ} (h : n ≤ 4 * a + c) : q ^ a ≤ s ^ n / s ^ c := by
  rw [le_div_iff₀ (by positivity), ← e, ← pow_mul, ← pow_add]
  exact pow_le_pow_of_le_one hs.le hs1.le h

theorem copy_loc (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} (hs : ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω)) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {C₁ : ℝ} (hC₁ : 0 < C₁) {n₁ : ℕ}
    (H₁ : ∀ (j : Tr b B δ θ) (L : ℕ), ∀ n ≥ n₁, ∀ ω, Bd b ω → (∀ k : ℕ, ω (k - n) = tl j L k) → ∀ (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M), Tow b B δ θ ω (s ω) (y ω) → ∀ (D : Dat) (h : Tan D.U), Bornology.IsBounded D.U → D.At b B δ θ ρ s y ω h →
      ‖hR (lp j.l (L + 1 + n)) D.U j.x - h‖ ≤ C₁ * q ^ n) {C₂ : ℝ} (hC₂ : 0 < C₂)
    (H₂ : ∀ w v : List (𝕋).P, (∀ i ∈ w, (𝕋).period i ≤ b) → (∀ i ∈ v, (𝕋).period i ≤ b) → diam ((𝕋).copy (w ++ v)) ≤ C₂ * q ^ v.length * diam ((𝕋).copy w)) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hσq : σ ^ 4 = q)
    {κ₁ : ℝ} (hκ₁ : 1 ≤ κ₁) {ω₀ : ℤ → (𝕋).P} (hω₀ : Bd b ω₀) : ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ m, ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → Ws ω₀ m (seen l (n / 2)) → ∀ i, (𝕋).period i ≤ b → Cmp x l i n κ₁ (C * σ ^ n) := by
  obtain ⟨D, hD⟩ := exists_dat K hs hω₀
  obtain ⟨h₀, H⟩ := hD ω₀ hω₀ (ws_self _ _)
  obtain ⟨u, hu⟩ := exists_can hT hω₀
  have W := H.2.2 u _ (can_cvg hu)
  have hbd : Bornology.IsBounded D.U := W.uc.isBounded.subset subset_closure
  obtain ⟨κ, hκ, m₁, k1⟩ := chart_ex H
  obtain ⟨m₂, k2⟩ := chart_up H hκ
  obtain ⟨m₃, k3⟩ := chart_idx H (by positivity : 0 < κ / 8) (by linarith : κ / 8 < κ)
  obtain ⟨C₃, hC₃, k4⟩ := slice_var (b := b) (B := B) (δ := δ) (θ := θ) hκ W.gr.hρ W.gr.hr hκ₁
  set m₀ := D.m + m₁ + m₂ + m₃ with hm₀
  -- the error
  set C₅ : ℝ := 1 + 2 * C₁ / σ ^ 6 + 4 * C₂ / σ ^ (4 * m₂ + 4) with hC₅
  have g1 : 0 < 2 * C₁ / σ ^ 6 := by positivity
  have g2 : 0 < 4 * C₂ / σ ^ (4 * m₂ + 4) := by positivity
  have hC5 : 1 ≤ C₅ := by linarith
  obtain ⟨n₂, hn₂⟩ := rate_small (C := C₃ * C₅) hσ hσ1 one_pos
  refine ⟨2 * (m₀ + n₁) + 4 + n₂, C₃ * C₅, by positivity, fun n hn x l hx hl hw i hi w hw' v hv' z u' hz hu' z0 u0 r1 r2 => ?_⟩
  set j := n / 2 with hj
  set ω := seen l j with hω
  have hωb : Bd b ω := fun p => hl _
  obtain ⟨T, rfl, rfl⟩ := hT.tr hx hl
  obtain ⟨T', hT'x, hT'l⟩ := hT.tr (itin_cons hx i) (fun k => by cases k with | zero => exact hi | succ k => exact hl k)
  have w1 : Win ω₀ m₀ T j := (win_seen (by omega)).trans (hw.mono (by omega))
  have w2 : Win ω₀ m₀ T' (j + 1) := ⟨by omega, fun p hp => by
    rw [← w1.2 p hp, hT'l]
    have := (abs_le.1 hp).1
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (j : ℤ) + p = a := ⟨((j : ℤ) + p).toNat, by omega⟩
    rw [ha, show ((j + 1 : ℕ) : ℤ) + p = (a + 1 : ℕ) by push_cast; omega]; rfl⟩
  have htl : tl T' (j + 1) = tl T j := funext fun a => by
    simp only [tl]; rw [hT'l, show j + 1 + 1 + a = (j + 1 + a) + 1 by omega]; rfl
  have hdd : T.d j = T'.d (j + 1) := itin_eq (l := tl T j) (fun k => by have := tl_cls T' (j + 1) k; rwa [htl] at this) fun k => tl_cls T j k
  -- the coordinates
  obtain ⟨ψ, c1⟩ := k1 T j (w1.mono (by omega))
  obtain ⟨ψ', c2⟩ := k1 T' (j + 1) (w2.mono (by omega))
  have u1 := k2 T j (w1.mono (by omega)) ψ c1
  have u2 := k2 T' (j + 1) (w2.mono (by omega)) ψ' c2
  obtain ⟨i1, i2, i3⟩ := k3 T j (w1.mono (by omega)) ψ c1
  obtain ⟨i1', -, i3'⟩ := k3 T' (j + 1) (w2.mono (by omega)) ψ' c2
  -- the classes
  obtain ⟨a, ha⟩ : ∃ a, n = j + 1 + (m₂ + a) := ⟨n - j - 1 - m₂, by omega⟩
  have hsplit : (𝕋).pre T.l n = (𝕋).pre T.l (j + 1) ++ (𝕋).pre (tl T j) (m₂ + a) := by rw [ha]; exact (𝕋).pre_add _ _ _
  have cl : ∀ w ∈ Idx, ∀ z : M, z = (𝕋).comp ((𝕋).pre T.l n) w → ∃ w' ∈ Idx, w' ∈ (𝕋).copy ((𝕋).pre (tl T j) m₃) ∧ z = (𝕋).comp ((𝕋).pre T.l (j + 1)) w' ∧ (𝕋).τ i z = (𝕋).comp ((𝕋).pre T'.l (j + 1 + 1)) w' := fun w hw z hz => by
    refine ⟨(𝕋).comp ((𝕋).pre (tl T j) (m₂ + a)) w, idx_comp _ hw, pre_le (by omega) ⟨w, rfl⟩, by rw [hz, hsplit, (𝕋).comp_append]; rfl, ?_⟩
    have e : (𝕋).pre T'.l (j + 1 + 1) = i :: (𝕋).pre T.l (j + 1) := by
      rw [hT'l, show j + 1 + 1 = 1 + (j + 1) by omega, pre_succ, pro_shift]; rfl
    rw [e, hz, hsplit, (𝕋).comp_append]; rfl
  obtain ⟨w', a1, a2, a3, a4⟩ := cl w hw' z hz
  obtain ⟨v', b1, b2, b3, b4⟩ := cl v hv' u' hu'
  obtain ⟨gw, t, t1, t2, t3⟩ := i3 w' a1 a2
  obtain ⟨gv, p, p1, p2, p3⟩ := i3 v' b1 b2
  obtain ⟨-, t', t1', t2', t3'⟩ := i3' w' a1 (by rw [htl]; exact a2)
  obtain ⟨-, p', p1', p2', p3'⟩ := i3' v' b1 (by rw [htl]; exact b2)
  rw [← a3] at t3; rw [← b3] at p3; rw [← a4] at t3'; rw [← b4] at p3'
  rw [mem_closedBall_zero_iff] at t1 p1 t1' p1'
  have hin : ∀ {t : ℂ}, ‖t‖ ≤ κ / 8 → t ∈ ball (0 : ℂ) κ := fun {t} h => by rw [mem_ball_zero_iff]; linarith
  -- two points that coincide
  rcases eq_or_ne z u' with rfl | hzu
  · have n1 : (z : ℂ) - T.x ≠ 0 := sub_ne_zero.2 fun h => z0 (Subtype.ext h)
    have n2 : ((𝕋).τ i z : ℂ) - (𝕋).τ i T.x ≠ 0 := sub_ne_zero.2 fun h => z0 ((𝕋).comp_injective [i] (Subtype.ext h))
    rw [div_self n1, div_self n2, div_one, sub_self, norm_zero]; positivity
  have hyc : (𝕋).comp ((𝕋).pre T.l (j + 1)) (T.d j) = T.x := T.tw.comp j
  have nw : w' ≠ T.d j := fun h => z0 (by rw [a3, h, hyc])
  have nv : v' ≠ T.d j := fun h => u0 (by rw [b3, h, hyc])
  have nwv : w' ≠ v' := fun h => hzu (by rw [a3, b3, h])
  -- the sizes
  set ε := C₅ * σ ^ n with hε
  have hσn : 0 < σ ^ n := by positivity
  have hσn1 : σ ^ n ≤ 1 := pow_le_one₀ hσ.le hσ1.le
  have hε2 : 4 * C₂ * q ^ a ≤ ε ^ 2 := by
    have h1 := pow_quart hσ hσ1 hσq (a := a) (c := 4 * m₂ + 4) (n := 2 * n) (by omega)
    have h3 : 4 * C₂ / σ ^ (4 * m₂ + 4) ≤ C₅ ^ 2 := by nlinarith
    calc 4 * C₂ * q ^ a ≤ 4 * C₂ * (σ ^ (2 * n) / σ ^ (4 * m₂ + 4)) := by gcongr
      _ = 4 * C₂ / σ ^ (4 * m₂ + 4) * (σ ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2]; ring
      _ ≤ C₅ ^ 2 * (σ ^ n) ^ 2 := by gcongr
      _ = _ := by rw [hε, mul_pow]
  have hz' : z ∈ (𝕋).copy ((𝕋).pre T.l (j + 1 + m₂ + a)) := by rw [Nat.add_assoc, ← ha]; exact ⟨w, hz.symm⟩
  have hu'' : u' ∈ (𝕋).copy ((𝕋).pre T.l (j + 1 + m₂ + a)) := by rw [Nat.add_assoc, ← ha]; exact ⟨v, hu'.symm⟩
  have up : ∀ {z : M}, z ∈ (𝕋).copy ((𝕋).pre T.l (j + 1 + m₂ + a)) → (𝕋).τ i z ∈ (𝕋).copy ((𝕋).pre T'.l (j + 1 + 1 + m₂ + a)) := fun {z} ⟨w, hw⟩ => by
    rw [hT'l, show j + 1 + 1 + m₂ + a = 1 + (j + 1 + m₂ + a) by omega, pre_succ, pro_shift]; exact ⟨w, by rw [← hw]; rfl⟩
  have s1 := (pos_small c1 hκ u1 hq hC₂ H₂ (hin t1) hz' t3).trans hε2
  have s2 := (pos_small c1 hκ u1 hq hC₂ H₂ (hin p1) hu'' p3).trans hε2
  have s3 := (pos_small c2 hκ u2 hq hC₂ H₂ (hin t1') (up hz') t3').trans hε2
  have s4 := (pos_small c2 hκ u2 hq hC₂ H₂ (hin p1') (up hu'') p3').trans hε2
  -- the closeness of the levels
  obtain ⟨h₁, H'⟩ := hD ω hωb (hw.mono (by omega))
  obtain ⟨n', hn'⟩ : ∃ n', j = n' + 1 := ⟨j - 1, by omega⟩
  have hl1 : ∀ k : ℕ, ω (k - n') = tl T 0 k := fun k => by
    simp only [hω, seen, tl]; congr 1; omega
  have q1 := H₁ T 0 n' (by omega) ω hωb hl1 s y (hs ω hωb) D h₁ hbd H'
  have q2 := H₁ T' 1 n' (by omega) ω hωb (fun k => by rw [hl1 k]; simp only [tl]; rw [hT'l, show 1 + 1 + k = (0 + 1 + k) + 1 by omega]; rfl) s y (hs ω hωb) D h₁ hbd H'
  rw [show 0 + 1 + n' = j by omega] at q1
  rw [show 1 + 1 + n' = j + 1 by omega] at q2
  have q3 : ‖hR (lp T'.l (j + 1)) D.U (ψ' 0) - hR (lp T.l j) D.U (ψ 0)‖ ≤ ε := by
    have e1 : ψ 0 = T.x := c1.2.2.2.1
    have e2 : ψ' 0 = T'.x := c2.2.2.2.1
    rw [e1, e2]
    have h1 := pow_quart hσ hσ1 hσq (a := n') (c := 6) (n := n) (by omega)
    have h2 : 2 * (C₁ * q ^ n') ≤ ε := by
      calc 2 * (C₁ * q ^ n') ≤ 2 * (C₁ * (σ ^ n / σ ^ 6)) := by gcongr
        _ = 2 * C₁ / σ ^ 6 * σ ^ n := by ring
        _ ≤ ε := by rw [hε]; gcongr; linarith
    have h3 := norm_sub_le_norm_sub_add_norm_sub (hR (lp T'.l (j + 1)) D.U T'.x) h₁ (hR (lp T.l j) D.U T.x)
    rw [norm_sub_rev h₁] at h3; linarith
  have key := k4 h₀ T T' j (j + 1) ψ ψ' (c1.lc i1) (c2.lc i1') w' v' hdd i2 gw gv
    (fun h hh => ⟨Dat.At.ne H (can_cvg hu) gw i2 nw hh, Dat.At.ne H (can_cvg hu) gv i2 nv hh, Dat.At.ne H (can_cvg hu) gw gv nwv hh⟩) t p t' p' t1 p1 t1' p1' t2 p2 t2' p2' ε (by rw [hε, ← mul_assoc]; exact hn₂ n (by omega)) q3 s1 s2 s3 s4
    (by rw [t3, p3]; exact r1) (by rw [t3, p3]; exact r2)
  rw [t3, p3, t3', p3', hT'x] at key
  refine key.trans (le_of_eq ?_)
  rw [hε, mul_assoc]

/-- **the comparison for all parameters of type `≤ b`** -/
theorem copy_var (b : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) : ∃ (C r : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ i, (𝕋).period i ≤ b → ∀ n ≥ n₀, Cmp x l i n κ (C * r ^ n) := by
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tcv b
  have hT : HT b B δ θ := hT
  have hex : ∀ ω : ℤ → (𝕋).P, (∀ j, (𝕋).period (ω j) ≤ b) → ∃ s y, Tow b B δ θ ω s y := fun ω hω => tcv_tow K hT hω
  have h0 : ∃ (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M), ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω) := by
    classical
    exact ⟨fun ω => if h : Bd b ω then (hex ω h).choose else fun _ => 0, fun ω => if h : Bd b ω then (hex ω h).choose_spec.choose else fun _ => ⟨0, zero_mem_M⟩, fun ω h => by
      simp only [dite_eq_left h]; exact (hex ω h).choose_spec.choose_spec⟩
  obtain ⟨s, y, hs⟩ := h0
  obtain ⟨r₁, hr₁, hr₁', C₁, hC₁, n₁, H₁⟩ := lvl_rate K hex
  obtain ⟨C₂, r₂, hC₂, hr₂, hr₂', H₂⟩ := copy_geo b
  set q := max r₁ r₂ with hq
  have hq0 : 0 < q := lt_max_of_lt_left hr₁
  have hq1 : q < 1 := max_lt hr₁' hr₂'
  obtain ⟨σ, hσ, hσq⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ^ 4 = q := ⟨q ^ (((4 : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow hq0.le (by norm_num)⟩
  have hσ1 : σ < 1 := by
    by_contra h
    have := one_le_pow₀ (not_lt.1 h) (n := 4)
    rw [hσq] at this; linarith
  have loc : ∀ ω₀ : {ω // Bd b ω}, ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ n ≥ m, ∀ (x : M) (l : ℕ → (𝕋).P), (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → Ws ω₀.1 m (seen l (n / 2)) → ∀ i, (𝕋).period i ≤ b → Cmp x l i n κ (C * σ ^ n) := fun ⟨ω₀, hω₀⟩ =>
    copy_loc K hT hs hq0 hq1 hC₁ (n₁ := n₁) (fun j L n hn ω hω hl s y T D h hB hD => (H₁ j L n hn ω hω hl s y T D h hB hD).trans (by gcongr; exact le_max_left _ _)) hC₂
      (fun w v hw hv => (H₂ w v hw hv).trans (by gcongr; exact le_max_right _ _)) hσ hσ1 hσq hκ hω₀
  choose m C hC H using loc
  obtain ⟨Ω, hΩ⟩ := cover m
  obtain ⟨C₀, hC₀, h1⟩ := fin_up Ω C
  refine ⟨C₀, σ, Ω.sup m, hC₀, hσ, hσ1, fun x l hx hl i hi n hn w hw v hv z u e1 e2 e3 e4 e5 e6 => ?_⟩
  obtain ⟨ω₀, h2, h3⟩ := hΩ (seen l (n / 2)) fun p => hl _
  exact (H ω₀ n ((Finset.le_sup h2).trans hn) x l hx hl h3 i hi w hw v hv z u e1 e2 e3 e4 e5 e6).trans (by gcongr; exact h1 _ h2)

end MLC.Ar

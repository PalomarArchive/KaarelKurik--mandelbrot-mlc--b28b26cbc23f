module

public import MLC.ArX

@[expose] public section

/-! # No foreign little sets near a level

`T : Tw …`: the levels of a parameter `x` of type `≤ b` in the plane of `f_x`. `A_L` = scaling factor of level `L`, `Q = Lit x n` the little sets of a much deeper level.
* `unbr`: one step, inside one level;
* `base`: the same for the first level in the plane of `f_x`;
* **`unbranched`: there is `n₁` such that a point that stays `n₁` steps at level `L` and is in `Q` (after division by `A_L`) is in the filled set of level `L`**, for all `L`. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b : ℕ} {B δ θ : ℝ}

lemma src_bdd (hθ : θ < 1) {s : Co} (hs : s ∈ Box B δ θ) {z : ℂ} (hz : z ∈ src s) : ‖z‖ ≤ B := by
  obtain ⟨t, ht, e⟩ := src_subset hs hz
  rw [← (show ev _ t = z from e)]
  exact hs.2.2.2.2.2.2.2 t (closedBall_subset_ball hθ ht)

/-- bounded sequences and finitely many values: a common subsequence -/
lemma sub_seq {r : ℝ} {m : ℕ} (u v : ℕ → ℂ) (j : ℕ → ℕ) (hu : ∀ n, ‖u n‖ ≤ r) (hv : ∀ n, ‖v n‖ ≤ r) (hj : ∀ n, j n ≤ m) :
    ∃ (φ : ℕ → ℕ) (u₀ v₀ : ℂ) (j₀ : ℕ), StrictMono φ ∧ Tendsto (fun k => u (φ k)) atTop (𝓝 u₀) ∧ Tendsto (fun k => v (φ k)) atTop (𝓝 v₀) ∧ ∀ᶠ k in atTop, j (φ k) = j₀ := by
  have hK : IsCompact ((closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℂ) r) ×ˢ (univ : Set (Fin (m + 1)))) := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod isCompact_univ
  obtain ⟨p, -, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun n => ((u n, v n), ⟨j n, by have := hj n; omega⟩)) fun n => ⟨⟨mem_closedBall_zero_iff.2 (hu n), mem_closedBall_zero_iff.2 (hv n)⟩, mem_univ _⟩
  have l1 := ((continuous_fst.comp continuous_fst).tendsto _).comp hl
  have l2 := ((continuous_snd.comp continuous_fst).tendsto _).comp hl
  have l3 := (continuous_snd.tendsto _).comp hl
  rw [nhds_discrete, tendsto_pure] at l3
  exact ⟨φ, p.1.1, p.1.2, p.2, hφ, l1, l2, l3.mono fun k hk => congrArg Fin.val hk⟩

/-- **one step** -/
theorem unbr (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) (m : ℕ) : ∃ n₁ : ℕ, ∀ (R : ℕ → ℂ → ℂ) (S : ℕ → Co) (d : ℕ → M) (i : ℕ → (𝕋).P), Lv b B δ θ R S d i →
    ∀ L z u j, z ∈ Stay (G (S (L + 1))) (src (S (L + 1))) n₁ → j ≤ m → u * (ar ((𝕋).period (i L)) (R L) * ar ((𝕋).period (i (L + 1))) (R (L + 1))) ∈ Kf (G (S (L + 2))) (src (S (L + 2))) →
      z = (G (S L))^[j] u * ar ((𝕋).period (i L)) (R L) → z ∈ Kf (G (S (L + 1))) (src (S (L + 1))) := by
  obtain ⟨N, hN, hlim⟩ := lv_lim (B := B) b hδ hθ
  by_contra! hcon
  choose R S d i H L z u j hz hj hu hzu hne using hcon
  -- everything at the levels `0, 1, 2`
  have H' := fun k => (H k).shift (L k)
  obtain ⟨φ, s, a, y, ι, hφ, W, hl⟩ := hlim _ _ _ _ H'
  have W' := fun k => hN _ _ _ _ (H k)
  have hu1 : ∀ k, u k * ar ((𝕋).period (i k (L k))) (R k (L k)) ∈ Kf (G (S k (L k + 1))) (src (S k (L k + 1))) := fun k => (W' k).sub₁ (L := L k + 1) (by rw [mul_assoc]; exact hu k)
  have hu0 := fun k => (W' k).sub₁ (hu1 k)
  obtain ⟨σ, z₀, u₀, j₀, hσ, m1, m2, m3⟩ := sub_seq (r := B) (m := m) (fun k => z (φ k)) (fun k => u (φ k)) (fun k => j (φ k)) (fun k => src_bdd hθ ((H _).box _) (hz _ 0 (Nat.zero_le _))) (fun k => src_bdd hθ ((H _).box _) (hu0 _ 0)) fun k => hj _
  have hσt := hσ.tendsto_atTop
  have hφσ : Tendsto (fun k => φ (σ k)) atTop atTop := hφ.tendsto_atTop.comp hσt
  have l0 : ∀ m, Tendsto (fun k => S (φ (σ k)) (L (φ (σ k)) + m)) atTop (𝓝 (s m)) := fun m => (hl m).1.comp hσt
  have a0 : Tendsto (fun k => ar ((𝕋).period (i (φ (σ k)) (L (φ (σ k))))) (R (φ (σ k)) (L (φ (σ k))))) atTop (𝓝 (a 0)) := (hl 0).2.2.2.comp hσt
  have a1 : Tendsto (fun k => ar ((𝕋).period (i (φ (σ k)) (L (φ (σ k)) + 1))) (R (φ (σ k)) (L (φ (σ k)) + 1))) atTop (𝓝 (a 1)) := (hl 1).2.2.2.comp hσt
  have hz₀ : z₀ ∈ Kf (G (s 1)) (src (s 1)) := (orb_lim hδ hθ (fun k => (H _).box _) (W.box 1) (l0 1) m1 fun n => by
    filter_upwards [hφσ.eventually_ge_atTop n] with k hk using hz _ n hk).1
  have hu₀ : u₀ * sca a 0 2 ∈ Kf (G (s 2)) (src (s 2)) := by
    have e : sca a 0 2 = a 0 * a 1 := by simp [sca, Finset.prod_range_succ]
    rw [e]
    exact kf_lim hδ hθ (fun k => (H _).box _) (W.box 2) (l0 2) (m2.mul (a0.mul a1)) (.of_forall fun k => hu _)
  have hu₁ : u₀ ∈ Kf (G (s 0)) (src (s 0)) := kf_lim hδ hθ (fun k => (H _).box _) (W.box 0) (l0 0) m2 (.of_forall fun k => hu0 _)
  have e0 : z₀ = (G (s 0))^[j₀] u₀ * a 0 := by
    refine tendsto_nhds_unique m1 (((orb_fwd hδ (fun k => (H _).box _) (W.box 0) (l0 0) m2 hu₁ j₀).mul a0).congr' ?_)
    filter_upwards [m3] with k hk
    rw [← hk]; exact (hzu _).symm
  have hoff := W.off hθ (L := 0) (j := j₀) hu₀ (by rw [← e0]; exact hz₀)
  -- back to a finite stage
  obtain ⟨k, k1, k2⟩ := (m3.and (hσt.eventually (hl 0).2.2.1)).exists
  have k2' : i (φ (σ k)) (L (φ (σ k))) = ι 0 := k2
  have k1' : j (φ (σ k)) = j₀ := k1
  obtain ⟨n, hn⟩ := Nat.dvd_of_mod_eq_zero hoff
  refine hne (φ (σ k)) ?_
  have h1 := (W' (φ (σ k))).nest_orb (L (φ (σ k))) (hu1 (φ (σ k))) n
  have ha := (H (φ (σ k))).ne (L (φ (σ k)))
  rw [mul_div_cancel_right₀ _ ha] at h1
  rw [hzu, k1', hn, ← k2', h1, div_mul_cancel₀ _ ha]
  exact kf_iter (hu1 _) n

/-! ## 2. The levels in the plane of `f_x` -/

lemma Lw.stay_up {N : ℕ} {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} (H : Lw b B δ θ N s a y ι) {n : ℕ} (hn : 2 * N ≤ n) (L : ℕ) {z : ℂ} (hz : z ∈ Stay (G (s (L + 1))) (src (s (L + 1))) n) : z / a L ∈ Stay (G (s L)) (src (s L)) n := by
  have hq := (𝕋).two_le_period (ι L)
  have key : ∀ i ≤ n - N, (G (s L))^[(𝕋).period (ι L) * i] (z / a L) = (G (s (L + 1)))^[i] z / a L := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Nat.mul_succ, add_comm, iterate_add_apply, ih (by omega), iterate_succ_apply', H.link L _ fun k hk => by rw [← iterate_add_apply]; exact hz _ (by omega), mul_div_cancel_left₀ _ (H.ne L)]
  intro k hk
  have h1 : k / (𝕋).period (ι L) ≤ k / 2 := Nat.div_le_div_left hq two_pos
  rw [← Nat.mod_add_div k ((𝕋).period (ι L)), iterate_add_apply, key _ (by omega)]
  exact H.stay L _ (fun j hj => by rw [← iterate_add_apply]; exact hz _ (by omega)) _ ((Nat.mod_lt _ (by omega)).le.trans (H.per L))

namespace Tw
variable {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d)
include T

lemma lvm : ∃ t t' ρ v, Wd.Lvm b x 0 ((𝕋).lvlPeriod l) t t' ρ v := by
  obtain ⟨t, t', ρ, v, h, -⟩ := Mx.lvm_run T.it T.bd
  exact ⟨t, t', ρ, v, h⟩

lemma anti {i j : ℕ} (h : i ≤ j) : Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l j) ⊆ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l i) := by
  obtain ⟨t, t', ρ, v, H⟩ := T.lvm
  exact antitone_nat_of_succ_le (f := fun j => Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l j)) (fun j => kn_sub H j) h

lemma modk (k m : ℕ) : (f (x : ℂ))^[m % (𝕋).lvlPeriod l (k + 1)] '' Tun.Kn x ((𝕋).lvlPeriod l (k + 1)) = (f (x : ℂ))^[m] '' Tun.Kn x ((𝕋).lvlPeriod l (k + 1)) := by
  obtain ⟨t, t', ρ, v, H⟩ := T.lvm
  obtain ⟨-, K, -, X⟩ := pet H k
  exact lit_mod X m

lemma iter {L : ℕ} {u : ℂ} (hu : u ∈ Kf (G (S L)) (src (S L))) (j : ℕ) : (G (S L))^[j] u / A ((𝕋).lvlPeriod l (L + 1)) x = (f (x : ℂ))^[(𝕋).lvlPeriod l (L + 1) * j] (u / A ((𝕋).lvlPeriod l (L + 1)) x) := by
  induction j with
  | zero => rfl
  | succ j ih => 
    have h1 : (G (S L))^[j] u ∈ src (S L) := kf_iter hu j 0
    rw [iterate_succ_apply', T.lv.eq L h1, Ret_apply, mul_div_cancel_left₀ _ (T.ne L), ih, ← iterate_add_apply, Nat.mul_succ, add_comm]

lemma lvl_le (L : ℕ) : (𝕋).lvlPeriod l (L + 1) ≤ b * (𝕋).lvlPeriod l L := by
  rw [(𝕋).lvlPeriod_succ, mul_comm]; exact Nat.mul_le_mul_right _ (T.bd L)

end Tw

lemma iter_joint (n : ℕ) : Continuous fun p : ℂ × ℂ => (f p.1)^[n] p.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    have : (fun p : ℂ × ℂ => (f p.1)^[n + 1] p.2) = fun p => ((f p.1)^[n] p.2) ^ 2 + p.1 := funext fun p => iterate_succ_apply' _ _ _
    rw [this]; exact (ih.pow 2).add continuous_fst

/-- the maps `Ret n x` in a limit -/
lemma lim_eq (hδ : 0 < δ) {S : ℕ → Co} {s : Co} (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {x : ℕ → ℂ} {x₀ : ℂ} (hx : Tendsto x atTop (𝓝 x₀)) {n : ℕ} (hA : A n x₀ ≠ 0)
    (he : ∀ᶠ k in atTop, EqOn (G (S k)) (Ret n (x k)) (src (S k))) : EqOn (G s) (Ret n x₀) (src s) := fun z hz => by
  have h1 := g_lim hδ hs (box_nw hS hl) (tendsto_const_nhds (x := z)) hz
  have h2 : Tendsto (fun k => A n (x k)) atTop (𝓝 (A n x₀)) := ((continuous_A n).tendsto _).comp hx
  have h3 : Tendsto (fun k => A n (x k) * (f (x k))^[n] (z / A n (x k))) atTop (𝓝 (A n x₀ * (f x₀)^[n] (z / A n x₀))) :=
    h2.mul (((iter_joint n).tendsto (x₀, z / A n x₀)).comp (hx.prodMk_nhds (tendsto_const_nhds.div h2 hA)))
  rw [Ret_apply]
  refine tendsto_nhds_unique h1 (h3.congr' ?_)
  filter_upwards [he, src_ev hδ hS hs hl (tendsto_const_nhds (x := z)) hz] with k k1 k2
  rw [k1 k2, Ret_apply]

/-- **the first level in the plane of the polynomial** -/
theorem base (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ n₁ : ℕ, ∀ (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d →
    ∀ z m, z ∈ Stay (G (S 0)) (src (S 0)) n₁ → z / A ((𝕋).lvlPeriod l 1) x ∈ (f (x : ℂ))^[m] '' Tun.Kn x ((𝕋).lvlPeriod l 2) → z ∈ Kf (G (S 0)) (src (S 0)) := by
  obtain ⟨N, -, hlim⟩ := lv_lim (B := B) b hδ hθ
  by_contra! hcon
  choose x l S d T z m hz hm hne using hcon
  -- the exponent can be reduced
  have hlb : ∀ k, (𝕋).lvlPeriod (l k) 2 ≤ b * b := fun k => by
    have h1 := (T k).lvl_le 0; have h2 := (T k).lvl_le 1
    have h0 : (𝕋).lvlPeriod (l k) 0 = 1 := rfl
    rw [h0, mul_one] at h1; exact h2.trans (Nat.mul_le_mul_left _ h1)
  have hm' : ∀ k, ∃ v j, j ≤ b * b ∧ v ∈ Tun.Kn (x k : ℂ) ((𝕋).lvlPeriod (l k) 2) ∧ (f (x k : ℂ))^[j] v = z k / A ((𝕋).lvlPeriod (l k) 1) (x k) := fun k => by
    have h1 := hm k
    rw [← (T k).modk 1] at h1
    obtain ⟨v, hv, e⟩ := h1
    obtain ⟨t, t', ρ, v', H⟩ := (T k).lvm
    exact ⟨v, _, (Nat.mod_lt _ (H.pos 2)).le.trans (hlb k), hv, e⟩
  choose v j hj hv hvz using hm'
  obtain ⟨φ, s, a, y, ι, hφ, W, hl⟩ := hlim _ _ _ _ fun k => (T k).lv
  -- the first letter
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  obtain ⟨i₀, φ', hφ', hi₀⟩ : ∃ i₀ : (𝕋).P, ∃ φ' : ℕ → ℕ, StrictMono φ' ∧ ∀ k, l (φ (φ' k)) 0 = i₀ := by
    obtain ⟨i₀, hi⟩ := Finite.exists_infinite_fiber (fun k => (⟨l (φ k) 0, (T _).bd 0⟩ : {i : (𝕋).P // (𝕋).period i ≤ b}))
    have h1 : {k | l (φ k) 0 = i₀.1}.Infinite := by
      refine (Set.infinite_coe_iff.1 hi).mono fun k hk => congrArg Subtype.val hk
    obtain ⟨φ', h2, h3⟩ := extraction_of_frequently_atTop (Nat.frequently_atTop_iff_infinite.2 h1)
    exact ⟨i₀.1, φ', h2, h3⟩
  have hw : ∀ k, v k * A ((𝕋).lvlPeriod (l k) 2) (x k) ∈ Kf (G (S k 1)) (src (S k 1)) := fun k => by
    rw [(T k).kn 1, mul_div_cancel_right₀ _ ((T k).ne 1)]; exact hv k
  obtain ⟨σ, z₀, w₀, j₀, hσ, m1, m2, m3⟩ := sub_seq (r := B) (m := b * b) (fun k => z (φ (φ' k))) (fun k => v (φ (φ' k)) * A ((𝕋).lvlPeriod (l (φ (φ' k))) 2) (x (φ (φ' k)))) (fun k => j (φ (φ' k)))
    (fun k => src_bdd hθ ((T _).lv.box 0) (hz _ 0 (Nat.zero_le _))) (fun k => src_bdd hθ ((T _).lv.box 1) (hw _ 0)) fun k => hj _
  set ψ : ℕ → ℕ := fun k => φ (φ' (σ k)) with hψ
  have hσt : Tendsto (fun k => φ' (σ k)) atTop atTop := hφ'.tendsto_atTop.comp hσ.tendsto_atTop
  have hψt : Tendsto ψ atTop atTop := hφ.tendsto_atTop.comp hσt
  have l0 : ∀ m, Tendsto (fun k => S (ψ k) m) atTop (𝓝 (s m)) := fun m => (hl m).1.comp hσt
  have l1 : ∀ᶠ k in atTop, l (ψ k) 1 = ι 0 := hσt.eventually (hl 0).2.2.1
  have l2 : ∀ k, l (ψ k) 0 = i₀ := fun k => hi₀ _
  -- the limit parameter
  set x₀ : M := (𝕋).τ i₀ (y 0) with hx₀
  set l₀ : ℕ → (𝕋).P := fun n => Nat.casesOn n i₀ ι with hl₀
  have hxl : Tendsto (fun k => x (ψ k)) atTop (𝓝 x₀) := by
    obtain ⟨t, t', P, X, -⟩ := (Tn.sys Tn.dht).word Tn.dht [] i₀
    refine (((X.cont.tendsto _).comp ((hl 0).2.1.comp hσt))).congr fun k => ?_
    have h1 := (T (ψ k)).comp 0
    rw [← h1]
    show (𝕋).comp ([] ++ [i₀]) _ = (𝕋).comp [l (ψ k) 0] _
    rw [l2 k]; rfl
  have hxc : Tendsto (fun k => (x (ψ k) : ℂ)) atTop (𝓝 (x₀ : ℂ)) := (continuous_subtype_val.tendsto _).comp hxl
  have hit : (𝕋).Itin x₀ l₀ := by
    have h1 := itin_of (y := fun n => Nat.casesOn n x₀ y) (ι := l₀) (fun L => by cases L with
      | zero => rfl
      | succ L => exact W.dyn L) 0
    have h2 : (fun k => l₀ (0 + k)) = l₀ := funext fun k => by rw [zero_add]
    rw [h2] at h1; exact h1
  have hbd : ∀ k, (𝕋).period (l₀ k) ≤ b := fun k => by
    cases k with
    | zero => have := (T (ψ 0)).bd 0; rwa [l2 0] at this
    | succ k => exact W.per k
  obtain ⟨B₀, δ₀, θ₀, -, -, hex⟩ := exists_lv b
  obtain ⟨S₀, d₀, T₀⟩ := hex x₀ l₀ hit hbd
  have p1 : ∀ k, (𝕋).lvlPeriod (l (ψ k)) 1 = (𝕋).lvlPeriod l₀ 1 := fun k => by simp [TuningData.lvlPeriod, l2 k, hl₀]
  have p2 : ∀ᶠ k in atTop, (𝕋).lvlPeriod (l (ψ k)) 2 = (𝕋).lvlPeriod l₀ 2 := l1.mono fun k hk => by simp [TuningData.lvlPeriod, Finset.prod_range_succ, l2 k, hk, hl₀]
  have hp : ∀ L, 1 ≤ (𝕋).lvlPeriod l₀ L := fun L => by obtain ⟨t, t', ρ, v', H⟩ := T₀.lvm; exact H.pos L
  have q1 := lim_eq hδ (fun k => (T (ψ k)).lv.box 0) (W.box 0) (l0 0) hxc (T₀.ne 0) (.of_forall fun k => by have := (T (ψ k)).lv.eq 0; simp only [zero_add] at this ⊢; rwa [p1 k] at this)
  have q2 := lim_eq hδ (fun k => (T (ψ k)).lv.box 1) (W.box 1) (l0 1) hxc (T₀.ne 1) (p2.mono fun k hk => by have := (T (ψ k)).lv.eq 1; simp only [one_add_one_eq_two] at this ⊢; rwa [hk] at this)
  have hz₀ : z₀ ∈ Kf (G (s 0)) (src (s 0)) := (orb_lim hδ hθ (fun k => (T _).lv.box 0) (W.box 0) (l0 0) m1 fun n => by
    filter_upwards [hψt.eventually_ge_atTop n] with k hk using hz _ n hk).1
  have hw₀ : w₀ ∈ Kf (G (s 1)) (src (s 1)) := kf_lim hδ hθ (fun k => (T _).lv.box 1) (W.box 1) (l0 1) m2 (.of_forall fun k => hw _)
  have r1 := (kn_box hθ (W.box 0) (hp 1) (T₀.ne 0) q1 (W.cls 0) z₀).1 hz₀
  have r2 := (kn_box hθ (W.box 1) (hp 2) (T₀.ne 1) q2 (W.cls 1) w₀).1 hw₀
  -- the relation in the limit
  have a1 : Tendsto (fun k => A ((𝕋).lvlPeriod l₀ 1) (x (ψ k))) atTop (𝓝 (A ((𝕋).lvlPeriod l₀ 1) x₀)) := ((continuous_A _).tendsto _).comp hxc
  have a2 : Tendsto (fun k => A ((𝕋).lvlPeriod l₀ 2) (x (ψ k))) atTop (𝓝 (A ((𝕋).lvlPeriod l₀ 2) x₀)) := ((continuous_A _).tendsto _).comp hxc
  have e0 : z₀ / A ((𝕋).lvlPeriod l₀ 1) x₀ = (f (x₀ : ℂ))^[j₀] (w₀ / A ((𝕋).lvlPeriod l₀ 2) x₀) := by
    refine tendsto_nhds_unique (m1.div a1 (T₀.ne 0)) ((((iter_joint j₀).tendsto (_, _)).comp (hxc.prodMk_nhds (m2.div a2 (T₀.ne 1)))).congr' ?_)
    filter_upwards [m3, p2] with k k1 k2
    have k1' : j (ψ k) = j₀ := k1
    have h1 := hvz (ψ k)
    rw [k1', p1 k] at h1
    have h2 := (T (ψ k)).ne 1
    show (f (x (ψ k) : ℂ))^[j₀] (v (ψ k) * A ((𝕋).lvlPeriod (l (ψ k)) 2) (x (ψ k)) / A ((𝕋).lvlPeriod l₀ 2) (x (ψ k))) = z (ψ k) / A ((𝕋).lvlPeriod l₀ 1) (x (ψ k))
    rw [← h1, ← k2, mul_div_cancel_right₀ _ h2]
  have hoff : j₀ % (𝕋).lvlPeriod l₀ 1 = 0 := by
    by_contra hcon
    obtain ⟨t, t', ρ, v', H⟩ := T₀.lvm
    refine no_touch H 0 (i := 0) (j := j₀) (z := z₀ / A ((𝕋).lvlPeriod l₀ 1) x₀) ?_ ?_ ?_ j₀ ?_
    · rw [zero_add, Nat.zero_mod]; exact fun h => hcon h.symm
    · rw [iterate_zero, image_id]; exact r1
    · rw [e0]; exact mem_image_of_mem _ (T₀.anti one_le_two r2)
    · rw [e0]; exact mem_image_of_mem _ r2
  obtain ⟨k, hk⟩ := m3.exists
  have hk' : j (ψ k) = j₀ := hk
  refine hne (ψ k) (((T (ψ k)).kn 0 _).2 ?_)
  have h1 : (f (x (ψ k) : ℂ))^[j₀] '' Tun.Kn (x (ψ k)) ((𝕋).lvlPeriod (l (ψ k)) 1) = Tun.Kn (x (ψ k)) ((𝕋).lvlPeriod (l (ψ k)) 1) := by
    rw [← (T (ψ k)).modk 0 j₀, zero_add, p1 k, hoff, iterate_zero, image_id]
  show z (ψ k) / A ((𝕋).lvlPeriod (l (ψ k)) 1) (x (ψ k)) ∈ Tun.Kn (x (ψ k)) ((𝕋).lvlPeriod (l (ψ k)) 1)
  rw [← h1, ← hvz (ψ k), hk']
  exact mem_image_of_mem _ ((T (ψ k)).anti one_le_two (hv _))

/-- **no foreign little sets near a level** -/
theorem unbranched (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ n₁ : ℕ, ∀ (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d →
    ∀ L K z m, L + 2 ≤ K → z ∈ Stay (G (S L)) (src (S L)) n₁ → z / A ((𝕋).lvlPeriod l (L + 1)) x ∈ (f (x : ℂ))^[m] '' Tun.Kn x ((𝕋).lvlPeriod l K) → z ∈ Kf (G (S L)) (src (S L)) := by
  obtain ⟨N, hN, -⟩ := lv_lim (B := B) b hδ hθ
  obtain ⟨m₀, h0⟩ := base (B := B) b hδ hθ
  obtain ⟨m₁, h1⟩ := unbr (B := B) b hδ hθ (b * b)
  refine ⟨2 * N + m₀ + m₁, fun x l S d T L => ?_⟩
  have W := hN _ _ _ _ T.lv
  obtain ⟨t, t', ρ, v', H⟩ := T.lvm
  induction L with
  | zero => exact fun K z m hK hz hm => h0 x l S d T z m (fun k hk => hz k (by omega)) (image_mono (T.anti hK) hm)
  | succ L ih =>
    intro K z m hK hz hm
    have ha := T.lv.ne L
    have hmul := T.mul L
    -- the point at level `L`
    have g1 : z / ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) ∈ Stay (G (S L)) (src (S L)) (2 * N + m₀ + m₁) := W.stay_up (by omega) L hz
    have e1 : z / ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) / A ((𝕋).lvlPeriod l (L + 1)) x = z / A ((𝕋).lvlPeriod l (L + 1 + 1)) x := by rw [hmul, div_div, mul_comm]
    have g2 := ih K _ m (by omega) g1 (by rw [e1]; exact hm)
    have g3 := (T.kn L _).1 g2
    rw [e1] at g3
    obtain ⟨v, hv, hvz⟩ := hm
    have hv3 := T.anti hK hv
    have hoff : m % (𝕋).lvlPeriod l (L + 1) = 0 := by
      by_contra hcon
      refine no_touch H L (i := 0) (j := m) (z := z / A ((𝕋).lvlPeriod l (L + 1 + 1)) x) ?_ ?_ ?_ m ?_
      · rw [Nat.zero_mod]; exact fun h => hcon h.symm
      · rw [iterate_zero, image_id]; exact g3
      · rw [← hvz]; exact mem_image_of_mem _ (T.anti (by omega) hv)
      · rw [← hvz]; exact mem_image_of_mem _ (T.anti (by omega) hv)
    -- a small exponent
    have hm3 : z / A ((𝕋).lvlPeriod l (L + 1 + 1)) x ∈ (f (x : ℂ))^[m % (𝕋).lvlPeriod l (L + 2 + 1)] '' Tun.Kn x ((𝕋).lvlPeriod l (L + 2 + 1)) := by
      rw [T.modk (L + 2) m, ← hvz]; exact mem_image_of_mem _ hv3
    obtain ⟨v₁, hv₁, hvz₁⟩ := hm3
    have hd : (𝕋).lvlPeriod l (L + 1) ∣ (𝕋).lvlPeriod l (L + 2 + 1) := H.dvd (by omega)
    obtain ⟨j, hj⟩ : (𝕋).lvlPeriod l (L + 1) ∣ m % (𝕋).lvlPeriod l (L + 2 + 1) := (Nat.dvd_mod_iff hd).2 (Nat.dvd_of_mod_eq_zero hoff)
    have hjb : j ≤ b * b := by
      have h2 := Nat.mod_lt m (H.pos (L + 2 + 1))
      have h3 := T.lvl_le (L + 2); have h4 := T.lvl_le (L + 1)
      have h5 : (𝕋).lvlPeriod l (L + 1) * j ≤ (𝕋).lvlPeriod l (L + 1) * (b * b) := by
        rw [← hj]; refine h2.le.trans (h3.trans ((Nat.mul_le_mul_left b h4).trans (le_of_eq (by ring))))
      exact Nat.le_of_mul_le_mul_left h5 (H.pos _)
    have hu3 : v₁ * A ((𝕋).lvlPeriod l (L + 1)) x * (ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) * ar ((𝕋).period (l (L + 1 + 1))) (Ret ((𝕋).lvlPeriod l (L + 1 + 1)) x)) ∈ Kf (G (S (L + 2))) (src (S (L + 2))) := by
      rw [show v₁ * A ((𝕋).lvlPeriod l (L + 1)) x * (ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) * ar ((𝕋).period (l (L + 1 + 1))) (Ret ((𝕋).lvlPeriod l (L + 1 + 1)) x)) =
        v₁ * (A ((𝕋).lvlPeriod l (L + 1)) x * ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) * ar ((𝕋).period (l (L + 1 + 1))) (Ret ((𝕋).lvlPeriod l (L + 1 + 1)) x)) by ring, ← hmul, ← T.mul (L + 1), T.kn (L + 2), mul_div_cancel_right₀ _ (T.ne (L + 2))]
      exact hv₁
    refine h1 _ _ _ _ T.lv L z _ j (fun k hk => hz k (by omega)) hjb hu3 ?_
    have huK : v₁ * A ((𝕋).lvlPeriod l (L + 1)) x ∈ Kf (G (S L)) (src (S L)) := by
      rw [T.kn L, mul_div_cancel_right₀ _ (T.ne L)]; exact T.anti (by omega) hv₁
    have h6 := T.iter huK j
    rw [mul_div_cancel_right₀ _ (T.ne L), ← hj, hvz₁] at h6
    rw [(div_eq_iff (T.ne L)).1 h6, hmul]
    show z = _ * ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x)
    have h7 := T.ne L
    have h8 : ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) ≠ 0 := ha
    field_simp

end MLC.Ar

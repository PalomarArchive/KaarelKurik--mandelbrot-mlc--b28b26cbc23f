module

public import MLC.ArV

@[expose] public section

/-! # Limits of whole sequences of levels

* `Lv.shift`, `Lv.up`: a tail of a sequence of levels is a sequence of levels; a larger bound for the type;
* `Lw b B δ θ N s a y ι`: what is left of `Lv` in a limit: normalized maps `G (s L)` of the classes `y L`, scaling factors `a L ≠ 0`, and the relation `G (s (L + 1)) z = a L · (G (s L))^q (z / a L)` for `z` that stay `N` steps in the source;
* `lv_lim`: **limits exist and are such sequences**. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

section
variable {R : ℕ → ℂ → ℂ} {S : ℕ → Co} {d : ℕ → M} {i : ℕ → (𝕋).P}

lemma Lv.shift (H : Lv b B δ θ R S d i) (m : ℕ) : Lv b B δ θ (fun L => R (m + L)) (fun L => S (m + L)) (fun L => d (m + L)) (fun L => i (m + L)) :=
  ⟨fun _ => H.box _, fun _ => H.eq _, fun _ => H.cls _, fun _ => H.diff _, fun _ => H.per _, fun _ => H.ne _, fun _ => H.link _, fun _ => H.nest _, fun _ => H.dyn _, fun L => by
    have := H.itin (m + L); simpa only [Nat.add_assoc] using this, fun _ => H.neg _⟩

lemma Lv.up (H : Lv b B δ θ R S d i) {b' : ℕ} (h : b ≤ b') : Lv b' B δ θ R S d i := { H with per := fun L => (H.per L).trans h }

end

/-- limits of sequences of levels -/
structure Lw (b : ℕ) (B δ θ : ℝ) (N : ℕ) (s : ℕ → Co) (a : ℕ → ℂ) (y : ℕ → M) (ι : ℕ → (𝕋).P) : Prop where
  box : ∀ L, s L ∈ Box B δ θ
  cls : ∀ L, Cls (y L) (G (s L)) (src (s L))
  per : ∀ L, (𝕋).period (ι L) ≤ b
  ne : ∀ L, a L ≠ 0
  dyn : ∀ L, y L = (𝕋).τ (ι L) (y (L + 1))
  itin : ∀ L, (𝕋).Itin (y L) fun k => ι (L + k)
  neg : ∀ L, -(G (s L) 0) ∈ Kf (G (s L)) (src (s L)) ∧ G (s L) (-(G (s L) 0)) = G (s L) (G (s L) 0)
  stay : ∀ L z, (∀ k ≤ N, (G (s (L + 1)))^[k] z ∈ src (s (L + 1))) → ∀ j ≤ b, (G (s L))^[j] (z / a L) ∈ src (s L)
  link : ∀ L z, (∀ k ≤ N, (G (s (L + 1)))^[k] z ∈ src (s (L + 1))) → G (s (L + 1)) z = a L * (G (s L))^[(𝕋).period (ι L)] (z / a L)

/-- the letters determine an itinerary -/
lemma itin_of {y : ℕ → M} {ι : ℕ → (𝕋).P} (h : ∀ L, y L = (𝕋).τ (ι L) (y (L + 1))) (L : ℕ) : (𝕋).Itin (y L) fun k => ι (L + k) := fun n => by
  have key : (𝕋).comp ((𝕋).pre (fun k => ι (L + k)) n) (y (L + n)) = y L := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [(𝕋).pre_add, (𝕋).comp_append, comp_apply, ← ih, h (L + n)]
      rfl
  exact ⟨_, key⟩

section
variable {S : ℕ → Co} {s : Co}

/-- finitely many iterates of near points converge -/
lemma orb_fin (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (k : ℕ) (hw : ∀ j < k, (G s)^[j] w ∈ src s) :
    Tendsto (fun n => (G (S n))^[k] (v n)) atTop (𝓝 ((G s)^[k] w)) := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    have h2 : Tendsto (fun n => G (S n) ((G (S n))^[k] (v n))) atTop (𝓝 (G s ((G s)^[k] w))) := g_lim hδ hs (box_nw hS hl) (ih fun j hj => hw j (hj.trans k.lt_succ_self)) (hw k k.lt_succ_self)
    rw [iterate_succ_apply']
    exact h2.congr fun n => (iterate_succ_apply' _ _ _).symm

/-- points that stay `k + 1` steps, in a limit -/
lemma orb_bwd (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (k : ℕ)
    (h1 : ∀ᶠ n in atTop, ∀ j ≤ k + 1, (G (S n))^[j] (v n) ∈ src (S n)) : ∀ j ≤ k, (G s)^[j] w ∈ src s := fun j => by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    refine src_lim (v := fun n => (G (S n))^[j] (v n)) hθ hS hs hl (orb_fin hδ hS hs hl hv j fun j' h' => ih j' h' (by omega)) ?_
    filter_upwards [h1] with n hn
    exact ⟨hn j (by omega), by have := hn (j + 1) (by omega); rwa [iterate_succ_apply'] at this⟩

/-- points that stay `k` steps in a limit do so before -/
lemma orb_ev (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (k : ℕ)
    (hw : ∀ j ≤ k, (G s)^[j] w ∈ src s) : ∀ᶠ n in atTop, ∀ j ≤ k, (G (S n))^[j] (v n) ∈ src (S n) := by
  have h : ∀ j ∈ Finset.range (k + 1), ∀ᶠ n in atTop, (G (S n))^[j] (v n) ∈ src (S n) := fun j hj => by
    have := Finset.mem_range.1 hj
    exact src_ev hδ hS hs hl (orb_fin hδ hS hs hl hv j fun j' h' => hw j' (by omega)) (hw j (by omega))
  filter_upwards [(Finset.eventually_all _).2 h] with n hn j hj
  exact hn j (Finset.mem_range.2 (by omega))

end

theorem lv_lim (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) : ∃ N : ℕ, (∀ (R : ℕ → ℂ → ℂ) (S : ℕ → Co) (d : ℕ → M) (i : ℕ → (𝕋).P), Lv b B δ θ R S d i → Lw b B δ θ N S (fun L => ar ((𝕋).period (i L)) (R L)) d i) ∧ ∀ (R : ℕ → ℕ → ℂ → ℂ) (S : ℕ → ℕ → Co) (d : ℕ → ℕ → M) (i : ℕ → ℕ → (𝕋).P), (∀ k, Lv b B δ θ (R k) (S k) (d k) (i k)) →
    ∃ (φ : ℕ → ℕ) (s : ℕ → Co) (a : ℕ → ℂ) (y : ℕ → M) (ι : ℕ → (𝕋).P), StrictMono φ ∧ Lw b B δ θ N s a y ι ∧ ∀ L, Tendsto (fun k => S (φ k) L) atTop (𝓝 (s L)) ∧ Tendsto (fun k => d (φ k) L) atTop (𝓝 (y L)) ∧
      (∀ᶠ k in atTop, i (φ k) L = ι L) ∧ Tendsto (fun k => ar ((𝕋).period (i (φ k) L)) (R (φ k) L)) atTop (𝓝 (a L)) := by
  obtain ⟨n₀, hn₀⟩ := deep (B := B) (b + 1) hδ hθ
  refine ⟨n₀, fun R S d i H => ?_, fun R S d i H => ?_⟩
  · have h1 : ∀ L z, (∀ k ≤ n₀, (G (S (L + 1)))^[k] z ∈ src (S (L + 1))) → ∀ j ≤ b + 1, (G (S L))^[j] (z / ar ((𝕋).period (i L)) (R L)) ∈ src (S L) := fun L z hz => hn₀ _ _ _ _ (H.up (Nat.le_succ b)) L z fun k hk => hz k hk.le
    refine ⟨H.box, H.cls, H.per, H.ne, H.dyn, H.itin, H.neg, fun L z hz j hj => h1 L z hz j (by omega), fun L z hz => ?_⟩
    have hp := H.per L
    have hz0 : z ∈ src (S (L + 1)) := hz 0 (Nat.zero_le _)
    rw [H.eq _ hz0, H.link L, ren, sc, inv_inv, ← div_eq_inv_mul, iter_eqOn (H.eq L) _ fun j hj => h1 L z hz j (by omega)]
  have hf : Finite {i : (𝕋).P // (𝕋).period i ≤ b} := (fin_letters b).to_subtype
  let _ : TopologicalSpace {i : (𝕋).P // (𝕋).period i ≤ b} := ⊥
  have : DiscreteTopology {i : (𝕋).P // (𝕋).period i ≤ b} := ⟨rfl⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hK : IsCompact (univ.pi fun _ : ℕ => (Box B δ θ ×ˢ (univ : Set M)) ×ˢ (univ : Set {i : (𝕋).P // (𝕋).period i ≤ b})) :=
    isCompact_univ_pi fun _ => ((box_compact hδ hθ).prod isCompact_univ).prod isCompact_univ
  obtain ⟨p, hp, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun k m => ((S k m, d k m), ⟨i k m, (H k).per m⟩)) fun k m _ => ⟨⟨(H k).box m, mem_univ _⟩, mem_univ _⟩
  have hl' := fun m => (tendsto_pi_nhds.1 hl) m
  have a1 : ∀ m, Tendsto (fun k => S (φ k) m) atTop (𝓝 (p m).1.1) := fun m => ((continuous_fst.comp continuous_fst).tendsto _).comp (hl' m)
  have a2 : ∀ m, Tendsto (fun k => d (φ k) m) atTop (𝓝 (p m).1.2) := fun m => ((continuous_snd.comp continuous_fst).tendsto _).comp (hl' m)
  have a3 : ∀ m, ∀ᶠ k in atTop, i (φ k) m = (p m).2.1 := fun m => by
    have h1 : Tendsto (fun k => (⟨i (φ k) m, (H _).per _⟩ : {i : (𝕋).P // (𝕋).period i ≤ b})) atTop (𝓝 (p m).2) := (continuous_snd.tendsto _).comp (hl' m)
    rw [nhds_discrete, tendsto_pure] at h1
    exact h1.mono fun k hk => congrArg Subtype.val hk
  have a4 : ∀ m, (p m).1.1 ∈ Box B δ θ := fun m => (hp m (mem_univ m)).1.1
  have a5 : ∀ m, (p m).1.2 = (𝕋).τ (p m).2.1 (p (m + 1)).1.2 := fun m => by
    obtain ⟨t, t', P, T, -⟩ := (Tn.sys Tn.dht).word Tn.dht [] (p m).2.1
    refine tendsto_nhds_unique (a2 m) (((T.cont.tendsto _).comp (a2 (m + 1))).congr' ?_)
    filter_upwards [a3 m] with k k1
    rw [comp_apply, (H (φ k)).dyn m, k1]; rfl
  have a6 : ∀ m, Cls (p m).1.2 (G (p m).1.1) (src (p m).1.1) := fun m => limclass TnE.lyu413 hδ hθ (fun k => (H _).box _) (a4 m) (a1 m) (a2 m) fun k => (H _).cls _
  have a7 := itin_of a5
  have a8 : ∀ m, -(G (p m).1.1 0) ∈ Kf (G (p m).1.1) (src (p m).1.1) ∧ G (p m).1.1 (-(G (p m).1.1 0)) = G (p m).1.1 (G (p m).1.1 0) := fun m => by
    have l1 := fun k => orb_fwd hδ (fun k => (H (φ k)).box _) (a4 m) (a1 m) tendsto_const_nhds (a6 m).1 k
    have l2 := l1 1
    simp only [iterate_one] at l2
    have h1 := kf_lim hδ hθ (fun k => (H (φ k)).box _) (a4 m) (a1 m) l2.neg (.of_forall fun k => ((H (φ k)).neg m).1)
    refine ⟨h1, tendsto_nhds_unique (g_lim hδ (a4 m) (box_nw (fun k => (H (φ k)).box _) (a1 m)) l2.neg (h1 0)) ((l1 2).congr fun k => ?_)⟩
    exact ((H (φ k)).neg m).2.symm
  have hx4 : ∀ m, (p (m + 1)).1.2 ≠ Tun.q4 := fun m => Wd.itin_ne (a7 (m + 1))
  set a : ℕ → ℂ := fun m => ∏ k ∈ Finset.range ((𝕋).period (p m).2.1 - 1), deriv (G (p m).1.1) ((G (p m).1.1)^[k + 1] 0)
  have b1 : ∀ m, a m ≠ 0 := fun m => arG_ne hθ (a4 m) (a6 m) (by have := ren_pt (p m).2.1 (hx4 m); rwa [← a5 m] at this)
  have b2 : ∀ m, Tendsto (fun k => ar ((𝕋).period (i (φ k) m)) (R (φ k) m)) atTop (𝓝 (a m)) := fun m => by
    refine Tendsto.congr' (f₁ := fun k => ∏ j ∈ Finset.range ((𝕋).period (p m).2.1 - 1), deriv (G (S (φ k) m)) ((G (S (φ k) m))^[j + 1] 0)) ?_ ?_
    · filter_upwards [a3 m] with k hk
      rw [ar_eq ((H (φ k)).box _) ((H (φ k)).cls _).1 ((H (φ k)).eq _), hk]
    · exact tendsto_finsetProd _ fun j _ => box_deriv hδ (fun k => (H _).box _) (a4 m) (a1 m) (orb_fwd hδ (fun k => (H _).box _) (a4 m) (a1 m) tendsto_const_nhds (a6 m).1 (j + 1)) ((a6 m).1 (j + 1))
  -- points that stay
  have key : ∀ m z, (∀ k ≤ n₀, (G (p (m + 1)).1.1)^[k] z ∈ src (p (m + 1)).1.1) → ∀ᶠ k in atTop, z ∈ src (S (φ k) (m + 1)) ∧ ∀ j ≤ b + 1, (G (S (φ k) m))^[j] (z / ar ((𝕋).period (i (φ k) m)) (R (φ k) m)) ∈ src (S (φ k) m) := fun m z hz => by
    filter_upwards [orb_ev hδ (fun k => (H (φ k)).box _) (a4 (m + 1)) (a1 (m + 1)) tendsto_const_nhds n₀ hz] with k hk
    exact ⟨hk 0 (Nat.zero_le _), hn₀ _ _ _ _ ((H (φ k)).up (Nat.le_succ b)) m z fun j hj => hk j hj.le⟩
  have hdiv : ∀ m z, Tendsto (fun k => z / ar ((𝕋).period (i (φ k) m)) (R (φ k) m)) atTop (𝓝 (z / a m)) := fun m z => tendsto_const_nhds.div (b2 m) (b1 m)
  have b3 : ∀ m z, (∀ k ≤ n₀, (G (p (m + 1)).1.1)^[k] z ∈ src (p (m + 1)).1.1) → ∀ j ≤ b, (G (p m).1.1)^[j] (z / a m) ∈ src (p m).1.1 := fun m z hz =>
    orb_bwd hδ hθ (fun k => (H (φ k)).box _) (a4 m) (a1 m) (hdiv m z) b ((key m z hz).mono fun k hk => hk.2)
  refine ⟨φ, fun m => (p m).1.1, a, fun m => (p m).1.2, fun m => (p m).2.1, hφ, ⟨a4, a6, fun m => (p m).2.2, b1, a5, a7, a8, b3, fun m z hz => ?_⟩, fun m => ⟨a1 m, a2 m, a3 m, b2 m⟩⟩
  have hq : (𝕋).period (p m).2.1 ≤ b := (p m).2.2
  have c1 := orb_fin hδ (fun k => (H (φ k)).box _) (a4 (m + 1)) (a1 (m + 1)) (tendsto_const_nhds (x := z)) 1 fun j hj => hz j (by omega)
  have c2 := orb_fin hδ (fun k => (H (φ k)).box _) (a4 m) (a1 m) (hdiv m z) ((𝕋).period (p m).2.1) fun j hj => b3 m z hz j (by omega)
  simp only [iterate_one] at c1
  refine tendsto_nhds_unique c1 (((b2 m).mul c2).congr' ?_)
  filter_upwards [key m z hz, a3 m] with k k1 k2
  rw [(H (φ k)).eq _ k1.1, (H (φ k)).link m, ren, sc, inv_inv, ← div_eq_inv_mul, k2]
  congr 1
  have := iter_eqOn ((H (φ k)).eq m) (z := z / ar ((𝕋).period (i (φ k) m)) (R (φ k) m)) ((𝕋).period (p m).2.1) fun j hj => k1.2 j (by omega)
  rw [k2] at this
  exact this.symm

/-! ## 2. The little sets of a limit -/

/-- a restriction with small target -/
lemma ql_small {g : ℂ → ℂ} {U V O : Set ℂ} (h : QL g U V) (h0 : 0 ∈ Kf g U) (hO : IsOpen O) (hK : Kf g U ⊆ O) : ∃ E F, QL g E F ∧ F ⊆ O ∧ E ⊆ O ∧ Kf g E = Kf g U := by
  obtain ⟨A, V₁, h1, h2, h3⟩ := h.deep h0 hO hK
  have hA : A ⊆ O ∩ U := subset_closure.trans h2
  refine ⟨A ∩ g ⁻¹' A, A, h1.pull (h3 (Kf_maps h0)), fun z hz => (hA hz).1, fun z hz => (hA hz.1).1, Subset.antisymm (fun z hz n => (hA (hz n).1).2) fun z hz n => ?_⟩
  have := kf_iter hz n
  exact ⟨h3 this, h3 (Kf_maps this)⟩

lemma cts_iter {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U) {z : ℂ} : ∀ n, (∀ j < n, g^[j] z ∈ U) → ContinuousAt g^[n] z
  | 0, _ => continuousAt_id
  | n + 1, h => by
    rw [iterate_succ']
    exact ContinuousAt.comp (hg.continuousAt (hU.mem_nhds (h n n.lt_succ_self))) (cts_iter hU hg n fun j hj => h j (hj.trans n.lt_succ_self))

/-- the product of the scaling factors of `m` levels -/
def sca (a : ℕ → ℂ) (L m : ℕ) : ℂ := ∏ k ∈ Finset.range m, a (L + k)

namespace Lw
variable {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} (H : Lw b B δ θ N s a y ι)
include H

lemma isOpen_src (L : ℕ) : IsOpen (src (s L)) := isOpen_unif (unif_src (H.box L))
lemma cont (L : ℕ) : ContinuousOn (G (s L)) (src (s L)) := (G_diff (H.box L)).continuousOn
lemma sca_ne (L m : ℕ) : sca a L m ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => H.ne _

/-- the orbit of a point of the filled set under the level above -/
lemma nest_orb (L : ℕ) {z : ℂ} (hz : z ∈ Kf (G (s (L + 1))) (src (s (L + 1)))) (n : ℕ) : (G (s L))^[(𝕋).period (ι L) * n] (z / a L) = (G (s (L + 1)))^[n] z / a L := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, add_comm, iterate_add_apply, ih, iterate_succ_apply', H.link L _ fun k _ => kf_iter hz n k, mul_div_cancel_left₀ _ (H.ne L)]

lemma nest (L : ℕ) {z : ℂ} (hz : z ∈ Kf (G (s (L + 1))) (src (s (L + 1)))) : z / a L ∈ Kf (G (s L)) (src (s L)) := fun n => by
  have hq : 0 < (𝕋).period (ι L) := by have := (𝕋).two_le_period (ι L); omega
  rw [← Nat.mod_add_div n ((𝕋).period (ι L)), iterate_add_apply, H.nest_orb L hz]
  exact H.stay L _ (fun k _ => kf_iter hz _ k) _ ((Nat.mod_lt _ hq).le.trans (H.per L))

/-- **quadratic-like restrictions of the iterates of one level, from the deeper levels** -/
theorem ql (hθ : θ < 1) (m : ℕ) : ∀ (L : ℕ) (O : Set ℂ), IsOpen O → Kf (G (s L)) (src (s L)) ⊆ O → ∃ E F, QL (G (s L))^[(𝕋).lvlPeriod (fun k => ι (L + k)) m] E F ∧ F ⊆ O ∧
    (∀ z ∈ E, ∀ j < (𝕋).lvlPeriod (fun k => ι (L + k)) m, (G (s L))^[j] z ∈ O) ∧ ∀ z, z ∈ Kf (G (s L))^[(𝕋).lvlPeriod (fun k => ι (L + k)) m] E ↔ z * sca a L m ∈ Kf (G (s (L + m))) (src (s (L + m))) := by
  induction m with
  | zero =>
    intro L O hO hK
    obtain ⟨E, F, h1, h2, h3, h4⟩ := ql_small (ql_G hθ (H.box L)) (H.cls L).1 hO hK
    have e : (𝕋).lvlPeriod (fun k => ι (L + k)) 0 = 1 := rfl
    rw [e]
    refine ⟨E, F, h1, h2, fun z hz j hj => ?_, fun z => ?_⟩
    · obtain rfl : j = 0 := by omega
      exact h3 hz
    · rw [iterate_one, h4]; simp [sca]
  | succ m ih =>
    intro L O hO hK
    have ha := H.ne L
    set q := (𝕋).period (ι L) with hq
    have hq0 : 0 < q := by have := (𝕋).two_le_period (ι L); omega
    set g := G (s L)
    set g' := G (s (L + 1))
    have hqb : q ≤ b := H.per L
    -- a neighborhood on which the levels are linked
    set O₁ : Set ℂ := {w | (∀ k ∈ Finset.range (N + 1), g'^[k] w ∈ src (s (L + 1))) ∧ ∀ j ∈ Finset.range q, g^[j] (w / a L) ∈ O}
    have hO₁ : Kf g' (src (s (L + 1))) ⊆ interior O₁ := fun w hw => by
      rw [mem_interior_iff_mem_nhds]
      refine Filter.Eventually.and ((Finset.eventually_all _).2 fun k _ => ?_) ((Finset.eventually_all _).2 fun j _ => ?_)
      · exact (cts_iter (H.isOpen_src _) (H.cont _) k fun j _ => hw j).eventually_mem ((H.isOpen_src _).mem_nhds (hw k))
      · have h1 := H.nest L hw
        have h2 : ContinuousAt (fun w => g^[j] (w / a L)) w := ContinuousAt.comp (f := fun w => w / a L) (cts_iter (H.isOpen_src _) (H.cont _) j fun i _ => h1 i) (continuousAt_id.div_const _)
        exact h2.eventually_mem (hO.mem_nhds (hK (kf_iter h1 j)))
    obtain ⟨E, F, h1, h2, h3, h4⟩ := ih (L + 1) _ isOpen_interior hO₁
    have hp : (𝕋).lvlPeriod (fun k => ι (L + k)) (m + 1) = q * (𝕋).lvlPeriod (fun k => ι (L + 1 + k)) m := by
      simp only [TuningData.lvlPeriod, Finset.prod_range_succ', Nat.add_zero, ← hq, Nat.add_assoc, Nat.add_comm 1]
      exact mul_comm _ _
    have hsc : sca a L (m + 1) = a L * sca a (L + 1) m := by
      simp only [sca, Finset.prod_range_succ', Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]
      exact mul_comm _ _
    set p := (𝕋).lvlPeriod (fun k => ι (L + 1 + k)) m
    have hstep : ∀ w ∈ O₁, g^[q] (w / a L) = g' w / a L := fun w hw => by
      have h1 : g' w = a L * g^[q] (w / a L) := H.link L w fun k hk => hw.1 k (Finset.mem_range.2 (by omega))
      rw [h1, mul_div_cancel_left₀ _ ha]
    have horb : ∀ z ∈ pre (a L) E, ∀ n ≤ p, g^[q * n] z = g'^[n] (a L * z) / a L := fun z hz n => by
      induction n with
      | zero => intro _; simp [mul_div_cancel_left₀ _ ha]
      | succ n ihn =>
        intro hn
        rw [Nat.mul_succ, add_comm, iterate_add_apply, ihn (by omega), hstep _ (interior_subset (h3 _ hz n (by omega))), iterate_succ_apply']
    have he : EqOn (sc (a L) g'^[p]) g^[q * p] (pre (a L) E) := fun z hz => by rw [horb z hz p le_rfl, sc, div_eq_inv_mul]
    rw [hp, hsc]
    refine ⟨pre (a L) E, pre (a L) F, (h1.sc ha).congr he, fun z hz => ?_, fun z hz j hj => ?_, fun z => ?_⟩
    · have := (interior_subset (h2 hz)).2 0 (Finset.mem_range.2 hq0)
      rwa [iterate_zero_apply, mul_div_cancel_left₀ _ ha] at this
    · have hn : j / q < p := Nat.div_lt_of_lt_mul hj
      rw [← Nat.mod_add_div j q, iterate_add_apply, horb z hz _ hn.le]
      exact (interior_subset (h3 _ hz _ hn)).2 _ (Finset.mem_range.2 (Nat.mod_lt _ hq0))
    · rw [← Kf_congr he, Kf_sc ha]
      refine (h4 (a L * z)).trans ?_
      rw [show a L * z * sca a (L + 1) m = z * (a L * sca a (L + 1) m) by ring, show L + 1 + m = L + (m + 1) by omega]

/-- **a conjugacy carries the deeper filled sets to the little sets of the polynomial** -/
theorem push (hθ : θ < 1) {L : ℕ} {O D K' : Set ℂ} {h : ℂ → ℂ} (hO : IsOpen O) (hK : Kf (G (s L)) (src (s L)) ⊆ O) (C : Cnj (G (s L)) O D K' (y L) h) (m : ℕ) :
    Tun.Kn (y L) ((𝕋).lvlPeriod (fun k => ι (L + k)) m) = h '' {z | z * sca a L m ∈ Kf (G (s (L + m))) (src (s (L + m)))} := by
  obtain ⟨E, F, h1, h2, h3, h4⟩ := H.ql hθ m L O hO hK
  have hp : 1 ≤ (𝕋).lvlPeriod (fun k => ι (L + k)) m := Nat.succ_le_of_lt (Finset.prod_pos fun k _ => two_pos.trans_le ((𝕋).two_le_period _))
  obtain ⟨p1, p2⟩ := ql_push C.isOpen C.cont C.inj C.zero C.dyn hp h1 (h2.trans C.sub) h3
  have hs := H.sca_ne L m
  have e : Kf (G (s L))^[(𝕋).lvlPeriod (fun k => ι (L + k)) m] E = {z | z * sca a L m ∈ Kf (G (s (L + m))) (src (s (L + m)))} := ext h4
  have h0 : (0 : ℂ) ∈ Kf (G (s L))^[(𝕋).lvlPeriod (fun k => ι (L + k)) m] E := by rw [h4, zero_mul]; exact (H.cls _).1
  have hc : IsConnected (Kf (G (s L))^[(𝕋).lvlPeriod (fun k => ι (L + k)) m] E) := by
    have e2 : Kf (G (s L))^[(𝕋).lvlPeriod (fun k => ι (L + k)) m] E = (fun z => z / sca a L m) '' Kf (G (s (L + m))) (src (s (L + m))) := by
      rw [e]; ext z; constructor
      · exact fun hz => ⟨_, hz, mul_div_cancel_right₀ _ hs⟩
      · rintro ⟨w, hw, rfl⟩; rw [mem_ofPred_eq, div_mul_cancel₀ _ hs]; exact hw
    rw [e2]; exact (H.cls _).2.1.image _ (by fun_prop)
  rw [← e, ← p2]
  refine Tn.kn_of hp p1 ?_ ?_
  · rw [p2]; exact ⟨0, h0, C.zero⟩
  · rw [p2]; exact hc.image h (C.cont.mono (Kf_subset.trans (h1.subset.trans (h2.trans C.sub))))

end Lw
end MLC.Ar

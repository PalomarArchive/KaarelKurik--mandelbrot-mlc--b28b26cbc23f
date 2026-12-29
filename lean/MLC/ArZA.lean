module

public import MLC.ArZ

@[expose] public section

/-! # Exits: the exponential estimate

A point `P` of the plane of `f_x` outside the little sets; `e L` = its first exit time at level `L`. The point `f^t(P)`, `t = n_{L+1} (e L - n₂ - 1)`, is the last one of this level that stays `n₂` steps.
* `Tw.time_lt`: these times increase when the levels go up;
* **`exit_exp`: after `M` levels the derivative of `f^t` at `P` is at least `κ τ^{-M}` in the scales of the levels**, `κ`, `τ < 1` depend on `b` only. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

local notation "𝕋" => Tn.TT Tn.dht

variable {b N : ℕ} {B δ θ : ℝ}

lemma Lw.up_time {s : ℕ → Co} {a : ℕ → ℂ} {y : ℕ → M} {ι : ℕ → (𝕋).P} (H : Lw b B δ θ N s a y ι) {n : ℕ} (hn : N ≤ n) (L : ℕ) {z : ℂ} (hz : z ∈ Stay (G (s (L + 1))) (src (s (L + 1))) n) :
    ∀ k ≤ (𝕋).period (ι L) * (n - N), (G (s L))^[k] (z / a L) ∈ src (s L) := by
  have hq : 0 < (𝕋).period (ι L) := two_pos.trans_le ((𝕋).two_le_period (ι L))
  have key : ∀ i ≤ n - N, (G (s L))^[(𝕋).period (ι L) * i] (z / a L) = (G (s (L + 1)))^[i] z / a L := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Nat.mul_succ, add_comm, iterate_add_apply, ih (by omega), iterate_succ_apply', H.link L _ fun k hk => by rw [← iterate_add_apply]; exact hz _ (by omega), mul_div_cancel_left₀ _ (H.ne L)]
  intro k hk
  have h1 : k / (𝕋).period (ι L) ≤ n - N := Nat.div_le_of_le_mul hk
  rw [← Nat.mod_add_div k ((𝕋).period (ι L)), iterate_add_apply, key _ h1]
  exact H.stay L _ (fun j hj => by rw [← iterate_add_apply]; exact hz _ (by omega)) _ ((Nat.mod_lt _ hq).le.trans (H.per L))

/-- the first exit time is `e` -/
def Ext (g : ℂ → ℂ) (U : Set ℂ) (z : ℂ) (e : ℕ) : Prop := (∀ k < e, g^[k] z ∈ U) ∧ g^[e] z ∉ U

lemma exists_ext {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (h : z ∉ Kf g U) : ∃ e, Ext g U z e := by
  classical
  have h1 : ∃ e, g^[e] z ∉ U := by by_contra! hcon; exact h hcon
  exact ⟨Nat.find h1, fun k hk => not_not.1 (Nat.find_min h1 hk), Nat.find_spec h1⟩

lemma Ext.lt {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} {e n : ℕ} (h : Ext g U z e) (hz : ∀ k ≤ n, g^[k] z ∈ U) : n < e := by
  by_contra! hcon; exact h.2 (hz e hcon)

/-- the last point that stays `n` steps -/
lemma Ext.last {g : ℂ → ℂ} {U : Set ℂ} {z : ℂ} {e n : ℕ} (h : Ext g U z e) (hn : n < e) : g^[e - n - 1] z ∈ Stay g U n ∧ g^[e - n - 1] z ∉ Stay g U (n + 1) := by
  refine ⟨fun k hk => ?_, fun hk => ?_⟩
  · rw [← iterate_add_apply]; exact h.1 _ (by omega)
  · have := hk (n + 1) le_rfl
    rw [← iterate_add_apply, show n + 1 + (e - n - 1) = e by omega] at this
    exact h.2 this

namespace Tw
variable {x : M} {l : ℕ → (𝕋).P} {S : ℕ → Co} {d : ℕ → M} (T : Tw b B δ θ x l S d)
include T

lemma iter' {L : ℕ} {u : ℂ} (j : ℕ) (hu : ∀ k < j, (G (S L))^[k] u ∈ src (S L)) : (G (S L))^[j] u / A ((𝕋).lvlPeriod l (L + 1)) x = (f (x : ℂ))^[(𝕋).lvlPeriod l (L + 1) * j] (u / A ((𝕋).lvlPeriod l (L + 1)) x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', T.lv.eq L (hu j j.lt_succ_self), Ret_apply, mul_div_cancel_left₀ _ (T.ne L), ih fun k hk => hu k (hk.trans j.lt_succ_self), ← iterate_add_apply, Nat.mul_succ, add_comm]

lemma lit_mem {K : ℕ} (hK : 1 ≤ K) (m : ℕ) {v : ℂ} (hv : v ∈ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l K)) : (f (x : ℂ))^[m] v ∈ PBw.Lit x ((𝕋).lvlPeriod l K) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  obtain ⟨t, t', ρ, v', H⟩ := T.lvm
  have h3 := mem_image_of_mem (f (x : ℂ))^[m] hv
  rw [← T.modk K m] at h3
  exact mem_iUnion₂.2 ⟨_, Finset.mem_range.2 (Nat.mod_lt _ (H.pos _)), h3⟩

lemma zero_kn (K : ℕ) : (0 : ℂ) ∈ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l (K + 1)) := by
  have := (T.kn K 0).1 (T.lv.cls K).1
  rwa [zero_div] at this

lemma lit_facts {K : ℕ} (hK : 1 ≤ K) : IsClosed (PBw.Lit x ((𝕋).lvlPeriod l K)) ∧ (PBw.Lit x ((𝕋).lvlPeriod l K)).Nontrivial ∧ MapsTo (f (x : ℂ)) (PBw.Lit x ((𝕋).lvlPeriod l K)) (PBw.Lit x ((𝕋).lvlPeriod l K)) ∧ (0 : ℂ) ∈ PBw.Lit x ((𝕋).lvlPeriod l K) := by
  obtain ⟨t, t', ρ, v', H⟩ := T.lvm
  have h0 : (0 : ℂ) ∈ Tun.Kn (x : ℂ) ((𝕋).lvlPeriod l K) := by
    obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    exact T.zero_kn K
  refine ⟨?_, ⟨0, T.lit_mem hK 0 h0, f (x : ℂ) 0, T.lit_mem hK 1 h0, fun h => aper H 0 one_pos h.symm⟩, fun z hz => ?_, T.lit_mem hK 0 h0⟩
  · obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    exact (lit_ful H K).1.isClosed
  · obtain ⟨i, -, v, hv, rfl⟩ := mem_iUnion₂.1 hz
    rw [← iterate_succ_apply' (f (x : ℂ))]; exact T.lit_mem hK _ hv

/-- **the exit times increase** -/
lemma time_lt (W : Lw b B δ θ N S (fun L => ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x)) d fun L => l (L + 1)) {n₂ : ℕ} (hn : 2 * N < n₂) {L e e' : ℕ} {P : ℂ}
    (h : Ext (G (S (L + 1))) (src (S (L + 1))) (P * A ((𝕋).lvlPeriod l (L + 1 + 1)) x) e) (h' : Ext (G (S L)) (src (S L)) (P * A ((𝕋).lvlPeriod l (L + 1)) x) e') (he : n₂ < e) :
    (𝕋).lvlPeriod l (L + 1 + 1) * (e - n₂ - 1) < (𝕋).lvlPeriod l (L + 1) * (e' - n₂ - 1) := by
  obtain ⟨t, t', ρ, v', H⟩ := T.lvm
  have h1 := W.up_time (n := e - 1) (by omega) L (z := P * A ((𝕋).lvlPeriod l (L + 1 + 1)) x) fun k hk => h.1 k (by omega)
  have e1 : P * A ((𝕋).lvlPeriod l (L + 1 + 1)) x / ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) = P * A ((𝕋).lvlPeriod l (L + 1)) x := by
    rw [T.mul L, ← mul_assoc]; exact mul_div_cancel_right₀ _ (T.lv.ne L)
  rw [e1] at h1
  have h2 := h'.lt h1
  have hq := (𝕋).two_le_period (l (L + 1))
  rw [(𝕋).lvlPeriod_succ l (L + 1), mul_assoc]
  refine Nat.mul_lt_mul_of_pos_left ?_ (H.pos _)
  obtain ⟨a, rfl⟩ : ∃ a, e = a + n₂ + 1 := ⟨e - n₂ - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, n₂ = 2 * N + 1 + c := ⟨n₂ - 2 * N - 1, by omega⟩
  have h3 : a + (2 * N + 1 + c) + 1 - 1 - N = a + (N + 1 + c) := by omega
  have h4 : a + (2 * N + 1 + c) + 1 - (2 * N + 1 + c) - 1 = a := by omega
  rw [h3, Nat.mul_add] at h2
  rw [h4]
  have h5 := Nat.mul_le_mul_right (N + 1 + c) hq
  omega

end Tw

lemma deriv_iter_add (c z : ℂ) (m n : ℕ) : deriv (f c)^[m + n] z = deriv (f c)^[m] ((f c)^[n] z) * deriv (f c)^[n] z := by
  rw [iterate_add]
  exact deriv_comp z (Pseudo.f_iter_diff c m _) (Pseudo.f_iter_diff c n z)

lemma prod_deriv (c P : ℂ) (t : ℕ → ℕ) (M : ℕ) (ht : ∀ i < M, t i ≤ t (i + 1)) :
    (∏ i ∈ Finset.range M, ‖deriv (f c)^[t (i + 1) - t i] ((f c)^[t i] P)‖) * ‖deriv (f c)^[t 0] P‖ = ‖deriv (f c)^[t M] P‖ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih fun i hi => ht i (by omega), mul_comm, ← norm_mul, ← deriv_iter_add, Nat.sub_add_cancel (ht M M.lt_succ_self)]

/-- **the exponential estimate** -/
theorem exit_exp (b : ℕ) (hδ : 0 < δ) (hθ : θ < 1) (n₀ : ℕ) : ∃ (n₂ : ℕ) (κ τ : ℝ), n₀ ≤ n₂ ∧ 0 < κ ∧ 0 < τ ∧ τ < 1 ∧ ∀ (x : M) (l : ℕ → (𝕋).P) (S : ℕ → Co) (d : ℕ → M), Tw b B δ θ x l S d →
    ∀ (L₀ m : ℕ) (P : ℂ) (e : ℕ → ℕ), m ≤ L₀ → P * A ((𝕋).lvlPeriod l (L₀ + 1)) x ∈ Stay (G (S L₀)) (src (S L₀)) n₂ →
      (∀ L, L₀ - m ≤ L → L ≤ L₀ → Ext (G (S L)) (src (S L)) (P * A ((𝕋).lvlPeriod l (L + 1)) x) (e L)) →
      n₂ < e (L₀ - m) ∧ ball ((f (x : ℂ))^[(𝕋).lvlPeriod l (L₀ - m + 1) * (e (L₀ - m) - n₂ - 1)] P) (κ / ‖A ((𝕋).lvlPeriod l (L₀ - m + 1)) x‖) ⊆ (PBw.Lit x ((𝕋).lvlPeriod l (L₀ + 2)))ᶜ ∧
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ MapsTo ψ (ball 0 1) (PBw.Lit x ((𝕋).lvlPeriod l (L₀ + 2)))ᶜ ∧ ψ 0 = P ∧
        κ / ‖A ((𝕋).lvlPeriod l (L₀ - m + 1)) x‖ ≤ τ ^ m * ‖deriv (f (x : ℂ))^[(𝕋).lvlPeriod l (L₀ - m + 1) * (e (L₀ - m) - n₂ - 1)] P‖ * ‖deriv ψ 0‖ := by
  obtain ⟨N, hN, -⟩ := lv_lim (B := B) b hδ hθ
  obtain ⟨n₁, hch⟩ := chain_out (B := B) b hδ hθ
  obtain ⟨J, hJ⟩ := hch (n₁ + 2 * N + 1 + n₀ + 1)
  refine ⟨n₁ + 2 * N + 1 + n₀, 1 / (J + 1), tau J, by omega, by positivity, tau_pos J, tau_lt J, fun x l S d T L₀ m P e hm hP he => ?_⟩
  set n₂ := n₁ + 2 * N + 1 + n₀
  have W := hN _ _ _ _ T.lv
  -- the point stays at all levels
  have hst : ∀ i ≤ m, P * A ((𝕋).lvlPeriod l (L₀ - i + 1)) x ∈ Stay (G (S (L₀ - i))) (src (S (L₀ - i))) n₂ := fun i => by
    induction i with
    | zero => exact fun _ => hP
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨L, hL⟩ : ∃ L, L₀ - i = L + 1 := ⟨L₀ - i - 1, by omega⟩
      rw [hL] at h1
      rw [show L₀ - (i + 1) = L by omega]
      have h2 := W.stay_up (by omega) L h1
      have e1 : P * A ((𝕋).lvlPeriod l (L + 1 + 1)) x / ar ((𝕋).period (l (L + 1))) (Ret ((𝕋).lvlPeriod l (L + 1)) x) = P * A ((𝕋).lvlPeriod l (L + 1)) x := by
        rw [T.mul L, ← mul_assoc]; exact mul_div_cancel_right₀ _ (T.lv.ne L)
      rwa [e1] at h2
  have hex : ∀ i ≤ m, Ext (G (S (L₀ - i))) (src (S (L₀ - i))) (P * A ((𝕋).lvlPeriod l (L₀ - i + 1)) x) (e (L₀ - i)) := fun i hi => he _ (by omega) (by omega)
  have hlt : ∀ i ≤ m, n₂ < e (L₀ - i) := fun i hi => (hex i hi).lt (hst i hi)
  set t : ℕ → ℕ := fun i => (𝕋).lvlPeriod l (L₀ - i + 1) * (e (L₀ - i) - n₂ - 1) with ht
  have htl : ∀ i < m, t i < t (i + 1) := fun i hi => by
    obtain ⟨L, hL⟩ : ∃ L, L₀ - i = L + 1 := ⟨L₀ - i - 1, by omega⟩
    have h1 := hex i hi.le; have h2 := hex (i + 1) hi; have h3 := hlt i hi.le
    have hL' : L₀ - (i + 1) = L := by omega
    simp only [ht]
    rw [hL] at h1 h3 ⊢; rw [hL'] at h2 ⊢
    exact T.time_lt W (by omega) h1 h2 h3
  -- the points of the levels
  have hpt : ∀ i ≤ m, (∃ p, f (x : ℂ) p ∈ PBw.Lit x ((𝕋).lvlPeriod l (L₀ + 2)) ∧ Chn (PBw.Lit x ((𝕋).lvlPeriod l (L₀ + 2)))ᶜ J ((f (x : ℂ))^[t i] P) p) ∧
      ball ((f (x : ℂ))^[t i] P) (1 / (J + 1) / ‖A ((𝕋).lvlPeriod l (L₀ - i + 1)) x‖) ⊆ (PBw.Lit x ((𝕋).lvlPeriod l (L₀ + 2)))ᶜ := fun i hi => by
    obtain ⟨h1, h2⟩ := (hex i hi).last (hlt i hi)
    have h3 := T.iter' (L := L₀ - i) (u := P * A ((𝕋).lvlPeriod l (L₀ - i + 1)) x) (e (L₀ - i) - n₂ - 1) fun k hk => (hex i hi).1 k (by omega)
    rw [mul_div_cancel_right₀ _ (T.ne _)] at h3
    obtain ⟨p, p1, p2, p3⟩ := hJ x l S d T (L₀ - i) (L₀ + 2) (by omega) _ (fun k hk => h1 k (by omega)) h2
    rw [h3] at p2 p3
    exact ⟨⟨p, p1, p2⟩, p3⟩
  obtain ⟨q1, q2, q3, q4⟩ := T.lit_facts (K := L₀ + 2) (by omega)
  have hA := norm_pos_iff.2 (T.ne (L₀ - m))
  have hκ : 0 < 1 / ((J : ℝ) + 1) / ‖A ((𝕋).lvlPeriod l (L₀ - m + 1)) x‖ := by positivity
  obtain ⟨ψ₁, a1, a2, a3, a4⟩ := expand q1 q2 q3 q4 (J := J) m (fun i => (f (x : ℂ))^[t i] P) (fun i => t (i + 1) - t i) _
    (fun i hi => ⟨by have := htl i hi; omega, by rw [← iterate_add_apply, Nat.sub_add_cancel (htl i hi).le], (hpt i hi.le).1⟩) hκ (hpt m le_rfl).2
  obtain ⟨ψ, b1, b2, b3, b4⟩ := pull_disk q3 q4 a1 a2 (n := t 0) (x := P) a3.symm
  refine ⟨hlt m le_rfl, (hpt m le_rfl).2, ψ, b1, fun u hu hQ => a2 hu (b2 u hu ▸ inv_iter q3 hQ _), b3, a4.trans (le_of_eq ?_)⟩
  rw [b4, ← prod_deriv (x : ℂ) P t m fun i hi => (htl i hi).le]
  ring

end MLC.Ar

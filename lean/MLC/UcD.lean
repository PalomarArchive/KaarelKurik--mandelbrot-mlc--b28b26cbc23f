module

public import MLC.UcC

@[expose] public section

/-! # Contraction for parameters with many primitive levels

`Prim x n`: `x` is in a primitive small copy of period `n`.

* `rel`: the relative class of an outer primitive level has the inner levels, with the relative periods;
* `chn_of`: primitive levels of `x` with quotients `≥ P` give a chain;
* `prim_exp`: **there are absolute `λ < 1` and `ρ > 0` such that the renormalizations of two quadratic-like maps of one class at the `k`-th of any increasing sequence of primitive levels differ on `|z| ≤ ρ` by at most `C λ ^ k`, where `C` depends only on the moduli. There is no condition on the periods.** -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.Tun
open MLC.LitRen (SameOrb)
open MLC.Ar (cf nm Wn)
open MLC.Mx (ModGe)

/-- `x` is in a primitive small copy of period `n` -/
def Prim (x : M) (n : ℕ) : Prop := ∃ (t t' : ℝ) (r : ℂ), Po n t t' r ∧ ¬ SameOrb t t' ∧ (x : ℂ) ∈ Co n t t' r

lemma Prim.two_le {x : M} {n : ℕ} (h : Prim x n) : 2 ≤ n := by obtain ⟨_, _, _, h, -⟩ := h; exact h.two_le

local notation "𝕋" => Tn.TT Tn.dht

/-- **the inner levels are the levels of the renormalization** -/
theorem rel {x : M} {n m : ℕ} (hn : Prim x n) (hm : Prim x m) (hnm : n < m) : ∃ (d : M) (q : ℕ), HRes x n d ∧ m = n * q ∧ Prim d q := by
  obtain ⟨t, t', r, P, s, hx⟩ := hn
  obtain ⟨u, u', r', P', s', hx'⟩ := hm
  have S := Tn.sys Tn.dht
  obtain ⟨w, i, a1, a2, a3⟩ := Wr.word_of S Tn.dht Ck.out.ren P
  obtain ⟨w', i', b1, b2, b3⟩ := Wr.word_of S Tn.dht Ck.out.ren P'
  have c1 : x ∈ (𝕋).copy (w ++ [i]) := by rw [a2] at hx; obtain ⟨y, hy, e⟩ := hx; rwa [← Subtype.ext e]
  have c2 : x ∈ (𝕋).copy (w' ++ [i']) := by rw [b2] at hx'; obtain ⟨y, hy, e⟩ := hx'; rwa [← Subtype.ext e]
  have pp : ∀ v : List (𝕋).P, 0 < (𝕋).wordPeriod v := fun v => List.prod_pos fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    have := (𝕋).two_le_period i; omega
  obtain ⟨z, hz⟩ : w ++ [i] <+: w' ++ [i'] := by
    refine ((𝕋).prefix_or_prefix c1 c2).resolve_right fun ⟨z, hz⟩ => ?_
    have := pp z
    rw [← hz, NoSize.wp_append, ← b1] at a1
    exact absurd (a1 ▸ Nat.le_mul_of_pos_right m this) (not_le.2 hnm)
  have z0 : z ≠ [] := fun h => by
    rw [h, List.append_nil] at hz
    rw [b1, ← hz, ← a1] at hnm; exact lt_irrefl _ hnm
  obtain ⟨v, k, rfl⟩ : ∃ v k, z = v ++ [k] := ⟨_, _, (List.dropLast_append_getLast z0).symm⟩
  have hk : k = i' := by
    rw [← List.append_assoc] at hz
    simpa using (List.append_inj' hz rfl).2
  obtain ⟨y, hy⟩ := c2
  rw [← hz, (𝕋).comp_append] at hy
  obtain ⟨σ, σ', -, T₁, e₁⟩ := S.word Tn.dht w i
  obtain ⟨θ, θ', Q, T₂, e₂⟩ := S.word Tn.dht v k
  refine ⟨(𝕋).comp (v ++ [k]) y, (𝕋).wordPeriod (v ++ [k]), ?_, by rw [b1, ← hz, NoSize.wp_append, ← a1], θ, θ', _, Q, fun h => s' (b3.2 (hk ▸ e₂.1 h)), ?_⟩
  · have h1 := T₁.cls ((𝕋).comp (v ++ [k]) y) (.inr fun h => s (a3.2 (e₁.1 h)))
    rw [← a1] at h1
    have h2 : (𝕋).comp (w ++ [i]) ((𝕋).comp (v ++ [k]) y) = x := hy
    rwa [h2] at h1
  · rw [← T₂.img]; exact ⟨_, ⟨y, rfl⟩, rfl⟩

/-- primitive levels with large quotients give a chain for the first renormalization -/
theorem chn_of {P : ℕ} : ∀ (j : ℕ) (x : M) (N : ℕ → ℕ), (∀ i ≤ j, Prim x (N i)) → (∀ i < j, N i < N (i + 1) ∧ P * N i ≤ N (i + 1)) → ∃ d q e, HRes x (N 0) d ∧ Chn P j d q e ∧ N j = N 0 * q
  | 0, x, N, h1, _ => by
    obtain ⟨t, t', r, Q, s, hx⟩ := h1 0 le_rfl
    obtain ⟨d, hd⟩ := exists_hres Q s hx
    exact ⟨d, 1, d, hd, .nil d, (mul_one _).symm⟩
  | j + 1, x, N, h1, h3 => by
    have p0 := h1 0 (Nat.zero_le _)
    have n0 : 0 < N 0 := by have := p0.two_le; omega
    obtain ⟨t, t', r, Q, s, hx⟩ := p0
    obtain ⟨d, hd⟩ := exists_hres Q s hx
    have hlt : ∀ i ≤ j, N 0 < N (i + 1) := fun i => by
      induction i with
      | zero => exact fun hi => (h3 0 (by omega)).1
      | succ i ih => exact fun hi => (ih (by omega)).trans (h3 (i + 1) (by omega)).1
    have hq : ∀ i ≤ j, N (i + 1) = N 0 * (N (i + 1) / N 0) ∧ Prim d (N (i + 1) / N 0) := fun i hi => by
      obtain ⟨d', q, e1, e2, e3⟩ := rel (h1 0 (Nat.zero_le _)) (h1 (i + 1) (by omega)) (hlt i hi)
      rw [e2, Nat.mul_div_cancel_left _ n0]
      exact ⟨rfl, hres_unique n0 e1 hd ▸ e3⟩
    obtain ⟨d', q, e, a1, a2, a3⟩ := chn_of j d (fun i => N (i + 1) / N 0) (fun i hi => (hq i hi).2) fun i hi => by
      have e1 := (hq i hi.le).1
      have e2 := (hq (i + 1) hi).1
      obtain ⟨g1, g2⟩ := h3 (i + 1) (by omega)
      constructor
      · refine Nat.lt_of_mul_lt_mul_left (a := N 0) ?_
        rw [← e1, ← e2]; exact g1
      · refine Nat.le_of_mul_le_mul_left ?_ n0
        rw [← e2, ← mul_assoc, mul_comm (N 0) P, mul_assoc, ← e1]; exact g2
    obtain ⟨u, u', w, Q', s', hx'⟩ := (hq 0 (Nat.zero_le _)).2
    refine ⟨d, _, e, hd, .cons Q' s' hx' ?_ a1 a2, ?_⟩
    · rw [Nat.le_div_iff_mul_le n0]; exact (h3 0 (by omega)).2
    · rw [(hq j le_rfl).1]; exact congrArg _ a3

/-- increasing primitive levels at least double -/
lemma lvl_pow {x : M} {N : ℕ → ℕ} {k : ℕ} (hN : ∀ i < k, N i < N (i + 1)) (hP : ∀ i ≤ k, Prim x (N i)) (i j : ℕ) (h : i + j ≤ k) : 2 ^ j * N i ≤ N (i + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨d, q, -, e, hq⟩ := rel (hP (i + j) (by omega)) (hP (i + j + 1) (by omega)) (hN _ (by omega))
    have := hq.two_le
    calc 2 ^ (j + 1) * N i = 2 ^ j * N i * 2 := by ring
      _ ≤ N (i + j) * q := Nat.mul_le_mul (ih (by omega)) this
      _ = N (i + (j + 1)) := e.symm

/-- the conclusion of the contraction theorem for one level of period `n`: both normalized iterates are defined on `|z| ≤ ρ` and differ at most by `ε` -/
structure Nrb (g g' : ℂ → ℂ) (X X' : Set ℂ) (n : ℕ) (ρ ε : ℝ) : Prop where
  cf₁ : cf g^[n] ≠ 0
  cf₂ : cf g'^[n] ≠ 0
  dom₁ : ∀ z, ‖z‖ ≤ ρ → z / cf g^[n] ∈ Wn g X n
  dom₂ : ∀ z, ‖z‖ ≤ ρ → z / cf g'^[n] ∈ Wn g' X' n
  le : ∀ z, ‖z‖ ≤ ρ → ‖nm g'^[n] z - nm g^[n] z‖ ≤ ε

/-- **Exponential contraction at primitive levels of any type.** `l` and `ρ` are absolute. For `μ > 0` there are `k₀` and `C` such that for two quadratic-like maps `g`, `g'` of modulus `≥ μ` and one class `x`,
and primitive levels `N 0 < N 1 < … < N k` of `x` with `k ≥ k₀`, the normalized renormalizations of period `N k` are defined on `|z| ≤ ρ` and differ there by at most `C l ^ k`. -/
theorem prim_exp : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ ρ > 0, ∀ μ > 0, ∃ (k₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (x : M) (N : ℕ → ℕ), ∀ k ≥ k₀, (∀ i < k, N i < N (i + 1)) → (∀ i ≤ k, Prim x (N i)) →
    ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y μ → QL g' X' Y' → ModGe X' Y' μ → Cls x g X → Cls x g' X' → Nrb g g' X X' (N k) ρ (C * l ^ k) := by
  obtain ⟨r, hr, ρ, hρ, C, hC, ν, -, P, H⟩ := prim_contr
  have r0 : 0 < r := one_pos.trans hr
  obtain ⟨L, hL⟩ : ∃ L : ℕ, P ≤ 2 ^ L := ⟨P, Nat.lt_two_pow_self.le⟩
  have L1 : 0 < L + 1 := Nat.succ_pos L
  set l : ℝ := r⁻¹ ^ (((L + 1 : ℕ) : ℝ)⁻¹) with hl
  have ri0 : 0 < r⁻¹ := inv_pos.2 r0
  have l0 : 0 < l := Real.rpow_pos_of_pos ri0 _
  have l1 : l < 1 := Real.rpow_lt_one ri0.le (inv_lt_one_of_one_lt₀ hr) (inv_pos.2 (by exact_mod_cast L1))
  have hlL : l ^ (L + 1) = r⁻¹ := Real.rpow_inv_natCast_pow ri0.le L1.ne'
  refine ⟨l, l0, l1, ρ, hρ, fun μ hμ => ?_⟩
  obtain ⟨P₁, H⟩ := H μ hμ
  refine ⟨P₁, C / l ^ (L + 1 + P₁), by positivity, fun x N k hk hN hP g g' X Y X' Y' hQ hM hQ' hM' hx hx' => ?_⟩
  set j := (k - P₁) / (L + 1) with hj
  have j1 : j * (L + 1) ≤ k - P₁ := Nat.div_mul_le_self _ _
  have j2 : k - P₁ < (L + 1) * (j + 1) := Nat.lt_mul_div_succ _ L1
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ + j * (L + 1) = k := ⟨k - j * (L + 1), by omega⟩
  have hi1 : P₁ ≤ i₀ := by omega
  have n0 : 0 < N i₀ := by have := (hP i₀ (by omega)).two_le; omega
  obtain ⟨t, t', r₀, Q, s, hc⟩ := hP i₀ (by omega)
  have hle : ∀ i ≤ k, i ≤ N i := fun i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih => exact fun hi => (Nat.succ_le_succ (ih (by omega))).trans (hN i (by omega))
  have hNi : P₁ ≤ N i₀ := hi1.trans (hle _ (by omega))
  have hij : ∀ i ≤ j, i₀ + i * (L + 1) ≤ k := fun i hi => by have := Nat.mul_le_mul_right (L + 1) hi; omega
  obtain ⟨d, q, e, hd, hch, hq⟩ := chn_of (P := P) j x (fun i => N (i₀ + i * (L + 1))) (fun i hi => hP _ (hij i hi)) fun i hi => by
    have e1 : i₀ + (i + 1) * (L + 1) = i₀ + i * (L + 1) + (L + 1) := by ring
    have e2 := hij (i + 1) hi
    rw [e1] at e2
    have h2 := lvl_pow hN hP _ (L + 1) e2
    have h3 : 0 < N (i₀ + i * (L + 1)) := by have := (hP _ (hij i hi.le)).two_le; omega
    rw [e1]
    refine ⟨lt_of_lt_of_le ?_ h2, (Nat.mul_le_mul_right _ (hL.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ L)))).trans h2⟩
    exact lt_mul_of_one_lt_left h3 (Nat.one_lt_two_pow L1.ne')
  simp only [zero_mul, add_zero] at hd hq
  rw [hi₀] at hq
  obtain ⟨H1, H2⟩ := H x _ t t' r₀ Q s hc hNi d hd j q e hch
  obtain ⟨a1, a2, -⟩ := H1 g X Y hQ hM hx
  obtain ⟨b1, b2, -⟩ := H1 g' X' Y' hQ' hM' hx'
  rw [hq]
  refine ⟨a1, b1, fun z hz => (a2 z hz).1, fun z hz => (b2 z hz).1, fun z hz => (H2 g g' X Y X' Y' hQ hM hQ' hM' hx hx' z hz).trans ?_⟩
  -- the rate
  have h1 : r ^ j = (l ^ (j * (L + 1)))⁻¹ := by rw [mul_comm, pow_mul, hlL, inv_pow, inv_inv]
  rw [h1, div_inv_eq_mul, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [le_div_iff₀ (pow_pos l0 _), ← pow_add]
  refine pow_le_pow_of_le_one l0.le l1.le ?_
  have : (L + 1) * (j + 1) = j * (L + 1) + (L + 1) := by ring
  omega

/-! ## Itineraries -/

lemma prim_itin {x : M} {a : ℕ → (𝕋).P} (h : (𝕋).Itin x a) {k : ℕ} (hk : ¬ (𝕋).satellite (a k)) : Prim x ((𝕋).lvlPeriod a (k + 1)) := by
  obtain ⟨t, t', r, P, h1, h2⟩ := Wr.copy_of (Tn.sys Tn.dht) Tn.dht a k
  exact ⟨t, t', r, P, fun s => hk (h2.1 s), by rw [h1]; exact mem_image_of_mem _ (h (k + 1))⟩

open Classical in
/-- the number of primitive letters among the first `n` -/
def pct (a : ℕ → (𝕋).P) (n : ℕ) : ℕ := Nat.count (fun i => ¬ (𝕋).satellite (a i)) n

open Classical in
/-- **the contraction along an itinerary**, in the number of primitive letters; the last letter is primitive -/
theorem itin_exp : ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∃ ρ > 0, ∀ μ > 0, ∃ (k₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ (x : M) (a : ℕ → (𝕋).P), (𝕋).Itin x a → ∀ n, ¬ (𝕋).satellite (a n) → k₀ ≤ pct a n →
    ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y μ → QL g' X' Y' → ModGe X' Y' μ → Cls x g X → Cls x g' X' → Nrb g g' X X' ((𝕋).lvlPeriod a (n + 1)) ρ (C * l ^ pct a n) := by
  obtain ⟨l, l0, l1, ρ, hρ, H⟩ := prim_exp
  refine ⟨l, l0, l1, ρ, hρ, fun μ hμ => ?_⟩
  obtain ⟨k₀, C, hC, H⟩ := H μ hμ
  refine ⟨k₀, C, hC, fun x a hx n hn hk g g' X Y X' Y' h1 h2 h3 h4 h5 h6 => ?_⟩
  set p : ℕ → Prop := fun i => ¬ (𝕋).satellite (a i) with hp
  have e : Nat.nth p (pct a n) = n := Nat.nth_count (p := p) hn
  have hc : ∀ i ≤ pct a n, ∀ hf : (setOf p).Finite, i < hf.toFinset.card := fun i hi hf => hi.trans_lt (Nat.count_lt_card hf hn)
  have := H x (fun i => (𝕋).lvlPeriod a (Nat.nth p i + 1)) (pct a n) hk (fun i hi => ?_) (fun i hi => prim_itin hx (Nat.nth_mem i (hc i hi))) g g' X Y X' Y' h1 h2 h3 h4 h5 h6
  · simpa only [e] using this
  · exact Wr.lvl_mono a (Nat.succ_lt_succ (Nat.nth_lt_nth' (Nat.lt_succ_self i) (hc (i + 1) hi)))

end MLC.Ub

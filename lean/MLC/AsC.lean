module

public import MLC.YzZ
public import MLC.AsB

@[expose] public section

/-! # Degrees by counting critical returns

`crt a n k`: the number of `j ∈ [1, k]` with `f^j(0)` in the critical piece of depth `n + k + 1 - j` (`a j m`: "`f^j(0)` is in the critical piece of depth `m`").
* `dsc_crt`: at the times of `Tab.div` it is at most `generation - 1`; so `crt_div`: **`∑ 2^{-crt}` over the returns to depth `n` diverges**;
* `Pz.fib`: `f^k : P_{n+k}(c) → P_n(f^k(c))` has at most `2^crt` points in a fiber. -/

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Prim (fill)
open Classical in
/-- the number of critical returns -/
def crt (a : ℕ → ℕ → Prop) (n k : ℕ) : ℕ := ((Finset.Icc 1 k).filter fun j => a j (n + k + 1 - j)).card

lemma crt_congr {a a' : ℕ → ℕ → Prop} {n k : ℕ} (h : ∀ j, 1 ≤ j → j ≤ k → (a j (n + k + 1 - j) ↔ a' j (n + k + 1 - j))) : crt a n k = crt a' n k := by
  classical
  unfold crt
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  exact h j h1 h2

open Classical in
lemma dsc_crt {a : ℕ → ℕ → Prop} (T : Tab a) {n g m : ℕ} (h : Dsc a n g m) : ∃ l, m = n + l ∧ a l n ∧ ((Finset.range l).filter fun j => a j (m - j)).card ≤ g := by
  induction h with
  | zero => exact ⟨0, rfl, T.zero _, by simp⟩
  | @succ g m k h1 hC ih =>
    obtain ⟨l, rfl, h2, h3⟩ := ih
    have hk := hC.1
    refine ⟨k + l, by omega, (T.copy (i := k) (j := l) (n := n) (T.anti (Nat.le_succ _) hC.2.1)).2 h2, ?_⟩
    have hsub : ((Finset.range (k + l)).filter fun j => a j (n + l + k - j)) ⊆ insert 0 (((Finset.range l).filter fun j => a j (n + l - j)).image fun i => k + i) := fun j hj => by
      obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hj
      have h5 := Finset.mem_range.1 h5
      rw [Finset.mem_insert, Finset.mem_image]
      rcases Nat.eq_zero_or_pos j with h7 | h7
      · exact .inl h7
      rcases lt_or_ge j k with h8 | h8
      · exact absurd h6 (hC.2.2 j h7 h8)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h8
        refine .inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩, rfl⟩
        rw [show n + l + k - (k + i) = n + l - i by omega] at h6
        exact (T.copy (i := k) (j := i) (n := n + l - i) (T.anti (by omega) hC.2.1)).1 h6
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans h3)))

/-- **the sum over the returns diverges** -/
theorem crt_div {a : ℕ → ℕ → Prop} (T : Tab a) (n : ℕ) : ¬ Summable ({k | a (k + 1) n}.indicator fun k => (1 : ℝ) / 2 ^ crt a n k) := by
  classical
  set S := {k | ∃ g, Dsc a n (g + 1) (n + k + 1)} with hS
  let N : ℕ → ℕ := fun k => if h : k ∈ S then 2 ^ h.choose else 1
  have hN : ∀ g k, Dsc a n (g + 1) (n + k + 1) → N k = 2 ^ g := fun g k h => by
    have hk : k ∈ S := ⟨g, h⟩
    have h1 := T.gen hk.choose_spec h
    simp only [N, dite_eq_left hk]; congr 1; omega
  have key : ∀ k g, Dsc a n (g + 1) (n + k + 1) → a (k + 1) n ∧ crt a n k ≤ g := fun k g h => by
    obtain ⟨l, h1, h2, h3⟩ := dsc_crt T h
    obtain rfl : l = k + 1 := by omega
    refine ⟨h2, ?_⟩
    have hsub : insert 0 ((Finset.Icc 1 k).filter fun j => a j (n + k + 1 - j)) ⊆ (Finset.range (k + 1)).filter fun j => a j (n + k + 1 - j) := fun j hj => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), T.zero _⟩
      · obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hj
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := Finset.mem_Icc.1 h4; omega), h5⟩
    have h4 := (Finset.card_le_card hsub).trans h3
    rw [Finset.card_insert_of_notMem (by simp)] at h4
    exact Nat.le_of_succ_le_succ h4
  intro hs
  refine T.div n hN ((hs.comp_injective (i := fun k : S => (k : ℕ)) Subtype.val_injective).of_nonneg_of_le (fun k => by positivity) fun ⟨k, g, hg⟩ => ?_)
  obtain ⟨h1, h2⟩ := key k g hg
  simp only [Function.comp_apply]
  rw [indicator_of_mem (show k ∈ {k | a (k + 1) n} from h1), hN g k hg]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h2)

namespace Pz
variable {Θ : Finset ℝ} {c α x : ℂ} (Z : Pz Θ c α)
include Z

open Classical in
/-- **degrees**: fibers of `f^i` on a piece -/
theorem fib (m i : ℕ) (hx : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) (y : ℂ) :
    {z ∈ P Θ (m + i) c x | (f c)^[i] z = y}.encard ≤ (2 ^ ((Finset.range i).filter fun j => (0 : ℂ) ∈ P Θ (m + i - j) c ((f c)^[j] x)).card : ℕ) := by
  induction i generalizing x with
  | zero =>
    refine le_trans (encard_le_encard (t := {y}) ?_) (by simp)
    rintro z ⟨-, hz⟩; exact hz
  | succ i ih =>
    have hx' : f c x ∈ fill c := Prim.fill_iter hx 1
    have hG := Z.orb_off hx ho 0 (m + i + 1)
    have h1 := ih hx' fun n => by rw [← Function.iterate_succ_apply]; exact ho _
    have e : ((Finset.range (i + 1)).filter fun j => (0 : ℂ) ∈ P Θ (m + (i + 1) - j) c ((f c)^[j] x)).card =
        ((Finset.range i).filter fun j => (0 : ℂ) ∈ P Θ (m + i - j) c ((f c)^[j] (f c x))).card + if (0 : ℂ) ∈ P Θ (m + i + 1) c x then 1 else 0 := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + (i + 1) - (j + 1) = m + i - j by omega, Function.iterate_succ_apply]
    rw [e, pow_add]
    refine encard_fib (φ := f c) (B := {z ∈ P Θ (m + i) c (f c x) | (f c)^[i] z = y}) (fun z hz => ⟨?_, by rw [← Function.iterate_succ_apply]; exact hz.2⟩) h1 fun b _ => ?_
    · rw [← Z.P_image hx hG]; exact mem_image_of_mem _ hz.1
    · split_ifs with h0
      · by_cases hb : ∃ z, f c z = b
        · obtain ⟨z, rfl⟩ := hb
          refine le_trans (encard_le_encard (t := {z, -z}) ?_) ((encard_insert_le _ _).trans (by rw [encard_singleton]; norm_num))
          rintro v ⟨-, hv⟩; exact f_pm hv
        · have : {z ∈ {z ∈ P Θ (m + (i + 1)) c x | (f c)^[i + 1] z = y} | f c z = b} = ∅ := eq_empty_of_forall_notMem fun z hz => hb ⟨z, hz.2⟩
          rw [this]; simp
      · refine le_trans (encard_le_one_iff.2 fun z w hz hw => ?_) (by simp)
        exact Z.P_inj hx hG h0 hz.1.1 hw.1.1 (hz.2.trans hw.2.symm)

end Pz
end MLC.Yoc

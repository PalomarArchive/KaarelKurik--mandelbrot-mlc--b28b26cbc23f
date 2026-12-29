module

public import MLC.RgI

@[expose] public section

/-! # Nests whose deepest levels may be primitive

`notes-review/DL-mixed-short.md`, section 3. `Nsw c L N …`: the levels `1, …, N` with the facts of `Lv`; only the levels `≤ L` are satellite. `Rg.Nst` is the case `L = N`.
The wave argument at level `l` uses `L = l + 1`: the level `l + 2`, which gives the thin tree and the thin obstacles, may be of any type. -/

namespace MLC.Rg
open MLC.HC MLC.LitRen

structure Nsw (c : ℂ) (L N : ℕ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (y y' : ℕ → ℂ) (K : ℕ → Set ℂ) : Prop where
  pos : 1 ≤ N
  zero : n 0 = 1
  lt : ∀ k < N, n k < n (k + 1)
  dvd : ∀ k < N, n k ∣ n (k + 1)
  lv : ∀ k, 1 ≤ k → k ≤ N → Lv c (n k) (t k) (t' k) (y k) (y' k) (K k)
  sat : ∀ k, 1 ≤ k → k ≤ N → k ≤ L → SameOrb (t k) (t' k)
  per : ∀ k < N, k < L → Function.minimalPeriod (f c) (y (k + 1)) = n k

variable {c : ℂ} {L N : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {y y' : ℕ → ℂ} {K : ℕ → Set ℂ}

lemma Nst.toW (S : Nst c N n t t' y y' K) (L : ℕ) : Nsw c L N n t t' y y' K :=
  ⟨S.pos, S.zero, S.lt, S.dvd, S.lv, fun k h1 h2 _ => S.sat k h1 h2, fun k h1 _ => S.per k h1⟩

/-- the satellite part -/
lemma Nsw.nst (S : Nsw c L N n t t' y y' K) (h0 : 1 ≤ L) (h : L ≤ N) : Nst c L n t t' y y' K :=
  ⟨h0, S.zero, fun k hk => S.lt k (hk.trans_le h), fun k hk => S.dvd k (hk.trans_le h), fun k h1 h2 => S.lv k h1 (h2.trans h), fun k h1 h2 => S.sat k h1 (h2.trans h) h2, fun k hk => S.per k (hk.trans_le h) hk⟩

lemma Nsw.mono (S : Nsw c L N n t t' y y' K) {i j : ℕ} (h : i < j) (hj : j ≤ N) : n i < n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 := S.lt j (by omega)
    rcases Nat.lt_or_ge i j with h2 | h2
    · exact (ih h2 (by omega)).trans h1
    · obtain rfl : i = j := by omega
      exact h1

lemma Nsw.fix (S : Nsw c L N n t t' y y' K) {k : ℕ} (hk : k < N) (hL : k < L) : (f c)^[n k] (y (k + 1)) = y (k + 1) := by
  rw [← S.per k hk hL]; exact Function.iterate_minimalPeriod

end MLC.Rg

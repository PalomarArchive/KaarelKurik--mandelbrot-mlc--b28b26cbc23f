module

public import MLC.CkA
public import MLC.WdH

@[expose] public section

/-! # A priori bounds for all bounded types: the statements

[DL] = Dudko, Lyubich, *MLC at Feigenbaum points*, Publ. Math. IHES 143 (2026). **This file only fixes statements and proves what connects them.** `ThmA` is a `Prop`, not a theorem.

* `ModGe X Y μ`: `mod (Y \ X) ≥ μ`, for Jordan disks `X ⋐ Y`;
* `QLAt c p μ`: `f_c^p` has a quadratic-like restriction `X → Y` between Jordan disks (`Ck.JQL`) with connected filled Julia set around `0` and `mod (Y \ X) ≥ μ`;
* **`ThmA`**: [DL, Theorem A] for quadratic polynomials, with one `μ` for each combinatorial bound, valid at every level. For polynomials nothing has to be said about "`n` large". For general quadratic-like maps [DL] claims more ("beau"); that is not stated here;
* `ThmASat`, `ThmAPrim`: the same for the parameters with only satellite, only primitive levels. -/

open Set Filter Topology Metric Complex

namespace MLC.Mx
open MLC.HC MLC.LitRen MLC.Ck

/-- `mod (Y \ X) ≥ μ`: the ring between `X` and the boundary of `Y` has a modulus, and it is at least `μ` -/
def ModGe (X Y : Set ℂ) (μ : ℝ) : Prop := ∃ m, μ ≤ m ∧ Funnel.IsMod (Y \ closure X) m

/-- `f_c^p` has a quadratic-like restriction around `0`, of modulus at least `μ`, with connected filled Julia set -/
def QLAt (c : ℂ) (p : ℕ) (μ : ℝ) : Prop :=
  ∃ X Y, JQL (f c)^[p] X Y ∧ (0 : ℂ) ∈ Kf (f c)^[p] X ∧ IsConnected (Kf (f c)^[p] X) ∧ ModGe X Y μ

/-- one modulus for all levels of `c` -/
def BdAt (c : ℂ) (μ : ℝ) : Prop := ∀ p, DHRen c p → QLAt c p μ

/-- **[DL, Theorem A] for quadratic polynomials**: a modulus that depends on the bound `b` only -/
def ThmA : Prop := ∀ b : ℕ, ∃ μ > 0, ∀ c ∈ M, Feig c b → BdAt c μ

/-- the same if all levels are satellite -/
def ThmASat : Prop := ∀ b : ℕ, ∃ μ > 0, ∀ c ∈ M, Wr.SatFrom 0 c → Feig c b → BdAt c μ

/-- the same if all levels are primitive -/
def ThmAPrim : Prop := ∀ b : ℕ, ∃ μ > 0, ∀ c ∈ M, (∀ n t t' r, Tun.Po n t t' r → c ∈ Tun.Co n t t' r → ¬ SameOrb t t') → Feig c b → BdAt c μ

lemma ModGe.mono {X Y : Set ℂ} {μ μ' : ℝ} (h : ModGe X Y μ) (hμ : μ' ≤ μ) : ModGe X Y μ' := by
  obtain ⟨m, h1, h2⟩ := h
  exact ⟨m, hμ.trans h1, h2⟩

lemma QLAt.mono {c : ℂ} {p : ℕ} {μ μ' : ℝ} (h : QLAt c p μ) (hμ : μ' ≤ μ) : QLAt c p μ' := by
  obtain ⟨X, Y, h1, h2, h3, h4⟩ := h
  exact ⟨X, Y, h1, h2, h3, h4.mono hμ⟩

lemma ThmA.sat (h : ThmA) : ThmASat := fun b => by
  obtain ⟨μ, h0, h1⟩ := h b
  exact ⟨μ, h0, fun c hc _ => h1 c hc⟩

lemma ThmA.prim (h : ThmA) : ThmAPrim := fun b => by
  obtain ⟨μ, h0, h1⟩ := h b
  exact ⟨μ, h0, fun c hc _ => h1 c hc⟩

end MLC.Mx

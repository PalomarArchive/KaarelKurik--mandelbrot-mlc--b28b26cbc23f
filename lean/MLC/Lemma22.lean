module

public import MLC.Lemma22Proof

/-!
# A counterexample to Lemma 2.2 of [DL]: the statement

[DL]: D. Dudko, M. Lyubich, *MLC at Feigenbaum points*, Publ. Math. IHES 143 (2026), 97-141; arXiv:2309.02107v3.

**This file is meant to be read by people who do not know the rest of the library.** It has the definitions that the statement needs, each with its counterpart in the paper, and then the theorem, `lemma_2_2_fails`. The proof is in `Lemma22Proof.lean`. It is checked by Lean and does not have to be read. What Lean cannot check is that the definitions below say what the paper means. So far only AI agents have compared them.

**Lemma 2.2** says: let `f : X → Y` be a quadratic-like map that is `n + 1` times renormalizable. If `A` is an invariant horizontal arc diagram on `X \ 𝔅`, where `𝔅` is the union of the little bushes of level `n`, then `A` is aligned with the Hubbard continuum `T_f`.

**The theorem** says: let `f(z) = z² + c` be the infinitely renormalizable real polynomial with the periods `2, 4, 8, …` (the Feigenbaum polynomial). For every level `n ≥ 2` there is a horizontal arc diagram that is invariant but not aligned with the real line, hence not with `T_f`, which is an interval of the real line.

**The diagram** consists of the segments of the real line between neighbouring bushes, and of one more arc. That arc goes from the left neighbour of the bush `𝔅₀ ∋ 0` to its right neighbour and passes below `𝔅₀`.

This concerns the lemma, not the main theorems of [DL]: Theorems A, B and D are proved in this library by other arguments (`MLC.Ar.beau`, `MLC.mlc_unconditional`, `MLC.Ar.self_sim_all`).

**Notation of Lean.** `Ioo 0 1` is the open and `Icc 0 1` the closed interval; `g^[k]` is the `k`-th iterate of `g`; `g '' S` is the image and `g ⁻¹' S` the preimage of `S`; `Sᶜ` is the complement.
-/

@[expose] public section

open Set Filter Metric Function

noncomputable section

namespace MLC.Lemma22

/-! ## 1. The polynomial and its little bushes -/

/-- The polynomial `f(z) = z² + c`. -/
def f (c z : ℂ) : ℂ := z ^ 2 + c

/-- `ψ` is a Riemann map from the unit disk onto `U`, with `ψ(0) = a`. -/
def IsRiemannMap (ψ : ℂ → ℂ) (U : Set ℂ) (a : ℂ) : Prop :=
  DifferentiableOn ℂ ψ (ball 0 1) ∧ InjOn ψ (ball 0 1) ∧ ψ '' ball 0 1 = U ∧ ψ 0 = a

/-- `g : U → V` is a quadratic-like map with the critical point `0`: `U` and `V` are topological disks, `U` is compactly contained in `V`, and in suitable Riemann maps `g` is `t ↦ t²`. -/
def IsQuadraticLike (g : ℂ → ℂ) (U V : Set ℂ) : Prop :=
  (∃ ψ φ, IsRiemannMap ψ U 0 ∧ IsRiemannMap φ V (g 0) ∧ ∀ t ∈ ball (0 : ℂ) 1, g (ψ t) = φ (t ^ 2)) ∧
  IsCompact (closure U) ∧ closure U ⊆ V

/-- The filled Julia set of `g : U → V`: the points whose orbit stays in `U`. -/
def filledJulia (g : ℂ → ℂ) (U : Set ℂ) : Set ℂ := {z | ∀ k : ℕ, g^[k] z ∈ U}

/-- The little filled Julia set `𝔎₀` of period `p` around `0`: the filled Julia set of a quadratic-like restriction `f^p : U → V`, if that set is connected. (It does not depend on `U` and `V`; the definition takes the union over all choices.) -/
def littleJulia (c : ℂ) (p : ℕ) : Set ℂ :=
  {z | ∃ U V, IsQuadraticLike (f c)^[p] U V ∧ (0 : ℂ) ∈ filledJulia (f c)^[p] U ∧
    IsConnected (filledJulia (f c)^[p] U) ∧ z ∈ filledJulia (f c)^[p] U}

/-- The little bush `𝔅ᵢ` of level `n`, for the periods `2, 4, 8, …`: the union of the two little Julia sets of the next level, of period `2 ^ (n + 1)`, that lie in the `i`-th little Julia set of level `n`. They touch at one point.

In the paper, (2.8), the bush of a map is its Hubbard continuum together with its little Julia sets of level 1. If the first renormalization is satellite, as here, these sets contain the Hubbard continuum. -/
def bush (c : ℂ) (n : ℕ) (i : Fin (2 ^ n)) : Set ℂ :=
  (f c)^[i] '' littleJulia c (2 ^ (n + 1)) ∪ (f c)^[i + 2 ^ n] '' littleJulia c (2 ^ (n + 1))

/-- Green's function `G(z) = lim 2^(-k) log⁺ |f^k(z)|`. -/
def green (c z : ℂ) : ℝ := limUnder atTop fun k : ℕ => Real.log (max 1 ‖(f c)^[k] z‖) / 2 ^ k

/-- The domain `{G < 1}`, a disk. `f` maps `f⁻¹(disk) = {G < 1/2}` onto it, as a quadratic-like map.

The paper has two domains, `f : X → Y`, and uses diagrams on `X \ 𝔅` and on `Y \ 𝔅`. Here `Y = disk` and `X = f⁻¹(disk)`; the diagram and the homotopies are in `Y \ 𝔅`, the lifts in `f⁻¹(Y \ 𝔅)`. `Y` is `X` with an annulus glued to its outer boundary, so homotopy classes are the same in both. -/
def disk (c : ℂ) : Set ℂ := {z | green c z < 1}

/-! ## 2. Arcs (Section 2.4.1 of the paper)

A path is a function `γ : ℝ → ℂ`, of which only the values `γ(t)` for `0 < t < 1` count. `S` is an open subset of the plane, here always `disk \ 𝔅`. -/

/-- The path in the opposite direction. -/
def reverse (γ : ℝ → ℂ) (t : ℝ) : ℂ := γ (1 - t)

/-- `γ` and `δ` are homotopic in `S` through proper paths: near both ends the homotopy `H` leaves every compact subset of `S`. So the ends may slide along the ideal boundary, as in the paper. -/
def Homotopic (S : Set ℂ) (γ δ : ℝ → ℂ) : Prop :=
  ∃ H : ℝ × ℝ → ℂ,
    ContinuousOn H (Icc 0 1 ×ˢ Ioo 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ S) ∧
    (∀ K ⊆ S, IsCompact K →
      ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, t < ε ∨ 1 - t < ε → H (s, t) ∉ K) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, H (0, t) = γ t) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, H (1, t) = δ t)

/-- `γ` is trivial in `S`: it can be moved into every neighbourhood of the ideal boundary, that is, off every compact subset of `S`. -/
def IsTrivial (S : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ∀ K ⊆ S, IsCompact K → ∃ δ, Homotopic S γ δ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∉ K

/-- `γ(t)` tends to the set `C` as `t → 0`. -/
def StartsAt (γ : ℝ → ℂ) (C : Set ℂ) : Prop :=
  ∀ O, IsOpen O → C ⊆ O → ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) 1, t < ε → γ t ∈ O

/-- `γ` is an open path in `S` that connects `C` to `C'`. -/
def Connects (S C C' : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ S) ∧ StartsAt γ C ∧ StartsAt (reverse γ) C'

/-! ## 3. Diagrams (Section 2.4.2 of the paper)

`X` is the domain, `B i` are the bushes, and `A` is a set of paths. -/

/-- `A` is a horizontal arc diagram on `X \ ⋃ B i`. The classes of the diagram are given by disjoint representatives. -/
structure IsHorizontalDiagram {ι : Type*} (X : Set ℂ) (B : ι → Set ℂ) (A : Set (ℝ → ℂ)) : Prop where
  finite : A.Finite
  /-- horizontal: every arc connects two bushes -/
  horizontal : ∀ γ ∈ A, ∃ i j, Connects (X \ ⋃ i, B i) (B i) (B j) γ
  /-- every arc is simple -/
  simple : ∀ γ ∈ A, InjOn γ (Ioo 0 1)
  /-- the arcs do not cross -/
  disjoint : ∀ γ ∈ A, ∀ δ ∈ A, γ ≠ δ → Disjoint (γ '' Ioo 0 1) (δ '' Ioo 0 1)
  nontrivial : ∀ γ ∈ A, ¬ IsTrivial (X \ ⋃ i, B i) γ
  /-- different arcs are in different classes, whatever their direction -/
  distinct : ∀ γ ∈ A, ∀ δ ∈ A, γ ≠ δ →
    ¬ Homotopic (X \ ⋃ i, B i) γ δ ∧ ¬ Homotopic (X \ ⋃ i, B i) γ (reverse δ)

/-- **Invariant**, first form: up to homotopy in `X \ F`, every arc of `A` lies in every neighbourhood `N` of `f⁻¹(F ∪ Γ)`. `F` is the union of the bushes and `Γ` that of the arcs. -/
def IsInvariant (c : ℂ) (X F : Set ℂ) (A : Set (ℝ → ℂ)) : Prop :=
  ∀ γ ∈ A, ∀ N, IsOpen N → f c ⁻¹' (F ∪ ⋃ α ∈ A, α '' Ioo 0 1) ⊆ N →
    ∃ δ, Homotopic (X \ F) γ δ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ N

/-- `ℓ` is a lift of the path `α` under `f`. -/
def IsLift (c : ℂ) (ℓ α : ℝ → ℂ) : Prop :=
  ContinuousOn ℓ (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, f c (ℓ t) = α t

/-- The piece of `δ` over the interval from `a` to `b`, as a path over `(0, 1)`. -/
def piece (δ : ℝ → ℂ) (a b : ℝ) (t : ℝ) : ℂ := δ (a + (b - a) * t)

/-- **Invariant**, second form, (2.10): `γ = ℓ₀ # γ₁ # ℓ₁ # … # γₛ # ℓₛ`, up to homotopy in `X \ F`. The concatenation is the path `δ`. The `γⱼ` are its pieces over finitely many disjoint intervals `(a, b)`, the pairs `(a, b)` in the set `T`. The rest are the `ℓᵢ`.
* Each `γⱼ` is homotopic in `f⁻¹(X \ F)` to a lift of an arc of `A`, in one of its two directions.
* The `ℓᵢ` lie in `f⁻¹(F)`. The paper allows more: also parts outside `f⁻¹(F)`, if they are trivial there. -/
def IsInvariant' (c : ℂ) (X F : Set ℂ) (A : Set (ℝ → ℂ)) : Prop :=
  ∀ γ ∈ A, ∃ δ, Homotopic (X \ F) γ δ ∧ ∃ T : Set (ℝ × ℝ), T.Finite ∧
    (∀ q ∈ T, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧
      ∃ α ∈ A, ∃ ℓ, (IsLift c ℓ α ∨ IsLift c ℓ (reverse α)) ∧
        Homotopic (f c ⁻¹' X \ f c ⁻¹' F) (piece δ q.1 q.2) ℓ) ∧
    (∀ q ∈ T, ∀ q' ∈ T, q ≠ q' → Disjoint (Ioo q.1 q.2) (Ioo q'.1 q'.2)) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, (∀ q ∈ T, t ∉ Ioo q.1 q.2) → δ t ∈ f c ⁻¹' F)

/-- `γ` is **aligned with the real line**: there is a connected set `T` of real points outside `F` such that, up to homotopy in `X \ F`, `γ` lies in every neighbourhood of the closure of `T`.

In the paper `T` is a geodesic continuum in `T_f \ F` that connects two bushes. For a real polynomial `T_f` is an interval of the real line. So an arc that is aligned with `T_f` in the sense of the paper is aligned in the sense of this definition, which asks for less. -/
def IsAlignedWithReal (X F : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ T ⊆ {z : ℂ | z.im = 0} \ F, IsPreconnected T ∧
    ∀ N, IsOpen N → closure T ⊆ N → ∃ δ, Homotopic (X \ F) γ δ ∧ ∀ t ∈ Ioo (0 : ℝ) 1, δ t ∈ N

/-! ## 4. The theorem -/

/-- **Lemma 2.2 of [DL], read with the definitions above, does not hold.** There is a real `c` for which the periods of the renormalizations of `f` are `2, 4, 8, …` (`renPeriods` is defined in `Reduction.lean`). For every level `n ≥ 2` the little Julia set of period `2 ^ (n + 1)` exists, and there is a horizontal arc diagram on the complement of the little bushes that is invariant in both forms and has an arc that is not aligned with the real line. -/
theorem lemma_2_2_fails :
    ∃ c : ℝ, renPeriods c = {p | ∃ k : ℕ, p = 2 ^ (k + 1)} ∧ ∀ n ≥ 2,
      0 ∈ littleJulia c (2 ^ (n + 1)) ∧
      ∃ A : Set (ℝ → ℂ),
        IsHorizontalDiagram (disk c) (bush c n) A ∧
        IsInvariant c (disk c) (⋃ i, bush c n i) A ∧
        IsInvariant' c (disk c) (⋃ i, bush c n i) A ∧
        ∃ u ∈ A, ¬ IsAlignedWithReal (disk c) (⋃ i, bush c n i) u := by
  -- What follows only translates the definitions above into those of `Lemma22Proof.lean`.
  have hK : ∀ c p, littleJulia c p = Tun.Kn c p := fun c p => by
    ext z; constructor
    · rintro ⟨U, V, ⟨⟨ψ, φ, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, h⟩, h'⟩, h''⟩
      exact ⟨U, V, ⟨⟨ψ, φ, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, h⟩, h'⟩, h''⟩
    · rintro ⟨U, V, ⟨⟨ψ, φ, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, h⟩, h'⟩, h''⟩
      exact ⟨U, V, ⟨⟨ψ, φ, ⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, h⟩, h'⟩, h''⟩
  have hB : ∀ (c : ℂ) (n : ℕ) (i : Fin (2 ^ n)), bush c n i = Rg.Bsh c (2 ^ n) (2 ^ (n + 1)) i := fun c n i => by
    ext z
    rw [Rg.mem_bsh, bush, hK]
    constructor
    · rintro (h | h)
      · exact ⟨i, ⟨i.2.trans (Nat.pow_lt_pow_right one_lt_two n.lt_succ_self), rfl⟩, h⟩
      · exact ⟨i + 2 ^ n, ⟨by rw [pow_succ]; have := i.2; omega, Nat.add_mod_right _ _⟩, h⟩
    · rintro ⟨k, ⟨h1, h2⟩, h⟩
      rw [Nat.mod_eq_of_lt i.2] at h2
      have h3 := Nat.div_add_mod k (2 ^ n)
      have h4 : k / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at h1)
      rw [h2] at h3
      interval_cases h5 : k / 2 ^ n
      · obtain rfl : k = i := by omega
        exact .inl h
      · obtain rfl : k = i + 2 ^ n := by omega
        exact .inr h
  obtain ⟨c, -, h1, h2⟩ := Lm.feigenbaum_counterexample
  refine ⟨c, by rw [h1]; ext p; exact ⟨fun ⟨k, h⟩ => ⟨k, h.symm⟩, fun ⟨k, h⟩ => ⟨k, h.symm⟩⟩, fun n hn => ?_⟩
  obtain ⟨h3, A, D, i1, i2, u, u1, u2⟩ := h2 n hn
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have hU : ⋃ i, bush c n i = ⋃ i : ZMod (2 ^ n), Rg.Bsh (c : ℂ) (2 ^ n) (2 ^ (n + 1)) i.val := by
    ext z; simp only [mem_iUnion, hB]
    exact ⟨fun ⟨i, h⟩ => ⟨(i.val : ZMod (2 ^ n)), by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt i.2]⟩, fun ⟨i, h⟩ => ⟨⟨i.val, i.val_lt⟩, h⟩⟩
  refine ⟨by rw [hK]; exact h3, A, ⟨D.fin, fun γ hγ => ?_, D.simple, D.disj, ?_, ?_⟩, ?_, ?_, u, u1, ?_⟩
  · obtain ⟨i, j, J⟩ := D.joins γ hγ
    refine ⟨⟨i.val, i.val_lt⟩, ⟨j.val, j.val_lt⟩, ?_⟩
    rw [hU, hB, hB]; exact ⟨J.cont, J.mem, J.src, J.tgt⟩
  · rw [hU]; exact D.nontriv
  · rw [hU]; exact D.distinct
  · rw [hU]; exact i1
  · rw [hU]; exact i2
  · rw [hU]; exact u2

end MLC.Lemma22

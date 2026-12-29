module

public import MLC.CpK

@[expose] public section

/-! # Unstable curves for all two-sided sequences of bounded type

`ω : ℤ → P` is a two-sided sequence of letters of period `≤ b`, `shb j ω` the sequence `i ↦ ω (i - j)`. Renormalization of period `ω 0` sends the map of `shb 1 ω` in the horseshoe to the map of `ω`.

* `Fan`: the unstable curves. For each `ω` there is a holomorphic family `Φ ω t`, `|t| < κ₁`, of normalized quadratic-like maps, and for `|t| < κ` there is a backward orbit `θ ω j t` of `t`:
  `Φ (shb j ω) (θ ω j t)` is the renormalization of `Φ (shb (j + 1) ω) (θ ω (j + 1) t)`, and `|θ ω j t| ≤ C r ^ j |t|`;
* **`exists_fan`: for each `b` there are such curves with constants `κ, κ₁, ρ, A, C, r < 1` that depend on `b` only**. So renormalization expands the curves uniformly;
* `Fan.injOn`: `θ ω j` is injective. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen MLC.Lg

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ ρ : ℝ} {b N : ℕ}

/-- the shift back by `j` -/
def shb (j : ℕ) (ω : ℤ → (𝕋).P) : ℤ → (𝕋).P := fun i => ω (i - j)

lemma shb_bd {ω : ℤ → (𝕋).P} (h : Bd b ω) (j : ℕ) : Bd b (shb j ω) := fun _ => h _

/-- **The unstable curves**: `U ω` is the domain and `y ω` the class of the map of `ω` in the horseshoe -/
structure Fan (b : ℕ) (κ κ₁ ρ A C r : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (y : (ℤ → (𝕋).P) → M) (Φ : (ℤ → (𝕋).P) → ℂ → ℂ → ℂ) (θ : (ℤ → (𝕋).P) → ℕ → ℂ → ℂ) : Prop where
  pos : 0 < κ ∧ κ ≤ κ₁ ∧ 0 < ρ ∧ 0 < A ∧ 0 < C ∧ 0 < r ∧ r < 1
  op : ∀ ω, Bd b ω → IsOpen (U ω) ∧ IsPreconnected (U ω) ∧ ball (0 : ℂ) ρ ⊆ U ω
  /-- the class of `ω` has the letters `ω 1, ω 2, …` -/
  it : ∀ ω, Bd b ω → (𝕋).Itin (y ω) fun j => ω (1 + j)
  nrm : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ₁, DifferentiableOn ℂ (Φ ω t) (U ω) ∧ Nrm (Φ ω t)
  hol : ∀ ω, Bd b ω → ∀ z ∈ U ω, DifferentiableOn ℂ (fun t => Φ ω t z) (ball 0 κ₁)
  /-- the maps are quadratic-like, and only the map with `t = 0` has the class of `ω` -/
  cls : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ₁, ∃ V' V, QL (Φ ω t) V' V ∧ V' ⊆ U ω ∧ (Cls (y ω) (Φ ω t) V' ↔ t = 0)
  /-- the distance on the curve is comparable to `|t|` -/
  up : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ₁, ∀ z ∈ U ω, ‖Φ ω t z - Φ ω 0 z‖ ≤ A * ‖t‖
  low : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ₁, ∀ c, (∀ z ∈ U ω, ‖Φ ω t z - Φ ω 0 z‖ ≤ c) → ‖t‖ ≤ A * c
  /-- different numbers have different maps -/
  inj : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ₁, ∀ t' ∈ ball (0 : ℂ) κ₁, EqOn (Φ ω t) (Φ ω t') (U ω) → t = t'
  zero : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ, θ ω 0 t = t
  dif : ∀ ω, Bd b ω → ∀ j, DifferentiableOn ℂ (θ ω j) (ball 0 κ)
  /-- **the backward orbits converge exponentially**, uniformly in `ω` -/
  exp : ∀ ω, Bd b ω → ∀ j, ∀ t ∈ ball (0 : ℂ) κ, ‖θ ω j t‖ ≤ C * r ^ j * ‖t‖ ∧ θ ω j t ∈ ball (0 : ℂ) κ₁
  /-- **one step of the backward orbit** -/
  ren : ∀ ω, Bd b ω → ∀ j : ℕ, ∀ t ∈ ball (0 : ℂ) κ, ar ((𝕋).period (ω (-j))) (Φ (shb (j + 1) ω) (θ ω (j + 1) t)) ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) ρ,
    (∀ i < (𝕋).period (ω (-j)), (Φ (shb (j + 1) ω) (θ ω (j + 1) t))^[i] (z / ar ((𝕋).period (ω (-j))) (Φ (shb (j + 1) ω) (θ ω (j + 1) t))) ∈ U (shb (j + 1) ω)) ∧
    Φ (shb j ω) (θ ω j t) z = Ar.ren ((𝕋).period (ω (-j))) (Φ (shb (j + 1) ω) (θ ω (j + 1) t)) z

lemma Fan.mono {b b' : ℕ} (h : b ≤ b') {κ κ₁ ρ A C r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : (ℤ → (𝕋).P) → M} {Φ : (ℤ → (𝕋).P) → ℂ → ℂ → ℂ} {θ : (ℤ → (𝕋).P) → ℕ → ℂ → ℂ} (F : Fan b' κ κ₁ ρ A C r U y Φ θ) : Fan b κ κ₁ ρ A C r U y Φ θ :=
  have hb : ∀ {ω}, Bd b ω → Bd b' ω := fun hω j => (hω j).trans h
  ⟨F.pos, fun ω hω => F.op ω (hb hω), fun ω hω => F.it ω (hb hω), fun ω hω => F.nrm ω (hb hω), fun ω hω => F.hol ω (hb hω), fun ω hω => F.cls ω (hb hω), fun ω hω => F.up ω (hb hω), fun ω hω => F.low ω (hb hω), fun ω hω => F.inj ω (hb hω),
    fun ω hω => F.zero ω (hb hω), fun ω hω => F.dif ω (hb hω), fun ω hω => F.exp ω (hb hω), fun ω hω => F.ren ω (hb hω)⟩

/-- the backward orbits are injective in `t` -/
lemma Fan.injOn {κ κ₁ ρ A C r : ℝ} {U : (ℤ → (𝕋).P) → Set ℂ} {y : (ℤ → (𝕋).P) → M} {Φ : (ℤ → (𝕋).P) → ℂ → ℂ → ℂ} {θ : (ℤ → (𝕋).P) → ℕ → ℂ → ℂ} (F : Fan b κ κ₁ ρ A C r U y Φ θ) {ω : ℤ → (𝕋).P} (hω : Bd b ω) (j : ℕ) : InjOn (θ ω j) (ball 0 κ) := by
  obtain ⟨-, -, hρ, -⟩ := F.pos
  induction j with
  | zero => exact fun t ht t' ht' e => by rwa [F.zero ω hω t ht, F.zero ω hω t' ht'] at e
  | succ j ih =>
    refine fun t ht t' ht' e => ih ht ht' ?_
    have hj := shb_bd hω j
    have a := (F.exp ω hω j t ht).2
    have a' := (F.exp ω hω j t' ht').2
    obtain ⟨o1, o2, o3⟩ := F.op _ hj
    refine F.inj _ hj _ a _ a' (((F.nrm _ hj _ a).1.analyticOnNhd o1).eqOn_of_preconnected_of_eventuallyEq ((F.nrm _ hj _ a').1.analyticOnNhd o1) o2 (o3 (mem_ball_self hρ)) ?_)
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    rw [((F.ren ω hω j t ht).2 z hz).2, ((F.ren ω hω j t' ht').2 z hz).2, e]

instance : Nonempty Dat := ⟨⟨0, 0, 0, 0, 0, 0, ∅, ∅, ∅, 0, 0, 0, fun _ _ => 0, 0, 0⟩⟩

/-- **The slices and the curves for all sequences**, with the constants, the towers and the level maps -/
structure Core (b : ℕ) where
  B : ℝ
  δ : ℝ
  θ : ℝ
  N : ℕ
  ρ : ℝ
  s : (ℤ → (𝕋).P) → ℕ → Co
  y : (ℤ → (𝕋).P) → ℕ → M
  D : (ℤ → (𝕋).P) → Dat
  /-- the slice depends on the letters in a window only, so there are finitely many slices -/
  w : ℕ
  loc : ∀ ω ω', Ws ω w ω' → D ω' = D ω
  /-- the center of the slice: the map of the horseshoe -/
  F : ∀ ω, Tan (D ω).U
  κ : ℝ
  A : ℝ
  η : ℝ
  M₀ : ℕ
  m : ℕ
  κ₀ : ℝ
  P : ℝ
  r : ℝ
  Φ : ∀ ω, ℂ → Tan (D ω).U
  χ : (ℤ → (𝕋).P) → ℕ → ℂ → ℂ
  K : Tc b B δ θ N ρ
  hs : ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω)
  hκ : 0 < κ
  hA : 0 < A
  hη : 0 < η
  hκ₀ : 0 < κ₀
  hκκ : κ₀ ≤ κ / 2
  hP : 0 < P
  hPη : A / κ * P * κ₀ ≤ η
  hr : 0 < r
  hr1 : r < 1
  hG : ∀ ω, Bd b ω → (D ω).Good b B δ θ ρ s y ω (F ω) κ A η M₀ m
  can : ∀ ω, Bd b ω → ∃ (u : ℕ → Tr b B δ θ) (n : ℕ → ℕ), Cvg ω u n
  dif : ∀ ω, Bd b ω → DifferentiableOn ℂ (Φ ω) (ball 0 κ)
  mem : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ, Φ ω t ∈ ball (F ω) (D ω).ρ₀ ∧ (D ω).Λ (y ω 0) (Φ ω t) = t
  zero : ∀ ω, Bd b ω → Φ ω 0 = F ω
  xdif : ∀ ω, Bd b ω → ∀ j, DifferentiableOn ℂ (χ ω j) (ball 0 κ₀)
  xle : ∀ ω, Bd b ω → ∀ j, ∀ t ∈ ball (0 : ℂ) κ₀, ‖χ ω j t‖ ≤ P * r ^ j * ‖t‖ ∧ χ ω j t ∈ ball (0 : ℂ) κ
  xzero : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ₀, χ ω 0 t = t
  /-- the maps on the curves are limits of the levels of one sequence of parameters -/
  lim : ∀ ω, Bd b ω → ∀ t ∈ ball (0 : ℂ) κ₀, ∃ (l : ℕ → ℕ → (𝕋).P) (c : ℕ → ℂ), (∀ k (i : ℕ), l k i = ω (i - k)) ∧ (∀ᶠ k in atTop, ∀ L ≤ k, MLC.HC.A (lp (l k) L) (c k) ≠ 0) ∧
    ∀ j, Tendsto (fun k => hR (lp (l k) (k - j)) (D (shb j ω)).U (c k)) atTop (𝓝 (Φ (shb j ω) (χ ω j t)))

/-- the slices can be taken in small neighborhoods of the filled sets, with the same towers -/
lemma Tc.mono {B δ θ ρ ρ' : ℝ} {N : ℕ} (K : Tc b B δ θ N ρ) (h0 : 0 < ρ') (h : ρ' ≤ ρ) : Tc b B δ θ N ρ' :=
  ⟨K.hδ, K.hθ, K.hi, h0, fun s hs y hy => (cthickening_mono (by linarith) _).trans (K.th s hs y hy)⟩

/-- the parameters with given letters -/
lemma HT.lev {B δ θ : ℝ} (hT : HT b B δ θ) (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) :
    ∃ u : (ℤ → (𝕋).P) → ℕ → Tr b B δ θ, (∀ ω, Bd b ω → ∀ k (i : ℕ), (u ω k).l i = ω (i - k)) ∧ (∀ ω j k, j ≤ k → u (shb j ω) (k - j) = u ω k) ∧ ∀ ω, Bd b ω → Cvg ω (u ω) fun k => k := by
  -- the parameters depend on the letters only
  have hM : (0 : ℂ) ∈ M := interior_subset (center_off one_pos (by simp [f]))
  have : Nonempty M := ⟨⟨0, hM⟩⟩
  have : Nonempty (Tr b B δ θ) := by
    obtain ⟨w, l, -, h1, h2⟩ := hb ⟨0, hM⟩
    exact ⟨(hT.tr h1 h2).choose⟩
  have h1 : ∀ l : ℕ → (𝕋).P, (∀ k, (𝕋).period (l k) ≤ b) → ∃ j : Tr b B δ θ, j.l = l := fun l hl => by
    obtain ⟨x, hx, -⟩ := Mx.exists_feig l hl
    obtain ⟨j, -, h⟩ := hT.tr hx hl
    exact ⟨j, h⟩
  choose! tr htr using h1
  set u : (ℤ → (𝕋).P) → ℕ → Tr b B δ θ := fun ω k => tr fun i => ω (i - k) with hu
  have ul : ∀ ω, Bd b ω → ∀ k (i : ℕ), (u ω k).l i = ω (i - k) := fun ω hω k i => by simp only [hu]; rw [htr _ fun j => hω _]
  have u_shb : ∀ ω j k, j ≤ k → u (shb j ω) (k - j) = u ω k := fun ω j k h => congrArg tr (funext fun i => by
    show ω _ = ω _
    congr 1; push_cast [Nat.cast_sub h]; ring)
  have cv : ∀ ω, Bd b ω → Cvg ω (u ω) fun k => k := fun ω hω => can_cvg (ul ω hω)
  exact ⟨u, ul, u_shb, cv⟩

/-- the towers of all sequences -/
lemma exists_tows {B δ θ ρ : ℝ} {N : ℕ} (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) (K : Tc b B δ θ N ρ) (hT : HT b B δ θ) :
    ∃ (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M), ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω) := by
  have hM : (0 : ℂ) ∈ M := interior_subset (center_off one_pos (by simp [f]))
  obtain ⟨u, ul, u_shb, cv⟩ := hT.lev hb
  have h2 : ∀ ω, Bd b ω → ∃ (s : ℕ → Co) (y : ℕ → M), Tow b B δ θ ω s y := fun ω hω => by
    obtain ⟨φ, s, y, -, T, -⟩ := tow_lim K.hδ K.hθ (fun k => (u ω k).tw) (cv ω hω).top (cv ω hω).let
    exact ⟨s, y, T⟩
  have h2' : ∃ (s : (ℤ → (𝕋).P) → ℕ → Co) (y : (ℤ → (𝕋).P) → ℕ → M), ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω) := by
    classical
    exact ⟨fun ω => if h : Bd b ω then (h2 ω h).choose else fun _ => 0, fun ω => if h : Bd b ω then (h2 ω h).choose_spec.choose else fun _ => ⟨0, hM⟩, fun ω h => by
      simp only [dite_eq_left h]; exact (h2 ω h).choose_spec.choose_spec⟩
  exact h2'

/-- **the core for given towers** -/
theorem core_at {B δ θ ρ : ℝ} {N : ℕ} (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) (K : Tc b B δ θ N ρ) (hT : HT b B δ θ)
    {s : (ℤ → (𝕋).P) → ℕ → Co} {y : (ℤ → (𝕋).P) → ℕ → M} (hs : ∀ ω, Bd b ω → Tow b B δ θ ω (s ω) (y ω)) : ∃ E : Core b, E.B = B ∧ E.δ = δ ∧ E.θ = θ ∧ E.ρ = ρ ∧ E.s = s ∧ E.y = y := by
  obtain ⟨u, ul, u_shb, cv⟩ := hT.lev hb
  obtain ⟨κ, A, η, M₀, m, w, D, hκ, hA, hη, hloc, hD⟩ := exists_atlas K hT hs
  choose! h₁ hG using hD
  obtain ⟨C, r, hC, hr, hr1, hgeo⟩ := copy_geo b
  -- the coordinates
  have hwin : ∀ ω, Bd b ω → ∀ j k, m + j ≤ k → Win (shb j ω) m (u ω k) (k - j) := fun ω hω j k hk => ⟨by omega, fun i hi => by
    rw [ul ω hω, shb]
    have := (abs_le.1 hi).1
    congr 1; omega⟩
  have shb0 : ∀ ω, shb 0 ω = ω := fun ω => funext fun i => by simp [shb]
  have h3 : ∀ ω, Bd b ω → ∀ k, m ≤ k → ∃ ψ, (D ω).Crd κ ψ (u ω k) k ∧ dsc M₀ (u ω k) k ≤ ‖deriv ψ 0‖ := fun ω hω k hk => (hG ω hω).chart _ _ (by have := hwin ω hω 0 k (by omega); rwa [shb0] at this)
  choose! ψ hψ1 hψ2 using h3
  have hψ : ∀ ω, Bd b ω → ∀ᶠ k in atTop, (D ω).Crd κ (ψ ω k) (u ω k) k := fun ω hω => (eventually_ge_atTop m).mono fun k hk => hψ1 ω hω k hk
  have hcur := fun ω (hω : Bd b ω) => (hG ω hω).at'.curve K hT hb (hs ω hω) hω (cv ω hω) hκ (hψ ω hω)
  choose! Φ f1 f2 f3 f4 using hcur
  have W := fun ω (hω : Bd b ω) => (hG ω hω).at'.2.2 _ _ (cv ω hω)
  have cv' : ∀ ω, Bd b ω → ∀ j, Cvg (shb j ω) (u ω) fun k => k - j := fun ω hω j m' => by
    filter_upwards [eventually_ge_atTop (m' + j)] with k hk
    refine ⟨by omega, fun i hi => ?_⟩
    rw [ul ω hω, shb]
    have := (abs_le.1 hi).1
    congr 1; omega
  set P := 16 * A * C with hP
  have hP0 : 0 < P := by positivity
  set κ₀ := min (κ / 2) (min (κ / P) (η / (A / κ * P))) with hκ₀d
  have hκ₀ : 0 < κ₀ := by positivity
  have k1 : κ₀ ≤ κ / 2 := min_le_left _ _
  have k2 : P * κ₀ ≤ κ := by
    have : κ₀ ≤ κ / P := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ hP0, mul_comm] at this
  have k3 : A / κ * P * κ₀ ≤ η := by
    have : κ₀ ≤ η / (A / κ * P) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  -- the backward orbits
  have stp : ∀ ω, Bd b ω → ∀ j, ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball 0 κ₀) ∧ ∀ t ∈ ball (0 : ℂ) κ₀, ‖χ t‖ ≤ 16 * (A * (C * r ^ j)) * ‖t‖ ∧ χ t ∈ ball (0 : ℂ) κ ∧
      Tendsto (fun k => hR (lp (u ω k).l (k - j)) (D (shb j ω)).U (ψ ω k t)) atTop (𝓝 (Φ (shb j ω) (χ t))) := fun ω hω j => by
    have hj := shb_bd hω j
    have hpre : ∀ a k, j ≤ k → (𝕋).pre (u ω k).l (k + 1 + a) = (𝕋).pre (u ω k).l (k - j + 1 + a) ++ (𝕋).pre (fun i => ω (1 + a + i - j)) j := fun a k hk => by
      have e : k + 1 + a = k - j + 1 + a + j := by omega
      rw [e, (𝕋).pre_add]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [ul ω hω]; congr 1; push_cast [Nat.cast_sub hk]; ring
    have hvb : ∀ a : ℕ, ∀ i ∈ (𝕋).pre (fun i : ℕ => ω (1 + a + i - j)) j, (𝕋).period i ≤ b := fun a i hi => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hi; exact hω _
    refine (hG ω hω).at'.step K hT hb (hs ω hω) hω (cv ω hω) hκ (hψ ω hω) (hG _ hj).at' (cv' ω hω j) (ψ' := fun k => ψ (shb j ω) (k - j)) ?_ (hvb 0) ?_ (by positivity) ?_ hκ₀ k1 ?_ (f1 _ hj).continuousOn ?_
    · filter_upwards [eventually_ge_atTop (m + j)] with k hk
      have := hψ1 _ hj (k - j) (by omega)
      rwa [u_shb ω j k (by omega)] at this
    · filter_upwards [eventually_ge_atTop j] with k hk using hpre 0 k hk
    · filter_upwards [eventually_ge_atTop (m + j)] with k hk
      have q1 := (hG ω hω).low _ _ (by have := hwin ω hω 0 k (by omega); rwa [shb0] at this) _ (hψ1 ω hω k (by omega))
      have q2 := hψ2 _ hj (k - j) (by omega)
      rw [u_shb ω j k (by omega)] at q2
      have q3 : dsc M₀ (u ω k) k ≤ C * r ^ j * dsc M₀ (u ω k) (k - j) := by
        have := hgeo ((𝕋).pre (u ω k).l (k - j + 1 + M₀)) _ (fun i hi => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hi; exact (u ω k).tw.bd _) (hvb M₀)
        rwa [← hpre M₀ k (by omega), TuningData.pre_length] at this
      calc ‖deriv (ψ ω k) 0‖ ≤ A * dsc M₀ (u ω k) k := q1
        _ ≤ A * (C * r ^ j * dsc M₀ (u ω k) (k - j)) := by gcongr
        _ ≤ A * (C * r ^ j * ‖deriv (ψ (shb j ω) (k - j)) 0‖) := by gcongr
        _ = _ := by ring
    · have : r ^ j ≤ 1 := pow_le_one₀ hr.le hr1.le
      calc 16 * (A * (C * r ^ j)) * κ₀ = P * κ₀ * r ^ j := by rw [hP]; ring
        _ ≤ P * κ₀ * 1 := by gcongr
        _ ≤ κ := by rw [mul_one]; exact k2
    · intro v hv t ht
      obtain ⟨V, hV, h⟩ := f2 _ hj v hv t ht
      refine ⟨V, hV, ?_⟩
      filter_upwards [(tendsto_sub_atTop_nat j).eventually h, eventually_ge_atTop j] with k a1 a2
      rwa [u_shb ω j k a2] at a1
  choose! χ x1 x2 using stp
  refine ⟨⟨B, δ, θ, N, ρ, s, y, D, w, hloc, h₁, κ, A, η, M₀, m, κ₀, P, r, Φ, χ, K, hs, hκ, hA, hη, hκ₀, k1, hP0, k3, hr, hr1, hG, fun ω hω => ⟨_, _, cv ω hω⟩, f1, f3, f4, x1, fun ω hω j t ht => ⟨(x2 ω hω j t ht).1.trans_eq (by rw [hP]; ring), (x2 ω hω j t ht).2.1⟩,
    fun ω hω t ht => ?_, fun ω hω t ht => ⟨fun k => (u ω k).l, fun k => ψ ω k t, ul ω hω, ?_, fun j => (x2 ω hω j t ht).2.2⟩⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨-, a2, a3⟩ := x2 ω hω 0 t ht
    have htκ : t ∈ ball (0 : ℂ) κ := ball_subset_ball (by linarith) ht
    rw [shb0] at a3
    have := tendsto_nhds_unique a3 ((f2 ω hω).tendsto_at htκ)
    rw [← (f3 ω hω _ a2).2, this, (f3 ω hω _ htκ).2]
  · have htκ : t ∈ ball (0 : ℂ) κ := ball_subset_ball (by linarith) ht
    filter_upwards [hψ ω hω] with k q1 L hL using ((q1.2.2.1 htκ).2 L hL).1

theorem exists_core (hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ b) :
    Nonempty (Core b) := by
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tcv b
  obtain ⟨s, y, hs⟩ := exists_tows hb K hT
  obtain ⟨E, -⟩ := core_at hb K hT hs
  exact ⟨E⟩

section
variable (E : Core b) {ω : ℤ → (𝕋).P} (hω : Bd b ω)
include hω

lemma Core.W : ∃ (u : ℕ → Tr b E.B E.δ E.θ) (n : ℕ → ℕ), (E.D ω).W u n (E.y ω 0) (E.F ω) := by
  obtain ⟨u, n, h⟩ := E.can ω hω
  exact ⟨u, n, (E.hG ω hω).at'.2.2 u n h⟩

lemma Core.up {t : ℂ} (ht : t ∈ ball (0 : ℂ) E.κ) : ‖E.Φ ω t - E.F ω‖ ≤ E.A / E.κ * ‖t‖ := by
  refine (Dat.At.up (E.mem ω hω) (E.zero ω hω) (E.dif ω hω) ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := (E.hG ω hω).hρ
  have := E.hκ
  gcongr

end

theorem fan_of (E : Core b) : ∃ (κ κ₁ ρ A C r : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (y : (ℤ → (𝕋).P) → M) (Φ : (ℤ → (𝕋).P) → ℂ → ℂ → ℂ) (θ : (ℤ → (𝕋).P) → ℕ → ℂ → ℂ), Fan b κ κ₁ ρ A C r U y Φ θ := by
  have hκ := E.hκ
  have hA := E.hA
  have hP := E.hP
  have hκκ := E.hκκ
  have hκ₀ := E.hκ₀
  choose u n W using fun ω (hω : Bd b ω) => E.W hω
  have hAκ : 0 < E.A / E.κ + E.A := by positivity
  have p1 : 0 < E.A / E.κ := by positivity
  have ext : ∀ ω, Bd b ω → ∀ t t' c, (∀ z ∈ (E.D ω).U, ‖fn (E.Φ ω t) z - fn (E.Φ ω t') z‖ ≤ c) → 0 ≤ c → ‖E.Φ ω t - E.Φ ω t'‖ ≤ c := fun ω hω t t' c hc hc0 => tan_dist_le hc0 fun z hz => by
    have := closure_minimal (s := (E.D ω).U) (t := {z ∈ closure (E.D ω).U | ‖fn (E.Φ ω t) z - fn (E.Φ ω t') z‖ ≤ c}) (fun z hz => ⟨subset_closure hz, hc z hz⟩)
      (isClosed_closure.isClosed_le ((fn_diff _).2.sub (fn_diff _).2).norm continuousOn_const) hz
    exact this.2
  refine ⟨E.κ₀, E.κ, E.η, E.A / E.κ + E.A, E.P, E.r, fun ω => (E.D ω).U, fun ω => E.y ω 0, fun ω t => fn (E.Φ ω t), E.χ, ?_⟩
  exact {
    pos := ⟨hκ₀, by linarith, E.hη, hAκ, hP, E.hr, E.hr1⟩
    op := fun ω hω => ⟨(W ω hω).uo, (W ω hω).con, (E.hG ω hω).sub⟩
    it := fun ω hω => by have := (E.hs ω hω).it 0; simpa using this
    nrm := fun ω hω t _ => ⟨(fn_diff _).1, fn_nrm (W ω hω).uo (W ω hω).z0 _⟩
    hol := fun ω hω z hz => fn_curve (E.dif ω hω) (subset_closure hz)
    cls := fun ω hω t ht => by
      obtain ⟨u, n, hu⟩ := E.can ω hω
      exact ⟨_, _, (E.hG ω hω).at'.cls (E.mem ω hω) hu ht⟩
    up := fun ω hω t ht z hz => by
      refine (fn_sub_le _ _ (subset_closure hz)).trans ?_
      rw [E.zero ω hω]
      exact (E.up hω ht).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    low := fun ω hω t ht c hc => by
      obtain ⟨u, n, hu⟩ := E.can ω hω
      have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 (W ω hω).z0)
      have h1 := ext ω hω t 0 c hc hc0
      rw [E.zero ω hω] at h1
      refine ((E.hG ω hω).at'.low (E.mem ω hω) hu ht).trans ?_
      have h2 : (E.D ω).r₁ / (E.D ω).ρ₀ ≤ E.A := (div_le_iff₀ (W ω hω).gr.hρ).2 (E.hG ω hω).hr
      exact mul_le_mul (by linarith) h1 (norm_nonneg _) hAκ.le
    inj := fun ω hω t ht t' ht' h => by
      have h1 : E.Φ ω t = E.Φ ω t' := by
        rw [← sub_eq_zero, ← norm_le_zero_iff]
        exact ext ω hω t t' 0 (fun z hz => by rw [show fn (E.Φ ω t) z = fn (E.Φ ω t') z from h hz, sub_self, norm_zero]) le_rfl
      rw [← (E.mem ω hω t ht).2, h1, (E.mem ω hω t' ht').2]
    zero := E.xzero
    dif := E.xdif
    exp := E.xle
    ren := fun ω hω j t ht => by
      have hj := shb_bd hω j
      have hj' := shb_bd hω (j + 1)
      obtain ⟨b1, b2⟩ := E.xle ω hω (j + 1) t ht
      obtain ⟨l, c, l1, l2, l3⟩ := E.lim ω hω t ht
      have e1 : shb (j + 1) ω 1 = ω (-j) := by rw [shb]; congr 1; push_cast; ring
      have h1 : ‖E.Φ (shb (j + 1) ω) (E.χ ω (j + 1) t) - E.F (shb (j + 1) ω)‖ < E.η := by
        refine (E.up hj' b2).trans_lt ?_
        have q2 : ‖E.χ ω (j + 1) t‖ ≤ E.P * ‖t‖ := b1.trans (by
          have : E.r ^ (j + 1) ≤ 1 := pow_le_one₀ E.hr.le E.hr1.le
          calc E.P * E.r ^ (j + 1) * ‖t‖ ≤ E.P * 1 * ‖t‖ := by gcongr
            _ = _ := by rw [mul_one])
        calc E.A / E.κ * ‖E.χ ω (j + 1) t‖ ≤ E.A / E.κ * (E.P * ‖t‖) := by gcongr
          _ = E.A / E.κ * E.P * ‖t‖ := by ring
          _ < E.A / E.κ * E.P * E.κ₀ := by have := mem_ball_zero_iff.1 ht; gcongr
          _ ≤ E.η := E.hPη
      obtain ⟨c1, c2⟩ := (E.hG _ hj').dom _ h1
      rw [e1] at c1 c2
      refine ⟨c1, fun z hz => ⟨c2 z hz, ?_⟩⟩
      refine ren_lim (l := l) (n := fun k => k - (j + 1)) (c := c) (W _ hj).uo (W _ hj').uo ((W _ hj).uc.isBounded.subset subset_closure) ((W _ hj').uc.isBounded.subset subset_closure)
        (one_le_two.trans ((𝕋).two_le_period _)) ?_ ?_ (l3 (j + 1)) ((l3 j).congr' ?_) E.hη c1 c2 hz ((E.hG _ hj).sub hz)
      · filter_upwards [eventually_ge_atTop (j + 1)] with k hk
        rw [l1]; congr 2; omega
      · filter_upwards [l2, eventually_ge_atTop (j + 1)] with k q1 q2
        exact ⟨q1 _ (by omega), q1 _ (by omega)⟩
      · filter_upwards [eventually_ge_atTop (j + 1)] with k hk
        rw [show k - (j + 1) + 1 = k - j by omega] }

/-- the core exists for a bound `≥ b` -/
theorem core_all (b : ℕ) : ∃ b', b ≤ b' ∧ Nonempty (Core b') := by
  obtain ⟨b₀, hb₀⟩ := exists_two
  exact ⟨max b b₀, le_max_left _ _, exists_core fun x => by
    obtain ⟨w, l, h1, h2, h3⟩ := hb₀ x
    exact ⟨w, l, h1, h2, fun k => (h3 k).trans (le_max_right _ _)⟩⟩

/-- **a core, and cores with the same towers whose slices are as thin as we like** -/
theorem core_two (b : ℕ) : ∃ b', b ≤ b' ∧ ∃ E : Core b', ∀ ρ, 0 < ρ → ρ ≤ E.ρ → ∃ E' : Core b', E'.ρ = ρ ∧ E'.s = E.s ∧ E'.y = E.y := by
  obtain ⟨b₀, hb₀⟩ := exists_two
  have hb : ∀ x : M, ∃ (w : M) (l : ℕ → (𝕋).P), w ≠ x ∧ (𝕋).Itin w l ∧ ∀ k, (𝕋).period (l k) ≤ max b b₀ := fun x => by
    obtain ⟨w, l, h1, h2, h3⟩ := hb₀ x
    exact ⟨w, l, h1, h2, fun k => (h3 k).trans (le_max_right _ _)⟩
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tcv (max b b₀)
  obtain ⟨s, y, hs⟩ := exists_tows hb K hT
  obtain ⟨E, -, -, -, e4, e5, e6⟩ := core_at hb K hT hs
  refine ⟨_, le_max_left _ _, E, fun ρ' h0 h => ?_⟩
  rw [e4] at h
  obtain ⟨E', -, -, -, f4, f5, f6⟩ := core_at hb (K.mono h0 h) hT hs
  exact ⟨E', f4, f5.trans e5.symm, f6.trans e6.symm⟩

/-- **Unstable curves for all two-sided sequences of letters of period `≤ b`, with constants that depend on `b` only** -/
theorem exists_fan (b : ℕ) : ∃ (κ κ₁ ρ A C r : ℝ) (U : (ℤ → (𝕋).P) → Set ℂ) (y : (ℤ → (𝕋).P) → M) (Φ : (ℤ → (𝕋).P) → ℂ → ℂ → ℂ) (θ : (ℤ → (𝕋).P) → ℕ → ℂ → ℂ), Fan b κ κ₁ ρ A C r U y Φ θ := by
  obtain ⟨b', hbb, ⟨E⟩⟩ := core_all b
  obtain ⟨κ, κ₁, ρ, A, C, r, U, y, Φ, θ, F⟩ := fan_of E
  exact ⟨κ, κ₁, ρ, A, C, r, U, y, Φ, θ, F.mono hbb⟩

end MLC.Ar

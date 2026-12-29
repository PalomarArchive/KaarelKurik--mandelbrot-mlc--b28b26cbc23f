module

public import MLC.QbH
public import MLC.QbK

@[expose] public section

/-! # The horseshoe of bounded type, II: the theorems

* `Shoe`, `exists_shoe`: **the horseshoe.** For each `b` there are quadratic-like maps `F ω`, one for each two-sided sequence `ω` of letters of periods `≤ b`, that depend continuously on `ω`, with different germs at `0` for different `ω`; the renormalization of `F ω` is `F` of the shifted sequence; and the
  renormalizations of every quadratic-like map of type `≤ b` converge to these maps at an exponential rate, with a base that depends on `b` alone and uniform constants for a given modulus;
* `Shoe.embed`: **the inverse is continuous**, so the horseshoe is a homeomorphic copy of the two-sided shift, with the renormalization as the shift;
* `Shoe.ren_inj`: the renormalization is injective on it;
* `Shoe.close`: **the renormalizations of two maps with the same letters converge to each other at an exponential rate**;
* `exists_ren_fixed`: **for each letter, renormalization has a fixed point, its germ is unique, and the renormalizations of all maps with this letter repeated converge to it at an exponential rate.**

Not here: the unstable direction of the renormalization operator, so hyperbolicity in a space of maps. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen
open MLC.Ck (JQL)
open MLC.Mx (ModGe)

local notation "𝕋" => Tn.TT Tn.dht

variable {B δ θ : ℝ} {b N : ℕ}

/-- the shift -/
def shf (ω : ℤ → (𝕋).P) : ℤ → (𝕋).P := fun j => ω (j + 1)

/-- **The horseshoe of type `≤ b`**: the maps `F ω` on `U ω`, a modulus `ν` and a size `ρ` -/
structure Shoe (b : ℕ) (F : (ℤ → (𝕋).P) → ℂ → ℂ) (U : (ℤ → (𝕋).P) → Set ℂ) (ν ρ : ℝ) : Prop where
  hν : 0 < ν
  hρ : 0 < ρ
  /-- the maps are quadratic-like and normalized: `F ω z = F ω 0 + z² + O(z³)` -/
  ql : ∀ ω, Bd b ω → ∃ V, QL (F ω) (U ω) V
  nrm : ∀ ω, Bd b ω → Nrm (F ω)
  /-- the domain has a definite size -/
  dom : ∀ ω, Bd b ω → cthickening ρ (Kf (F ω) (U ω)) ⊆ U ω
  /-- the modulus is definite -/
  jql : ∀ ω, Bd b ω → ∃ X Y, JQL (F ω) X Y ∧ ModGe X Y ν ∧ Y ⊆ U ω ∧ Kf (F ω) X = Kf (F ω) (U ω)
  /-- the class is that of the parameter with the letters `ω 1, ω 2, …` -/
  cls : ∀ ω, Bd b ω → ∀ x : M, (𝕋).Itin x (fun j => ω (j + 1)) → Cls x (F ω) (U ω)
  /-- **the shift is the renormalization**, near the filled set -/
  shift : ∀ ω, Bd b ω → ∀ w ∈ Kf (F (shf ω)) (U (shf ω)), ∀ᶠ z in 𝓝 w, (∀ i < (𝕋).period (ω 1), (F ω)^[i] (z / ar ((𝕋).period (ω 1)) (F ω)) ∈ U ω) ∧ F (shf ω) z = ren ((𝕋).period (ω 1)) (F ω) z
  /-- **continuity**, uniformly on neighborhoods of a definite size -/
  cont : ∀ ε > 0, ∃ m : ℕ, ∀ ω ω', Bd b ω → Bd b ω' → (∀ j : ℤ, |j| ≤ m → ω' j = ω j) → ∀ z ∈ cthickening ρ (Kf (F ω) (U ω)), z ∈ U ω' ∧ ‖F ω' z - F ω z‖ ≤ ε
  /-- **injectivity**: the germ at `0` determines the whole sequence, the past letters `ω 0, ω (-1), …` too -/
  inj : ∀ ω ω', Bd b ω → Bd b ω' → F ω =ᶠ[𝓝 0] F ω' → ω = ω'
  /-- **attraction at an exponential rate**: the level `n` of a map with the letters `l` is `C rⁿ`-near `F ω` if `ω (j - n) = l j` for all `j ≥ 0`. The base `r` is the same for all maps; `C` and the first depth depend only on a bound for the modulus. -/
  rate : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ > 0, ∃ C > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g X → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁, cf g^[lp l n] ≠ 0 ∧
    ∀ ω, Bd b ω → (∀ j : ℕ, ω (j - n) = l j) → ∀ z ∈ cthickening ρ (Kf (F ω) (U ω)), (∀ i < lp l n, g^[i] (z / cf g^[lp l n]) ∈ X) ∧ ‖nm g^[lp l n] z - F ω z‖ ≤ C * r ^ n

/-- the constants exist -/
lemma exists_tc (b : ℕ) : ∃ (B δ θ : ℝ) (N : ℕ) (ρ : ℝ), Tc b B δ θ N ρ ∧ ∀ ω, Bd b ω → ∃ s y, Tow b B δ θ ω s y := by
  obtain ⟨B, δ, θ, hδ, hθ, hT⟩ := exists_tow b
  obtain ⟨N, hN⟩ := hi_of_pr b B hδ hθ
  obtain ⟨ρ, hρ, h⟩ := kf_thick (B := B) hδ hθ (2 * N + 2 + 1)
  exact ⟨B, δ, θ, N, ρ / 3, ⟨hδ, hθ, hN, by positivity, fun s hs y hc => by rw [show 2 * (ρ / 3) + ρ / 3 = ρ by ring]; exact h s hs y hc⟩, hT⟩

/-- **The horseshoe exists.** -/
theorem exists_shoe (b : ℕ) : ∃ F U ν ρ, Shoe b F U ν ρ := by
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tc b
  have hδ := K.hδ
  have hθ := K.hθ
  have hρ := K.hρ
  have : Nonempty M := ⟨Tun.q4⟩
  choose! s y T using hT
  obtain ⟨ν, hν, hJ⟩ := box_jql (B := B) hδ hθ
  have hs : ∀ ω, Bd b ω → s ω 0 ∈ Box B δ θ := fun ω hω => ((T ω hω).pr 0).b₁
  have hc : ∀ ω, Bd b ω → Cls (y ω 0) (G (s ω 0)) (src (s ω 0)) := fun ω hω => ((T ω hω).pr 0).c₁
  refine ⟨fun ω => G (s ω 0), fun ω => src (s ω 0), ν, ρ, hν, hρ, fun ω hω => ⟨_, ql_G hθ (hs ω hω)⟩, fun ω hω => nrm_G hδ (hs ω hω), fun ω hω => ?_, fun ω hω => ?_, fun ω hω x hx => ?_, fun ω hω => ?_, fun ε hε => ?_, fun ω ω' hω hω' he => tow_inj K (T ω hω) (T ω' hω') he, ?_⟩
  · exact (cthickening_mono (by linarith) _).trans ((K.th _ (hs ω hω) _ (hc ω hω)).trans fun z hz => hz 0 (Nat.zero_le _))
  · obtain ⟨X, Y, J, h1, h2, h3⟩ := hJ _ (hs ω hω) _ (hc ω hω)
    exact ⟨X, Y, J, h2, h3, h1⟩
  · have e : x = y ω 0 := (T ω hω).cls_eq 0 (by
      refine (iff_of_eq ?_).1 hx
      congr 1; funext j; congr 1; push_cast; ring)
    rw [e]; exact hc ω hω
  · exact tow_ren K (T ω hω) (T (shf ω) fun j => hω _)
  · by_contra hcon
    have hcon' : ∀ m : ℕ, ∃ ω ω', Bd b ω ∧ Bd b ω' ∧ (∀ j : ℤ, |j| ≤ m → ω' j = ω j) ∧ ∃ z ∈ cthickening ρ (Kf (G (s ω 0)) (src (s ω 0))), ¬ (z ∈ src (s ω' 0) ∧ ‖G (s ω' 0) z - G (s ω 0) z‖ ≤ ε) := fun m => by
      by_contra h
      refine hcon ⟨m, fun ω ω' h1 h2 h3 z hz => ?_⟩
      by_contra h4
      exact h ⟨ω, ω', h1, h2, h3, z, hz, h4⟩
    choose ω ω' h1 h2 h3 z hz hne using hcon'
    obtain ⟨φ, ω₀, hφ, hb₀, hω₀⟩ := seq_cpt h1
    have hω' : ∀ j, ∀ᶠ k in atTop, ω' (φ k) j = ω₀ j := fun j => by
      filter_upwards [hω₀ j, hφ.tendsto_atTop.eventually_ge_atTop j.natAbs] with k k1 k2
      rw [h3 _ _ (by rw [Int.abs_eq_natAbs]; exact_mod_cast k2), k1]
    have ev1 := tow_cv K (fun k => T _ (h1 (φ k))) (T ω₀ hb₀) hω₀ (half_pos hε)
    have ev2 := tow_cv K (fun k => T _ (h2 (φ k))) (T ω₀ hb₀) hω' (half_pos hε)
    obtain ⟨k, ⟨a1, a2, a3⟩, -, b2, b3⟩ := (ev1.and ev2).exists
    have hz' : z (φ k) ∈ cthickening (2 * ρ) (Kf (G (s ω₀ 0)) (src (s ω₀ 0))) := by
      have h1 := cthickening_thickening_subset hρ.le ρ _ (cthickening_subset_of_subset ρ a1 (hz (φ k)))
      rwa [← two_mul] at h1
    refine hne (φ k) ⟨b2 hz', ?_⟩
    have c1 := a3 _ hz'
    have c2 := b3 _ hz'
    rw [norm_sub_rev] at c1
    linarith [norm_sub_le_norm_sub_add_norm_sub (G (s (ω' (φ k)) 0) (z (φ k))) (G (s ω₀ 0) (z (φ k))) (G (s (ω (φ k)) 0) (z (φ k)))]
  · obtain ⟨r, hr0, hr1, H⟩ := tow_rate K fun ω hω => ⟨_, _, T ω hω⟩
    refine ⟨r, hr0, hr1, fun μ hμ => ?_⟩
    obtain ⟨C, hC, n₁, H⟩ := H μ hμ
    refine ⟨C, hC, n₁, fun g X Y hQ hM x l hc hl hb n hn => ?_⟩
    obtain ⟨h1, h2⟩ := H g X Y hQ hM x l hc hl hb n hn
    exact ⟨h1, fun ω hω hωl => h2 ω hω hωl _ _ (T ω hω)⟩

section
variable {F : (ℤ → (𝕋).P) → ℂ → ℂ} {U : (ℤ → (𝕋).P) → Set ℂ} {ν ρ : ℝ}

/-- `C rⁿ` is small for large `n` -/
lemma rate_small {C r ε : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hε : 0 < ε) : ∃ n₂ : ℕ, ∀ n ≥ n₂, C * r ^ n ≤ ε := by
  have h : Tendsto (fun n : ℕ => C * r ^ n) atTop (𝓝 0) := by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
  exact eventually_atTop.1 (h.eventually_le_const hε)

/-- **attraction**, with one depth for all maps with moduli at least `μ` -/
theorem Shoe.attr (H : Shoe b F U ν ρ) {μ : ℝ} (hμ : 0 < μ) {ε : ℝ} (hε : 0 < ε) : ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g X → (𝕋).Itin x l → (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁, ∃ c : ℂ, c ≠ 0 ∧
    ∀ ω, Bd b ω → (∀ j : ℕ, ω (j - n) = l j) → ∀ z ∈ cthickening ρ (Kf (F ω) (U ω)), (∀ i < lp l n, g^[i] (z / c) ∈ X) ∧ ‖c * g^[lp l n] (z / c) - F ω z‖ ≤ ε := by
  obtain ⟨r, hr0, hr1, h⟩ := H.rate
  obtain ⟨C, hC, n₁, h⟩ := h μ hμ
  obtain ⟨n₂, hn₂⟩ := rate_small (C := C) hr0 hr1 hε
  refine ⟨max n₁ n₂, fun g X Y hQ hM x l hc hl hb n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h g X Y hQ hM x l hc hl hb n ((le_max_left _ _).trans hn)
  exact ⟨_, h1, fun ω hω hωl z hz => ⟨(h2 ω hω hωl z hz).1, (h2 ω hω hωl z hz).2.trans (hn₂ n ((le_max_right _ _).trans hn))⟩⟩

/-- **Maps with the same letters** — in particular, hybrid equivalent maps — **have renormalizations that converge to each other at an exponential rate**, with a base that depends on the type alone. The domains are neighborhoods of a definite size of the filled sets of the maps of the horseshoe. -/
theorem Shoe.close (H : Shoe b F U ν ρ) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ > 0, ∃ C > 0, ∃ n₁ : ℕ, ∀ (g g' : ℂ → ℂ) (X Y X' Y' : Set ℂ), QL g X Y → ModGe X Y μ → QL g' X' Y' → ModGe X' Y' μ → ∀ (x : M) (l : ℕ → (𝕋).P), Cls x g X → Cls x g' X' → (𝕋).Itin x l →
    (∀ k, (𝕋).period (l k) ≤ b) → ∀ n ≥ n₁, cf g^[lp l n] ≠ 0 ∧ cf g'^[lp l n] ≠ 0 ∧ ∃ ω, Bd b ω ∧ ∀ z ∈ cthickening ρ (Kf (F ω) (U ω)), (∀ i < lp l n, g^[i] (z / cf g^[lp l n]) ∈ X ∧ g'^[i] (z / cf g'^[lp l n]) ∈ X') ∧ ‖nm g^[lp l n] z - nm g'^[lp l n] z‖ ≤ C * r ^ n := by
  obtain ⟨r, hr0, hr1, h⟩ := H.rate
  refine ⟨r, hr0, hr1, fun μ hμ => ?_⟩
  obtain ⟨C, hC, n₁, h⟩ := h μ hμ
  refine ⟨2 * C, by positivity, n₁, fun g g' X Y X' Y' hQ hM hQ' hM' x l hc hc' hl hb n hn => ?_⟩
  obtain ⟨c0, h1⟩ := h g X Y hQ hM x l hc hl hb n hn
  obtain ⟨c0', h1'⟩ := h g' X' Y' hQ' hM' x l hc' hl hb n hn
  have hω : Bd b fun j : ℤ => l (j + n).toNat := fun j => hb _
  have hωl : ∀ j : ℕ, (fun j : ℤ => l (j + n).toNat) (j - n) = l j := fun j => by simp
  refine ⟨c0, c0', _, hω, fun z hz => ?_⟩
  obtain ⟨a1, a2⟩ := h1 _ hω hωl z hz
  obtain ⟨b1, b2⟩ := h1' _ hω hωl z hz
  refine ⟨fun i hi => ⟨a1 i hi, b1 i hi⟩, ?_⟩
  rw [norm_sub_rev] at b2
  linarith [norm_sub_le_norm_sub_add_norm_sub (nm g^[lp l n] z) (F (fun j : ℤ => l (j + n).toNat) z) (nm g'^[lp l n] z)]

/-- the critical point is in the filled set -/
lemma Shoe.zero (H : Shoe b F U ν ρ) {ω : ℤ → (𝕋).P} (hω : Bd b ω) : 0 ∈ Kf (F ω) (U ω) := by
  obtain ⟨x, hx, -⟩ := Mx.exists_feig (fun j : ℕ => ω (j + 1)) fun j => hω _
  exact (H.cls ω hω x hx).1

/-- **Renormalization is injective on the horseshoe**: if the renormalizations of `F ω` and `F ω'` have the same germ at `0`, the maps are equal. -/
theorem Shoe.ren_inj (H : Shoe b F U ν ρ) {ω ω' : ℤ → (𝕋).P} (hω : Bd b ω) (hω' : Bd b ω') (h : F (shf ω) =ᶠ[𝓝 0] F (shf ω')) : ω = ω' := by
  have h1 := H.inj (shf ω) (shf ω') (fun j => hω _) (fun j => hω' _) h
  funext j
  have := congrFun h1 (j - 1)
  simpa [shf] using this

/-- **The inverse is continuous**, uniformly: the letters `ω j` with `|j| ≤ m` are determined by the values of `F ω` on a fixed disk up to an error `ε`. So with `cont` and `inj`, `ω ↦ F ω` is a homeomorphism of the two-sided shift onto the horseshoe. -/
theorem Shoe.embed (H : Shoe b F U ν ρ) (m : ℕ) : ∃ ε > 0, ∀ ω ω', Bd b ω → Bd b ω' → (∀ z ∈ ball (0 : ℂ) ρ, ‖F ω' z - F ω z‖ ≤ ε) → ∀ j : ℤ, |j| ≤ m → ω' j = ω j := by
  by_contra! hcon
  choose ω ω' h1 h2 h3 j hj hne using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨φ, ω₀, hφ, b₀, l₀⟩ := seq_cpt h1
  obtain ⟨ψ, ω₁, hψ, b₁, l₁⟩ := seq_cpt fun k => h2 (φ k)
  have ht := hψ.tendsto_atTop
  have hsub : ∀ {η : ℤ → (𝕋).P}, Bd b η → ball (0 : ℂ) ρ ⊆ cthickening ρ (Kf (F η) (U η)) := fun hη => (ball_subset_thickening (H.zero hη) ρ).trans (thickening_subset_cthickening _ _)
  -- finitely many letters agree in the end
  have hev : ∀ {η : ℕ → ℤ → (𝕋).P} {η₀ : ℤ → (𝕋).P}, (∀ j, ∀ᶠ k in atTop, η k j = η₀ j) → ∀ n : ℕ, ∀ᶠ k in atTop, ∀ j : ℤ, |j| ≤ n → η k j = η₀ j := fun h n => by
    filter_upwards [(Finset.eventually_all (Finset.Icc (-(n : ℤ)) n)).2 fun j _ => h j] with k hk j hj
    exact hk j (Finset.mem_Icc.2 (abs_le.1 hj))
  have l₀' : ∀ j, ∀ᶠ k in atTop, ω (φ (ψ k)) j = ω₀ j := fun j => ht.eventually (l₀ j)
  have he : ω₀ = ω₁ := H.inj _ _ b₀ b₁ (by
    filter_upwards [ball_mem_nhds (0 : ℂ) H.hρ] with z hz
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := H.cont (ε / 3) (by positivity)
    have hs : Tendsto (fun k => 1 / ((φ (ψ k) : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.tendsto_atTop.comp ht)
    obtain ⟨k, k1, k2, k3⟩ := ((hev l₀' n).and ((hev l₁ n).and (hs.eventually_lt_const (show 0 < ε / 3 by positivity)))).exists
    have c1 := (hn _ _ b₀ (h1 _) k1 z (hsub b₀ hz)).2
    have c2 := (hn _ _ b₁ (h2 _) k2 z (hsub b₁ hz)).2
    have c3 := (h3 (φ (ψ k)) z hz).trans k3.le
    have e : F ω₀ z - F ω₁ z = (F (ω' (φ (ψ k))) z - F ω₁ z) - (F (ω' (φ (ψ k))) z - F (ω (φ (ψ k))) z) - (F (ω (φ (ψ k))) z - F ω₀ z) := by ring
    rw [e]
    linarith [norm_sub_le (F (ω' (φ (ψ k))) z - F ω₁ z - (F (ω' (φ (ψ k))) z - F (ω (φ (ψ k))) z)) (F (ω (φ (ψ k))) z - F ω₀ z), norm_sub_le (F (ω' (φ (ψ k))) z - F ω₁ z) (F (ω' (φ (ψ k))) z - F (ω (φ (ψ k))) z)])
  obtain ⟨k, k1, k2⟩ := ((hev l₀' m).and (hev l₁ m)).exists
  exact hne _ (by rw [k1 _ (hj _), k2 _ (hj _), he])

end

/-! ## Fixed points -/

/-- `g` on `U` is its own renormalization of period `q`, near the filled set -/
def Fix (q : ℕ) (g : ℂ → ℂ) (U : Set ℂ) : Prop := ∀ w ∈ Kf g U, ∀ᶠ z in 𝓝 w, (∀ i < q, g^[i] (z / ar q g) ∈ U) ∧ g z = ren q g z

/-- iterates of two maps that agree near an invariant set -/
lemma iter_near {g R : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) (h : ∀ w ∈ Kf g U, R =ᶠ[𝓝 w] g) (j : ℕ) : ∀ w ∈ Kf g U, R^[j] =ᶠ[𝓝 w] g^[j] := by
  induction j with
  | zero => exact fun w _ => EventuallyEq.rfl
  | succ j ih =>
    intro w hw
    have hc := (deriv_iter_on hU hg j fun k _ => hw k).continuousAt
    filter_upwards [ih w hw, hc.eventually (h _ (kf_iter hw j))] with z z1 z2
    rw [iterate_succ_apply', iterate_succ_apply', z1, z2]

/-- the filled set of a fixed point is mapped into itself by the scaling -/
lemma Fix.nest {q : ℕ} {g : ℂ → ℂ} {U : Set ℂ} (h : Fix q g U) (hq : 0 < q) (ha : ar q g ≠ 0) {w : ℂ} (hw : w ∈ Kf g U) : w / ar q g ∈ Kf g U := by
  have h1 : ∀ v ∈ Kf g U, g^[q] (v / ar q g) = g v / ar q g := fun v hv => by
    have := (h v hv).self_of_nhds.2
    rw [ren, sc, inv_inv, ← div_eq_inv_mul] at this
    rw [this, mul_div_cancel_left₀ _ ha]
  have h2 : ∀ k, g^[q * k] (w / ar q g) = g^[k] w / ar q g := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, ih, h1 _ (kf_iter hw k), iterate_succ_apply']
  intro n
  rw [← Nat.mod_add_div n q, iterate_add_apply, h2]
  exact (h _ (kf_iter hw _)).self_of_nhds.1 _ (Nat.mod_lt _ hq)

/-- the periods of the levels for one repeated letter -/
lemma lp_const (i : (𝕋).P) (n : ℕ) : lp (fun _ => i) n = (𝕋).period i ^ (n + 1) := by
  induction n with
  | zero => rw [lp_nil, zero_add, pow_one]
  | succ n ih => rw [lp_succ, ih, ← pow_succ]

/-- **For each letter `i` the renormalization has a fixed point**, a normalized quadratic-like map in the class with the letters `i, i, …`, and **every other one has the same germ at `0`.** The renormalizations of every map with these letters converge to it at an exponential rate, with one base for all moduli. For period doubling this is the solution of the Feigenbaum-Cvitanović equation. -/
theorem exists_ren_fixed (i : (𝕋).P) : ∃ (F : ℂ → ℂ) (U V : Set ℂ), QL F U V ∧ Nrm F ∧ (∀ x : M, (𝕋).Itin x (fun _ => i) → Cls x F U) ∧ Fix ((𝕋).period i) F U ∧
    (∃ ρ > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ μ > 0, ∃ C > 0, ∃ n₁ : ℕ, ∀ (g : ℂ → ℂ) (X Y : Set ℂ), QL g X Y → ModGe X Y μ → ∀ x : M, (𝕋).Itin x (fun _ => i) → Cls x g X → ∀ n ≥ n₁, cf g^[(𝕋).period i ^ (n + 1)] ≠ 0 ∧
      ∀ z ∈ cthickening ρ (Kf F U), (∀ j < (𝕋).period i ^ (n + 1), g^[j] (z / cf g^[(𝕋).period i ^ (n + 1)]) ∈ X) ∧ ‖nm g^[(𝕋).period i ^ (n + 1)] z - F z‖ ≤ C * r ^ n) ∧
    ∀ (g : ℂ → ℂ) (X Y : Set ℂ) (μ : ℝ), 0 < μ → QL g X Y → ModGe X Y μ → Nrm g → ∀ x : M, (𝕋).Itin x (fun _ => i) → Cls x g X → Fix ((𝕋).period i) g X → g =ᶠ[𝓝 0] F := by
  set b := (𝕋).period i with hbd
  obtain ⟨B, δ, θ, N, ρ, K, hT⟩ := exists_tc b
  have hω : Bd b fun _ : ℤ => i := fun _ => le_rfl
  obtain ⟨s, y, T⟩ := hT _ hω
  have hδ := K.hδ
  have hθ := K.hθ
  have hs := (T.pr 0).b₁
  have hc := (T.pr 0).c₁
  refine ⟨G (s 0), src (s 0), tgt (s 0), ql_G hθ hs, nrm_G hδ hs, fun x hx => ?_, tow_ren K T T, ⟨ρ, K.hρ, ?_⟩, fun g X Y μ hμ hQ ⟨m, hm, hm'⟩ hN x hx hcx hF => ?_⟩
  · rw [T.cls_eq 0 hx]; exact hc
  · obtain ⟨r, hr0, hr1, H⟩ := tow_rate K hT
    refine ⟨r, hr0, hr1, fun μ hμ => ?_⟩
    obtain ⟨C, hC, n₁, H⟩ := H μ hμ
    refine ⟨C, hC, n₁, fun g X Y hQ hM x hx hcx n hn => ?_⟩
    obtain ⟨h1, h2⟩ := H g X Y hQ hM x _ hcx hx (fun _ => le_rfl) n hn
    rw [lp_const] at h1 h2
    exact ⟨h1, h2 _ hω (fun _ => rfl) _ _ T⟩
  obtain ⟨B₁, δ₁, θ₁, hδ₁, hθ₁, hbox⟩ := box_of hμ
  obtain ⟨t, ht, t1, -, t3, t4⟩ := hbox _ _ _ m hQ hN hm' hm hcx.1
  have hto := isOpen_unif (unif_src ht)
  have hct : Cls x (G t) (src t) := hcx.transfer t4 hto (by rw [← t4]; exact Kf_subset) t3.symm
  have h0 := hct.1
  have hq : 1 ≤ b := one_le_two.trans ((𝕋).two_le_period i)
  have hd := G_diff ht
  set l : ℕ → (𝕋).P := fun _ => i
  -- the scaling factors do not vanish
  have hA : ∀ n, ar (lp l n) (G t) ≠ 0 := fun n => by
    rw [ar_prod ht h0]
    exact arG_ne hθ₁ ht hct (by have : lp l n ∈ renPeriods (x : ℂ) := by rw [Ck.periods_eq hx]; exact ⟨n, rfl⟩
                                exact this)
  have hl0 : lp l 0 = b := by simp [lp, TuningData.lvlPeriod, l, hbd]
  have hAb : ar b (G t) ≠ 0 := by rw [← hl0]; exact hA 0
  have hAg : ar b g = ar b (G t) := by rw [ar_eq ht h0 t3, ar_prod ht h0]
  -- `G t` is a fixed point
  have hnear : ∀ w ∈ Kf (G t) (src t), g =ᶠ[𝓝 w] G t := fun w hw => by filter_upwards [hto.mem_nhds (hw 0)] with z hz using (t3 hz).symm
  have hdiv : ∀ w : ℂ, Tendsto (fun z => z / ar b (G t)) (𝓝 w) (𝓝 (w / ar b (G t))) := fun w => (continuous_id.div_const _).tendsto w
  have hnst : ∀ w ∈ Kf (G t) (src t), w / ar b (G t) ∈ Kf (G t) (src t) := fun w hw => by
    rw [t4, ← hAg]; exact hF.nest hq (by rw [hAg]; exact hAb) (by rwa [← t4])
  have hfix : ∀ w ∈ Kf (G t) (src t), ren b (G t) =ᶠ[𝓝 w] G t := fun w hw => by
    filter_upwards [hF w (by rwa [← t4]), hnear w hw, (hdiv w).eventually (iter_near hto hd hnear b _ (hnst w hw))] with z z1 z2 z3
    rw [← z2, z1.2]; simp only [ren, sc, inv_inv, hAg, ← div_eq_inv_mul]; rw [z3]
  have hall : ∀ n, ∀ w ∈ Kf (G t) (src t), ren (lp l n) (G t) =ᶠ[𝓝 w] G t := fun n => by
    induction n with
    | zero => rw [hl0]; exact hfix
    | succ n ih =>
      intro w hw
      have e1 : ar b (ren (lp l n) (G t)) = ar b (G t) := by
        rw [ar, ar, (ih 0 h0).self_of_nhds]
        exact (iter_near hto hd ih (b - 1) _ (kf_iter h0 1)).deriv_eq
      have e2 : ren (lp l (n + 1)) (G t) = ren b (ren (lp l n) (G t)) := by rw [lp_succ]; exact ren_mul ht h0 (lp_pos _ _) hq (hA n)
      rw [e2]
      filter_upwards [hfix w hw, (hdiv w).eventually (iter_near hto hd ih b _ (hnst w hw))] with z z1 z2
      rw [← z1]; simp only [ren, sc, inv_inv] at z2 e1 ⊢; rw [e1, ← div_eq_inv_mul, z2]
  -- on a disk the iterates do not depend on `n`, and converge
  have hBall : ball (0 : ℂ) ρ ⊆ cthickening ρ (Kf (G (s 0)) (src (s 0))) := (ball_subset_thickening hc.1 ρ).trans (thickening_subset_cthickening _ _)
  have hR : ∀ ε > 0, ∃ n₁ : ℕ, ∀ n ≥ n₁, DifferentiableOn ℂ (ren (lp l n) (G t)) (ball 0 ρ) ∧ ∀ z ∈ ball (0 : ℂ) ρ, ‖ren (lp l n) (G t) z - G (s 0) z‖ ≤ ε := fun ε hε => by
    obtain ⟨n₁, h1⟩ := tow_attr K hT hδ₁ hθ₁ hε (B := B₁)
    refine ⟨n₁, fun n hn => ?_⟩
    have h2 := ((h1 t ht x l hct hx (fun _ => le_rfl) n hn).2 _ hω (fun _ => rfl) _ _ T).2
    refine ⟨fun z hz => ?_, fun z hz => (h2 z (hBall hz)).2⟩
    have h3 := (deriv_iter_on hto hd (lp l n) fun k hk => (h2 z (hBall hz)).1 k hk).differentiableAt
    exact ((h3.comp z (f := fun z => (ar (lp l n) (G t))⁻¹ * z) (by fun_prop)).const_mul (ar (lp l n) (G t))⁻¹⁻¹).differentiableWithinAt
  obtain ⟨n₁, hn₁⟩ := hR 1 one_pos
  have hsame : ∀ n ≥ n₁, EqOn (ren (lp l n) (G t)) (ren (lp l n₁) (G t)) (ball 0 ρ) := fun n hn =>
    ((hn₁ n hn).1.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq ((hn₁ n₁ le_rfl).1.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) ρ).isPreconnected (mem_ball_self K.hρ) ((hall n 0 h0).trans (hall n₁ 0 h0).symm)
  have hlim : EqOn (ren (lp l n₁) (G t)) (G (s 0)) (ball 0 ρ) := fun z hz => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨n₂, h2⟩ := hR ε hε
    rw [zero_add, ← hsame _ (le_max_left n₁ n₂) hz]
    exact (h2 _ (le_max_right _ _)).2 z hz
  filter_upwards [hnear 0 h0, hall n₁ 0 h0, ball_mem_nhds (0 : ℂ) K.hρ] with z z1 z2 z3
  rw [z1, ← z2, hlim z3]

end MLC.Ar

module

public import MLC.DyB
public import MLC.ArC

@[expose] public section

/-! # Period tripling, and `q`-tupling

* `exists_sat`: for each primitive root of unity `ω` of order `q ≥ 2` there is a satellite letter of period `q` whose copy is attached to the main cardioid at the parameter with the multiplier `ω`;
* `sat_charts`: the multiplier charts of the components of the satellite words, for the constructed tuning data;
* **`tupling`: the scaling laws of the cascade of successive `q`-tuplings with the multiplier `ω`**, in the parameter plane and in the dynamical plane, with definitions of Mathlib only. For `q = 2` this is the period doubling cascade; for `q = 3` the limits are those of Golberg, Khanin and Sinai (`tripling`). -/

open Set Filter Topology Metric Complex Function
open scoped Real

noncomputable section
namespace MLC.Ar
open MLC.Wr MLC.Bd MLC.Fib MLC.StarRot MLC.Annul MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize MLC.Lit
open MLC.HC MLC.ParamFacts MLC.FinOrb
open MLC.Tn (Sys TT KK Max)
open MLC.Tun (Po)
open MLC.Lg (Idx)

local notation "𝕋" => Tn.TT Tn.dht

/-- the multiplier charts of the components of the satellite words -/
theorem sat_charts : ∃ (κ : ℝ) (rot : (𝕋).P → ℝ) (ψ : List (𝕋).P → ℂ → ℂ), 0 < κ ∧ ψ [] = Chart.cardioid ∧ (∀ w, (∀ i ∈ w, (𝕋).satellite i) → WordChart 𝕋 κ w (ψ w) ∧ ψ w 0 = (𝕋).center w) ∧
    ∀ w i, (∀ j ∈ w, (𝕋).satellite j) → (𝕋).satellite i → (𝕋).root (w ++ [i]) = ψ w (Chart.e (rot i)) ∧ ψ (w ++ [i]) 1 = (𝕋).root (w ++ [i]) := by
  have G := Tn.good_of Tn.dht TnI.tuneRay
  have E : BaseFacts := Fbr.base
  have hPar := PlaneRest.parabolicFact E.flower
  have hRL := RayL.raysLand E.flower
  have hN := MilS.mil00bL Qch.charts MilS.mil00bS
  have N' : ParamFacts.Mil00bOrbit Btt.Phi Btt.Rb := MilS.itf.mil_orbit
  have N := hN.full E Btt.extMap N'
  have hF : PortraitFacts := portraitFacts hPar E.sat.unif' E.sat.gaussBonnet N N' Btt.rays Btt.boe Btt.hRY
  have := quarterI Tn.dht
  have F := sizeF Tn.dht
  have hSL := ParamFacts.satLink E.sat Gehr.hybHol Btt.rays G.sat F
  obtain ⟨r₁, hr₁, hRE⟩ := exists_rootExt E.riemann E.sat
  obtain ⟨κ, hκ, εF, -, -, HX⟩ := exists_satComps E.sat.unif E.sat.unif' E.sat.gaussBonnet E.sat.schottky E.sat.leauFatou E.sat.charts hF hr₁ hRE
  obtain ⟨ψ, h0, hW, hR⟩ := HX hSL
  refine ⟨κ, Tn.RR 𝕋, ψ, hκ.1, h0, fun w hw => ⟨hW w hw, center_eq F (hW w hw)⟩, fun w i hw hi => ?_⟩
  obtain ⟨h1, X, hX⟩ := hR w i hw hi
  refine ⟨h1, ?_⟩
  have h2 := X.core.root
  rw [hX.ψ, hX.ψp, hX.ξ, ← h1] at h2
  exact h2

/-- **the satellite with a given multiplier at its root** -/
theorem exists_sat {q : ℕ} (hq : 2 ≤ q) {ω : ℂ} (hω : IsPrimitiveRoot ω q) : ∃ i : (𝕋).P, (𝕋).satellite i ∧ (𝕋).period i = q ∧ (𝕋).root [i] = Chart.cardioid ω := by
  have Sy := Tn.sys Tn.dht
  obtain ⟨a, ha, hc, rfl⟩ := (Complex.isPrimitiveRoot_iff ω q (by omega)).1 hω
  have he : exp (2 * π * I * (a / q)) = Chart.e ((a : ℝ) / q) := by rw [Chart.e]; push_cast; rfl
  rw [he]
  have D : SatPar (Chart.cardioid (Chart.e ((a : ℝ) / q))) 1 q (Chart.e ((a : ℝ) / q) / 2) a := ⟨cardioid_cycle _, hc, ha, hq⟩
  obtain ⟨t, t', C⟩ := MilS.itf.mil_arc D
  have P := MilS.itf.portrait D.cyc (MilS.satPar_prim D) (by have := hq; omega) C
  rw [one_mul] at P
  have hm : Max q t t' (Chart.cardioid (Chart.e ((a : ℝ) / q))) := fun m s s' u P₂ h => by
    have h1 := h ⟨P.root_mem, Or.inl rfl⟩
    by_cases hr : Chart.cardioid (Chart.e ((a : ℝ) / q)) = u
    · subst hr; exact (Tn.root_same P P₂).1.symm
    · have h2 := Fbr.ren_repels (Tn.renorm_off P₂ h1 hr) one_pos P₂.two_le D.cyc.fix
      rw [D.cyc.mult, Chart.norm_e] at h2; exact absurd h2 (lt_irrefl _)
  obtain ⟨i, h1, rfl, rfl, h4⟩ := Sy.all _ _ _ _ P hm
  exact ⟨i, (Sy.sat i).2 (by_contra fun h => Tn.prim_root P h (PrimCopy.cardioid_closure (by rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, Chart.norm_e]))), h1, h4⟩

/-- the powers of one letter -/
lemma comp_rep (i : (𝕋).P) (k : ℕ) : (𝕋).comp (List.replicate k i) = ((𝕋).comp [i])^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, show i :: List.replicate k i = [i] ++ List.replicate k i from rfl, (𝕋).comp_append, ih, iterate_succ']

lemma per_rep (i : (𝕋).P) (k : ℕ) : (𝕋).wordPeriod (List.replicate k i) = (𝕋).period i ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, show (𝕋).wordPeriod (i :: List.replicate k i) = (𝕋).period i * (𝕋).wordPeriod (List.replicate k i) from rfl, ih, pow_succ']

/-- **The cascade of `q`-tuplings.** Let `ω` be a primitive root of unity of order `q ≥ 2`. There are hyperbolic components of the Mandelbrot set, given by their multiplier charts `ψ k`: `ψ 0` is the chart of the main cardioid; for `|μ| ≤ 1`, `μ ≠ 1`, the polynomial `z ^ 2 + ψ k μ` has a cycle of the exact period `q ^ k` with the multiplier `μ`; and
the component `k + 1` is attached to the component `k` at the point with the multiplier `ω`. Let `ψ k 0` be the centers, where `0` has the period `q ^ k`. **The centers, and the points of attachment, converge to one parameter `c'`, and the ratios of the successive differences converge to one number `δ`, `|δ| > 1`.** Under `P z = z ^ 2 + c'` **the ratios `P^(q ^ n)(0) / P^(q ^ (n + 1))(0)` converge to a number `α`, `|α| > 1`.** -/
theorem tupling {q : ℕ} (hq : 2 ≤ q) {ω : ℂ} (hω : IsPrimitiveRoot ω q) : ∃ (ψ : ℕ → ℂ → ℂ) (c' δ α : ℂ),
    (∀ μ, ψ 0 μ = μ / 2 - μ ^ 2 / 4) ∧ (∀ k, DifferentiableOn ℂ (ψ k) (ball 0 1) ∧ InjOn (ψ k) (ball 0 1) ∧ ContinuousOn (ψ k) (closedBall 0 1)) ∧
    (∀ k μ, ‖μ‖ ≤ 1 → μ ≠ 1 → ∃ z, minimalPeriod (fun w : ℂ => w ^ 2 + ψ k μ) z = q ^ k ∧ deriv (fun w : ℂ => w ^ 2 + ψ k μ)^[q ^ k] z = μ) ∧
    (∀ k, ψ (k + 1) 1 = ψ k ω) ∧ (∀ k, minimalPeriod (fun w : ℂ => w ^ 2 + ψ k 0) 0 = q ^ k) ∧
    1 < ‖δ‖ ∧ (∀ μ ∈ ({0, 1} : Set ℂ), Tendsto (fun k => ψ k μ) atTop (𝓝 c') ∧ Tendsto (fun k => (ψ k μ - ψ (k + 1) μ) / (ψ (k + 1) μ - ψ (k + 2) μ)) atTop (𝓝 δ)) ∧
    1 < ‖α‖ ∧ Tendsto (fun n => (fun w : ℂ => w ^ 2 + c')^[q ^ n] 0 / (fun w : ℂ => w ^ 2 + c')^[q ^ (n + 1)] 0) atTop (𝓝 α) := by
  obtain ⟨i, hs, hp, hr⟩ := exists_sat hq hω
  obtain ⟨κ, rot, ψ, hκ, h0, hW, hR⟩ := sat_charts
  have hv := List.cons_ne_nil i []
  obtain ⟨x, hx, -⟩ := exists_fix hv
  obtain ⟨δ, hδ, hl⟩ := exists_feigenbaum hv
  obtain ⟨F, U, α, r, H, hα, hr0, hr1, D⟩ := exists_dyn_orb hv hx
  have hw : (𝕋).wordPeriod [i] = q := by rw [show (𝕋).wordPeriod [i] = (𝕋).period i * 1 from rfl, hp, mul_one]
  rw [hw] at H D
  have hsw : ∀ k, ∀ j ∈ List.replicate k i, (𝕋).satellite j := fun k j hj => List.eq_of_mem_replicate hj ▸ hs
  have hsn : ∀ k, List.replicate k i ++ [i] = List.replicate (k + 1) i := fun k => List.replicate_succ'.symm
  -- the multiplier at the root
  have he : Chart.e (rot i) = ω := by
    refine cardioid_inj (Chart.norm_e _).le (hω.norm'_eq_one (by omega)).le ?_
    have h1 := (hR [] i (by simp) hs).1
    rw [h0, List.nil_append, hr] at h1
    exact h1.symm
  have hper : ∀ k, (𝕋).wordPeriod (List.replicate k i) = q ^ k := fun k => by rw [per_rep, hp]
  -- the centers and the roots
  set z₀ : M := ⟨0, zero_mem_M⟩ with hz₀
  have c0 : ∀ k, ψ (List.replicate k i) 0 = (((𝕋).comp [i])^[k] z₀ : M) := fun k => by rw [(hW _ (hsw k)).2, TuningData.center, comp_rep]
  have c1 : ∀ k, ψ (List.replicate k i) 1 = (((𝕋).comp [i])^[k] Tun.q4 : M) := fun k => by
    cases k with
    | zero => rw [List.replicate_zero, h0, Chart.cardioid, iterate_zero_apply]; norm_num [Tun.q4]
    | succ k => rw [← hsn, (hR _ i (hsw k) hs).2, hsn, TuningData.root, comp_rep]; rfl
  have hcyc : ∀ k μ, ‖μ‖ ≤ 1 → μ ≠ 1 → ∃ z, IsCycle (ψ (List.replicate k i) μ) (q ^ k) z μ := fun k μ h1 h2 => by
    obtain ⟨w, -, h3⟩ := (hW _ (hsw k)).1.comp.continues hκ (by linarith) h2
    rw [← hper]; exact ⟨w μ, h3.self_of_nhds⟩
  have hfix : ∀ y : M, (y : ℂ) ∉ ({(x : ℂ)} : Set ℂ) → (𝕋).comp [i] y ≠ y := fun y hy h => hy (by
    obtain ⟨-, -, hu⟩ := (exists_fix hv).choose_spec
    rw [mem_singleton_iff, hu y h, hu x hx])
  have hxF : (x : ℂ) ∈ frontier M := itin_frontier (itin_fix hv hx)
  have hxne : ∀ n, 0 < n → (f (x : ℂ))^[n] 0 ≠ 0 := fun n hn => itin_orb (itin_fix hv hx) hn
  have key : ∀ y : M, y ∈ Idx → (y : ℂ) ≠ x → Tendsto (fun k => (((𝕋).comp [i])^[k] y : ℂ)) atTop (𝓝 (x : ℂ)) ∧
      Tendsto (fun k => (((𝕋).comp [i])^[k] y - ((𝕋).comp [i])^[k + 1] y : ℂ) / (((𝕋).comp [i])^[k + 1] y - ((𝕋).comp [i])^[k + 2] y)) atTop (𝓝 δ) := fun y hy h =>
    ⟨(continuous_subtype_val.tendsto x).comp (iter_lim hv hx y), hl y hy (hfix y h)⟩
  have hz : (z₀ : ℂ) ≠ x := fun h => hxne 1 one_pos (by rw [← h]; simp [f, hz₀])
  have hq4 : (Tun.q4 : ℂ) ≠ x := fun h => by
    have h1 : (𝕋).comp [i] Tun.q4 = Tun.q4 := by rw [show Tun.q4 = x from Subtype.ext h, hx]
    have h2 : Chart.cardioid ω = Chart.cardioid 1 := by
      rw [← hr, show (𝕋).root [i] = (((𝕋).comp [i] Tun.q4 : M) : ℂ) from rfl, h1, Chart.cardioid]; norm_num [Tun.q4]
    exact hω.ne_one (by omega) (cardioid_inj (hω.norm'_eq_one (by omega)).le (by simp) h2)
  have k0 := key z₀ (.inr ⟨1, one_pos, by simp [f, hz₀]⟩) hz
  have k1 := key Tun.q4 (.inl ⟨subset_closure Tun.q4.2, TnE.quart⟩) hq4
  refine ⟨fun k => ψ (List.replicate k i), x, δ, α, fun μ => by simp only [List.replicate_zero, h0, Chart.cardioid], fun k => ?_, fun k μ h1 h2 => (hcyc k μ h1 h2).imp fun z C => ⟨C.per, C.mult⟩, fun k => ?_, fun k => ?_, hδ, ?_, hα, ?_⟩
  · have h1 := (hW _ (hsw k)).1.comp.chart
    have h2 := h1.diff
    exact ⟨h2.mono (ball_subset_ball (by linarith)), h1.inj, h2.continuousOn.mono (closedBall_subset_ball (by linarith))⟩
  · change ψ (List.replicate (k + 1) i) 1 = ψ (List.replicate k i) ω
    rw [← hsn, (hR _ i (hsw k) hs).2, (hR _ i (hsw k) hs).1, he]
  · obtain ⟨z, C⟩ := hcyc k 0 (by simp) zero_ne_one
    obtain ⟨n, -, hn⟩ := Finset.mem_image.1 (C.mult_eq_zero.1 rfl)
    have h1 : z ∈ periodicPts (f (ψ (List.replicate k i) 0)) := minimalPeriod_pos_iff_mem_periodicPts.1 (by rw [C.per]; exact C.pos)
    have h2 := minimalPeriod_apply_iterate h1 n
    rw [hn, C.per] at h2
    exact h2
  · rintro μ (rfl | rfl)
    · simp only [c0]; exact k0
    · simp only [c1]; exact k1
  · have hF0 : F 0 ≠ 0 := H.crit (itin_fix hv hx) one_pos
    obtain ⟨-, -, -, h1⟩ := D (f x) (ball 0 8) (ball x 64) [] (f_ql (norm_two x.2)) (f_cls x.2 (Lg.fj_conn x.2))
    have h2 := tend_of_rate hr0 hr1 (h1 1)
    simp only [show (𝕋).wordPeriod [] = 1 from rfl, one_mul, mul_one, iterate_one, mul_div_assoc, div_self hF0] at h2
    exact h2

/-- **Period tripling** (Golberg, Khanin, Sinai): the case `q = 3`, `ω = exp (2 π i / 3)`: parameters `c k` with the critical point of the exact period `3 ^ k` and parameters `r k` with a cycle of the exact period `3 ^ k` and the multiplier `ω`, with one limit `c'`. The ratios of the differences converge to one complex number `δ`, `|δ| > 1`, for both sequences, and the ratios of the critical orbit at the limit converge to a complex number `α`, `|α| > 1`. This statement does not say how the parameters lie to each other; `tupling` does: they are the centers of successive components and the points of attachment. -/
theorem tripling : ∃ (c r : ℕ → ℂ) (c' δ α : ℂ), c 0 = 0 ∧ (∀ k, minimalPeriod (fun w : ℂ => w ^ 2 + c k) 0 = 3 ^ k) ∧
    (∀ k, ∃ z, minimalPeriod (fun w : ℂ => w ^ 2 + r k) z = 3 ^ k ∧ deriv (fun w : ℂ => w ^ 2 + r k)^[3 ^ k] z = exp (2 * π * I / 3)) ∧
    Tendsto c atTop (𝓝 c') ∧ Tendsto r atTop (𝓝 c') ∧ 1 < ‖δ‖ ∧ Tendsto (fun k => (c k - c (k + 1)) / (c (k + 1) - c (k + 2))) atTop (𝓝 δ) ∧ Tendsto (fun k => (r k - r (k + 1)) / (r (k + 1) - r (k + 2))) atTop (𝓝 δ) ∧
    1 < ‖α‖ ∧ Tendsto (fun n => (fun w : ℂ => w ^ 2 + c')^[3 ^ n] 0 / (fun w : ℂ => w ^ 2 + c')^[3 ^ (n + 1)] 0) atTop (𝓝 α) := by
  have hω : IsPrimitiveRoot (exp (2 * π * I / (3 : ℕ))) 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  obtain ⟨ψ, c', δ, α, h0, -, h2, h3, h4, h5, h6, h7, h8⟩ := tupling (by norm_num) hω
  obtain ⟨a1, a2⟩ := h6 0 (by simp)
  obtain ⟨b1, b2⟩ := h6 1 (by simp)
  have b1' := b1.comp (tendsto_add_atTop_nat 1)
  have b2' := b2.comp (tendsto_add_atTop_nat 1)
  refine ⟨fun k => ψ k 0, fun k => ψ (k + 1) 1, c', δ, α, by simp [h0], h4, fun k => ?_, a1, b1', h5, a2, b2', h7, h8⟩
  obtain ⟨z, z1, z2⟩ := h2 k _ (hω.norm'_eq_one (by norm_num)).le (hω.ne_one (by norm_num))
  simp only [h3]
  exact ⟨z, z1, by simpa using z2⟩

end MLC.Ar

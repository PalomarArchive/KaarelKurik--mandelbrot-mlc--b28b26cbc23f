module

public import MLC.UcG
public import MLC.DyC

@[expose] public section

/-! # There are primitive letters of every odd prime period

`exists_prim_letter`: for an odd prime `p` there is a primitive letter of period `p`. So the sequences of `PShoe` exist, and their periods are not bounded.

A real center of period `p` is in some letter of period `p`. If the letter were satellite, then its root would be `cardioid ζ` with a primitive root of unity `ζ` of order `p`. The set of the parameters in copies of period `p` is invariant under the conjugation, so the copy of the letter, which has a real point, contains the conjugate root `cardioid ζ⁻¹` too. That is the root of another satellite letter, and copies of different letters are disjoint. -/

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.Tun MLC.Ar

local notation "𝕋" => Tn.TT Tn.dht
local notation "σ" => starRingEnd ℂ

/-- a real center of odd period `≥ 3` -/
lemma real_center {p : ℕ} (hp : Odd p) (h3 : 3 ≤ p) : ∃ t ∈ Ioo (-2 : ℝ) (-1), Rz p t = 0 := by
  have e2 : ∀ n, Rz (n + 2) (-2) = 2 := fun n => by
    induction n with
    | zero => norm_num [rz_succ, Rz]
    | succ n ih => rw [show n + 1 + 2 = (n + 2) + 1 by ring, rz_succ, ih]; norm_num
  have e1 : ∀ n, Rz (2 * n) (-1) = 0 ∧ Rz (2 * n + 1) (-1) = -1 := fun n => by
    induction n with
    | zero => norm_num [rz_succ, Rz]
    | succ n ih =>
      have h1 : Rz (2 * (n + 1)) (-1) = 0 := by rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, rz_succ, ih.2]; norm_num
      exact ⟨h1, by rw [rz_succ, h1]; norm_num⟩
  have hc : Continuous (Rz p) := by
    have : Rz p = fun t => Polynomial.aeval t (LitRen.Zz p) := funext fun t => (rz_eval p t).symm
    rw [this]; exact Polynomial.continuous_aeval _
  obtain ⟨n, rfl⟩ := hp
  have a : Rz (2 * n + 1) (-2) = 2 := by obtain ⟨k, hk⟩ : ∃ k, 2 * n + 1 = k + 2 := ⟨2 * n - 1, by omega⟩; rw [hk, e2]
  exact intermediate_value_Ioo' (by norm_num) hc.continuousOn ⟨by rw [(e1 n).2]; norm_num, by rw [a]; norm_num⟩

/-- the period of a center in a letter is a multiple of the period of the letter -/
lemma dvd_center (i : (𝕋).P) (x : M) {p : ℕ} (hp : 0 < p) (h : (f ((𝕋).τ i x : M))^[p] 0 = 0) : (𝕋).period i ∣ p := by
  have S := Tn.sys Tn.dht
  have hn := (𝕋).two_le_period i
  have hn0 : 0 < (𝕋).period i := by omega
  have hr := Tn.center_ne hp h (S.po i)
  have hx : (x : ℂ) ≠ 1 / 4 := fun e => hr (congrArg (fun y => (((𝕋).τ i y : M) : ℂ)) (Subtype.ext e : x = ⟨1 / 4, quarter_mem_M⟩))
  obtain ⟨U, V, N, ψ, β, D⟩ := S.letter i (y := x) (Or.inl hx)
  have A := D.dat
  have h3 := Nat.div_add_mod p ((𝕋).period i)
  have h5 := Tn.dat_iter A A.zero (p / (𝕋).period i)
  by_contra h4
  have h4 : p % (𝕋).period i ≠ 0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
  have h7 : (f ((𝕋).τ i x : M))^[p % (𝕋).period i] ((f ((𝕋).τ i x : M))^[(𝕋).period i * (p / (𝕋).period i)] 0) = 0 := by rw [← Function.iterate_add_apply, Nat.add_comm, h3, h]
  have h8 : (0 : ℂ) = β := (A.rule 0 hn0 _ (Nat.mod_lt _ hn0) (Ne.symm h4) 0 ⟨⟨0, A.zero, rfl⟩, ⟨_, h5.1, h7⟩⟩).1
  have h9 : (f ((𝕋).τ i x : M))^[(𝕋).period i * (p / (𝕋).period i)] 0 = 0 := by rw [Function.iterate_mul]; exact Function.iterate_fixed (by rw [h8]; exact A.fix) _
  rw [h9] at h7
  exact Fbr.ren_orbit (Tn.renorm_off (S.po i) (S.mem i x) hr) (Nat.pos_of_ne_zero h4) (Nat.mod_lt _ hn0) (Nat.zero_le _) h7

/-- for a prime `p`, the conjugate of a point of a copy of period `p` is in a copy of period `p` -/
lemma conj_letter {p : ℕ} (hp : p.Prime) (i : (𝕋).P) (hi : (𝕋).period i = p) (y : M) : ∃ j, (𝕋).period j = p ∧ cM ((𝕋).τ i y) ∈ range ((𝕋).τ j) := by
  have key : ∀ y : M, y ≠ q4 → ∃ j, (𝕋).period j = p ∧ cM ((𝕋).τ i y) ∈ range ((𝕋).τ j) := fun y hy => by
    have R := ren_pt i hy
    rw [hi] at R
    obtain ⟨u, y', h1, h2, h3⟩ := Lit.ren_copy Ck.out.ren (Lit.renorm_conj R)
    obtain ⟨j, w, rfl⟩ := List.exists_cons_of_ne_nil h1
    have e : (𝕋).wordPeriod (j :: w) = (𝕋).period j * (𝕋).wordPeriod w := by simp [TuningData.wordPeriod]
    rw [e] at h2
    refine ⟨j, ((Nat.dvd_prime hp).1 ⟨_, h2.symm⟩).resolve_left (by have := (𝕋).two_le_period j; omega), (𝕋).comp w y', Subtype.ext h3⟩
  by_cases hy : y = q4
  · subst hy
    -- a limit of real parameters
    have hfin : {j : (𝕋).P | (𝕋).period j = p}.Finite := (fin_letters p).subset fun j hj => le_of_eq hj
    have hcl : IsClosed (⋃ j ∈ {j : (𝕋).P | (𝕋).period j = p}, range ((𝕋).τ j)) := hfin.isClosed_biUnion fun j _ => by
      have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
      exact (isCompact_range ((𝕋).cont j)).isClosed
    have hq : rM (1 / 4) = q4 := Subtype.ext (by rw [rM_of ⟨by norm_num, le_rfl⟩]; show (((1 / 4 : ℝ)) : ℂ) = 1 / 4; push_cast; ring)
    have h1 : Tendsto (fun n : ℕ => rM (1 / 4 - 1 / ((n : ℝ) + 1))) atTop (𝓝 q4) := by
      rw [← hq]
      have : Tendsto (fun n : ℕ => (1 / 4 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 4)) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 / 4 : ℝ)
      exact (rM_cont.tendsto _).comp this
    have h2 : Continuous cM := Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) _
    have h3 := hcl.mem_of_tendsto (((h2.comp ((𝕋).cont i)).tendsto _).comp h1) (.of_forall fun n => by
      obtain ⟨j, j1, j2⟩ := key (rM (1 / 4 - 1 / ((n : ℝ) + 1))) fun h => by
        have h4 := congrArg (fun y : M => (y : ℂ).re) (h.trans hq.symm)
        have h5 : 0 < 1 / ((n : ℝ) + 1) := by positivity
        have h6 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
        simp only [rM_of (show (1 / 4 - 1 / ((n : ℝ) + 1)) ∈ Icc (-2 : ℝ) (1 / 4) from ⟨by linarith, by linarith⟩), rM_of (show (1 / 4 : ℝ) ∈ Icc (-2 : ℝ) (1 / 4) from ⟨by norm_num, le_rfl⟩), Complex.ofReal_re] at h4
        linarith
      exact mem_biUnion j1 j2)
    obtain ⟨j, j1, j2⟩ := mem_iUnion₂.1 h3
    exact ⟨j, j1, j2⟩
  · exact key y hy

/-- **there is a primitive letter of every odd prime period** -/
theorem exists_prim_letter {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ∃ i : (𝕋).P, (𝕋).period i = p ∧ ¬ (𝕋).satellite i := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨t, ht, h0⟩ := real_center (hp.odd_of_ne_two h2) h3
  have hc : (f (t : ℂ))^[p] 0 = 0 := by rw [rz_cast, h0, Complex.ofReal_zero]
  obtain ⟨u, hu⟩ := (Tn.sys Tn.dht).allCenters Tn.dht (t : ℂ) p hp.pos hc
  obtain ⟨i, w, rfl⟩ : ∃ i w, u = i :: w := List.exists_cons_of_ne_nil fun h => by
    rw [h] at hu
    have : ((0 : ℝ) : ℂ) = (t : ℂ) := by rw [← hu]; simp [TuningData.center, TuningData.comp]
    have := Complex.ofReal_injective this
    linarith [ht.2]
  set x := (𝕋).comp w ⟨0, zero_mem_M⟩
  have hx : (((𝕋).τ i x : M) : ℂ) = t := hu
  have hi : (𝕋).period i = p := ((Nat.dvd_prime hp).1 (dvd_center i x hp.pos (by rw [hx]; exact hc))).resolve_left (by have := (𝕋).two_le_period i; omega)
  refine ⟨i, hi, fun hs => ?_⟩
  -- the copy is invariant under the conjugation
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hfin : {j : (𝕋).P | (𝕋).period j = p ∧ j ≠ i}.Finite := (fin_letters p).subset fun j hj => le_of_eq hj.1
  have : PreconnectedSpace M := isPreconnected_iff_preconnectedSpace.1 Btt.conn_M.isPreconnected
  have hcM : Continuous cM := Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) _
  have hconn : IsPreconnected (range fun y => cM ((𝕋).τ i y)) := isPreconnected_range (hcM.comp ((𝕋).cont i))
  have hsub : range (fun y => cM ((𝕋).τ i y)) ⊆ range ((𝕋).τ i) := by
    refine isPreconnected_iff_subset_of_disjoint_closed.1 hconn (range ((𝕋).τ i)) (⋃ j ∈ {j : (𝕋).P | (𝕋).period j = p ∧ j ≠ i}, range ((𝕋).τ j)) (isCompact_range ((𝕋).cont i)).isClosed (hfin.isClosed_biUnion fun j _ => (isCompact_range ((𝕋).cont j)).isClosed) ?_ ?_ |>.resolve_right fun h => ?_
    · rintro _ ⟨y, rfl⟩
      obtain ⟨j, j1, j2⟩ := conj_letter hp i hi y
      by_cases hj : j = i
      · subst hj; exact .inl j2
      · exact .inr (mem_biUnion (show j ∈ {j : (𝕋).P | (𝕋).period j = p ∧ j ≠ i} from ⟨j1, hj⟩) j2)
    · refine eq_empty_of_forall_notMem ?_
      rintro z ⟨-, h1, h2⟩
      obtain ⟨j, ⟨-, j1⟩, j2⟩ := mem_iUnion₂.1 h2
      exact disjoint_left.1 ((𝕋).disj i j j1.symm) h1 j2
    · have e : cM ((𝕋).τ i x) = (𝕋).τ i x := Subtype.ext (by show σ (((𝕋).τ i x : M) : ℂ) = _; rw [hx, Complex.conj_ofReal])
      obtain ⟨j, ⟨-, j1⟩, j2⟩ := mem_iUnion₂.1 (h ⟨x, rfl⟩)
      simp only [e] at j2
      exact disjoint_left.1 ((𝕋).disj i j j1.symm) ⟨x, rfl⟩ j2
  -- the conjugate root
  have Sy := Tn.sys Tn.dht
  obtain ⟨r1, r2⟩ := Sy.rot i hs
  rw [hi] at r1
  set ζ := Chart.e (Tn.RR 𝕋 i)
  have hζ : ‖ζ‖ = 1 := Chart.norm_e _
  have r1' : IsPrimitiveRoot (σ ζ) p := r1.map_of_injective (f := σ) (starRingEnd ℂ).injective
  obtain ⟨j, s1, s2, s3⟩ := exists_sat hp.two_le r1'
  have e1 : cM ((𝕋).τ i q4) = (𝕋).τ j q4 := Subtype.ext (by
    have a1 : (((𝕋).τ i q4 : M) : ℂ) = (𝕋).root [i] := (Sy.tu i).root
    have a2 : (((𝕋).τ j q4 : M) : ℂ) = (𝕋).root [j] := (Sy.tu j).root
    show σ (((𝕋).τ i q4 : M) : ℂ) = _
    have c2 : σ (2 : ℂ) = 2 := map_ofNat σ 2
    have c4 : σ (4 : ℂ) = 4 := map_ofNat σ 4
    rw [a1, a2, r2, s3, Chart.cardioid, Chart.cardioid, map_sub, map_div₀, map_div₀, map_pow, c2, c4])
  have e2 : i = j := by
    by_contra hij
    refine disjoint_left.1 ((𝕋).disj i j hij) (hsub ⟨q4, rfl⟩) ?_
    simp only [e1]; exact ⟨q4, rfl⟩
  subst e2
  rw [r2] at s3
  have e3 : ζ = σ ζ := ParamFacts.cardioid_inj hζ.le (by rw [Complex.norm_conj]; exact hζ.le) s3
  have e4 : ζ * ζ = 1 := by
    nth_rewrite 2 [e3]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num
  exact absurd (Nat.le_of_dvd two_pos (r1.dvd_of_pow_eq_one 2 (by rw [sq]; exact e4))) (by omega)

/-- the sequences of primitive letters exist, with any prescribed odd prime periods -/
theorem exists_prw (q : ℤ → ℕ) (h : ∀ j, (q j).Prime ∧ q j ≠ 2) : ∃ ω, Prw ω ∧ ∀ j, (𝕋).period (ω j) = q j := by
  choose ω h1 h2 using fun j => exists_prim_letter (h j).1 (h j).2
  exact ⟨ω, h2, h1⟩

end MLC.Ub

module

public import MLC.ArL
public import MLC.MxTC

@[expose] public section

/-! # The area of the boundary of `M`, IV: what is left

`area_zero`: `∂M` has area zero, and `z ^ 2 + c` is hyperbolic for almost every `c`, **if** the following two statements hold (`Rest`; hypotheses here, both proved later: `rest` in `MLC/AsH.lean`):
* `nonren`: the nonrenormalizable parameters of `Mrep` have area zero ([Shi95, §3, Theorem 4]; [AM05, Theorem F]);
* `feig`: the infinitely renormalizable parameters of bounded type have area zero.

Proved here without hypotheses:
* `neutral_adm`: parameters with a neutral cycle, multiplier `≠ 1`;
* `SatU`, `satU_null`: all levels satellite, periods unbounded;
* `prim_null`: infinitely many primitive levels;
* `push_word` (`MLC/ArL.lean`): tuning maps take subsets of `∂M` of area zero to sets of area zero. -/

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Ar
open MLC.Fib MLC.FinOrb MLC.ParamFacts MLC.Wr
open MLC.Tun (Po Tuned q4)
open MLC.Tn (TT)

local notation "𝕋" => TT Tn.dht

/-! ## 1. Neutral cycles -/

/-- near a parameter with a neutral cycle, a definite part of the plane consists of parameters with an attracting cycle -/
theorem neutral_adm {c z l : ℂ} {p : ℕ} (D : IsCycle c p z l) (h1 : ‖l‖ = 1) (h2 : l ≠ 1) : ∃ κ > 0, Adm κ (frontier M) c := by
  obtain ⟨Ψ, e, hΨ, hd, w, -, hw⟩ := MilS.exists_sheet Tn.cuspU (Near.schottky Uz.planeUnif) Qch.charts D h1 h2
  set d := ‖deriv Ψ l‖
  have hd0 : 0 < d := norm_pos_iff.2 hd
  -- a disk about `l` on which all is good
  have a1 : ∀ᶠ x in 𝓝 l, d / 2 < ‖deriv Ψ x‖ := (hΨ.deriv.continuousAt.norm).eventually (lt_mem_nhds (half_lt_self hd0))
  have a2 : ∀ᶠ x in 𝓝 l, ‖Ψ x - Ψ l‖ ≤ 2 * d * ‖x - l‖ := by
    have h3 := (hΨ.differentiableAt.hasDerivAt.isLittleO.def (c := d) hd0)
    filter_upwards [h3] with x hx
    calc ‖Ψ x - Ψ l‖ ≤ ‖Ψ x - Ψ l - (x - l) • deriv Ψ l‖ + ‖(x - l) • deriv Ψ l‖ := norm_le_norm_sub_add _ _
      _ ≤ d * ‖x - l‖ + ‖x - l‖ * d := add_le_add hx (norm_smul_le _ _)
      _ = _ := by ring
  obtain ⟨V, hV, hVi⟩ : ∃ V ∈ 𝓝 l, InjOn Ψ V := by
    have h := hΨ.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
    exact ⟨_, (h.toOpenPartialHomeomorph _).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source, (h.toOpenPartialHomeomorph _).injOn⟩
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 (((a1.and a2).and (hw.and hΨ.eventually_analyticAt)).and hV)
  let x : ℝ → ℂ := fun r => (1 - r : ℝ) * l
  have x1 : ∀ r : ℝ, 0 ≤ r → ‖x r - l‖ = r := fun r hr => by
    have : x r - l = -(r : ℂ) * l := by simp only [x]; push_cast; ring
    rw [this, norm_mul, h1, norm_neg, norm_real, Real.norm_of_nonneg hr, mul_one]
  have x2 : ∀ r : ℝ, 0 < r → r < 1 → ball (x r) (r / 2) ⊆ ball l (2 * r) ∩ ball 0 1 := fun r hr hr1 y hy => by
    have hy := mem_ball_iff_norm.1 hy
    constructor
    · rw [mem_ball_iff_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub y (x r) l, x1 r hr.le]
    · rw [mem_ball_zero_iff]
      have h3 : ‖x r‖ = 1 - r := by simp only [x]; rw [norm_mul, h1, norm_real, Real.norm_of_nonneg (by linarith), mul_one]
      linarith [norm_le_norm_sub_add y (x r)]
  have hs : Tendsto (fun r : ℝ => r * d / 16) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => r * d / 16) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun r : ℝ => r * d / 16 := by fun_prop
        simpa using h.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      exact mem_Ioi.2 (by positivity)
  refine ⟨_, by norm_num, Adm.of_near (a := fun r => Ψ (x r)) (C := 32) (by norm_num) hs (Eventually.frequently ?_)⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (ε / 2) by positivity)] with r ⟨hr, hr'⟩
  have hr1 := hr'.trans_le (min_le_left _ _)
  have hrε := hr'.trans_le (min_le_right _ _)
  have hsub : ball (x r) (r / 2) ⊆ ball l ε := ((x2 r hr hr1).trans inter_subset_left).trans (ball_subset_ball (by linarith))
  have hxm : x r ∈ ball (x r) (r / 2) := mem_ball_self (by linarith)
  obtain ⟨⟨⟨b1, b2⟩, -, -⟩, -⟩ := hB _ (hsub hxm)
  constructor
  · rw [x1 r hr.le, e, norm_sub_rev] at b2
    linarith
  · have h3 := Cusp.quarter' (f := Ψ) (a := x r) (r := r / 2) (by linarith) (fun y hy => (hB y (hsub hy)).1.2.2.differentiableAt.differentiableWithinAt)
      (hVi.mono fun y hy => (hB y (hsub hy)).2)
    refine disjoint_left.2 fun y hy hyF => ?_
    have h4 : r * d / 16 ≤ r / 2 * ‖deriv Ψ (x r)‖ / 4 := by nlinarith
    obtain ⟨y', hy', rfl⟩ := h3 (ball_subset_ball h4 hy)
    exact hyF.2 (Hyp.att_int (attP_sub ⟨_, _, (hB y' (hsub hy')).1.2.1, mem_ball_zero_iff.1 (x2 r hr hr1 hy').2⟩))

/-! ## 2. Infinitely renormalizable parameters -/

/-- a parameter with an itinerary is on the boundary of `M` -/
lemma itin_frontier {c : M} {l : ℕ → (𝕋).P} (hc : (𝕋).Itin c l) : (c : ℂ) ∈ frontier M :=
  have h := Bd.renPeriods_infinite₀ Hyp.out hc
  ⟨subset_closure c.2, Hyp.inf_off h fun _ hs => Hyp.alone h hs⟩

/-- the parameters with an itinerary with a given property -/
def Its (T : TuningData) (Q : (ℕ → T.P) → Prop) : Set ℂ := {c : ℂ | ∃ x : M, (x : ℂ) = c ∧ ∃ l, T.Itin x l ∧ Q l}

lemma prim_null_of {T : TuningData} (O : Bd.Out₀ T) (hF : ∀ (c : M) l, T.Itin c l → (c : ℂ) ∈ frontier M) : volume (Its T fun l => ∃ᶠ n in atTop, ¬ T.satellite (l n)) = 0 :=
  adm_null (S := frontier M) (by rintro _ ⟨x, rfl, l, h, -⟩; exact hF x l h) (by rintro _ ⟨x, rfl, l, h, hp⟩; obtain ⟨κ, h1, h2⟩ := prim_adm O h hp; exact ⟨κ, h1, h2.anti fun z hz => hz.2⟩)

lemma satU_null_of {T : TuningData} (O : Bd.Out₀ T) {C : ℝ} (hC : RootBd T C) (hF : ∀ (c : M) l, T.Itin c l → (c : ℂ) ∈ frontier M) :
    volume (Its T fun l => (∀ n, T.satellite (l n)) ∧ ∀ b, ∃ n, b < T.period (l n)) = 0 := by
  obtain ⟨p₀, h⟩ := sat_adm O hC
  refine adm_null (S := frontier M) (by rintro _ ⟨x, rfl, l, h, -⟩; exact hF x l h) ?_
  rintro _ ⟨x, rfl, l, h1, h2, h3⟩
  obtain ⟨κ, k1, k2⟩ := h h1 h2 fun m => by
    obtain ⟨n, a1, a2, a3⟩ := exists_record h3 m p₀
    exact ⟨n, a1, a2, fun k hk => (a3 k hk).le⟩
  exact ⟨κ, k1, k2.anti fun z hz => hz.2⟩

/-- **infinitely many primitive levels**: area zero -/
theorem prim_null : volume (Its 𝕋 fun l => ∃ᶠ n in atTop, ¬ (𝕋).satellite (l n)) = 0 := prim_null_of Hyp.out fun _ _ => itin_frontier

/-- **all levels satellite, periods unbounded**: area zero -/
theorem satU_null : volume (Its 𝕋 fun l => (∀ n, (𝕋).satellite (l n)) ∧ ∀ b, ∃ n, b < (𝕋).period (l n)) = 0 :=
  let ⟨_, hC⟩ := rootBd Tn.dht
  satU_null_of Hyp.out hC fun _ _ => itin_frontier

/-! ## 3. What is left -/

/-- the statements that are left for the area of `∂M`; hypotheses of `area_zero` and `ae_hyperbolic`, proved in `MLC/AsH.lean` (`rest`) -/
structure Rest : Prop where
  /-- [Shi95, §3, Theorem 4]; [Avila-Lyubich-Shen, arXiv:0804.2197, Theorem 1.3]: the nonrenormalizable parameters with only repelling cycles and infinite critical orbit have area zero -/
  nonren : volume {c : ℂ | c ∈ Mrep ∧ ∀ p, ¬ Renorm c p} = 0
  /-- the infinitely renormalizable parameters of bounded type; a part of [Lyu99], see [Jaswal, Proposition 5.4] -/
  feig : ∀ b, volume {c : ℂ | c ∈ M ∧ Ck.Feig c b} = 0

lemma quarter_notMrep : (1 / 4 : ℂ) ∉ Mrep := fun h => by
  have h1 := h.2.1 1 one_pos (1 / 2) (by simp [f]; norm_num)
  rw [Function.iterate_one, (FinOrb.hasDerivAt_f _ _).deriv] at h1
  norm_num at h1

/-- a parameter of `Mrep` that is not infinitely renormalizable is a nonrenormalizable one, tuned with a word -/
lemma fin_word {c : M} (hc : (c : ℂ) ∈ Mrep) (hr : ¬ (𝕋).InfRen c) : ∃ w, (c : ℂ) ∈ img ((𝕋).comp w) {d : ℂ | d ∈ Mrep ∧ ∀ p, ¬ Renorm d p} := by
  obtain ⟨w, hw, hmax⟩ := (not_infinite.1 hr).exists_maximalFor List.length _ ⟨[], c, rfl⟩
  obtain ⟨d, hd⟩ := hw
  have hdN : ∀ p, ¬ Renorm (d : ℂ) p := fun p hp => by
    obtain ⟨u, y, hu, -, h2⟩ := Lit.ren_copy Hyp.out.ren hp
    have h3 : c ∈ (𝕋).copy (w ++ u) := ⟨y, by rw [(𝕋).comp_append, Function.comp_apply, Subtype.ext h2, hd]⟩
    have h4 := hmax h3 (by simp)
    have := List.length_pos_iff.2 hu
    simp at h4; exact hu h4
  refine ⟨w, d, ⟨?_, hdN⟩, congrArg Subtype.val hd⟩
  rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
  · obtain rfl : d = c := hd
    exact hc
  · obtain ⟨s, s', P, H, -⟩ := (Tn.sys Tn.dht).word Tn.dht w' i
    rw [List.concat_eq_append] at hd
    rw [← hd] at hc
    have hd4 : d ≠ q4 := fun e => P.root (by rw [← H.root, ← e]; exact hc.2.1)
    exact Yoc.mrep_of_res (Tn.npos P) hc (H.cls d (Or.inl hd4))

/-- **infinitely renormalizable parameters**: a parameter with an itinerary has infinitely many primitive levels, or bounded type, or it is tuned from one with satellite levels and unbounded periods -/
lemma inf_cases {c : M} {l : ℕ → (𝕋).P} (hl : (𝕋).Itin c l) : (∃ᶠ n in atTop, ¬ (𝕋).satellite (l n)) ∨ (∃ b, Ck.Feig (c : ℂ) b) ∨
    ∃ w, (c : ℂ) ∈ img ((𝕋).comp w) (Its 𝕋 fun l => (∀ n, (𝕋).satellite (l n)) ∧ ∀ b, ∃ n, b < (𝕋).period (l n)) := by
  by_cases hp : ∃ᶠ n in atTop, ¬ (𝕋).satellite (l n)
  · exact .inl hp
  simp only [not_frequently, not_not, eventually_atTop] at hp
  obtain ⟨r, hr⟩ := hp
  by_cases hb : ∃ b, ∀ k, (𝕋).period (l k) ≤ b
  · obtain ⟨b, hb⟩ := hb
    exact .inr (.inl ⟨b, (Ck.feig_iff c b).1 (Mx.itin_feig hl hb)⟩)
  push Not at hb
  obtain ⟨d, hd, hd'⟩ := shift r hl
  refine .inr (.inr ⟨(𝕋).pre l r, d, ⟨d, rfl, _, hd', fun n => hr _ (by omega), fun b => ?_⟩, congrArg Subtype.val hd⟩)
  obtain ⟨n, h1, h2, -⟩ := exists_record (q := fun k => (𝕋).period (l k)) hb r (b + 1)
  refine ⟨n - r, ?_⟩
  change b < (𝕋).period (l (r + (n - r)))
  rw [show r + (n - r) = n by omega]; omega

/-- the words are countable -/
lemma countable_P : Countable (𝕋).P := by
  have F := sizeF Tn.dht
  have h : (univ : Set (𝕋).P) = ⋃ n : ℕ, {i | (𝕋).period i = n} := by ext i; simp
  exact countable_univ_iff.1 (h ▸ countable_iUnion fun n => (Bd.fin_of F n).countable)

/-- a parameter with a neutral cycle, not of multiplier `1` -/
def Neu : Set ℂ := {c | ∃ p z l, IsCycle c p z l ∧ ‖l‖ = 1 ∧ l ≠ 1}

/-- **`∂M` has area zero, if `Rest` holds** -/
theorem area_zero (R : Rest) : volume (frontier M) = 0 := by
  have := countable_P
  have hU := Hyp.out
  set N : Set ℂ := {d : ℂ | d ∈ Mrep ∧ ∀ p, ¬ Renorm d p}
  set S : Set ℂ := Its 𝕋 fun l => (∀ n, (𝕋).satellite (l n)) ∧ ∀ b, ∃ n, b < (𝕋).period (l n)
  have q1 : (1 / 4 : ℂ) ∉ N := fun h => quarter_notMrep h.1
  have q2 : (1 / 4 : ℂ) ∉ S := by
    rintro ⟨x, hx, l, hl, -⟩
    have hq := quarterI Tn.dht
    obtain ⟨d, hd⟩ := hl 1
    exact hq.quarter_notMem (l 0) d (by rw [← hx, ← hd]; simp [TuningData.pre, TuningData.comp])
  have hsub : frontier M ⊆ (TnL.Par ∪ {c | Mis c}) ∪ (Neu ∩ frontier M) ∪ ((⋃ w, img ((𝕋).comp w) N) ∪ ((Its 𝕋 fun l => ∃ᶠ n in atTop, ¬ (𝕋).satellite (l n)) ∪ ((⋃ b, {c | c ∈ M ∧ Ck.Feig c b}) ∪ ⋃ w, img ((𝕋).comp w) S))) := fun c hc => by
    have hcM : c ∈ M := isClosed_M.frontier_subset hc
    by_cases hr : AllRep c
    · by_cases hm : c ∈ Mrep
      · refine .inr ?_
        by_cases hi : (𝕋).InfRen ⟨c, hcM⟩
        · obtain ⟨l, hl⟩ := hi.exists_itin
          rcases inf_cases hl with h | ⟨b, h⟩ | ⟨w, h⟩
          · exact .inr (.inl ⟨⟨c, hcM⟩, rfl, l, hl, h⟩)
          · exact .inr (.inr (.inl (mem_iUnion.2 ⟨b, hcM, h⟩)))
          · exact .inr (.inr (.inr (mem_iUnion.2 ⟨w, h⟩)))
        · exact .inl (mem_iUnion.2 (fin_word (c := ⟨c, hcM⟩) hm hi))
      · exact .inl (.inl (.inr (mis_of_not hcM hm hr)))
    · simp only [AllRep, not_forall, not_lt] at hr
      obtain ⟨n, hn, w, hw, hd⟩ := hr
      obtain ⟨p, m, C, hm⟩ := exists_cycle hn hw hd
      have h1 : ‖m‖ = 1 := hm.antisymm (not_lt.1 fun h => hc.2 (Hyp.att_int (attP_sub ⟨w, m, C, h⟩)))
      by_cases h2 : m = 1
      · exact .inl (.inl (.inl (TnL.par_of_cycle C one_pos (by rw [h2, one_pow]))))
      · exact .inl (.inr ⟨⟨p, w, m, C, h1, h2⟩, hc⟩)
  have hPar : TnL.Par.Countable := by
    refine Bd.par_countable.mono ?_
    rintro c ⟨n, hn, w, h1, h2⟩; exact ⟨n, w, hn, h1, h2⟩
  refine measure_mono_null hsub (measure_union_null (measure_union_null (measure_union_null (hPar.measure_zero _) (Bd.mis_countable.measure_zero _)) ?_) (measure_union_null ?_ (measure_union_null prim_null (measure_union_null (measure_iUnion_null R.feig) ?_))))
  · refine adm_null inter_subset_right ?_
    rintro c ⟨⟨p, z, l, C, h1, h2⟩, -⟩; exact neutral_adm C h1 h2
  · exact measure_iUnion_null fun w => push_word w (fun _ h => ⟨subset_closure h.1.1, Hyp.mrep_off h.1⟩) q1 R.nonren
  · exact measure_iUnion_null fun w => push_word w (by rintro _ ⟨x, rfl, l, hl, -⟩; exact itin_frontier hl) q2 satU_null

/-- **`z ^ 2 + c` is hyperbolic for almost every `c`, if `Rest` holds** -/
theorem ae_hyperbolic (R : Rest) : ∀ᵐ c : ℂ, c ∉ M ∨ HasAttractingCycle c := by
  refine measure_mono_null (fun c hc => ?_) (area_zero R)
  simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_not] at hc
  exact ⟨subset_closure hc.1, fun h => hc.2 (Hyp.interior_eq.subset h)⟩

end MLC.Ar

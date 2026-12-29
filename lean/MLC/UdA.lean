module

public import MLC.MxG
public import MLC.BdG
public import MLC.BdH
public import MLC.LtC
public import MLC.LgD
public import MLC.LyC3
public import MLC.ArC

@[expose] public section

/-! # One parameter for each class, uniformly in the period

`notes-review/Unbounded-plan.md`, section 5, step 2. For a primitive copy of any period `p` and `x` in it, let `Ω` be a connected set of parameters
that contains `x`, on which the normalized `p`-th iterate is near that of `x` on a small disk around the critical point. Then in `Ω` the class of
the return determines the parameter. "Near" does not depend on the copy, nor on its period, nor on `x`.

The argument is [Jas26a, Lemmas 7.1, 7.2, 8.4 and (8.3)]: the homotopy class of the paths from `0` to `f_c^p(0)` near the small filled Julia set
singles out the copy, and a connected set on which finitely many coefficients stay near cannot leave the open set of a chart.

* `ident`: in the open set of a chart, a return of class `y'` belongs to the point `y'` of the given copy, for every `y'`;
* `near_chart`: the points of the copy with class near `y` lie in charts, near the center;
* `stay_chart`: connected sets with near returns stay in the chart;
* **`prim_isol`**: the statement above, for all primitive copies and all classes in `∂M`. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.HC.One

variable {T : TuningData} {b D θ L : ℝ} {y : M}

/-- **in the closed set of a chart, the class of the return determines the parameter** (the first half of [Jas26a, Lemma 8.4], for all classes) -/
lemma ident (A8 : Lit8At T y) (N8 : New8 T b D θ) (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {w : List T.P} {i : T.P} (hi : ¬ T.satellite i) {c : ℂ}
    (hc : c ∈ closure (OO X L (per T w i) (cen T w i))) {y' : M} (hcls : Cls y' (Ret (per T w i) c) (cs (fn (hR (per T w i) X.U c)) X.U X.Q)) :
    c = pt T w i y' := by
  have hp3 := A8.three_le (w := w) hi
  have hW := weak_of_closure X hp3 hc
  set p := per T w i with hp
  have hA := hW.A0
  set S := cs (fn (hR p X.U c)) X.U X.Q with hS
  have hfp : sc (A p c) (Ret p c) = (f c)^[p] := by
    funext z
    rw [sc, Ret_apply, mul_div_cancel_left₀ _ hA, inv_mul_cancel_left₀ hA]
  have hclsf : Cls y' ((f c)^[p]) (pre (A p c) S) := by
    have := hcls.sc hA; rwa [hfp] at this
  obtain ⟨w', i', hi', hp', hc'⟩ := A8.renorm p c _ _ y' hp3 hW.adm hclsf
  have hadm := hW.adm
  have hL2 : Linked p c (pre (A p c) X.Q) (cen T w' i') := by
    have := N8.lemma72 w' i' hi' y' (pre (A p c) S) (pre (A p c) X.Q)
    rw [hp', ← hc'] at this
    exact this hadm hclsf.1
  have hcen : cen T w i = cen T w' i' := by
    obtain ⟨γ, g1, g2, g3, g4⟩ := hW.link
    obtain ⟨γ', g1', g2', g3', g4'⟩ := hL2
    obtain ⟨⟨-, φ, -, hφ, -⟩, -⟩ := hadm.ql
    exact N8.lemma71 p hp3 _ _ (g4.symm.trans
      ((link_disk hφ hadm.mem_Xp (fun i hi => hadm.mark hi) g1 g1' g2 g3 g2' g3').trans g4'))
  have hw := word_eq (hp ▸ hp').symm hcen
  rw [hc', pt, pt, hw]

/-- the return in a chart is quadratic-like -/
lemma ret_ql (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {p : ℕ} (hp : 1 ≤ p) {a c : ℂ} (hW : Weak X L p a c) :
    QL (Ret p c) (cs (fn (hR p X.U c)) X.U X.Q) X.Q :=
  (X.E.ql _ (X.ballW (mem_closedBall_iff_norm.2 hW.near))).congr fun _ hz => fn_hR hp X.E.bdd hW.A0 (subset_closure (cs_subset _ _ _ hz).1)

/-- the points of the copies with class near `y` lie in charts near `y`, near the center of the chart, and there the return has their class -/
lemma near_chart (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (hL : 2 * (D ^ 2 / b ^ 2) < L) (A8 : Lit8At T y) (N8 : New8 T b D θ)
    {a : ℕ} {X : Fin a → Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ} {ε : Fin a → ℝ} (hε : ∀ j, 0 < ε j ∧ ε j ≤ (X j).r)
    (hcov : ∀ s ∈ BoxD b D θ, Cls y (G s) (src s) → ∃ j, closure (X j).Up ⊆ src s ∧ ∀ z ∈ closure (X j).U, ‖G s z - fn (X j).h₀ z‖ ≤ ε j / 2) :
    ∃ V ∈ 𝓝 y, ∀ w i, ¬ T.satellite i → ∀ y' ∈ V, ∃ j, pt T w i y' ∈ OO (X j) L (per T w i) (cen T w i) ∧
      ‖hR (per T w i) (X j).U (pt T w i y') - (X j).h₀‖ < ε j ∧
      Cls y' (Ret (per T w i) (pt T w i y')) (cs (fn (hR (per T w i) (X j).U (pt T w i y'))) (X j).U (X j).Q) := by
  have hδ : 0 < b ^ 2 / D ^ 2 := by positivity
  by_contra hcon
  push Not at hcon
  choose w i hi y' hy' hno using fun n : ℕ => hcon (ball y (1 / ((n : ℝ) + 1))) (ball_mem_nhds _ (by positivity))
  have hyl : Tendsto y' atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hy' n)).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose S hS hRep hcls using fun n => pair_a hb A8.period N8 (w := w n) (hi n) (y' n)
  obtain ⟨s, hs, φ, hφ, hlim⟩ := (box_compact hδ hθ).tendsto_subseq hS
  have hs' := limclass A8.lyu413 hδ hθ (fun n => hS (φ n)) hs hlim (hyl.comp hφ.tendsto_atTop) fun n => hcls (φ n)
  obtain ⟨l, hl1, hl2⟩ := hcov s hs hs'
  have hp1 : ∀ n, 1 ≤ per T (w n) (i n) := fun n => by have := A8.three_le (w := w n) (hi n); omega
  obtain ⟨g₂, -, -, -, h9⟩ := catch_limit hb hD hθ hL (X l) (hε l).2
    (p := fun n => per T (w (φ n)) (i (φ n))) (fun n => hp1 _)
    (c := fun n => pt T (w (φ n)) (i (φ n)) (y' (φ n))) (a := fun n => cen T (w (φ n)) (i (φ n)))
    (fun n => (mem_closedBall_zero_iff.1 (M_subset (T.comp _ (y' (φ n))).2)).trans_lt (by norm_num))
    (fun n => hS (φ n)) hs hlim (fun n => hRep (φ n)) hl1 (half_lt_self (hε l).1) hl2 (half_pos (hε l).1).le
  have hsl : Tendsto (S ∘ φ) atTop (𝓝[BoxD b D θ] s) := tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => hS (φ n)⟩
  have h10 := hsl.eventually (near_compact hδ hs (X l).compUp hl1 one_pos)
  obtain ⟨n, hn1, hn2⟩ := (h9.and h10).exists
  refine hno (φ n) l hn1.1 hn1.2 ?_
  have hW := weak_of_closure (X l) (A8.three_le (w := w (φ n)) (hi (φ n))) (subset_closure hn1.1)
  have hsub : (X l).U ⊆ src (S (φ n)) := (X l).UUp'.trans hn2.1
  obtain ⟨-, -, -, -, hA, -, h5⟩ := hRep (φ n)
  have he : EqOn (fn (hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) (y' (φ n))))) (G (S (φ n))) (X l).U := fun z hz => by
    rw [fn_hR (hp1 _) (X l).E.bdd hA (subset_closure hz), h5 (hsub hz)]
  have hKe := (X l).E.Kf_eq A8.mcm511 ((X l).ballW (mem_closedBall_iff_norm.2 hW.near)) (ql_G hθ (hS (φ n))) hsub he
  have hR' : EqOn (G (S (φ n))) (Ret (per T (w (φ n)) (i (φ n))) (pt T (w (φ n)) (i (φ n)) (y' (φ n)))) (X l).U := fun z hz => h5 (hsub hz)
  have hcU : cs (fn (hR (per T (w (φ n)) (i (φ n))) (X l).U (pt T (w (φ n)) (i (φ n)) (y' (φ n))))) (X l).U (X l).Q ⊆ (X l).U := fun z hz => (cs_subset _ _ _ hz).1
  refine (hcls (φ n)).transfer ?_ (X l).E.openU (hKe ▸ Kf_subset.trans hcU) hR'
  rw [← hKe]
  exact Kf_congr fun z hz => (he (hcU hz)).trans (hR' (hcU hz)) |>.symm

/-- the coefficients of returns that are near on a disk are near -/
lemma rc_near {p : ℕ} (hp : 1 ≤ p) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η) {c x : ℂ} (hc : A p c ≠ 0) (hx : A p x ≠ 0)
    (h : ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret p c z - Ret p x z‖ ≤ η) (k : ℕ) : ‖rc p k c - rc p k x‖ ≤ η / (ρ / 2) ^ k := by
  have hb : Bornology.IsBounded (ball (0 : ℂ) ρ) := isBounded_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  rw [← tc_hR hp isOpen_ball hb h0 hc, ← tc_hR hp isOpen_ball hb h0 hx]
  refine (tc_sub_le isOpen_ball (half_pos hρ) (closedBall_subset_ball (half_lt_self hρ)) _ _ k).trans ?_
  gcongr
  refine tan_dist_le hη fun z hz => ?_
  rw [fn_hR hp hb hc hz, fn_hR hp hb hx hz]
  exact h z (closure_ball_subset_closedBall hz)

/-- **a connected set of parameters with near returns stays in the chart** -/
lemma stay_chart (X : Chart y b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) {m : ℕ} {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 ≤ η)
    (hs : ∑ k : Fin m, (2 * ((m : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 ≤ 1 / 2) {p : ℕ} (hp : 3 ≤ p) {a x : ℂ} {Ω : Set ℂ}
    (hfr : ∀ c ∈ frontier (OO X L p a), 3 ≤ ∑ k : Fin m, ‖lam m * rc p k c - lam m * tc X.h₀ k‖ ^ 2)
    (hx : x ∈ OO X L p a) (hx1 : ∑ k : Fin m, ‖lam m * rc p k x - lam m * tc X.h₀ k‖ ^ 2 < 1) (hΩ : IsPreconnected Ω) (hxΩ : x ∈ Ω)
    (h : ∀ c ∈ Ω, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret p c z - Ret p x z‖ ≤ η) : Ω ⊆ OO X L p a := by
  by_contra hno
  obtain ⟨c, hcΩ, hc⟩ := not_subset.1 hno
  obtain ⟨c, hcΩ, hc⟩ := hΩ.inter_frontier_nonempty ⟨x, hxΩ, hx⟩ ⟨c, hcΩ, hc⟩
  have hW := weak_of_closure X hp (frontier_subset_closure hc)
  refine (hfr c hc).not_gt ?_
  have key : ∀ k : Fin m, ‖lam m * rc p k c - lam m * tc X.h₀ k‖ ^ 2 ≤
      2 * (2 * ((m : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 + 2 * ‖lam m * rc p k x - lam m * tc X.h₀ k‖ ^ 2 := fun k => by
    have h1 : ‖lam m * rc p k c - lam m * rc p k x‖ ≤ 2 * ((m : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ)) := by
      rw [← mul_sub, norm_mul, norm_lam]
      have := rc_near (by omega : 1 ≤ p) hρ hη hW.A0 hx.1 (h c hcΩ) k
      gcongr
    have h2 := norm_sub_le_norm_sub_add_norm_sub (lam m * rc p k c) (lam m * rc p k x) (lam m * tc X.h₀ k)
    calc _ ≤ (2 * ((m : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ)) + ‖lam m * rc p k x - lam m * tc X.h₀ k‖) ^ 2 := by gcongr; linarith
      _ ≤ _ := by nlinarith [sq_nonneg (2 * ((m : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ)) - ‖lam m * rc p k x - lam m * tc X.h₀ k‖)]
  refine (Finset.sum_le_sum fun k _ => key k).trans_lt ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- what `prim_isol` says, for one copy, one point `x = pt T w i y'` and one set of parameters -/
def Isol (T : TuningData) (w : List T.P) (i : T.P) (y' : M) (Ω : Set ℂ) : Prop :=
  ∃ (Q : Set ℂ) (S : ℂ → Set ℂ), (∀ c ∈ Ω, QL (Ret (per T w i) c) (S c) Q) ∧ Cls y' (Ret (per T w i) (pt T w i y')) (S (pt T w i y')) ∧
    ∀ c ∈ Ω, ∀ y'' : M, Cls y'' (Ret (per T w i) c) (S c) → c = pt T w i y''

/-- `prim_isol` near one class -/
lemma isol_near (hb : 0 < b) (hD : 0 < D) (hθ : θ < 1) (A8 : Lit8At T y) (N8 : New8 T b D θ) (hy : (y : ℂ) ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ V ∈ 𝓝 y, ∃ η > 0, ∀ w i, ¬ T.satellite i → ∀ y' ∈ V, ∀ Ω : Set ℂ, IsPreconnected Ω → pt T w i y' ∈ Ω →
      (∀ c ∈ Ω, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret (per T w i) c z - Ret (per T w i) (pt T w i y') z‖ ≤ η) → Isol T w i y' Ω := by
  have hL : 2 * (D ^ 2 / b ^ 2) < 2 * (D ^ 2 / b ^ 2) + 1 := by linarith
  obtain ⟨a, X, m, ε, hε, hbd, hclose, hcov⟩ := family hb hD hθ hL A8 N8 hy
  obtain ⟨V, hV, H⟩ := near_chart hb hD hθ hL A8 N8 hε hcov
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j, ∑ k : Fin (m j), (2 * ((m j : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 ≤ 1 / 2 := by
    refine eventually_all.2 fun j => ?_
    have h1 : Continuous fun η : ℝ => ∑ k : Fin (m j), (2 * ((m j : ℝ) + 1) * (η / (ρ / 2) ^ (k : ℕ))) ^ 2 := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_div, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h2
    exact (h2.mono_left nhdsWithin_le_nhds).eventually_le_const (by norm_num)
  obtain ⟨η, h1, h2⟩ := (hη.and self_mem_nhdsWithin).exists
  have hη0 : 0 < η := h2
  refine ⟨V, hV, η, hη0, fun w i hi y' hy' Ω hΩ hxΩ h => ?_⟩
  obtain ⟨j, k1, k2, k3⟩ := H w i hi y' hy'
  have hp3 := A8.three_le (w := w) hi
  have hx1 := hclose j _ k2
  simp only [tc_hR (by omega : 1 ≤ per T w i) (X j).E.openU (X j).E.bdd (X j).zeroU k1.1] at hx1
  have hs := stay_chart (X j) hρ hη0.le (h1 j) hp3 (hbd j w i hi) k1 hx1 hΩ hxΩ h
  exact ⟨(X j).Q, fun c => cs (fn (hR (per T w i) (X j).U c)) (X j).U (X j).Q,
    fun c hc => ret_ql (X j) (by omega) (weak_of_closure (X j) hp3 (subset_closure (hs hc))), k3,
    fun c hc y'' h3 => ident A8 N8 (X j) hi (subset_closure (hs hc)) h3⟩

end MLC.HC.One

namespace MLC.Ub
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize

local notation "𝕋" => Tn.TT Tn.dht

/-- what the charts need, for the constructed tuning data -/
theorem lit8B : Lit8B 𝕋 := by
  have G := Tn.good_of Tn.dht TnI.tuneRay
  have A := copyLit Tn.dht
  have E : BaseFacts := Fbr.base
  have hRays := Btt.rays
  have hRL := RayL.raysLand E.flower
  have L : Lit.LitRen 𝕋 := Ck.out.ren
  obtain ⟨-, hT, F, -, P⟩ := base₁ A (Lit.renormAnyP L Str.strUnique McL.mcM71 A.tuning) G.sat (RootMap.oneCycle E.flower) Gehr.hybHol E.charts E.riemann hRays Btt.boe Btt.hRY hRL
  have : (𝕋).Quarter := Ar.quarterI Tn.dht
  have hG : Ly.Graphs := Lg.graphs Ly.matingF Ly.uniqLine
  have hRC : HC.RenormCopy 𝕋 := renormCopy P.small P.touch P.renorm
  have h3 := Wr.period_three hT G.sat G.ang F
  exact ⟨Ly.lyu417B_graphs hG, A.lyu413, McM.mcm511, hRC, Ly.transverseB hG hRC (fin_of F) h3, h3⟩

/-- the bounds for the returns, for the constructed tuning data -/
theorem new8T : ∃ b > 0, ∃ D > 0, ∃ θ < 1, New8 𝕋 b D θ := by
  obtain ⟨h31, hQ, F, S, hT, hC⟩ := Mx.prim_facts
  have B := Fbr.base.plane.textbook
  obtain ⟨b, hb, D, hD, θ, hθ, H⟩ := new8 h31 B.qc B.covers B.riemann B.disk B.collapse B.jordan B.arc McL.mcM71
  exact ⟨b, hb, D, hD, θ, hθ, H Mx.conn_M' F S hT Btt.rays hC⟩

/-- **One parameter for each class, uniformly in the period.** For `ρ > 0` there is `η > 0` such that for every primitive copy of `M`, of any
period `p`, every point `x` of it with class `y ∈ ∂M`, and every connected set `Ω ∋ x` of parameters `c` whose normalized return `R_c` satisfies
`‖R_c - R_x‖ ≤ η` on `|z| ≤ ρ`: all `R_c`, `c ∈ Ω`, have quadratic-like restrictions with one target; that of `R_x` has class `y`; and the parameter
in `Ω` at which this restriction has a given class `y''` is the point `y''` of the given copy. So no other copy of period `p` is met. -/
theorem prim_isol {ρ : ℝ} (hρ : 0 < ρ) : ∃ η > 0, ∀ w i, ¬ (𝕋).satellite i → ∀ y : M, (y : ℂ) ∈ frontier M → ∀ Ω : Set ℂ, IsPreconnected Ω → pt 𝕋 w i y ∈ Ω →
    (∀ c ∈ Ω, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret (per 𝕋 w i) c z - Ret (per 𝕋 w i) (pt 𝕋 w i y) z‖ ≤ η) → One.Isol 𝕋 w i y Ω := by
  obtain ⟨b, hb, D, hD, θ, hθ, N8⟩ := new8T
  have A8 := lit8B
  have key : ∀ y : {y : M | (y : ℂ) ∈ frontier M}, ∃ V ∈ 𝓝 (y : M), ∃ η > 0, ∀ w i, ¬ (𝕋).satellite i → ∀ y' ∈ V, ∀ Ω : Set ℂ, IsPreconnected Ω → pt 𝕋 w i y' ∈ Ω →
      (∀ c ∈ Ω, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖Ret (per 𝕋 w i) c z - Ret (per 𝕋 w i) (pt 𝕋 w i y') z‖ ≤ η) → One.Isol 𝕋 w i y' Ω := fun ⟨y, hy⟩ =>
    One.isol_near hb hD hθ ⟨fun g V' V => A8.lyu417 y g V' V hy, A8.lyu413, A8.mcm511, A8.renorm, fun w i hi E V => A8.trans w i hi y E V hy, A8.period⟩ N8 (ne_zero_of_frontier hy) hρ
  choose V hV η hη H using key
  have hM : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hK : IsCompact {y : M | (y : ℂ) ∈ frontier M} := (isClosed_frontier.preimage continuous_subtype_val).isCompact
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun y hy => V ⟨y, hy⟩) fun y hy => hV ⟨y, hy⟩
  obtain ⟨η₀, h1, h2⟩ : ∃ η₀ > 0, ∀ y ∈ t, η₀ ≤ η y := by
    have : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ y ∈ t, e ≤ η y := (Filter.eventually_all_finset t).2 fun y _ => nhdsWithin_le_nhds (Iic_mem_nhds (hη y))
    obtain ⟨e, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨e, h2, h1⟩
  refine ⟨η₀, h1, fun w i hi y hy Ω hΩ hx h => ?_⟩
  obtain ⟨y₀, hy₀, h3⟩ := mem_iUnion₂.1 (ht hy)
  exact H y₀ w i hi y h3 Ω hΩ hx fun c hc z hz => (h c hc z hz).trans (h2 y₀ hy₀)

end MLC.Ub

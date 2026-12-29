module

public import MLC.ArQ

@[expose] public section

/-! # Limits of orbits of the maps in the box

* `src_lim`, `orb_lim`: limits of points that stay `n → ∞` steps in the source lie in the filled set;
* `kf_lim`: limits of points of filled sets lie in the filled set;
* `box_ql_lsc`: `ql_lsc` for the maps of the box. -/

open Set Filter Topology Metric Complex Function

noncomputable section
namespace MLC.Ar
open MLC.HC MLC.LitRen

variable {B δ θ : ℝ} {S : ℕ → Co} {s : Co}

lemma box_nw (hS : ∀ n, S n ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) : Tendsto S atTop (𝓝[Box B δ θ] s) := tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall hS⟩

/-- limits of points that stay two steps in the source are in the source -/
theorem src_lim (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w))
    (h1 : ∀ᶠ n in atTop, v n ∈ src (S n) ∧ G (S n) (v n) ∈ src (S n)) : w ∈ src s := by
  set r := Real.sqrt (max θ 0)
  have hr : r < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]; exact max_lt hθ one_pos
  have hr2 : r ^ 2 = max θ 0 := Real.sq_sqrt (le_max_right _ _)
  have key : ∀ᶠ n in atTop, inv (S n) (v n) ∈ closedBall (0 : ℂ) r := h1.mono fun n ⟨a1, a2⟩ => by
    have hi := HC.inv_mem a1
    obtain ⟨u, hu, e⟩ := src_subset (hS n) a2
    have hu1 : u ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hθ hu
    have e2 : inv (S n) (v n) ^ 2 = u := (hS n).2.2.2.2.2.1 (sq_mem_ball hi) hu1 (by rw [e]; rfl)
    rw [mem_closedBall_zero_iff] at hu ⊢
    have h3 : ‖inv (S n) (v n)‖ ^ 2 ≤ r ^ 2 := by rw [← norm_pow, e2, hr2]; exact hu.trans (le_max_left _ _)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.sqrt_nonneg _) two_ne_zero).1 h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (key.and h1)
  obtain ⟨t, ht, φ, hφ, hφl⟩ := (isCompact_closedBall (0 : ℂ) r).tendsto_subseq (x := fun n => inv (S (n + N)) (v (n + N))) fun n => (hN _ (Nat.le_add_left _ _)).1
  have ht1 : ‖t‖ < 1 := (mem_closedBall_zero_iff.1 ht).trans_lt hr
  have hφ' : Tendsto (fun k => φ k + N) atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have h2 : Tendsto (fun k => ev (S (φ k + N)).1 (inv (S (φ k + N)) (v (φ k + N)))) atTop (𝓝 (ev s.1 t)) :=
    ev_tendsto (l := atTop) (a := fun k => (S (φ k + N)).1) (.of_forall fun k n => ((hS _).1 n).1)
      (fun n => (((continuous_apply n).comp continuous_fst).tendsto s).comp (hl.comp hφ')) hφl ht1
  have h3 : Tendsto (fun k => ev (S (φ k + N)).1 (inv (S (φ k + N)) (v (φ k + N)))) atTop (𝓝 w) := (hv.comp hφ').congr fun k => (ev_inv (hN _ (Nat.le_add_left _ _)).2.1).symm
  exact ⟨t, mem_ball_zero_iff.2 ht1, tendsto_nhds_unique h2 h3⟩

lemma g_lim (hδ : 0 < δ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝[Box B δ θ] s)) {u : ℕ → ℂ} {w : ℂ} (hu : Tendsto u atTop (𝓝 w)) (hw : w ∈ src s) : Tendsto (fun n => G (S n) (u n)) atTop (𝓝 (G s w)) := by
  have h1 := tendsto_G hδ hs hw
  have h2 : Tendsto (fun n => (S n, u n)) atTop (𝓝[Box B δ θ] s ×ˢ 𝓝 w) := hl.prodMk hu
  have h3 := h1.comp h2
  simpa only [Function.comp_def] using h3

/-- **limits of orbits** -/
theorem orb_lim (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w))
    (h1 : ∀ k, ∀ᶠ n in atTop, (G (S n))^[k] (v n) ∈ src (S n)) : w ∈ Kf (G s) (src s) ∧ ∀ k, Tendsto (fun n => (G (S n))^[k] (v n)) atTop (𝓝 ((G s)^[k] w)) := by
  have hl' := box_nw hS hl
  have step : ∀ k, Tendsto (fun n => (G (S n))^[k] (v n)) atTop (𝓝 ((G s)^[k] w)) → (G s)^[k] w ∈ src s := fun k hk => by
    refine src_lim (v := fun n => (G (S n))^[k] (v n)) hθ hS hs hl hk ?_
    filter_upwards [h1 k, h1 (k + 1)] with n a1 a2
    rw [iterate_succ_apply'] at a2
    exact ⟨a1, a2⟩
  have hlim : ∀ k, Tendsto (fun n => (G (S n))^[k] (v n)) atTop (𝓝 ((G s)^[k] w)) := fun k => by
    induction k with
    | zero => exact hv
    | succ k ih =>
      have h2 : Tendsto (fun n => G (S n) ((G (S n))^[k] (v n))) atTop (𝓝 (G s ((G s)^[k] w))) := g_lim hδ hs hl' ih (step k ih)
      rw [iterate_succ_apply']
      exact h2.congr fun n => (iterate_succ_apply' _ _ _).symm
  exact ⟨fun k => step k (hlim k), hlim⟩

theorem kf_lim (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w))
    (h1 : ∀ᶠ n in atTop, v n ∈ Kf (G (S n)) (src (S n))) : w ∈ Kf (G s) (src s) :=
  (orb_lim hδ hθ hS hs hl hv fun k => h1.mono fun _ hn => hn k).1

/-- a point near the source is in the source -/
lemma src_ev (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (hw : w ∈ src s) : ∀ᶠ n in atTop, v n ∈ src (S n) :=
  ((box_nw hS hl).prodMk hv).eventually ((kern hδ hs hw one_pos).mono fun _ h => h.2.1)

lemma box_cpt (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) (C : Set ℂ) (hC : C ⊆ src s) (hCc : IsCompact C) :
    (∀ᶠ n in atTop, C ⊆ src (S n)) ∧ TendstoUniformlyOn (fun n => G (S n)) (G s) atTop C := by
  refine ⟨(box_nw hS hl).eventually ((near_compact hδ hs hCc hC one_pos).mono fun _ h => h.1), Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [(box_nw hS hl).eventually (near_compact hδ hs hCc hC hε)] with n h z hz
  rw [dist_comm, dist_eq_norm]; exact h.2 z hz

/-- points of the boundary of the filled set are limits of points of the filled sets -/
theorem box_ql_lsc (hδ : 0 < δ) (hθ : θ < 1) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {y : ℕ → M} {y₀ : M} (hy : Tendsto y atTop (𝓝 y₀)) (hc : ∀ n, Cls (y n) (G (S n)) (src (S n)))
    {w : ℂ} (hw : w ∈ frontier (Kf (G s) (src s))) : ∃ (φ : ℕ → ℕ) (v : ℕ → ℂ), StrictMono φ ∧ Tendsto v atTop (𝓝 w) ∧ ∀ m, v m ∈ Kf (G (S (φ m))) (src (S (φ m))) := by
  have h0 := (limclass TnE.lyu413 hδ hθ hS hs hl hy hc).1
  obtain ⟨φ, hφ, h1⟩ := extraction_forall_of_eventually fun m : ℕ => ql_lsc (fun n => ql_G hθ (hS n)) hc (ql_G hθ hs) h0 hy (fun C h1 h2 => box_cpt hδ hS hs hl C h1 h2) hw (isOpen_ball (x := w) (ε := 1 / (m + 1 : ℝ))) (mem_ball_self (by positivity))
  choose v hv using h1
  refine ⟨φ, v, hφ, ?_, fun m => (hv m).2⟩
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun m => (mem_ball.1 (hv m).1).le) tendsto_one_div_add_atTop_nhds_zero_nat)

/-! ## 2. The scaling factor -/

lemma deriv_iter_on {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ g U) {z : ℂ} : ∀ m : ℕ, (∀ k < m, g^[k] z ∈ U) → HasDerivAt g^[m] (∏ k ∈ Finset.range m, deriv g (g^[k] z)) z
  | 0, _ => by simpa using hasDerivAt_id z
  | m + 1, h => by
    rw [iterate_succ', Finset.prod_range_succ, mul_comm]
    exact ((hd.differentiableAt (hU.mem_nhds (h m m.lt_succ_self))).hasDerivAt).comp z (deriv_iter_on hU hd m fun k hk => h k (hk.trans m.lt_succ_self))

lemma box_deriv (hδ : 0 < δ) (hS : ∀ n, S n ∈ Box B δ θ) (hs : s ∈ Box B δ θ) (hl : Tendsto S atTop (𝓝 s)) {v : ℕ → ℂ} {w : ℂ} (hv : Tendsto v atTop (𝓝 w)) (hw : w ∈ src s) :
    Tendsto (fun n => deriv (G (S n)) (v n)) atTop (𝓝 (deriv (G s) w)) := by
  have hso : IsOpen (src s) := isOpen_unif (unif_src hs)
  obtain ⟨r, r0, hr⟩ := nhds_basis_closedBall.mem_iff.1 (hso.mem_nhds hw)
  obtain ⟨h1, h2⟩ := box_cpt hδ hS hs hl _ hr (isCompact_closedBall w r)
  have h3 : TendstoLocallyUniformlyOn (fun n => G (S n)) (G s) atTop (ball w r) := (h2.mono ball_subset_closedBall).tendstoLocallyUniformlyOn
  have h4 := h3.deriv (h1.mono fun n hn => (G_diff (hS n)).mono (ball_subset_closedBall.trans hn)) isOpen_ball
  have h5 : ContinuousAt (deriv (G s)) w := (((G_diff hs).deriv hso).differentiableAt (hso.mem_nhds hw)).continuousAt
  exact h4.tendsto_comp h5.continuousWithinAt (mem_ball_self r0) (tendsto_nhdsWithin_iff.2 ⟨hv, hv.eventually (ball_mem_nhds w r0)⟩)

end MLC.Ar

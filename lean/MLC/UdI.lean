module

public import MLC.UdH

@[expose] public section

/-! # Limits of the rescaled parameter disks

`Lm`: a limit `Φ` of the families `s ↦ R_{x + d s}`, where `x` is the point of class `y` of a primitive copy of diameter `d`, along a sequence of copies whose periods may be unbounded. `Φ` is a holomorphic curve in the slice of a chart.

* `Lm.cls0`, `Lm.cover`: the map `Φ 0` has the class `y₀ = lim y`, and all classes in the `δ`-neighborhood of `y₀` occur for `|s| ≤ κ / 2`;
* **`Lm.inj`: each class in `∂M` occurs at most once on the curve**;
* **`Lm.deriv_ne`: `Φ' 0 ≠ 0`**: transversality, from the disjointness of the leaves (`Ar.simple_of_disj`);
* `chart_fam`, `lm_fam`: such limits exist, for countably many sequences of copies at the same time;
* **`speed`: the speed of the families at the point `x` is bounded below by an absolute constant**, for all primitive copies. -/

open Set Filter Topology Metric Function

noncomputable section
namespace MLC.Ub
open MLC.HC MLC.LitRen MLC.Tun MLC.Bd MLC.Primitive MLC.SatFam MLC.Prim MLC.PrimCopy MLC.NoSize
open MLC.Ar (ar ren A_mul Ret_mul tan_ext)
open MLC.Lg (Graph Idx Good)

local notation "𝕋" => Tn.TT Tn.dht

/-! ## 1. Convergence -/

lemma tlu_joint {E : Type*} [NormedAddCommGroup E] {F : ℕ → ℂ → E} {Φ : ℂ → E} {O : Set ℂ} (hO : IsOpen O) (h : TendstoLocallyUniformlyOn F Φ atTop O) (hc : ContinuousOn Φ O) {s : ℂ} (hs : s ∈ O) :
    Tendsto (fun q : ℕ × ℂ => F q.1 q.2) (atTop ×ˢ 𝓝 s) (𝓝 (Φ s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 h (ε / 2) (half_pos hε) s hs
  rw [hO.nhdsWithin_eq hs] at ht
  have h2 := Metric.tendsto_nhds.1 (hc.continuousAt (hO.mem_nhds hs)) (ε / 2) (half_pos hε)
  filter_upwards [h1.prod_mk (inter_mem ht h2)] with q hq
  have h3 := hq.1 q.2 hq.2.1
  have h4 : dist (Φ q.2) (Φ s) < ε / 2 := hq.2.2
  rw [dist_comm] at h3
  linarith [dist_triangle (F q.1 q.2) (Φ q.2) (Φ s)]

lemma joint_at {E : Type*} [TopologicalSpace E] {F : ℕ → ℂ → E} {e : E} {s : ℕ → ℂ} {s₀ : ℂ} (h : Tendsto (fun q : ℕ × ℂ => F q.1 q.2) (atTop ×ˢ 𝓝 s₀) (𝓝 e)) (hs : Tendsto s atTop (𝓝 s₀)) : Tendsto (fun n => F n (s n)) atTop (𝓝 e) :=
  h.comp (tendsto_id.prodMk hs)

/-- bounded holomorphic families that converge on a dense set converge -/
lemma dense_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {κ C : ℝ} {F : ℕ → ℂ → E} (hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball 0 κ) ∧ ∀ z ∈ ball (0 : ℂ) κ, ‖F k z‖ ≤ C)
    {D : Set ℂ} (hD : Dense D) (hl : ∀ z ∈ D, z ∈ ball (0 : ℂ) κ → ∃ l, Tendsto (fun k => F k z) atTop (𝓝 l)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) κ) : ∃ l, Tendsto (fun k => F k z) atTop (𝓝 l) := by
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
  set L := |C| / (r / 2)
  have hL : 0 ≤ L := by positivity
  have h1 : ∀ᶠ k in atTop, ∀ w ∈ ball z (r / 2), ‖F k w - F k z‖ ≤ L * ‖w - z‖ := by
    filter_upwards [hF] with k ⟨k1, k2⟩ w hw
    refine (convex_ball z (r / 2)).norm_image_sub_le_of_norm_deriv_le (fun u hu => k1.differentiableAt (isOpen_ball.mem_nhds (hrs (ball_subset_ball (by linarith) hu)))) (fun u hu => ?_) (mem_ball_self (by positivity)) hw
    have hsub : closedBall u (r / 2) ⊆ ball 0 κ := fun v hv => hrs (by
      rw [mem_ball] at hu ⊢; rw [mem_closedBall] at hv; linarith [dist_triangle v u z])
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ((k1.mono hsub).diffContOnCl_ball subset_rfl) fun v hv => (k2 v (hsub (sphere_subset_closedBall hv))).trans (le_abs_self C)
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨d, hd1, hd2⟩ := hD.inter_open_nonempty (ball z (min (r / 2) (ε / 4 / (L + 1)))) isOpen_ball ⟨z, mem_ball_self (by positivity)⟩
  have hdr : d ∈ ball z (r / 2) := ball_subset_ball (min_le_left _ _) hd1
  obtain ⟨l, hl⟩ := hl d hd2 (hrs (ball_subset_ball (by linarith) hdr))
  have h4 : ‖d - z‖ < ε / 4 / (L + 1) := by rw [← dist_eq_norm]; exact mem_ball.1 (ball_subset_ball (min_le_right _ _) hd1)
  have h5 : L * ‖d - z‖ < ε / 4 := by
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith [norm_nonneg (d - z)]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨n1, n2⟩ := hN n hn
  obtain ⟨m1, m2⟩ := hN N le_rfl
  have a1 := n1 d hdr
  have a2 := m1 d hdr
  rw [← dist_eq_norm] at a1 a2
  have b1 := dist_triangle4 (F n z) (F n d) (F N d) (F N z)
  have b2 := dist_triangle_right (F n d) (F N d) l
  rw [dist_comm (F n z) (F n d)] at b1
  linarith

/-! ## 2. The classes near a map, in a smaller slice -/

section
variable {y : ℂ} {U Q T : Set ℂ} {W : Set (Tan U)} {Ψ : Tan U → ℂ}

/-- **the classes near a map of class `x ∈ ∂M` in the domain of an equation are graphs in a smaller slice** -/
theorem loc (E : Eqn y U Q T W Ψ) (h0U : (0 : ℂ) ∈ U) {k : Tan U} (hk : k ∈ W) {x : M} (hx : (x : ℂ) ∈ frontier M) (hc : Cls x (fn k) (cs (fn k) U Q)) :
    ∃ (U' Q' T' : Set ℂ) (e : Tan U') (ρ r₁ : ℝ) (Λ : M → Tan U' → ℂ) (r : Tan U →L[ℂ] Tan U'), IsOpen U' ∧ Q' ⊆ U' ∧ IsCompact T' ∧ T' ⊆ Q' ∧ Graph x Q' T' (r k) e ρ r₁ Λ ∧
      ∀ᶠ h in 𝓝 k, r h ∈ ball (r k) ρ ∧ ∀ x' : M, Cls x' (fn h) (cs (fn h) U Q) ↔ Cls x' (fn (r h)) (cs (fn (r h)) U' Q') := by
  have hq := E.ql k hk
  have hn := fn_nrm E.openU h0U k
  have hcsU : cs (fn k) U Q ⊆ U := fun z hz => (cs_subset _ _ _ hz).1
  obtain ⟨N₀, n1, n2, n3⟩ := Lg.graphs_all Ly.matingF Ly.uniqLine hx hq hn hc
  obtain ⟨U', Q', h', ψ, φ, R, S, -, b1, -, b3⟩ := exists_slice hq hn hc (N := N₀ ∩ Q) (n1.inter E.openQ) (subset_inter n2 (Kf_subset.trans hq.subset))
  have hU'c : U' ⊆ cs (fn k) U Q := fun z hz => (b1 (subset_closure hz)).2
  have hU'U : U' ⊆ U := hU'c.trans hcsU
  have hU'Q : U' ⊆ Q := fun z hz => (b1 (subset_closure hz)).1.2
  obtain ⟨r, hr⟩ := PrimCopy.exists_res hU'U
  have e0 : r k = h' := tan_ext fun z hz => by rw [hr _ z hz, b3 z hz]
  obtain ⟨T', e, ρ, r₁, Λ, t1, t2, G⟩ := n3 U' Q' h' (fun z hz => ⟨(b1 (subset_closure hz)).1.1, hU'c hz⟩) (fun z hz => b3 z (subset_closure hz)) S
  have hU'o : IsOpen U' := by obtain ⟨V, hV⟩ := S.src; exact hV.isOpen
  have hQ'U : Q' ⊆ U' := subset_closure.trans S.subQ
  refine ⟨U', Q', T', e, ρ, r₁, Λ, r, hU'o, hQ'U, t1, t2, e0 ▸ G, ?_⟩
  have h1 : ∀ᶠ h in 𝓝 k, r h ∈ ball (r k) ρ := r.continuous.continuousAt.eventually (ball_mem_nhds _ G.hρ)
  filter_upwards [h1, E.openW.mem_nhds hk] with h h1 h2
  refine ⟨h1, fun x' => ?_⟩
  have g := (Ar.Graph.good' G (e0 ▸ h1)).ql
  have hsub : cs (fn (r h)) U' Q' ⊆ U' := fun z hz => (cs_subset _ _ _ hz).1
  have he : EqOn (fn (r h)) (fn h) (cs (fn (r h)) U' Q') := fun z hz => hr h z (subset_closure (hsub hz))
  have hle : cs (fn (r h)) U' Q' ⊆ cs (fn h) U Q := connectedComponentIn_mono 0 fun z hz => ⟨hU'U hz.1, by rw [← hr h z (subset_closure hz.1)]; exact hU'Q (hQ'U hz.2)⟩
  have hq' := g.congr he
  rw [Ly.cls_sub (E.ql h h2) hq' hle]
  exact ⟨fun c => c.transfer (Kf_congr he) hq'.isOpen Kf_subset fun z hz => (he hz).symm, fun c => c.transfer (Kf_congr he).symm g.isOpen Kf_subset he⟩

end

/-! ## 3. The limits -/

variable {J : Type} {b D θ L κ δ : ℝ} {Y : J → M} {X : ∀ j, HC.Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ}

/-- `Φ` is the limit of the rescaled families of the copies `w n ++ [i n]` at the points of class `y n → y₀`, in the chart `j` -/
structure Lm (L κ δ : ℝ) (X : ∀ j, HC.Chart (Y j) b (D ^ 2 / b ^ 2) (b ^ 2 / D ^ 2) θ) (j : J) (w : ℕ → List (𝕋).P) (i : ℕ → (𝕋).P) (y : ℕ → M) (y₀ : M) (Φ : ℂ → Tan (X j).U) : Prop where
  prim : ∀ n, ¬ (𝕋).satellite (i n)
  fit : ∀ᶠ n in atTop, Fit L κ δ X j (w n) (i n) (y n)
  lim : Tendsto y atTop (𝓝 y₀)
  cv : ∀ s ∈ ball (0 : ℂ) κ, Tendsto (fun n => Hm X j (w n) (i n) (y n) s) atTop (𝓝 (Φ s))

namespace Lm
variable {j : J} {w : ℕ → List (𝕋).P} {i : ℕ → (𝕋).P} {y : ℕ → M} {y₀ : M} {Φ : ℂ → Tan (X j).U} (H : Lm L κ δ X j w i y y₀ Φ)
include H

lemma bd : ∀ᶠ n in atTop, DifferentiableOn ℂ (Hm X j (w n) (i n) (y n)) (ball 0 κ) ∧ ∀ s ∈ ball (0 : ℂ) κ, ‖Hm X j (w n) (i n) (y n) s‖ ≤ ‖(X j).h₀‖ + (X j).r := H.fit.mono fun n hn => ⟨hn.diff, fun s hs => by
  have h1 := mem_closedBall_iff_norm.1 (hn.mem hs)
  have h2 := norm_le_norm_add_norm_sub' (Hm X j (w n) (i n) (y n) s) (X j).h₀
  linarith⟩

lemma tlu : TendstoLocallyUniformlyOn (fun n => Hm X j (w n) (i n) (y n)) Φ atTop (ball 0 κ) ∧ DifferentiableOn ℂ Φ (ball 0 κ) :=
  have : CompleteSpace (Tan (X j).U) := Lg.complete (X j).E.openU (X j).zeroU
  Ar.unif_banach H.bd H.cv

lemma joint {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : Tendsto (fun q : ℕ × ℂ => Hm X j (w q.1) (i q.1) (y q.1) q.2) (atTop ×ˢ 𝓝 s) (𝓝 (Φ s)) := tlu_joint (F := fun n => Hm X j (w n) (i n) (y n)) isOpen_ball H.tlu.1 H.tlu.2.continuousOn hs

lemma at_ {s : ℕ → ℂ} {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) κ) (hs : Tendsto s atTop (𝓝 s₀)) : Tendsto (fun n => Hm X j (w n) (i n) (y n) (s n)) atTop (𝓝 (Φ s₀)) := by
  exact joint_at (F := fun n => Hm X j (w n) (i n) (y n)) (H.joint hs₀) hs

lemma mem {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : Φ s ∈ closedBall (X j).h₀ (X j).r := isClosed_closedBall.mem_of_tendsto (H.cv s hs) (H.fit.mono fun n hn => hn.mem hs)
lemma memW {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : Φ s ∈ (X j).W := (X j).ballW (H.mem hs)
lemma ql {s : ℂ} (hs : s ∈ ball (0 : ℂ) κ) : QL (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q) (X j).Q := (X j).E.ql _ (H.memW hs)

/-- limits of classes -/
lemma cls_lim {s : ℕ → ℂ} {s₀ : ℂ} (hs₀ : s₀ ∈ ball (0 : ℂ) κ) (hs : Tendsto s atTop (𝓝 s₀)) (hsm : ∀ᶠ n in atTop, s n ∈ ball (0 : ℂ) κ) {x : ℕ → M} {x₀ : M} (hx : Tendsto x atTop (𝓝 x₀))
    (hc : ∀ᶠ n in atTop, Cls (x n) (fn (Hm X j (w n) (i n) (y n) (s n))) (cs (fn (Hm X j (w n) (i n) (y n) (s n))) (X j).U (X j).Q)) : Cls x₀ (fn (Φ s₀)) (cs (fn (Φ s₀)) (X j).U (X j).Q) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H.fit.and (hsm.and hc))
  have hsh := tendsto_add_atTop_nat N
  exact (X j).E.cls_lim lit8B.lyu413 (X j).zeroU (h := fun n => Hm X j (w (n + N)) (i (n + N)) (y (n + N)) (s (n + N))) (fun n => (hN _ (Nat.le_add_left _ _)).1.memW (hN _ (Nat.le_add_left _ _)).2.1) (H.memW hs₀)
    ((H.at_ hs₀ hs).comp hsh) (hx.comp hsh) fun n => (hN _ (Nat.le_add_left _ _)).2.2

lemma cls0 (hκ : 0 < κ) (hδ : 0 < δ) : Cls y₀ (fn (Φ 0)) (cs (fn (Φ 0)) (X j).U (X j).Q) :=
  H.cls_lim (mem_ball_self hκ) tendsto_const_nhds (.of_forall fun _ => mem_ball_self hκ) H.lim (H.fit.mono fun n hn => hn.cls hδ)

/-- **all classes near `y₀` occur** -/
theorem cover (hκ : 0 < κ) {x : M} (hx : dist x y₀ < δ) : ∃ s ∈ closedBall (0 : ℂ) (κ / 2), Cls x (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q) := by
  have h1 : ∀ᶠ n in atTop, dist x (y n) < δ := (tendsto_const_nhds.dist H.lim).eventually_lt_const hx
  set s : ℕ → ℂ := fun n => (HC.pt 𝕋 (w n) (i n) x - HC.pt 𝕋 (w n) (i n) (y n)) / dm (w n) (i n) with hs
  have hd : ∀ n, (dm (w n) (i n) : ℂ) ≠ 0 := fun n => by exact_mod_cast (dm_pos _ _).ne'
  have e : ∀ n, cp (w n) (i n) (y n) (s n) = HC.pt 𝕋 (w n) (i n) x := fun n => by rw [cp, hs]; simp only; rw [mul_div_cancel₀ _ (hd n)]; ring
  have h2 : ∀ᶠ n in atTop, s n ∈ closedBall (0 : ℂ) (κ / 2) ∧ Cls x (fn (Hm X j (w n) (i n) (y n) (s n))) (cs (fn (Hm X j (w n) (i n) (y n) (s n))) (X j).U (X j).Q) := by
    filter_upwards [h1, H.fit] with n n1 n2
    obtain ⟨k1, k2⟩ := n2.2 x n1
    refine ⟨?_, by rw [Hm, e]; exact k2⟩
    rw [mem_closedBall_zero_iff, hs]; simp only
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (dm_pos _ _).le, div_le_iff₀ (dm_pos _ _)]
    exact (mem_ball_iff_norm.1 k1).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  obtain ⟨s₀, hs₀, φ, hφ, hl⟩ := (isCompact_closedBall (0 : ℂ) (κ / 2)).tendsto_subseq fun n => (hN (n + N) (Nat.le_add_left _ _)).1
  have hs₀' : s₀ ∈ ball (0 : ℂ) κ := closedBall_subset_ball (half_lt_self hκ) hs₀
  have hφN : Tendsto (fun n => φ n + N) atTop atTop := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have H' : Lm L κ δ X j (fun n => w (φ n + N)) (fun n => i (φ n + N)) (fun n => y (φ n + N)) y₀ Φ := ⟨fun n => H.prim _, hφN.eventually H.fit, H.lim.comp hφN, fun s hs => (H.cv s hs).comp hφN⟩
  exact ⟨s₀, hs₀, H'.cls_lim hs₀' hl (.of_forall fun n => closedBall_subset_ball (half_lt_self hκ) (hN _ (Nat.le_add_left _ _)).1) tendsto_const_nhds (.of_forall fun n => (hN _ (Nat.le_add_left _ _)).2)⟩

/-- near a map of the curve with class `x ∈ ∂M`: either all maps have this class, or no other map; and then the families have it near this map too -/
lemma alt {x : M} (hx : (x : ℂ) ∈ frontier M) {s₁ : ℂ} (hs₁ : s₁ ∈ ball (0 : ℂ) κ) (hc : Cls x (fn (Φ s₁)) (cs (fn (Φ s₁)) (X j).U (X j).Q)) :
    (∀ᶠ s in 𝓝 s₁, Cls x (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q)) ∨ ((∀ᶠ s in 𝓝[≠] s₁, ¬ Cls x (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q)) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ s ∈ ball s₁ ε, Cls x (fn (Hm X j (w n) (i n) (y n) s)) (cs (fn (Hm X j (w n) (i n) (y n) s)) (X j).U (X j).Q)) := by
  obtain ⟨U', Q', T', e, ρ, r₁, Λ, r, o1, o2, o3, o4, G, hloc⟩ := loc (X j).E (X j).zeroU (H.memW hs₁) hx hc
  have hxG : x ∈ Ar.Gr Q' (r (Φ s₁)) e ρ r₁ Λ := G.graph.self_of_nhdsWithin (.inl hx)
  have hΦc : ∀ s ∈ ball (0 : ℂ) κ, ContinuousAt Φ s := fun s hs => H.tlu.2.continuousOn.continuousAt (isOpen_ball.mem_nhds hs)
  set S : Set (Tan (X j).U) := {h | r h ∈ ball (r (Φ s₁)) ρ ∧ ∀ x' : M, Cls x' (fn h) (cs (fn h) (X j).U (X j).Q) ↔ Cls x' (fn (r h)) (cs (fn (r h)) U' Q')} with hS
  have hz : ∀ h ∈ S, Λ x (r h) = 0 ↔ Cls x (fn h) (cs (fn h) (X j).U (X j).Q) := fun h hh => by rw [Ar.Gr.zero G hxG hh.1, hh.2 x]
  -- a small disk
  have h1 : ∀ᶠ q : ℕ × ℂ in atTop ×ˢ 𝓝 s₁, Hm X j (w q.1) (i q.1) (y q.1) q.2 ∈ S := (H.joint hs₁).eventually hloc
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 h1
  have h2 : ∀ᶠ s in 𝓝 s₁, Φ s ∈ S := (hΦc s₁ hs₁).eventually hloc
  obtain ⟨ζ, hζ, hζs⟩ := Metric.eventually_nhds_iff_ball.1 (hpb.and (h2.and (isOpen_ball.mem_nhds hs₁)))
  set m₀ : ℂ → ℂ := fun s => Λ x (r (Φ s)) with hm₀
  have hm₀d : DifferentiableOn ℂ m₀ (ball s₁ ζ) := fun s hs => by
    have k := (hζs s hs).2
    exact (((hxG.1 _ k.1.1).differentiableAt.comp s (r.differentiableAt.comp s (H.tlu.2.differentiableAt (isOpen_ball.mem_nhds k.2)))) : DifferentiableAt ℂ m₀ s).differentiableWithinAt
  have hm₀0 : m₀ s₁ = 0 := (hz _ (hζs s₁ (mem_ball_self hζ)).2.1).2 hc
  rcases (hm₀d.analyticAt (ball_mem_nhds _ hζ)).eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · left
    filter_upwards [h3, h2] with s s1 s2 using (hz _ s2).1 s1
  right
  refine ⟨by filter_upwards [h3, h2.filter_mono nhdsWithin_le_nhds] with s s1 s2 using fun h => s1 ((hz _ s2).2 h), fun ε hε => ?_⟩
  have h4 := hurwitz (F := fun n s => Λ x (r (Hm X j (w n) (i n) (y n) s))) (l := atTop) (g := m₀) (t₀ := s₁) hζ ?_ ?_ hm₀d hm₀0 (fun h => ?_) (lt_min hε hζ)
  · filter_upwards [h4, hpa] with n ⟨t, t1, t2⟩ n2
    exact ⟨t, ball_subset_ball (min_le_left _ _) t1, (hz _ (hpab n2 (hζs t (ball_subset_ball (min_le_right _ _) t1)).1)).1 t2⟩
  · filter_upwards [hpa, H.bd] with n n1 n2 s hs
    have k := hζs s hs
    exact (((hxG.1 _ (hpab n1 k.1).1).differentiableAt.comp s (r.differentiableAt.comp s (n2.1.differentiableAt (isOpen_ball.mem_nhds k.2.2)))) : DifferentiableAt ℂ (fun s => Λ x (r (Hm X j (w n) (i n) (y n) s))) s).differentiableWithinAt
  · intro t ht
    have k := (hζs t ht).2
    exact ((hxG.1 _ k.1.1).continuousAt.tendsto.comp (r.continuous.continuousAt.tendsto.comp (H.joint k.2)))
  · obtain ⟨s, s1, s2⟩ := ((h.filter_mono nhdsWithin_le_nhds).and h3).exists
    exact s2 s1

/-- **each class in `∂M` occurs at most once** -/
theorem inj (hκ : 0 < κ) (hδ : 0 < δ) (At : Atlas J b D θ L κ δ Y X) (hy₀ : (y₀ : ℂ) ∈ frontier M) {x : M} (hx : (x : ℂ) ∈ frontier M) {s₁ s₂ : ℂ} (hs₁ : s₁ ∈ ball (0 : ℂ) κ) (hs₂ : s₂ ∈ ball (0 : ℂ) κ)
    (h1 : Cls x (fn (Φ s₁)) (cs (fn (Φ s₁)) (X j).U (X j).Q)) (h2 : Cls x (fn (Φ s₂)) (cs (fn (Φ s₂)) (X j).U (X j).Q)) : s₁ = s₂ := by
  -- the class is not constant near a point
  have key : ∀ s ∈ ball (0 : ℂ) κ, Cls x (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q) → ¬ ∀ᶠ s' in 𝓝 s, Cls x (fn (Φ s')) (cs (fn (Φ s')) (X j).U (X j).Q) := fun s hs _ hno => by
    have : PreconnectedSpace (ball (0 : ℂ) κ) := isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
    set I : Set (ball (0 : ℂ) κ) := {s | ∀ᶠ s' in 𝓝 (s : ℂ), Cls x (fn (Φ s')) (cs (fn (Φ s')) (X j).U (X j).Q)} with hI
    have o : IsOpen I := isOpen_iff_mem_nhds.2 fun s hs => (continuous_subtype_val.tendsto s).eventually (eventually_eventually_nhds.2 hs)
    have c : IsClosed I := IsSeqClosed.isClosed fun u s hu hus => by
      have hus' : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 (s : ℂ)) := (continuous_subtype_val.tendsto s).comp hus
      have k1 : Cls x (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q) := (X j).E.cls_lim lit8B.lyu413 (X j).zeroU (h := fun n => Φ (u n)) (fun n => H.memW (u n).2) (H.memW s.2)
        ((H.tlu.2.continuousOn.continuousAt (isOpen_ball.mem_nhds s.2)).tendsto.comp hus') (tendsto_const_nhds (x := x)) fun n => (hu n).self_of_nhds
      rcases H.alt hx s.2 k1 with k | ⟨k, -⟩
      · exact k
      by_cases hex : ∃ n, (u n : ℂ) = s
      · obtain ⟨n, hn⟩ := hex
        have := hu n
        rw [hI, mem_ofPred_eq, hn] at this; exact this
      push Not at hex
      have k2 : Tendsto (fun n => (u n : ℂ)) atTop (𝓝[≠] (s : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨hus', .of_forall hex⟩
      obtain ⟨n, hn⟩ := (k2.eventually k).exists
      exact absurd (hu n).self_of_nhds hn
    have hu : I = univ := IsClopen.eq_univ ⟨c, o⟩ ⟨⟨s, hs⟩, hno⟩
    have hall : ∀ s ∈ ball (0 : ℂ) κ, Cls x (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q) := fun s hs => (hu ▸ mem_univ (⟨s, hs⟩ : ball (0 : ℂ) κ) : (⟨s, hs⟩ : ball (0 : ℂ) κ) ∈ I).self_of_nhds
    have e1 : x = y₀ := Str.strUnique _ _ _ _ _ (H.ql (mem_ball_self hκ)) (hall 0 (mem_ball_self hκ)) (H.cls0 hκ hδ)
    obtain ⟨u, u1, u2⟩ := Ar.exists_idx hy₀
    obtain ⟨n, hn⟩ := ((u1.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds y₀ hδ)).exists
    obtain ⟨s', t1, t2⟩ := H.cover hκ (mem_ball.1 hn)
    have t3 : s' ∈ ball (0 : ℂ) κ := closedBall_subset_ball (half_lt_self hκ) t1
    exact u2 n ((Str.strUnique _ _ _ _ _ (H.ql t3) t2 (hall s' t3)).trans e1)
  by_contra hne
  have p1 := ((H.alt hx hs₁ h1).resolve_left (key s₁ hs₁ h1)).2
  have p2 := ((H.alt hx hs₂ h2).resolve_left (key s₂ hs₂ h2)).2
  obtain ⟨ε₁, he1, hb1⟩ := Metric.isOpen_iff.1 isOpen_ball s₁ hs₁
  obtain ⟨ε₂, he2, hb2⟩ := Metric.isOpen_iff.1 isOpen_ball s₂ hs₂
  have hd := dist_pos.2 hne
  obtain ⟨n, ⟨t, t1, t2⟩, ⟨t', t1', t2'⟩, hn⟩ := ((p1 (min ε₁ (dist s₁ s₂ / 2)) (by positivity)).and ((p2 (min ε₂ (dist s₁ s₂ / 2)) (by positivity)).and H.fit)).exists
  have a1 := At.one j (w n) (i n) (H.prim n) _ (hn.oo (hb1 (ball_subset_ball (min_le_left _ _) t1))) x t2
  have a2 := At.one j (w n) (i n) (H.prim n) _ (hn.oo (hb2 (ball_subset_ball (min_le_left _ _) t1'))) x t2'
  have a3 : t = t' := by
    have := a1.trans a2.symm
    rw [cp, cp, add_right_inj] at this
    exact mul_left_cancel₀ (by exact_mod_cast (dm_pos _ _).ne') this
  have b1 := (mem_ball.1 t1).trans_le (min_le_right _ _)
  have b2 := (mem_ball.1 t1').trans_le (min_le_right _ _)
  rw [← a3] at b2
  linarith [dist_triangle_left s₁ s₂ t]

end Lm

/-- points of `∂M` are not isolated in it -/
lemma fr_near {y₀ : M} (hy₀ : (y₀ : ℂ) ∈ frontier M) : ∃ x : ℕ → M, Tendsto x atTop (𝓝 y₀) ∧ ∀ n, x n ≠ y₀ ∧ (x n : ℂ) ∈ frontier M := by
  have : Nontrivial FM := by
    obtain ⟨i, i', hne⟩ := Ar.two_letters
    obtain ⟨u, hu⟩ := copy_fr [i]
    obtain ⟨u', hu'⟩ := copy_fr [i']
    exact ⟨⟨_, hu⟩, ⟨_, hu'⟩, fun h => disjoint_left.1 ((𝕋).disj i i' hne) ⟨u, rfl⟩ ⟨u', (Subtype.ext_iff.1 h).symm⟩⟩
  have : ConnectedSpace FM := { toNonempty := ⟨⟨y₀, hy₀⟩⟩ }
  have h1 : (𝓝[≠] (⟨y₀, hy₀⟩ : FM)).NeBot := inferInstance
  obtain ⟨x, hx⟩ := exists_seq_tendsto (𝓝[≠] (⟨y₀, hy₀⟩ : FM))
  obtain ⟨h2, h3⟩ := tendsto_nhdsWithin_iff.1 hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 h3
  exact ⟨fun n => x (n + N), (continuous_subtype_val.tendsto _).comp (h2.comp (tendsto_add_atTop_nat N)), fun n => ⟨fun h => hN (n + N) (Nat.le_add_left _ _) (Subtype.ext h), (x (n + N)).2⟩⟩

/-- **transversality** -/
theorem Lm.deriv_ne {j : J} {w : ℕ → List (𝕋).P} {i : ℕ → (𝕋).P} {y : ℕ → M} {y₀ : M} {Φ : ℂ → Tan (X j).U} (H : Lm L κ δ X j w i y y₀ Φ) (hκ : 0 < κ) (hδ : 0 < δ) (At : Atlas J b D θ L κ δ Y X) (hy₀ : (y₀ : ℂ) ∈ frontier M) : deriv Φ 0 ≠ 0 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) κ := mem_ball_self hκ
  have hc := H.cls0 hκ hδ
  obtain ⟨U', Q', T', e, ρ, r₁, Λ, r, o1, o2, o3, o4, G, hloc⟩ := loc (X j).E (X j).zeroU (H.memW h00) hy₀ hc
  have hΦd : ∀ s ∈ ball (0 : ℂ) κ, DifferentiableAt ℂ Φ s := fun s hs => H.tlu.2.differentiableAt (isOpen_ball.mem_nhds hs)
  obtain ⟨ζ, hζ, hζs⟩ := Metric.eventually_nhds_iff_ball.1 (((hΦd 0 h00).continuousAt.eventually hloc).and (isOpen_ball.mem_nhds h00))
  obtain ⟨x, x1, x2⟩ := fr_near hy₀
  have x3 : Tendsto x atTop (𝓝[Idx] y₀) := tendsto_nhdsWithin_iff.2 ⟨x1, .of_forall fun n => .inl (x2 n).2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (x3.eventually G.graph)
  have hyG : y₀ ∈ Ar.Gr Q' (r (Φ 0)) e ρ r₁ Λ := G.graph.self_of_nhdsWithin (.inl hy₀)
  have hxG : ∀ n, x (n + N) ∈ Ar.Gr Q' (r (Φ 0)) e ρ r₁ Λ := fun n => hN _ (Nat.le_add_left _ _)
  have hdf : ∀ x' ∈ Ar.Gr Q' (r (Φ 0)) e ρ r₁ Λ, DifferentiableOn ℂ (fun s => Λ x' (r (Φ s))) (ball 0 ζ) := fun x' hx' s hs => by
    have k := hζs s hs
    exact (((hx'.1 _ k.1.1).differentiableAt.comp s (r.differentiableAt.comp s (hΦd s k.2))) : DifferentiableAt ℂ (fun s => Λ x' (r (Φ s))) s).differentiableWithinAt
  have hz : ∀ x' ∈ Ar.Gr Q' (r (Φ 0)) e ρ r₁ Λ, ∀ s ∈ ball (0 : ℂ) ζ, Λ x' (r (Φ s)) = 0 ↔ Cls x' (fn (Φ s)) (cs (fn (Φ s)) (X j).U (X j).Q) := fun x' hx' s hs => by
    have k := (hζs s hs).1
    rw [Ar.Gr.zero G hx' k.1, k.2 x']
  have h1 : deriv (fun s => Λ y₀ (r (Φ s))) 0 ≠ 0 := by
    refine Ar.simple_of_disj hζ (m := fun n s => Λ (x (n + N)) (r (Φ s))) (fun n => hdf _ (hxG n)) (hdf _ hyG) ?_ ((hz _ hyG 0 (mem_ball_self hζ)).2 hc) (fun s hs h => ?_) (fun n s hs s' hs' h h' => ?_) fun n s hs h => ?_
    · refine Ar.unif_of_pt (C := r₁) (.of_forall fun n => ⟨hdf _ (hxG n), fun s hs => ((hxG n).2 _ (hζs s hs).1.1).1.le⟩) (hdf _ hyG) fun s hs => ?_
      exact (G.lim _ (hζs s hs).1.1).comp (x3.comp (tendsto_add_atTop_nat N))
    · exact H.inj hκ hδ At hy₀ hy₀ (hζs s hs).2 h00 ((hz _ hyG s hs).1 h) hc
    · exact H.inj hκ hδ At hy₀ (x2 _).2 (hζs s hs).2 (hζs s' hs').2 ((hz _ (hxG n) s hs).1 h) ((hz _ (hxG n) s' hs').1 h')
    · exact (x2 _).1 (Ar.Gr.inj G (hxG n) hyG (hζs s hs).1.1 h)
  intro h0
  apply h1
  have k := (hζs 0 (mem_ball_self hζ)).1.1
  have h2 : HasDerivAt (fun s => r (Φ s)) (r (deriv Φ 0)) 0 := r.hasFDerivAt.comp_hasDerivAt 0 (hΦd 0 h00).hasDerivAt
  have h3 := (hyG.1 _ k).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 h2
  rw [h0, map_zero, map_zero] at h3
  exact h3.deriv

/-! ## 4. Existence -/

/-- one chart for each of countably many sequences -/
lemma chart_fam (At : Atlas J b D θ L κ δ Y X) {ι : Type} [Countable ι] {w : ι → ℕ → List (𝕋).P} {i : ι → ℕ → (𝕋).P} {y : ι → ℕ → M} (hi : ∀ m n, ¬ (𝕋).satellite (i m n)) (hy : ∀ m n, (y m n : ℂ) ∈ frontier M) :
    ∃ (φ : ℕ → ℕ) (j : ι → J), StrictMono φ ∧ ∀ m, ∀ᶠ n in atTop, Fit L κ δ X (j m) (w m (φ n)) (i m (φ n)) (y m (φ n)) := by
  have := At.fin
  let _ : TopologicalSpace J := ⊥
  have : DiscreteTopology J := ⟨rfl⟩
  let _ : MetricSpace J := TopologicalSpace.metrizableSpaceMetric J
  choose j hj using fun m n => At.at_ (w m n) (i m n) (hi m n) (y m n) (hy m n)
  obtain ⟨φ, x, h1, h2⟩ := diag_cpt (X := fun _ : ι => J) (K := fun _ => univ) (fun _ => isCompact_univ) (f := fun n m => j m n) fun m => .of_forall fun n => mem_univ _
  refine ⟨φ, x, h1, fun m => ?_⟩
  have h3 := (h2 m).2
  rw [nhds_discrete, tendsto_pure] at h3
  filter_upwards [h3] with n hn
  rw [← hn]; exact hj m (φ n)

/-- **limits exist**, for countably many sequences at the same time -/
theorem lm_fam (hκ : 0 < κ) {ι : Type} [Countable ι] {j : ι → J} {w : ι → ℕ → List (𝕋).P} {i : ι → ℕ → (𝕋).P} {y : ι → ℕ → M} {y₀ : ι → M} (hi : ∀ m n, ¬ (𝕋).satellite (i m n)) (hf : ∀ m, ∀ᶠ n in atTop, Fit L κ δ X (j m) (w m n) (i m n) (y m n))
    (hy : ∀ m, Tendsto (y m) atTop (𝓝 (y₀ m))) : ∃ (φ : ℕ → ℕ) (Φ : ∀ m, ℂ → Tan (X (j m)).U), StrictMono φ ∧ ∀ m, Lm L κ δ X (j m) (fun n => w m (φ n)) (fun n => i m (φ n)) (fun n => y m (φ n)) (y₀ m) (Φ m) := by
  classical
  choose K hK hKr hKm using fun j => (X j).cpt (L := L)
  set d : ℕ → ℂ := fun k => if TopologicalSpace.denseSeq ℂ k ∈ ball (0 : ℂ) κ then TopologicalSpace.denseSeq ℂ k else 0 with hd
  have hdb : ∀ k, d k ∈ ball (0 : ℂ) κ := fun k => by
    simp only [hd]; split_ifs with h
    exacts [h, mem_ball_self hκ]
  obtain ⟨φ, x, h1, h2⟩ := diag_cpt (ι := ι × ℕ) (X := fun a => Tan (X (j a.1)).U) (K := fun a => K (j a.1)) (fun a => hK _) (f := fun n a => Hm X (j a.1) (w a.1 n) (i a.1 n) (y a.1 n) (d a.2))
    fun a => (hf a.1).mono fun n hn => hKm _ _ (per_pos _ _) _ _ (hn.oo (hdb a.2))
  have h3 : ∀ m, ∀ s ∈ ball (0 : ℂ) κ, ∃ l, Tendsto (fun n => Hm X (j m) (w m (φ n)) (i m (φ n)) (y m (φ n)) s) atTop (𝓝 l) := fun m s hs => by
    have : CompleteSpace (Tan (X (j m)).U) := Lg.complete (X (j m)).E.openU (X (j m)).zeroU
    refine dense_banach (F := fun n s => Hm X (j m) (w m (φ n)) (i m (φ n)) (y m (φ n)) s) (C := ‖(X (j m)).h₀‖ + (X (j m)).r) ?_ (TopologicalSpace.denseRange_denseSeq ℂ) ?_ hs
    · refine (h1.tendsto_atTop.eventually (hf m)).mono fun n hn => ⟨hn.diff, fun s hs => ?_⟩
      have k1 := mem_closedBall_iff_norm.1 (hn.mem hs)
      have k2 := norm_le_norm_add_norm_sub' (Hm X (j m) (w m (φ n)) (i m (φ n)) (y m (φ n)) s) (X (j m)).h₀
      linarith
    · rintro _ ⟨k, rfl⟩ hz
      have e : d k = TopologicalSpace.denseSeq ℂ k := by simp only [hd]; rw [ite_eq_left hz]
      rw [← e]; exact ⟨_, (h2 (m, k)).2⟩
  choose! Φ hΦ using h3
  exact ⟨φ, Φ, h1, fun m => ⟨fun n => hi _ _, h1.tendsto_atTop.eventually (hf m), (hy m).comp h1.tendsto_atTop, hΦ m⟩⟩

/-- the derivatives converge -/
lemma Lm.deriv_lim {j : J} {w : ℕ → List (𝕋).P} {i : ℕ → (𝕋).P} {y : ℕ → M} {y₀ : M} {Φ : ℂ → Tan (X j).U} (H : Lm L κ δ X j w i y y₀ Φ) (hκ : 0 < κ) : Tendsto (fun n => deriv (Hm X j (w n) (i n) (y n)) 0) atTop (𝓝 (deriv Φ 0)) :=
  have : CompleteSpace (Tan (X j).U) := Lg.complete (X j).E.openU (X j).zeroU
  (H.tlu.1.deriv (H.bd.mono fun n hn => hn.1) isOpen_ball).tendsto_at (mem_ball_self hκ)

/-- **The speed of the families is bounded below**, uniformly over all primitive copies. -/
theorem speed (At : Atlas J b D θ L κ δ Y X) : ∃ a > 0, ∀ (j : J) (w : List (𝕋).P) (i : (𝕋).P), ¬ (𝕋).satellite i → ∀ y : M, (y : ℂ) ∈ frontier M → Fit L κ δ X j w i y → a ≤ ‖deriv (Hm X j w i y) 0‖ := by
  obtain ⟨-, -, -, -, hκ, hδ⟩ := At.pos
  have := At.fin
  have key : ∀ j : J, ∃ a > 0, ∀ (w : List (𝕋).P) (i : (𝕋).P), ¬ (𝕋).satellite i → ∀ y : M, (y : ℂ) ∈ frontier M → Fit L κ δ X j w i y → a ≤ ‖deriv (Hm X j w i y) 0‖ := fun j => by
    by_contra! hcon
    choose w i hi y hy hf hsm using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨y₀, -, χ, hχ, hl⟩ := (isCompact_univ (X := FM)).tendsto_subseq (x := fun n => (⟨y n, hy n⟩ : FM)) fun _ => mem_univ _
    obtain ⟨φ, Φ, hφ, H⟩ := lm_fam (X := X) (L := L) (δ := δ) hκ (ι := Unit) (j := fun _ => j) (w := fun _ n => w (χ n)) (i := fun _ n => i (χ n)) (y := fun _ n => y (χ n)) (y₀ := fun _ => y₀) (fun _ n => hi _) (fun _ => .of_forall fun n => hf _)
      fun _ => (continuous_subtype_val.tendsto y₀).comp hl
    refine (H ()).deriv_ne hκ hδ At y₀.2 (norm_eq_zero.1 (tendsto_nhds_unique ((H ()).deriv_lim hκ).norm ?_))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (hsm _).le) ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (hχ.comp hφ).tendsto_atTop)
  choose a ha h using key
  have h1 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ j, e ≤ a j := eventually_all.2 fun j => nhdsWithin_le_nhds (Iic_mem_nhds (ha j))
  obtain ⟨e, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h3, fun j w i hi y hy hf => (h2 j).trans (h j w i hi y hy hf)⟩

end MLC.Ub
